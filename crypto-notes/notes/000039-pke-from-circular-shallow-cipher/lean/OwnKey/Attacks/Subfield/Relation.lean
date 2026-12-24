import Shared.Algebra.Polynomial.Lagrange
import Shared.Complexity.Math.Sizes
import Shared.Cryptography.Noise.Elimination
import Shared.Probability.Basic

/-! # A relation that is rare and easy to detect

Let y assign a bit to each element of a finite field K. The distinguisher of Section 11 looks for polynomials of low
degree with g(x) y(x) = h(x) + h'(x^e) for all x. They rarely exist if the bits are uniform, and Gaussian elimination
decides whether they do. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography Finset Matrix Polynomial
open Noise (generalizedInverse)

variable {K : Type} [Field K] {e D : ℕ}

/-- There are polynomials g ≠ 0, h and h' of degree below D such that g(x) y(x) = h(x) + h'(x^e) for all x. -/
def HasPolynomialRelation [Algebra F2 K] (e D : ℕ) (y : K → F2) : Prop :=
  ∃ g h h' : degreeLT K D, g ≠ 0 ∧ ∀ x, g.1.eval x * algebraMap F2 K (y x) = h.1.eval x + h'.1.eval (x ^ e)

/-! ## Uniform bits rarely have one -/

section Counting
variable [Fintype K] [Algebra F2 K]

/-- One choice of the polynomials fixes y everywhere but at the roots of g. -/
private theorem pr_one_choice (g : degreeLT K D) (r : K → K) :
    ((unif (K → F2)).pr fun y => g ≠ 0 ∧ ∀ x, g.1.eval x * algebraMap F2 K (y x) = r x) ≤
      2 ^ D / 2 ^ Fintype.card K := by
  classical
  by_cases zero : g = 0
  · rw [Law.pr_eq_zero _ fun _ h => h.1 zero]
    positivity
  have nonzero : g.1 ≠ 0 := fun h => zero (Subtype.ext h)
  have few_roots : #{x | g.1.eval x = 0} ≤ D :=
    (card_filter_eval_eq_zero_le nonzero _).trans (natDegree_lt_of_mem_degreeLT g.2 nonzero).le
  let Fits (x : K) (b : F2) : Prop := g.1.eval x * algebraMap F2 K b = r x
  have one_point (x : K) : (unif F2).pr (Fits x) ≤ (if g.1.eval x = 0 then 2 else 1) / 2 := by
    rw [Law.pr_eq, ex_unif_F2]
    gcongr
    simp only [Fits, map_zero, map_one, mul_zero, mul_one]
    split_ifs <;> simp_all [one_add_one_eq_two]
  calc _ ≤ (unif (K → F2)).pr fun y => ∀ x, Fits x (y x) := Law.pr_mono _ fun _ => And.right
    _ = ∏ x, (unif F2).pr (Fits x) := by rw [unif_fun, Law.pr_pi_forall]
    _ ≤ ∏ x, (if g.1.eval x = 0 then 2 else 1) / 2 := prod_le_prod₀ (fun _ _ => Law.pr_nonneg ..) fun x _ => one_point x
    _ = 2 ^ #{x | g.1.eval x = 0} / 2 ^ Fintype.card K := by simp [prod_div_distrib, prod_ite]
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_right₀ one_le_two few_roots) (by positivity)

/-- The union bound over the three polynomials. -/
theorem pr_hasPolynomialRelation_le :
    (unif (K → F2)).pr (HasPolynomialRelation e D) ≤ (Fintype.card K ^ D) ^ 3 * 2 ^ D / 2 ^ Fintype.card K := by
  refine (Law.pr_exists_le_card_mul_const _ fun g => Law.pr_exists_le_card_mul_const _ fun _ =>
    Law.pr_exists_le_card_mul_const _ fun _ => pr_one_choice g _).trans_eq ?_
  rw [card_degreeLT, Nat.cast_pow]
  ring

end Counting

/-! ## Gaussian elimination finds it -/

/-- A generalized inverse shows whether a homogeneous system has a solution that is nonzero at the position j. -/
private theorem exists_solution_iff {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix ι κ K) (j : κ) : (∃ v, M *ᵥ v = 0 ∧ v j ≠ 0) ↔ (generalizedInverse M * M) j ≠ (1 : Matrix κ κ K) j := by
  constructor
  · rintro ⟨v, solves, nonzero⟩ same
    have fixed : ((generalizedInverse M * M) *ᵥ v) j = ((1 : Matrix κ κ K) *ᵥ v) j := congrArg (· ⬝ᵥ v) same
    rw [← mulVec_mulVec, solves, mulVec_zero, one_mulVec] at fixed
    exact nonzero fixed.symm
  · intro differ
    obtain ⟨l, differ⟩ := Function.ne_iff.1 differ
    refine ⟨(generalizedInverse M * M - 1) *ᵥ Pi.single l 1, ?_, ?_⟩
    · rw [mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, Noise.mul_generalizedInverse_mul, Matrix.mul_one, sub_self,
        zero_mulVec]
    · rw [mulVec_single_one]
      exact sub_ne_zero.2 differ

variable [Algebra F2 K]

/-- The relation as a linear system, with one equation for each x. The unknowns are the coefficients of g, h and h'. -/
private def system (e D : ℕ) (y : K → F2) : Matrix K (Fin 3 × Fin D) K :=
  .of fun x c => ![x ^ c.2.val * algebraMap F2 K (y x), -x ^ c.2.val, -(x ^ e) ^ c.2.val] c.1

private theorem solves_system_iff (y : K → F2) (p : Fin 3 → degreeLT K D) :
    system e D y *ᵥ (fun c => degreeLTEquiv K D (p c.1) c.2) = 0 ↔
      ∀ x, (p 0).1.eval x * algebraMap F2 K (y x) = (p 1).1.eval x + (p 2).1.eval (x ^ e) := by
  refine _root_.funext_iff.trans (forall_congr' fun x => .trans (Eq.congr_left ?_) sub_eq_zero)
  simp [system, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, eval_eq_sum_of_mem_degreeLT (p _).2,
    Finset.sum_mul, mul_comm _ (coeff _ _), mul_assoc]
  ring

private theorem relation_iff_solution (y : K → F2) :
    HasPolynomialRelation e D y ↔ ∃ i v, system e D y *ᵥ v = 0 ∧ v (0, i) ≠ 0 := by
  constructor
  · rintro ⟨g, h, h', nonzero, relation⟩
    obtain ⟨i, coefficient⟩ := Function.ne_iff.1 ((degreeLTEquiv K D).map_ne_zero_iff.2 nonzero)
    exact ⟨i, _, (solves_system_iff y ![g, h, h']).2 relation, coefficient⟩
  · rintro ⟨i, v, solves, nonzero⟩
    choose p coefficients using fun a : Fin 3 => (degreeLTEquiv K D).surjective fun j => v (a, j)
    obtain rfl : (fun c => degreeLTEquiv K D (p c.1) c.2) = v := _root_.funext fun c => congrFun (coefficients c.1) c.2
    exact ⟨p 0, p 1, p 2, fun zero => nonzero (by simp [zero]), (solves_system_iff y p).1 solves⟩

/-- A circuit whose size is polynomial in the size of the field decides whether there is a relation. -/
theorem exists_test_for_polynomialRelation [Fintype K] (e : ℕ) (few : D ≤ Fintype.card K) :
    ∃ test : (K → F2) → F2, HasCirc test (Fintype.card K ^ 24) ∧ ∀ y, test y = 1 ↔ HasPolynomialRelation e D y := by
  classical
  -- Write the elements of the field in any way. Its operations are looked up in tables.
  obtain ⟨code, injective⟩ := exists_code K (Nat.card_eq_fintype_card.trans_le Nat.lt_two_pow_self.le)
  let _ : Bits K := .comap code
  have : Faithful K := ⟨(Faithful.inj (α := Fin (Fintype.card K) → F2)).comp injective⟩
  have length : len K = Fintype.card K := by simp
  have two : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have inverse : HasCirc (fun x : K => x⁻¹) (4 * Fintype.card K ^ 2 * len K) :=
    (HasCirc.table _).mono (by rw [length]; nlinarith)
  -- Write down the system, eliminate, and compare the rows that belong to g with those of the identity matrix.
  have write : IsShift (system (K := K) e D) := IsShift.pi (δ := fun _ => Fin 3 × Fin D → K) fun x =>
    (IsShift.of_F2 fun b => system e D (fun _ => b) x).comp (IsShift.apply (δ := fun _ => F2) x)
  have rows : Fintype.card K ≤ 3 * Fintype.card K := by omega
  have columns : Fintype.card (Fin 3 × Fin D) ≤ 3 * Fintype.card K := by simpa using few
  have eliminate := (ringCirc_table K).matrixMul columns rows columns
    (Noise.hasCirc_generalizedInverse (ringCirc_table K) inverse rows columns) (IsProj.id.hasCirc (s := 0))
  have select : IsProj fun (M : Matrix (Fin 3 × Fin D) (Fin 3 × Fin D) K) (i : Fin D) c => M (0, i) c :=
    .pi fun i => .pi fun c => Noise.isProj_entry .id (0, i) c
  have compare := (hasCirc_eq_const fun (i : Fin D) c => (1 : Matrix (Fin 3 × Fin D) _ K) (0, i) c).comp_proj select
  refine ⟨_, ((compare.comp (eliminate.comp write.hasCirc)).op (· + ·) ((IsProj.const 1).hasCirc (s := 0))).mono ?_,
    fun y => ?_⟩
  · simp only [len_fun, len_matrix, Fintype.card_prod, Fintype.card_fin, length]
    monomial_bound two
  · simp only [relation_iff_solution, exists_solution_iff, F2.add_one_eq_one_iff, ite_eq_left_iff, zero_ne_one,
      imp_false, not_not]
    exact Function.ne_iff

end OwnKey
