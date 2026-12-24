import CipherToDecoding.Scale.Leak
import Shared.Algebra.Hamming
import Shared.Cryptography.Noise.UniformMatrices
import Shared.Cryptography.Noise.Circuits
import Shared.LinearAlgebra.Blocks
import Shared.Probability.Part

/-!
# Exponents and uniform matrices

Every size in Section 14 is bounded by a power of `λ = 2 ^ s`. We keep only the exponent, so that all the bookkeeping is
linear arithmetic. The rest of this file collects the facts on uniform matrices that the reductions use.
-/

noncomputable section
namespace CipherToDecoding.Rates
open Complexity Filter Function Matrix
open Fintype (card)

-- When the size of a factor is left to inference, `A * B` is to be the product of `Matrix`, not that of `CStarMatrix`.
attribute [default_instance 100] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ## Exponents -/

/-- `f ≤ λ ^ a` at large scales. -/
def UpTo (a : ℕ) (f : ℕ → ℕ) : Prop := ∀ᶠ s in atTop, f s ≤ 2 ^ (a * s)

namespace UpTo
variable {a b : ℕ} {f g : ℕ → ℕ}

theorem self (a : ℕ) : UpTo a fun s => 2 ^ (a * s) := .of_forall fun _ => le_rfl

theorem fin (a : ℕ) : UpTo a fun s => card (Fin (2 ^ (a * s))) := .of_forall fun _ => (Fintype.card_fin _).le

theorem of_small (h : Small f) : UpTo 1 f := by simpa only [UpTo, one_mul] using h.le_two_pow

theorem feasible (h : UpTo a f) : Feasible f := ⟨a, h⟩

theorem weaken (h : UpTo a f) (le : a ≤ b := by omega) : UpTo b f :=
  Eventually.mono h fun s h => h.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right s le))

theorem of_le (h : UpTo a g) (le : ∀ s, f s ≤ g s) : UpTo a f := Eventually.mono h fun s h => (le s).trans h

theorem mul (hf : UpTo a f) (hg : UpTo b g) : UpTo (a + b) fun s => f s * g s :=
  (Eventually.and hf hg).mono fun s h => by rw [add_mul, pow_add]; exact Nat.mul_le_mul h.1 h.2

theorem add (hf : UpTo a f) (hg : UpTo b g) : UpTo (max a b + 1) fun s => f s + g s := by
  unfold UpTo
  filter_upwards [hf.weaken (le_max_left a b), hg.weaken (le_max_right a b),
    (self (max a b)).mul (of_small (.const 2))] with s hf hg h
  omega

/-- A gap of one in the exponent leaves room for `ω(s)`. -/
theorem negl (h : UpTo a f) (lt : a < b := by omega) : Negl fun s => 2 ^ f s / 2 ^ card (Fin (2 ^ (b * s))) :=
  .two_pow_div fun c => by
    filter_upwards [h, ((self a).mul (of_small (f := fun s => 1 + c * s) (by small))).weaken lt] with s h room
    have := Nat.le_mul_of_pos_left (c * s) (Nat.two_pow_pos (a * s))
    rw [Fintype.card_fin]
    rw [mul_add] at room
    omega

theorem negl_of_le (h : UpTo a f) (le : ∀ s, 2 ^ ((a + 1) * s) ≤ g s) : Negl fun s => 2 ^ f s / 2 ^ g s :=
  (h.negl a.lt_succ_self).mono fun s => div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ one_le_two ((Fintype.card_fin _).trans_le (le s)))

end UpTo

/-- Maps that are injective at the scales where there is room. -/
theorem exists_injective {A B : ℕ → Type} [∀ s, Fintype (A s)] [∀ s, Fintype (B s)] [hB : Few B]
    (le : ∀ᶠ s in atTop, card (A s) ≤ card (B s)) : ∃ f : ∀ s, A s → B s, ∀ᶠ s in atTop, Injective (f s) := by
  have (s : ℕ) : ∃ f : A s → B s, card (A s) ≤ card (B s) → Injective f := by
    by_cases h : card (A s) ≤ card (B s)
    · obtain ⟨f⟩ := Embedding.nonempty_of_card_le h
      exact ⟨f, fun _ => f.injective⟩
    · exact ⟨fun _ => (hB.nonempty s).some, fun le => (h le).elim⟩
  choose f hf using this
  exact ⟨f, le.mono hf⟩

/-! ## Comparing experiments -/

/-- Reduces an equality of two experiments to one between nested means of a test function `φ`. -/
scoped macro "same_law " φ:ident : tactic =>
  `(tactic| (refine Law.ext' fun $φ => ?_; simp only [Law.ex_bind, Law.ex_map, Law.ex_prod, ex_law]))

/-- Two sequences of experiments are equal if they make the same draws in the same order and give the same result. -/
scoped macro "same_draws" : tactic => `(tactic| (
  refine fun _ => Law.ext' fun _ => ?_
  simp only [Law.ex_bind, Law.ex_map, Law.ex_prod, ex_law, Law.ex_const] <;> rfl))

/-- Makes the draw from `μ` the first one on both sides, and fixes its outcome `x`. -/
scoped macro "draw " x:ident " from " μ:term : tactic =>
  `(tactic| ((try simp only [Law.ex_comm _ $μ]); refine Law.ex_congr _ fun $x => ?_))

theorem ex_pr_comm {A B : Type} (μ : Law A) (ν : Law B) (E : A → B → Prop) :
    (μ.ex fun a => ν.pr fun b => E a b) = ν.ex fun b => μ.pr fun a => E a b :=
  (Law.pr_prod μ ν fun p => E p.1 p.2).symm.trans (Law.pr_prod' μ ν _)

section Uniform
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Finite A] [Finite B] [Finite C]

/-- A uniform value may be shifted by a constant. -/
theorem ex_shift (c : A) (φ : A → ℝ) : (unif A).ex φ = (unif A).ex fun a => φ (a + c) :=
  (ex_unif_comp (law_add_right c) φ).symm

/-- A surjective additive function of two uniform arguments is uniform. -/
theorem ex_of_onto (f : A → B → C) (add : ∀ a a' b b', f (a + a') (b + b') = f a b + f a' b')
    (onto : ∀ c, ∃ a b, f a b = c) (φ : C → ℝ) :
    (unif C).ex φ = (unif A).ex fun a => (unif B).ex fun b => φ (f a b) := by
  rw [← ex_unif_pair fun p => φ (f p.1 p.2)]
  exact (ex_unif_comp (Cryptography.Noise.law_additive (f := fun p : A × B => f p.1 p.2) (fun _ _ => add _ _ _ _)
    fun c => let ⟨a, b, h⟩ := onto c; ⟨(a, b), h⟩) φ).symm

end Uniform

/-- The independent draws in the set `S` may be made after all the others. -/
theorem ex_iid_split {I A : Type} [Finite I] (μ : Law A) (S : I → Prop) [DecidablePred S] (φ : (I → A) → ℝ) :
    (μ.iid I).ex φ = (μ.iid I).ex fun x => (μ.iid I).ex fun y => φ fun i => if S i then y i else x i :=
  congrArg (·.ex φ) (Law.pi_resample (fun _ : I => μ) S).symm

theorem ex_unif_split {I A : Type} [Finite I] [Finite A] [Nonempty A] (S : I → Prop) [DecidablePred S]
    (φ : (I → A) → ℝ) : (unif (I → A)).ex φ =
      (unif (I → A)).ex fun x => (unif (I → A)).ex fun y => φ fun i => if S i then y i else x i := by
  rw [unif_fun]
  exact ex_iid_split _ S φ

/-! ## Matrices -/

section Matrices
variable {Ω I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem ex_transpose (φ : Matrix I J F2 → ℝ) : (unif _).ex φ = (unif (Matrix J I F2)).ex fun A => φ Aᵀ :=
  (ex_unif_equiv (transposeAddEquiv J I F2).toEquiv φ).symm

/-- The rows in `S` of a uniform matrix may be drawn after the others. -/
theorem ex_rows_split (S : I → Prop) [DecidablePred S] (φ : Matrix I J F2 → ℝ) : (unif _).ex φ =
    (unif (Matrix I J F2)).ex fun A => (unif (Matrix I J F2)).ex fun B => φ (of fun i => if S i then B i else A i) :=
  ex_unif_split (A := J → F2) S φ

/-- The two column blocks of a uniform matrix may be drawn separately. -/
theorem ex_fromCols (φ : Matrix I (J ⊕ K) F2 → ℝ) :
    (unif _).ex φ = (unif (Matrix I K F2)).ex fun B => (unif (Matrix I J F2)).ex fun A => φ (fromCols A B) :=
  ex_of_onto (fun (B : Matrix I K F2) (A : Matrix I J F2) => fromCols A B) (fun _ _ _ _ => by ext i (j | j) <;> rfl)
    (fun H => ⟨_, _, fromCols_toCols H⟩) φ

/-- The columns of a tall uniform matrix are rarely dependent. -/
theorem pr_dependent :
    ((unif (Matrix I J F2)).pr fun A => ¬Injective A.mulVec) ≤ 2 ^ card J / 2 ^ card I := by
  classical
  simpa only [Ne, Matrix.rank_eq_card_width_iff_injective, ZMod.card, Nat.cast_ofNat]
    using pr_rank_ne_card_width_le (m := I) (n := J) (K := F2)

/-- Distinct rows of a uniform matrix form a uniform matrix. -/
theorem law_rows {f : K → I} (inj : Injective f) : (law fun A : Matrix I J F2 => A.submatrix f id) = unif _ :=
  Cryptography.Noise.law_submatrix inj injective_id

theorem pr_dependent_on_rows {f : K → I} (inj : Injective f) :
    ((unif (Matrix I J F2)).pr fun A => ¬Injective (A.submatrix f id).mulVec) ≤ 2 ^ card J / 2 ^ card K :=
  (pr_unif_comp (law_rows inj) fun A : Matrix K J F2 => ¬Injective A.mulVec).trans_le pr_dependent

theorem exists_left_inverse [DecidableEq J] {A : Matrix I J F2} (h : Injective A.mulVec) :
    ∃ B : Matrix J I F2, B * A = 1 :=
  rank_eq_card_width_iff_exists_left_inverse.1 (rank_eq_card_width_iff_injective.2 h)

/-- A uniform matrix times a matrix with independent columns is uniform. -/
theorem law_mul_of_injective {X : Matrix J K F2} (h : Injective X.mulVec) :
    (law fun A : Matrix I J F2 => A * X) = unif _ := by
  classical
  obtain ⟨L, hL⟩ := exists_left_inverse h
  exact Cryptography.Noise.law_additive (fun _ _ => Matrix.add_mul _ _ _)
    fun B => ⟨B * L, by simp only [Matrix.mul_assoc, hL, Matrix.mul_one]⟩

open Classical in
/-- Multiplying by `keep S` keeps the rows in `S` and erases the others. -/
def keep (S : I → Prop) : Matrix I I F2 := diagonal fun i => if S i then 1 else 0

omit [Fintype J] in
theorem keep_mul (S : I → Prop) (A : Matrix I J F2) (i : I) (j : J) [Decidable (S i)] :
    (keep S * A) i j = if S i then A i j else 0 := by
  by_cases h : S i <;> simp [keep, h]

/-- A sparse random matrix usually takes a sparse vector to a sparse vector. Only the columns in `T` may be non-zero. -/
theorem likely_sparse (μ : Law Ω) (Ξ : Ω → Matrix I J F2) (e : J → F2) (T : Finset J) {d k t : ℕ} (pos : 0 < t)
    (rare : ∀ i j, (μ.pr fun ω => Ξ ω i j ≠ 0) ≤ 1 / 2 ^ k)
    (only : ∀ ω ∈ μ.support, ∀ i j, Ξ ω i j ≠ 0 → e j ≠ 0 → j ∈ T) (mean : 2 * (d * (card I * T.card)) ≤ t * 2 ^ k) :
    1 / 2 ≤ μ.pr fun ω => d * hammingNorm (Ξ ω *ᵥ e) ≤ t := by
  replace mean : 2 * (d * (card I * (T.card * (1 / 2 ^ k : ℝ)))) ≤ t := by
    simp only [← mul_div_assoc, mul_one]
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast mean
  replace pos : (0 : ℝ) < t := Nat.cast_pos.2 pos
  generalize (1 / 2 ^ k : ℝ) = η at rare mean
  have row (i : I) : (μ.pr fun ω => (Ξ ω *ᵥ e) i ≠ 0) ≤ T.card * η := by
    refine le_trans (μ.pr_mono_support fun ω hω h => ?_) (μ.pr_exists_mem_le_card_mul T fun j _ => rare i j)
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨j, only ω hω i j (left_ne_zero_of_mul hj) (right_ne_zero_of_mul hj), left_ne_zero_of_mul hj⟩
  have total : (μ.ex fun ω => hammingNorm (Ξ ω *ᵥ e)) ≤ card I * (T.card * η) :=
    (μ.ex_card_filter Finset.univ fun i ω => (Ξ ω *ᵥ e) i ≠ 0).trans_le
      ((Finset.sum_le_sum fun i _ => row i).trans (by simp))
  have markov := (μ.pr_gt_le (φ := fun ω => d * hammingNorm (Ξ ω *ᵥ e)) (fun _ => by positivity) pos).trans
    (c := 1 / 2) (by rw [div_le_iff₀ pos, Law.ex_const_mul]; linarith [mul_le_mul_of_nonneg_left total d.cast_nonneg])
  simp only [← not_le, Law.pr_not, ← Nat.cast_mul, Nat.cast_le] at markov
  linarith

end Matrices

section Easy
variable {X I J : ℕ → Type} [∀ s, Bits (X s)] [∀ s, Fintype (I s)] [∀ s, Fintype (J s)] [Few I] [Few J]
  {A : ∀ s, X s → Matrix (I s) (J s) F2}

theorem easy_transpose (h : Easy A) : Easy fun s x => (A s x)ᵀ := .matrix fun j i => h.entry i j

theorem easy_vecMul {v : ∀ s, X s → I s → F2} (hv : Easy v) (h : Easy A) : Easy fun s x => v s x ᵥ* A s x :=
  ((easy_transpose h).mulVec hv).congr fun _ _ => (mulVec_transpose _ _).symm

omit [Few I] [Few J] in
theorem easy_fromCols {K : ℕ → Type} [∀ s, Fintype (K s)] {B : ∀ s, X s → Matrix (I s) (K s) F2} (h : Easy A)
    (h' : Easy B) : Easy fun s x => fromCols (A s x) (B s x) :=
  (Easy.proj (f := fun s (p : Matrix (I s) (J s) F2 × Matrix (I s) (K s) F2) => fromCols p.1 p.2) fun _ =>
    Cryptography.Noise.isProj_matrix fun i => Sum.rec (Cryptography.Noise.isProj_entry IsProj.id.fst i)
      (Cryptography.Noise.isProj_entry IsProj.id.snd i)).comp (h.prodMk h')

end Easy

end CipherToDecoding.Rates
