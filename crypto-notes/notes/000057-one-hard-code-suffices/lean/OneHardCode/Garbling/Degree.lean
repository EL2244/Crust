import OneHardCode.Ring.Programs
import Shared.LinearAlgebra.Binomial

/-!
# Functions of low degree in the bits of a key, with values in a vector space

The garbling rests on one fact: a function of `t + 1` bits has degree `t` once the sum of all its values, times the product of the
bits, is taken away. A function of low degree is then published by its coefficients, of which there are few.
-/

noncomputable section
namespace OneHardCode.Planting
open Complexity Fintype

variable {X Y V K ι : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup V] [Module F2 V] {t t' : ℕ}

/-- The function has degree at most `t`. -/
inductive Degree : ℕ → (X → V) → Prop
  | const (t : ℕ) (v : V) : Degree t fun _ => v
  | add {t : ℕ} {f g : X → V} : Degree t f → Degree t g → Degree t fun x => f x + g x
  | smul {t : ℕ} {f : X → V} {b : X → F2} : Degree t f → Affine b → Degree (t + 1) fun x => b x • f x

namespace Degree
variable {f g : X → V}

theorem congr (h : Degree t f) (e : ∀ x, f x = g x) : Degree t g := funext e ▸ h

theorem mono (h : Degree t f) (le : t ≤ t') : Degree t' f := by
  induction h generalizing t' with
  | const _ v => exact const _ v
  | add _ _ ih ih' => exact (ih le).add (ih' le)
  | smul _ hb ih =>
    obtain ⟨t', rfl⟩ : ∃ k, t' = k + 1 := ⟨t' - 1, by omega⟩
    exact (ih (by omega)).smul hb

theorem comp (h : Degree t f) {φ : Y → X} (hφ : Affine φ) : Degree t fun y => f (φ y) := by
  induction h with
  | const t v => exact const t v
  | add _ _ ih ih' => exact ih.add ih'
  | smul _ hb ih => exact ih.smul (hφ.map hb)

theorem sum (T : Finset ι) {f : ι → X → V} (h : ∀ i ∈ T, Degree t (f i)) : Degree t fun x => ∑ i ∈ T, f i x := by
  classical
  induction T using Finset.induction_on with
  | empty => exact const t 0
  | insert i T hi ih =>
    simpa only [Finset.sum_insert hi] using (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod (T : Finset ι) {b : X → ι → F2} (hb : Affine b) (v : V) : Degree T.card fun x => (∏ i ∈ T, b x i) • v := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using const 0 v
  | insert i T hi ih =>
    simpa only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_smul] using ih.smul (b := fun x => b x i) (by affine)

/-- **The gate identity.** The top coefficient of a function of `t + 1` bits is the sum of all its values. -/
theorem top_coefficient (φ : (Fin (t + 1) → F2) → V) {b : X → Fin (t + 1) → F2} (hb : Affine b) :
    Degree t fun x => φ (b x) + (∏ i, b x i) • ∑ β, φ β := by
  refine (sum Finset.univ fun (β : Fin (t + 1) → F2) _ => sum (Finset.univ.powerset.erase Finset.univ) fun T hT =>
    (prod T hb ((∏ i ∈ Finset.univ \ T, (β i + 1)) • φ β)).mono ?_).congr fun x => ?_
  · exact Nat.le_of_lt_succ (by simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.2 (Finset.ne_of_mem_erase hT)))
  have interpolate : φ (b x) = ∑ β, (∏ i, (b x i + (β i + 1))) • φ β := by simp [← add_assoc, F2.prod_add_add_one]
  rw [interpolate, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.prod_add (b x), ← Finset.add_sum_erase Finset.univ.powerset _ (Finset.mem_powerset.2 subset_rfl), add_smul]
  simp only [Finset.sdiff_self, Finset.prod_empty, mul_one, add_add_cancel_middle, Finset.sum_smul, mul_smul]

end Degree

/-! ## Monomials -/

/-- The multilinear monomials of degree at most `t`. -/
abbrev Monomial (K : Type) (t : ℕ) : Type := {B : Finset K // B.card ≤ t}

/-- The constant monomial. -/
def Monomial.one : Monomial K t := ⟨∅, Nat.zero_le t⟩

/-- The values of all monomials at a point. -/
def monomials (y : K → F2) (B : Monomial K t) : F2 := ∏ i ∈ B.1, y i

/-- A monomial is a product of exactly `t` factors, each of which is one of its variables or the constant one. -/
theorem exists_factors (B : Monomial K t) :
    ∃ σ : Fin t → Option K, (∀ j i, σ j = some i → i ∈ B.1) ∧ ∀ y : K → F2, ∏ j, (σ j).elim 1 y = ∏ i ∈ B.1, y i := by
  classical
  induction t with
  | zero => exact ⟨fun _ => none, by simp [Finset.card_eq_zero.1 (Nat.le_zero.1 B.2)]⟩
  | succ t ih =>
    rcases B.1.eq_empty_or_nonempty with e | ⟨a, ha⟩
    · exact ⟨fun _ => none, by simp [e]⟩
    obtain ⟨σ, inside, product⟩ := ih ⟨B.1.erase a, by have := B.2; rw [Finset.card_erase_of_mem ha]; omega⟩
    refine ⟨Fin.cons (some a) σ, Fin.cases (by rintro _ ⟨⟩; exact ha) fun j i h => Finset.mem_of_mem_erase (inside j i h),
      fun y => ?_⟩
    rw [← Finset.mul_prod_erase _ y ha, ← product, Fin.prod_univ_succ]
    rfl

/-- The variables of a monomial, padded with ones. -/
def factors (B : Monomial K t) (y : K → F2) (j : Fin t) : F2 := ((exists_factors B).choose j).elim 1 y

theorem prod_factors (B : Monomial K t) (y : K → F2) : ∏ j, factors B y j = monomials y B := (exists_factors B).choose_spec.2 y

theorem factors_affine (B : Monomial K t) : Affine (factors B) := .pi fun j => by
  unfold factors
  cases (exists_factors B).choose j <;> simp only [Option.elim] <;> affine

theorem factors_congr {B : Monomial K t} {y y' : K → F2} (h : ∀ i ∈ B.1, y i = y' i) : factors B y = factors B y' := by
  funext j
  unfold factors
  rcases e : (exists_factors B).choose j with _ | i
  exacts [rfl, h i ((exists_factors B).choose_spec.1 j i e)]

/-- The coefficients of a constant polynomial. -/
def constant (v : V) (B : Monomial K t) : V := unit Monomial.one B • v

theorem constant_affine : Affine (constant : V → Monomial K t → V) := by unfold constant; affine

variable [Fintype K]

@[simp] theorem codeword_constant (v : V) (y : K → F2) : codeword (constant (t := t) v) (monomials y) = v :=
  (Finset.sum_congr rfl fun _ _ => smul_comm _ _ _).trans ((codeword_unit (monomials y · • v) .one).trans (one_smul _ v))

/-- A function of degree `t` is a combination of the monomials of degree at most `t`. -/
theorem Degree.exists_coefficients {f : (K → F2) → V} (h : Degree t f) :
    ∃ C : Monomial K t → V, ∀ y, codeword C (monomials y) = f y := by
  classical
  induction h with
  | const _ v => exact ⟨constant v, codeword_constant v⟩
  | add _ _ ih ih' => exact let ⟨C, h⟩ := ih; let ⟨C', h'⟩ := ih'; ⟨C + C', fun y => by rw [codeword_add_left, h, h']⟩
  | @smul t f b _ hb ih =>
    obtain ⟨C, ih⟩ := ih
    obtain ⟨G, c, hb⟩ := affine_eq hb
    let times (B : Monomial K t) : Monomial K (t + 1) → F2 :=
      ∑ i, G i • unit ⟨insert i B.1, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ B.2)⟩ +
        c • unit ⟨B.1, B.2.trans t.le_succ⟩
    have value (y) : (fun B => codeword (monomials y) (times B)) = b y • monomials y := funext fun B => by
      simp only [times, codeword_add, codeword_sum, codeword_smul, codeword_unit]
      simp only [hb, monomials, Finset.insert_eq, F2.prod_union, Finset.prod_singleton, codeword_def, Pi.smul_apply, smul_eq_mul,
        add_mul, Finset.sum_mul, mul_assoc, mul_left_comm (G _)]
    exact ⟨fun B' => codeword C fun B => times B B', fun y => by rw [codeword_transpose, value, codeword_smul, ih]⟩

/-- There are few monomials if the number of variables is not much larger than the degree. -/
theorem card_monomial_le {m : ℕ} (h : card K ≤ 2 ^ m * t) : card (Monomial K t) ≤ 2 ^ ((m + 2) * t) := by
  classical
  have count : card (Monomial K t) ≤ ∑ i ∈ Finset.range (t + 1), (2 ^ m * t).choose i := calc
    _ ≤ ((Finset.range (t + 1)).biUnion (Finset.univ : Finset K).powersetCard).card :=
      (card_subtype _).trans_le (Finset.card_le_card fun B => by simp)
    _ ≤ _ := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => by simpa using Nat.choose_le_choose i h)
  have base : Real.exp 1 * (2 ^ m * t : ℕ) / t ≤ 2 ^ (m + 2) := div_le_of_le_mul₀ (by positivity) (by positivity) <|
    (mul_le_mul_of_nonneg_right (show Real.exp 1 ≤ 4 by linarith [Real.exp_one_lt_three]) (by positivity)).trans_eq
      (by push_cast; ring)
  rw [pow_mul]
  exact count.trans <| mod_cast (Nat.sum_choose_le_exp_mul_div_pow (Nat.le_mul_of_pos_left t m.two_pow_pos)).trans
    (pow_le_pow_left₀ (by positivity) base t)

end OneHardCode.Planting
