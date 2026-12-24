import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
open Polynomial
namespace LatticeNode
variable {F : Type*} [Field F]

/-- class multiplier: 1 for bit 0, c (a non-square) for bit 1 -/
def mul (c : F) (b : Bool) : F := if b then c else 1
/-- what a tester proves at one level: s^2 * y = 1 or c -/
def Cls (c y : F) (b : Bool) : Prop := ∃ s : F, s * s * y = mul c b

/-- norm-form routing: a simple root of a side in norm form for class b' is not of the other class -/
theorem norm_side {c k x R : F} {O u v : F[X]} {b : Bool} (hc : ¬ IsSquare c) (hk : k ≠ 0)
    (hn : C k * O = u ^ 2 - C (mul c (!b)) * (X + C R) * v ^ 2)
    (hx : O.eval x = 0) (hs : ¬ (X - C x) ^ 2 ∣ O) (hb : Cls c (x + R) b) : False := by
  have h1 : (u.eval x) ^ 2 = mul c (!b) * (x + R) * (v.eval x) ^ 2 := by
    have := congrArg (eval x) hn
    simp [hx] at this
    linear_combination (-1 : F) * this
  by_cases hv : v.eval x = 0
  · have hu : u.eval x = 0 := by
      rw [hv] at h1; simpa using h1
    obtain ⟨u', hu'⟩ := dvd_iff_isRoot.mpr hu
    obtain ⟨v', hv'⟩ := dvd_iff_isRoot.mpr hv
    apply hs
    refine ⟨C k⁻¹ * (u' ^ 2 - C (mul c (!b)) * (X + C R) * v' ^ 2), ?_⟩
    have hkk : (C k⁻¹ * C k : F[X]) = 1 := by rw [← C_mul, inv_mul_cancel₀ hk, C_1]
    rw [hu', hv'] at hn
    linear_combination (C k⁻¹) * hn - O * hkk
  · obtain ⟨s, hs'⟩ := hb
    apply hc
    have hm : mul c (!b) * mul c b = c := by cases b <;> simp [mul]
    refine ⟨u.eval x * s / v.eval x, ?_⟩
    field_simp
    rw [← hm, ← hs']
    linear_combination (-(s ^ 2)) * h1

/-- the descend identity (no squarefreeness needed) -/
theorem sibling_side {c x R : F} {sib u h : F[X]} {b : Bool} (hc : ¬ IsSquare c)
    (hn : u ^ 2 - C (mul c (!b)) * (X + C R) = sib * h)
    (hx : sib.eval x = 0) (hb : Cls c (x + R) b) : False := by
  have h1 : (u.eval x) ^ 2 = mul c (!b) * (x + R) := by
    have := congrArg (eval x) hn
    simp [hx] at this
    linear_combination this
  obtain ⟨s, hs'⟩ := hb
  apply hc
  have hm : mul c (!b) * mul c b = c := by cases b <;> simp [mul]
  refine ⟨u.eval x * s, ?_⟩
  rw [← hm, ← hs']
  linear_combination (-(s ^ 2)) * h1

theorem root_of_dvd {S P : F[X]} {x : F} (h : S ∣ P) (hx : S.eval x = 0) : P.eval x = 0 := by
  obtain ⟨q, rfl⟩ := h; simp [hx]

/-- product of linear factors -/
noncomputable def lin (l : List F) : F[X] := (l.map fun r => X - C r).prod
theorem lin_nil : lin ([] : List F) = 1 := by simp [lin]
theorem lin_cons (a : F) (l : List F) : lin (a :: l) = (X - C a) * lin l := by simp [lin]
theorem lin_append (l m : List F) : lin (l ++ m) = lin l * lin m := by simp [lin]
theorem lin_root {l : List F} {x : F} : (lin l).eval x = 0 ↔ x ∈ l := by
  induction l with
  | nil => simp [lin]
  | cons a l ih => rw [lin_cons]; simp [ih, sub_eq_zero]
theorem lin_simple {l : List F} (h : l.Nodup) (x : F) : ¬ (X - C x) ^ 2 ∣ lin l := by
  induction l with
  | nil =>
    intro hd
    have := root_of_dvd (x := x) hd (by simp)
    simp [lin] at this
  | cons a l ih =>
    rw [List.nodup_cons] at h
    intro hd
    rw [lin_cons] at hd
    by_cases e : x = a
    · subst e
      rw [pow_two] at hd
      have := (mul_dvd_mul_iff_left (X_sub_C_ne_zero x)).mp hd
      exact h.1 (lin_root.mp (dvd_iff_isRoot.mp this))
    · apply ih h.2
      have hcop : IsCoprime (X - C x : F[X]) (X - C a) :=
        isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr e).isUnit
      exact (hcop.pow_left (m := 2)).dvd_of_dvd_mul_left hd

/-- Lemma N(a), the converse: values of one class have a norm form, with witnesses of half the degree. -/
theorem norm_exists (m R : F) (l : List F) (h : ∀ y ∈ l, ∃ r, r * r = m * (y + R)) :
    ∃ u v : F[X], C ((-m) ^ l.length) * lin l = u ^ 2 - C m * (X + C R) * v ^ 2 ∧
      2 * u.natDegree ≤ l.length ∧ (v = 0 ∨ 2 * v.natDegree < l.length) := by
  induction l with
  | nil => exact ⟨1, 0, by simp [lin], by simp, Or.inl rfl⟩
  | cons y l ih =>
    obtain ⟨u, v, e, du, dv⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨r, hr⟩ := h y List.mem_cons_self
    have hr' : (C r * C r : F[X]) = C m * (C y + C R) := by rw [← C_mul, hr, C_mul, C_add]
    have d1 : ∀ p : F[X], (C r * p).natDegree ≤ p.natDegree := fun p => natDegree_C_mul_le r p
    refine ⟨C r * u + C m * (X + C R) * v, u + C r * v, ?_, ?_, Or.inr ?_⟩
    · rw [lin_cons, List.length_cons, pow_succ, C_mul, C_neg]
      linear_combination (-C m * (X - C y)) * e - (u ^ 2 - C m * (X + C R) * v ^ 2) * hr'
    · have a := natDegree_add_le (C r * u) (C m * (X + C R) * v)
      have b := d1 u
      rcases dv with rfl | dv
      · simp only [mul_zero, add_zero, List.length_cons]; omega
      · have c : (C m * (X + C R) * v).natDegree ≤ 1 + v.natDegree := natDegree_mul_le.trans
          (Nat.add_le_add_right ((natDegree_C_mul_le _ _).trans (natDegree_X_add_C R).le) _)
        rw [List.length_cons]; omega
    · have a := natDegree_add_le u (C r * v)
      have b := d1 v
      rcases dv with rfl | dv
      · simp only [mul_zero, add_zero, List.length_cons]; omega
      · rw [List.length_cons]; omega

/-- prefix code of the first d side bits -/
def code (β : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | d + 1 => 2 * code β d + (β d).toNat
theorem code_succ {β : ℕ → Bool} {d n : ℕ} {b : Bool} (h : code β (d + 1) = 2 * n + b.toNat) :
    code β d = n ∧ β d = b := by
  simp only [code] at h
  cases hb : β d <;> cases b <;> simp [hb] at h ⊢ <;> omega
end LatticeNode
