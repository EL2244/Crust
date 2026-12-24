import Mathlib
open Finset
namespace Link
/-- Wrap soundness: the unverified mask y has one integer lift, so parities are pinned. -/
theorem wrap_sound (q M n y s s' z z' k k' : ℤ) (hq : 2*M + n ≤ q) (hM : 2 ∣ M)
    (hs : 0 ≤ s ∧ s ≤ n) (hs' : 0 ≤ s' ∧ s' ≤ n) (hz : 0 ≤ z ∧ z < M) (hz' : 0 ≤ z' ∧ z' < M)
    (hk : k = 0 ∨ k = 1) (hk' : k' = 0 ∨ k' = 1)
    (h : q ∣ y + s - z - k*M) (h' : q ∣ y + s' - z' - k'*M) : 2 ∣ (z - s) - (z' - s') := by
  have d : q ∣ (y + s - z - k*M) - (y + s' - z' - k'*M) := dvd_sub h h'
  have e : (y + s - z - k*M) - (y + s' - z' - k'*M) = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd d
    rw [abs_lt]
    rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl <;> constructor <;> omega
  obtain ⟨m, rfl⟩ := hM
  rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl <;> omega
/-- Quadratic mode: modulo a prime, the product equation gives zero wraps or one. -/
theorem wrap_quad (q : ℕ) (hq : q.Prime) (a M : ℤ) (h : (q : ℤ) ∣ a * (a - M)) :
    ∃ k : ℤ, (k = 0 ∨ k = 1) ∧ (q : ℤ) ∣ a - k * M := by
  rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd h with h | h
  · exact ⟨0, .inl rfl, by simpa using h⟩
  · exact ⟨1, .inr rfl, by simpa using h⟩
/-- Wrap completeness, both modes. -/
theorem wrap_complete (M n y s : ℤ) (hn : n ≤ M) (hy : 0 ≤ y ∧ y < M) (hs : 0 ≤ s ∧ s ≤ n) :
    (y + s = (y + s) % M ∨ y + s = (y + s) % M + M) ∧ (n ≤ (y + s) % M → y + s = (y + s) % M) := by
  by_cases c : y + s < M
  · have : (y + s) % M = y + s := Int.emod_eq_of_lt (by omega) c
    constructor
    · left; omega
    · intro _; omega
  · have h1 : (y + s - M) % M = y + s - M := Int.emod_eq_of_lt (by omega) (by omega)
    have h2 : (y + s - M) % M = (y + s) % M := by simp
    constructor
    · right; omega
    · intro _; omega
/-- Wrap perfect hiding. -/
theorem wrap_hide (M : ℕ) (s : ZMod M) : Function.Bijective (fun y : ZMod M => y + s) :=
  (Equiv.addRight s).bijective
/-- AXU: a nonzero difference polynomial hits a target set T at few keys. -/
theorem axu {F : Type*} [Field F] [Fintype F] [DecidableEq F] (P : Polynomial F) (hP : 0 < P.natDegree)
    (T : Finset F) : (univ.filter fun a : F => P.eval a ∈ T).card ≤ T.card * P.natDegree := by
  have sub : (univ.filter fun a : F => P.eval a ∈ T) ⊆ T.biUnion fun t => (P - Polynomial.C t).roots.toFinset := by
    intro a ha
    rw [Finset.mem_biUnion]
    refine ⟨_, (Finset.mem_filter.mp ha).2, ?_⟩
    have ne : P - Polynomial.C (P.eval a) ≠ 0 := by
      intro h
      have := Polynomial.natDegree_sub_C (p := P) (a := P.eval a)
      rw [h] at this; simp at this; omega
    simp [Polynomial.mem_roots ne]
  refine (Finset.card_le_card sub).trans ?_
  refine (Finset.card_biUnion_le_card_mul _ _ _ ?_)
  intro t _
  refine (Multiset.toFinset_card_le _).trans ?_
  refine (Polynomial.card_roots' _).trans ?_
  rw [Polynomial.natDegree_sub_C]
/-- Resampling step. -/
theorem resample {ι : Type*} (s : Finset ι) (p : ι → ℝ) (m : ℝ) (h0 : ∀ x ∈ s, 0 ≤ p x) (hm : ∀ x ∈ s, p x ≤ m)
    (hp : 0 < ∑ x ∈ s, p x) :
    (∑ x ∈ s, p x) - m ≤ ∑ x ∈ s, p x * (1 - p x / ∑ y ∈ s, p y) := by
  set P := ∑ x ∈ s, p x with hP
  have : ∑ x ∈ s, p x * (1 - m / P) ≤ ∑ x ∈ s, p x * (1 - p x / P) := by
    apply Finset.sum_le_sum; intro x hx
    apply mul_le_mul_of_nonneg_left _ (h0 x hx)
    have := div_le_div_of_nonneg_right (hm x hx) hp.le
    linarith
  rw [← Finset.sum_mul, ← hP] at this
  have e : P * (1 - m / P) = P - m := by field_simp
  linarith

/-- Linear mode needs only M <= q. -/
theorem wrap_lin (q M S y s s' z z' : ℤ) (hq : M ≤ q) (hs : 0 ≤ s ∧ s ≤ S) (hs' : 0 ≤ s' ∧ s' ≤ S)
    (hz : S ≤ z ∧ z < M) (hz' : S ≤ z' ∧ z' < M) (h : q ∣ y + s - z) (h' : q ∣ y + s' - z') : z - s = z' - s' := by
  have e : (y + s - z) - (y + s' - z') = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd (dvd_sub h h')
    rw [abs_lt]; constructor <;> omega
  omega
end Link
#print axioms Link.wrap_lin
#print axioms Link.wrap_sound
#print axioms Link.wrap_quad
#print axioms Link.wrap_complete
#print axioms Link.axu
#print axioms Link.resample
