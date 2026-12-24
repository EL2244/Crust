import Theorems.BinaryField.Polynomials
import Mathlib.Algebra.Polynomial.UnitTrinomial
import Mathlib.Tactic.IntervalCases

/-! The reduction polynomials follow the rule of selection in SEC 1, 2.1.2, and SP 800-186, 3.1.3. -/
namespace Standards
open Polynomial

/-- `z^m + z^k + 1` is the irreducible trinomial with the least `k`. -/
def LeastTrinomial (m k : ℕ) : Prop :=
  Irreducible (X ^ m + X ^ k + 1 : (ZMod 2)[X]) ∧ ∀ j, 0 < j → j < k → ¬Irreducible (X ^ m + X ^ j + 1 : (ZMod 2)[X])

/-- No trinomial is irreducible, and `z^m + z^a + z^b + z^c + 1` is the irreducible pentanomial with the least `a`,
then `b`, then `c`. -/
def LeastPentanomial (m a b c : ℕ) : Prop :=
  (∀ k, 0 < k → k < m → ¬Irreducible (X ^ m + X ^ k + 1 : (ZMod 2)[X])) ∧
  Irreducible (X ^ m + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]) ∧
  ∀ a' b' c', 0 < c' → c' < b' → b' < a' → toLex (a', toLex (b', c')) < toLex (a, toLex (b, c)) →
    ¬Irreducible (X ^ m + X ^ a' + X ^ b' + X ^ c' + 1 : (ZMod 2)[X])

private theorem lt {a e : ℕ} (h : a < e) : 2 ^ a < 2 ^ e := Nat.pow_lt_pow_right one_lt_two h

private theorem irreducible_mirror {f : (ZMod 2)[X]} (h : Irreducible f) : Irreducible f.mirror := by
  have unit (g : (ZMod 2)[X]) (h : IsUnit g.mirror) : IsUnit g := by
    obtain ⟨c, hc, e⟩ := isUnit_iff.1 h
    rw [← g.mirror_mirror, ← e, mirror_C]; exact isUnit_C.2 hc
  refine ⟨mt (unit f) h.1, fun a b e => (h.2 (a := a.mirror) (b := b.mirror) ?_).imp (unit a) (unit b)⟩
  rw [← mirror_mul_of_domain, ← e, mirror_mirror]

private theorem reducible {m n : ℕ} (hm : m < 1024) (hn : n < 2 ^ (2 * m / 3)) (h : !Spaced.fixesZ (.ofNat m n))
    (one : 1 < m) : ¬Irreducible (modulus (.ofNat m n)) := fun irr => by
  rw [fixesZ_of_irreducible one ⟨hm, (Nat.mod_le ..).trans_lt hn⟩ irr] at h; cases h

private theorem trinomials {m b : ℕ} (h : ∀ j < b, 0 < j → !Spaced.fixesZ (.ofNat m (2 ^ j ^^^ 1)))
    (hm : m < 1024 ∧ b ≤ 2 * m / 3 := by decide) (j : ℕ) (h₀ : 0 < j) (hb : j < b) :
    ¬Irreducible (X ^ m + X ^ j + 1 : (ZMod 2)[X]) := by
  rw [← modulus_trinomial (by omega)]
  exact reducible hm.1 (Nat.xor_lt_two_pow (lt (by omega)) (lt (a := 0) (by omega))) (h j hb h₀) (by omega)

/-- A trinomial and its mirror image are irreducible together. -/
private theorem no_trinomial {m : ℕ} (h : ∀ j, 0 < j → j < m / 2 + 1 → ¬Irreducible (X ^ m + X ^ j + 1 : (ZMod 2)[X]))
    (k : ℕ) (h₀ : 0 < k) (h₁ : k < m) : ¬Irreducible (X ^ m + X ^ k + 1 : (ZMod 2)[X]) := fun irr => by
  have e (k) : (X ^ m + X ^ k + 1 : (ZMod 2)[X]) = trinomial 0 k m 1 1 1 := by simp [trinomial_def]; ring
  by_cases hk : k ≤ m / 2
  · exact h k h₀ (by omega) irr
  · refine h (m - k) (by omega) (by omega) ?_
    have := irreducible_mirror irr
    rwa [e, trinomial_mirror h₀ h₁ one_ne_zero one_ne_zero, ← e] at this

private theorem pentanomials {m a b c : ℕ}
    (h : ∀ a' ≤ a, (List.range a').all fun b' => (List.range' 1 (b' - 1)).all fun c' =>
      decide (a' = a ∧ (b < b' ∨ b = b' ∧ c ≤ c')) || !Spaced.fixesZ (.ofNat m (2 ^ a' ^^^ 2 ^ b' ^^^ 2 ^ c' ^^^ 1)))
    (hm : m < 1024 ∧ a < 2 * m / 3 := by decide) : ∀ a' b' c', 0 < c' → c' < b' → b' < a' →
      toLex (a', toLex (b', c')) < toLex (a, toLex (b, c)) →
        ¬Irreducible (X ^ m + X ^ a' + X ^ b' + X ^ c' + 1 : (ZMod 2)[X]) := fun a' b' c' _ _ _ lex => by
  simp only [Prod.Lex.toLex_lt_toLex] at lex
  simp only [List.all_eq_true, List.mem_range, List.mem_range'_1, Bool.or_eq_true, decide_eq_true_eq] at h
  rw [← modulus_pentanomial (by omega)]
  exact reducible hm.1 (by repeat' first | apply Nat.xor_lt_two_pow | exact lt (by omega) | exact lt (a := 0) (by omega))
    ((h a' (by omega) b' (by omega) c' (by omega)).resolve_left (by omega)) (by omega)

/-- One evaluation in the kernel for each value of the variable. -/
local macro "each" : tactic => `(tactic| (intro j _; interval_cases j <;> decide +kernel))

theorem least233 : LeastTrinomial 233 74 := ⟨by rw [← modulus233]; exact irreducible233.out, trinomials (by each)⟩
theorem least239 : LeastTrinomial 239 36 := ⟨by rw [← modulus239]; exact irreducible239.out, trinomials (by each)⟩
theorem least409 : LeastTrinomial 409 87 := ⟨by rw [← modulus409]; exact irreducible409.out, trinomials (by each)⟩

theorem least163 : LeastPentanomial 163 7 6 3 :=
  ⟨no_trinomial (trinomials (b := 82) (by each)), by rw [← modulus163]; exact irreducible163.out, pentanomials (by each)⟩
theorem least283 : LeastPentanomial 283 12 7 5 :=
  ⟨no_trinomial (trinomials (b := 142) (by each)), by rw [← modulus283]; exact irreducible283.out, pentanomials (by each)⟩
set_option maxHeartbeats 800000 in
theorem least571 : LeastPentanomial 571 10 5 2 :=
  ⟨no_trinomial (trinomials (b := 286) (by each)), by rw [← modulus571]; exact irreducible571.out, pentanomials (by each)⟩

end Standards
