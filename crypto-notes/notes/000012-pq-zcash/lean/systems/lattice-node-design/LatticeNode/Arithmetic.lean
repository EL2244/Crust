import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.ModEq
import Words.Rounding
/-! Integer lemmas behind the signature steps (Appendix D) and the reads of profile N (Appendix E). -/
namespace LatticeNode.Arith

/-! ### UseHint of FIPS 204, at the parameters of ML-DSA-87 -/

def q : Int := 8380417
def γ₂ : Int := 261888

open Words.Rounding
export Words.Rounding (useHint)

example : q = Standards.Fips204.q ∧ γ₂ = Standards.Fips204.ML_DSA_87.γ₂ := by decide

/-- The bits of one remainder: low is the value of the 17 bits of weights 1 to 2^16. -/
structure Rem where
  low : Int
  (top s hp hm : Bool)
  low_ge : 0 ≤ low
  low_lt : low < 2 ^ 17

def Rem.val (r : Rem) : Int :=
  r.low + (γ₂ - 2 ^ 17 + 1) * r.top.toNat - (γ₂ - 1) * r.s.toNat + (γ₂ - 2) * (r.hp.toNat - r.hm.toNat)

def Rem.count (r : Rem) : Nat := r.hp.toNat + r.hm.toNat

/-- Lemma XR, the ranges of a remainder. -/
theorem Rem.range (r : Rem) : -2 * γ₂ + 3 ≤ r.val ∧ r.val ≤ 2 * γ₂ - 2 ∧
    (r.count = 0 → -γ₂ < r.val ∧ r.val ≤ γ₂) := by
  obtain ⟨low, top, s, hp, hm, h0, h1⟩ := r
  cases top <;> cases s <;> cases hp <;> cases hm <;> simp [Rem.val, Rem.count, γ₂] <;> omega

/-- Lemma XR, the converse: every value of either range has such bits. -/
theorem Rem.exists_of_range (e : Int) (h0 : -2 * γ₂ + 3 ≤ e) (h1 : e ≤ 2 * γ₂ - 2) :
    ∃ r : Rem, r.val = e ∧ r.count ≤ 1 ∧ (-γ₂ < e → e ≤ γ₂ → r.count = 0) := by
  have narrow : ∀ (x : Int) (hp hm : Bool), -γ₂ < x → x ≤ γ₂ → ∃ r : Rem, r.hp = hp ∧ r.hm = hm ∧
      r.val = x + (γ₂ - 2) * (hp.toNat - hm.toNat) := by
    intro x hp hm a b
    unfold γ₂ at a b
    by_cases c : x < 0
    · by_cases d : x + 261887 < 2 ^ 17
      · exact ⟨⟨x + 261887, false, true, hp, hm, by omega, d⟩, rfl, rfl, by simp [Rem.val, γ₂]⟩
      · exact ⟨⟨x + 131070, true, true, hp, hm, by omega, by omega⟩, rfl, rfl, by simp [Rem.val, γ₂]; omega⟩
    · by_cases d : x < 2 ^ 17
      · exact ⟨⟨x, false, false, hp, hm, by omega, d⟩, rfl, rfl, by simp [Rem.val, γ₂]⟩
      · exact ⟨⟨x - 130817, true, false, hp, hm, by omega, by omega⟩, rfl, rfl, by simp [Rem.val, γ₂]⟩
  by_cases a : γ₂ < e
  · obtain ⟨r, p, m, v⟩ := narrow (e - (γ₂ - 2)) true false (by unfold γ₂ at *; omega) (by unfold γ₂ at *; omega)
    exact ⟨r, by simp [v], by simp [Rem.count, p, m], fun _ c => by omega⟩
  · by_cases b : e ≤ -γ₂
    · obtain ⟨r, p, m, v⟩ := narrow (e + (γ₂ - 2)) false true (by unfold γ₂ at *; omega) (by unfold γ₂ at *; omega)
      exact ⟨r, by simp [v]; omega, by simp [Rem.count, p, m], fun c _ => by omega⟩
    · obtain ⟨r, p, m, v⟩ := narrow e false false (by omega) (by omega)
      exact ⟨r, by simp [v], by simp [Rem.count, p, m], fun _ _ => by simp [Rem.count, p, m]⟩

/-- Lemma UH for one coefficient. -/
theorem useHint_one (w K : Int) (r : Rem) (hw0 : 0 ≤ w) (hw1 : w < 16) :
    ∃ h : Bool, useHint h (2 * γ₂ * w + r.val + q * K) = w ∧ h.toNat ≤ r.count := by
  obtain ⟨e0, e1, e2⟩ := r.range
  generalize r.val = e at *
  have red : (2 * γ₂ * w + e + q * K) % 8380417 = if 0 ≤ 2 * γ₂ * w + e then 2 * γ₂ * w + e else 2 * γ₂ * w + e + q := by
    unfold q γ₂ at *; split <;> omega
  by_cases c : (-γ₂ < e ∧ e ≤ γ₂) ∨ (w = 0 ∧ e = -γ₂)
  · refine ⟨false, ?_, by simp⟩
    simp only [useHint_eq_fast, Fast.useHint, decompose_eq_fast, Fast.decompose, Fast.modpm, red]
    unfold q γ₂ at *
    simp only [Bool.false_eq_true, if_false]
    split_ifs <;> simp only [] <;> omega
  · refine ⟨true, ?_, by simp; by_contra z; exact c (Or.inl (e2 (by omega)))⟩
    simp only [useHint_eq_fast, Fast.useHint, decompose_eq_fast, Fast.decompose, Fast.modpm, red]
    unfold q γ₂ at *
    simp only [if_true]
    split_ifs <;> simp only [] at * <;> omega

/-- Lemma UH: if y = 2γ₂ w + e + qK in every coefficient and the count of A3 is at most 75, then w is
UseHint of y under at most 75 hints. -/
theorem useHint_all {n : Nat} (y w K : Fin n → Int) (r : Fin n → Rem) (hw : ∀ i, 0 ≤ w i ∧ w i < 16)
    (hy : ∀ i, y i = 2 * γ₂ * w i + (r i).val + q * K i) (hc : ∑ i, (r i).count ≤ 75) :
    ∃ h : Fin n → Bool, (∀ i, useHint (h i) (y i) = w i) ∧ ∑ i, (h i).toNat ≤ 75 := by
  choose h a b using fun i => useHint_one (w i) (K i) (r i) (hw i).1 (hw i).2
  exact ⟨h, fun i => hy i ▸ a i, (Finset.sum_le_sum fun i _ => b i).trans hc⟩

/-- The limit on hints is needed: one past the narrow range, the high part is not returned without a hint. -/
example : useHint false (2 * γ₂ * 3 + (γ₂ + 1)) ≠ 3 := by
  simp only [useHint_eq_fast, Fast.useHint, decompose_eq_fast]; decide

/-- Keccak's χ as one linear equation over the integers. -/
theorem chi (a b c X x₀ : Bool) (k : Int)
    (h : 2 * (X.toNat : Int) - x₀.toNat + 4 * k = 2 * a.toNat - b.toNat + c.toNat) :
    X = xor a (!b && c) ∧ x₀ = xor b c := by
  cases a <;> cases b <;> cases c <;> cases X <;> cases x₀ <;> simp at h ⊢ <;> omega

/-- Lemma G: a read of profile N cannot wrap around the field. -/
theorem gap {p lo hi x a b : Int} (hp : 2 ^ 254 < p) (hlo : 0 ≤ lo) (hle : lo ≤ hi) (hhi : hi < p)
    (hx0 : 0 ≤ x) (hx1 : x < p) (ha0 : 0 ≤ a) (ha1 : a < 2 ^ 253) (hb0 : 0 ≤ b) (hb1 : b < 2 ^ 253)
    (ha : x - lo - 1 ≡ a [ZMOD p]) (hb : hi - x - 1 ≡ b [ZMOD p]) : lo < x ∧ x < hi := by
  have eq_of : ∀ u v : Int, u ≡ v [ZMOD p] → 0 ≤ u → u < p → 0 ≤ v → v < p → u = v := by
    intro u v h a b c d
    rwa [Int.ModEq, Int.emod_eq_of_lt a b, Int.emod_eq_of_lt c d] at h
  have h1 : hi - lo = a + b + 2 := by
    refine eq_of _ _ ?_ (by omega) (by omega) (by omega) (by omega)
    have := (ha.add hb).add_right 2
    rwa [show x - lo - 1 + (hi - x - 1) + 2 = hi - lo by omega] at this
  have h2 : x = lo + 1 + a := by
    refine eq_of _ _ ?_ hx0 hx1 (by omega) (by omega)
    have := ha.add_left (lo + 1)
    rwa [show lo + 1 + (x - lo - 1) = x by omega] at this
  omega

#print axioms useHint_all
#print axioms Rem.exists_of_range
#print axioms chi
#print axioms gap
end LatticeNode.Arith
