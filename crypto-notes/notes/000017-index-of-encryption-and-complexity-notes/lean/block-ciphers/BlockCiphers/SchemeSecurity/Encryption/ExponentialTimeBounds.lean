import Mathlib
import Foundations.PolyTime.Bridge.Regime
import Foundations.PolyTime.Calculus.Budget
import Foundations.Extra

/-! A quantity polynomial in the code of a parameter `n`, the budget `2 ^ n` and a drawn string is bounded by `2 ^
O(n)` (`exists_le_two_pow`). Here the length of the string is itself computable in time `2 ^ O(n)`. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Unif

theorem exists_le_two_pow_budget {f : ℕ → ℕ} (hf : PBound (budget id) f) : ∃ k, ∀ n, 0 < n → f n ≤ 2 ^ (k * n) := by
  have two (n : ℕ) : 2 ≤ 2 ^ (n + 1) := Nat.le_self_pow n.succ_ne_zero 2
  have power : PBound (fun n : ℕ => enc (2 ^ (n + 1))) fun n => 2 ^ (n + 1) := PTime.pbound PTree.self
  obtain ⟨k, hk⟩ := (hf.pull_of_size (e' := fun n => enc (2 ^ (n + 1))) id (PBound.size_node
    (power.of_le fun n => n.le_succ.trans Nat.lt_two_pow_self.le).size_enc_nat
    (power.of_le fun n => Nat.pow_le_pow_right two_pos n.le_succ).size_enc_nat)).exists_le_pow two
  exact ⟨2 * k, fun n pos => (hk n).trans ((pow_mul ..).ge.trans (Nat.pow_le_pow_right two_pos (by nlinarith)))⟩

theorem exists_le_two_pow {w : ℕ → ℕ} (hw : PTime (budget id) w) {Q : (Σ n, V (w n)) → Prop} {f : {a // Q a} → ℕ}
    (hf : PBound (sub (ext (budget id) fun n => V (w n)) Q) f) : ∃ k, ∀ a, 0 < a.1.1 → f a ≤ 2 ^ (k * a.1.1) := by
  have size : PBound (ext (budget id) fun n => V (w n)) fun p => (ext (budget id) (fun n => V (w n)) p).size := .size
  obtain ⟨c, hc⟩ := hf
  obtain ⟨b, hb, le⟩ := ((size.add (.const 1)).pow c).exists_forall_le (PSpace.cube hw).bounded
  exact (exists_le_two_pow_budget hb).imp fun k hk a pos => (hc a).trans ((le a.1).trans (hk _ pos))

open Filter Finset in
theorem ptime_two_pow_of_eventually_le {f : ℕ → ℕ} (hf : PTime (budget id) f) (le : ∀ᶠ n in atTop, f n ≤ n) :
    PTime (budget id) fun n => 2 ^ f n := by
  obtain ⟨n₀, le⟩ := eventually_atTop.1 le
  refine .powNat (.const 2) hf ((ptime_two_pow.pbound.add (.const ((range n₀).sup fun n => 2 ^ f n))).of_le fun n => ?_)
  rcases lt_or_ge n n₀ with h | h
  exacts [le_add_left (le_sup (f := fun n => 2 ^ f n) (mem_range.2 h)),
    le_add_right (Nat.pow_le_pow_right two_pos (le n h))]

end Pke.IndependentFactors
