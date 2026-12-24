import QuantumLubyRackoff.Pseudorandom.Rounds
import Shared.Cryptography.Efficient

/-! # The network takes polynomial time if its round functions do -/

namespace QuantumLubyRackoff
open Function Reduction
open Complexity (Coded PTime)
open Cryptography (Efficient efficient_iff)
variable {Key : ℕ → Type} [∀ n, Coded (Key n)]

theorem Reduction.efficient_nthRound (i : ℕ) {f : ∀ n, Key n → Word n → Word n} (h : Efficient fun n => uncurry (f n)) :
    Efficient fun n => uncurry fun k => ⇑(nthRound i (f n k)) := by
  unfold nthRound
  split
  · change Efficient fun n => uncurry fun k (x : Block n) => (x.1 + f n k x.2, x.2)
    efficient [h.call₂]
  · change Efficient fun n => uncurry fun k (x : Block n) => (x.1, x.2 + f n k x.1)
    efficient [h.call₂]

theorem Reduction.efficient_feistel {r : ℕ} {f : ∀ n, Key n → Fin r → Word n → Word n}
    (h : ∀ i, Efficient fun n => uncurry fun k => f n k i) :
    Efficient (fun n => uncurry fun k => ⇑(feistel (f n k))) ∧
      Efficient fun n => uncurry fun k => ⇑(feistel (f n k)).symm := by
  induction r with
  | zero => exact ⟨efficient_iff.2 PTime.var.snd, efficient_iff.2 PTime.var.snd⟩
  | succ r ih =>
    obtain ⟨forward, backward⟩ := ih (f := fun n k i => f n k i.castSucc) fun i => h i.castSucc
    have last := efficient_nthRound r (h (.last r))
    have undo : Efficient fun n => uncurry fun k => ⇑(nthRound r (f n k (.last r))).symm := by simpa only [nthRound_symm]
    exact ⟨efficient_iff.2 (last.call₂ PTime.self.weaken PTime.var.fst (efficient_iff.1 forward)),
      efficient_iff.2 (backward.call₂ PTime.self.weaken PTime.var.fst (efficient_iff.1 undo))⟩

theorem Reduction.efficient_bothWays {r : ℕ} {f : ∀ n, Key n → Fin r → Word n → Word n}
    (h : ∀ i, Efficient fun n => uncurry fun k => f n k i) :
    Efficient fun n => uncurry fun k => Shared.Quantum.bothWays (feistel (f n k)) := by
  obtain ⟨forward, backward⟩ := efficient_feistel h
  unfold Shared.Quantum.bothWays
  efficient [forward.call₂, backward.call₂]

theorem network_efficient : NetworkEfficient := fun r Key _ F h =>
  efficient_bothWays (f := fun n k => curry (F n k)) fun i => by
    unfold curry
    efficient [h.call₂]

end QuantumLubyRackoff
