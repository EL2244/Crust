import Vrf.Hash.SelfSalt.Apart
import Vrf.Hash.SelfSalt.Witness.Reach
/-! # Pins: the game on bias written out, and the bound for distinct salts at the byte map -/
noncomputable section
namespace Vrf.Hash.SelfSalt.Witness
open Classical Common Quantum.Textbook Vrf.Core
/-- The owner may spend the whole budget of skips. -/
def Spends : Prop := ∀ (w : ℕ) [Fact (w ≤ 32)] (X Msg D : Type) (e : Point w Msg ↪ X) (m L s : ℕ) inp want (A : Owner X w m D),
  steers e L inp want s A = (rom X).Pr do
    let k ← A.first; let β ← sample (unif Node); let l ← A.rest k.2 β; let r ← l.mapM (shown e L inp k.1 β)
    pure (skips (l.map (·.2.1)) ≤ s ∧ none ∉ r ∧ want k.1 β r.reduceOption)
/-- Each run that the follower accepts, of 1 to L slots and with any jumps, shows the output of its last slot. -/
def Shows : Prop := ∀ (w : ℕ) [Fact (w ≤ 32)] (X Msg D : Type) (e : Point w Msg ↪ X) (m L : ℕ) (inp : Fin m → Node → D → Msg) k β c,
  shown e L inp k β c = check (oracle e) (k c.1) c.2.1 >>= fun r => r.elim (pure none) fun h =>
    if l : 0 < h.length ∧ h.length ≤ L then (fun y => some (c.1, ⟨h.length - 1, by omega⟩, c.2.2, y)) <$>
      output (oracle e) (k c.1) h.length (h.getD (h.length - 1) 0) (inp c.1 β c.2.2) else pure none
/-- At 136 bits, for n keys of up to 2^31 slots with distinct salts, no term grows with n. The ideal bound may use the rule. -/
def Distinct : Prop := ∃ e : Point 17 Bytes ↪ Bytes, (∀ p, e p = p.bytes) ∧ ∀ (q q' s n N : ℕ) (D : Type) [Fintype D]
  (inp : Fin n → Node → D → Bytes) want (ε : ℝ) (A : Owner Bytes 17 n D), N ≤ 2 ^ 31 → q + 2 ≤ 2 ^ 128 →
  (Function.Injective fun c : Fin n × Node × D => inp c.1 c.2.1 c.2.2) → Calls A.first q → (∀ σ β, Calls (A.rest σ β) q') →
  let apart k β l := (Function.Injective fun i => (k i).salt) ∧ want k β l
  (Allowed N want ε → steers e N inp apart s A ≤ ε + (q + 2) / 2 ^ 128 + q / 2 ^ 256 + (q' + s + 1) / 2 ^ 136) ∧
  (Allowed N apart ε → steers e N inp apart s A ≤ ε + forkBound 17 q + q / 2 ^ 256 + (q' + s + 1) / 256 ^ 17)
theorem distinct : Distinct := by
  obtain ⟨e, he, -⟩ := atBytes.1
  refine ⟨e, he, fun q q' s n N D _ inp want ε A hN hq inj a b => ?_⟩
  have n' i β d i' β' d' (h : inp i β d = inp i' β' d') : i = i' ∧ β = β' ∧ d = d' := by
    simpa using @inj (i, β, d) (i', β', d') h
  exact ⟨fun al => Main.unbiasedApart.2 _ _ D e n N s q q' inp want ε A (by omega) hq n' al a b,
    fun al => Main.unbiasedApart.1 17 _ _ D e n N s q q' inp want ε A (by omega) n' al a b⟩
theorem runs : Shows := fun _ _ _ _ _ _ _ _ _ _ _ _ => by
  unfold shown; congr; funext r; cases r <;> simp only [Option.elim, bind_pure_comp]
theorem apartPins : Spends ∧ Shows ∧ Distinct := ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, runs, distinct⟩
end Vrf.Hash.SelfSalt.Witness
