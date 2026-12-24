import Vrf.Hash.KeyGen.Proof.Noted
/-! # The number of candidates -/
noncomputable section
namespace Vrf.Hash.KeyGen
open Classical Common Vrf.Core Vrf.Bounds Function
variable {P α : Type} {Y : P → Type} [∀ z, Fintype (Y z)]

def ends : Prog P Y α → Table P Y → Finset (α × Table P Y)
  | .ret a, L => {(a, L)}
  | .draw .., _ => ∅
  | .ask z k, L => Finset.univ.biUnion fun y => ends (k y) (update L z (some y))
theorem mem_ends {p : Prog P Y α} (h : NoDraw p) {H L r} (c : Can H (from' p L) r) : r ∈ ends p L := by
  induction p generalizing L with
  | ret a => exact Finset.mem_singleton.2 ((PMF.mem_support_pure_iff ..).1 c)
  | draw => exact h.elim
  | ask z k ih => exact Finset.mem_biUnion.2 ⟨H z, Finset.mem_univ _, ih _ (h _) c⟩
theorem card_ends {p : Prog P Y α} {B n : ℕ} (hB : ∀ z, Fintype.card (Y z) ≤ B) (B0 : 0 < B) (h : Asks p n) (L) :
    (ends p L).card ≤ B ^ n := by
  induction p generalizing L n with
  | ret a => exact Nat.one_le_pow _ _ B0
  | draw => exact Nat.zero_le _
  | ask z k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := h.1; simp at this; omega⟩
    refine (Finset.card_biUnion_le_card_mul _ _ (B ^ m) fun y _ => ih y (h.2 y) _).trans ?_
    rw [pow_succ']; exact Nat.mul_le_mul_right _ (hB z)
theorem bits : Bits := by
  intro P Ω Y _ _ S μ g s b K e h hs hb
  refine ⟨Finset.univ.biUnion fun ω => ends (g ω) fun _ => none, fun H c hc => ?_, ?_⟩
  · rw [e] at hc
    obtain ⟨ω, -, hc⟩ := (PMF.mem_support_bind_iff ..).1 hc
    exact Finset.mem_biUnion.2 ⟨ω, Finset.mem_univ _, mem_ends (h ω).1 hc⟩
  · refine (Finset.card_biUnion_le_card_mul _ _ ((2 ^ b) ^ K) fun ω _ => card_ends hb (by positivity) (h ω).2 _).trans ?_
    rw [pow_add, ← pow_mul, mul_comm b]; exact Nat.mul_le_mul_right _ hs
end Vrf.Hash.KeyGen
