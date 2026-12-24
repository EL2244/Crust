import Vrf.Vole.CipherSound.Proof.Plain
import Vrf.Vole.Quantum.Proof.Pinned
/-! # Theorem B holds -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common

theorem systemB {b : Bool} (P : Params) (ε n ρ : ℝ) (D : P.R.Doom ε) (St W K : Type) (U : Outer P.R St W K) (F once t)
    (G : Type) (RG : G → Type) (E : Env G RG) (B) (fl : Flat P b) (ok : P.Sound) (few : Aes.Holds P.G (2 ^ P.c) n ρ) (dooms : U.Dooms D) :
    let x := ((opsB P b).system F U once t).sound (Core.beside E (ideal P)) B
    (∀ h : ℕ, Law.Calls Sum.isRight B h → let N : ℝ := h + nv P + 13
      x ≤ N * (err P n + ρ) + 18 * N ^ 2 / 2 ^ 256 + 1 / 2 ^ 1000) ∧
    ∀ a (q d h : ℕ), Quantum.Tabled E a → Qrom.Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d h B →
      let W := Core.work q d (h + nv P + 1); x ≤ W * ρ + Select.sharedBound W (err P n) (2 ^ 256) 12 + 1 / 2 ^ 1000 := by
  intro x
  refine ⟨fun h c => le_trans ?_ (classicalB P ε n ρ D fl ok few G RG E ((fun x => (U.st x.1, x.2)) <$> B.via swap) h
    (lawCalls_map _ ?_)), fun a q d h tab c =>
      (toSystem _ St W K _ _ _ (opsB P b) F U once t ε D _ G RG E a B q d h dooms tab c).1 _ (quantumB P ε n ρ D fl ok few)⟩
  · rw [show x = Nizk.System.sound _ _ _ from rfl, Nizk.System.sound, Env.Pr, law_swap, via_bind, Ops.cheats, cheats, bind_map_left]
    refine pr_bind_mono _ _ fun x s => ?_
    simp only [via_bind, own_swap, Ops.system]
    split_ifs with e
    · simp only [bind_eq, lawWith_bind, Common.mean_bind]
      exact mean_mono _ fun r _ => by
        simpa [lawWith, Prog.via, pure] using ind_mono fun k => ⟨k.1, dooms _ (by simpa using k.2) _ _ e⟩
    · exact (le_of_eq (by simp [lawWith, Prog.via, pure, Core.left, bind_eq, Prog.bind])).trans zero_le
  · clear x
    induction B generalizing h with
    | ret => trivial
    | draw p k ih => exact fun b hb => ih b h (c b hb)
    | ask z k ih => cases z <;> exact ⟨c.1, fun v => ih v _ (c.2 v)⟩
theorem soundSystem : SoundSystem := fun P ε n ρ D St W K U F once t G RG E B =>
  systemB (b := false) P ε n ρ D St W K U F once t G RG E B nofun
theorem soundTwo : SoundTwo := fun P ε n ρ D a b ok few =>
  have fl : Flat P true := fun _ => ⟨a, b⟩
  ⟨classicalB P ε n ρ D fl ok few, quantumB P ε n ρ D fl ok few,
    fun St W K U F once t G RG E B => systemB (b := true) P ε n ρ D St W K U F once t G RG E B fl ok few⟩
/-- Theorem B at degree 2, with no third hash. -/
theorem theoremBTwo : SoundTwo ∧ SoundTwoAt ∧ SoundTwoNamed := ⟨soundTwo, soundTwoAt, soundTwoNamed⟩
/-- Theorem B, for classical and for quantum queries. -/
theorem theoremB : SoundClassical ∧ SoundQuantum ∧ SoundSystem ∧ SoundAt := ⟨soundClassical, soundQuantum, soundSystem, soundAt⟩
/-- The same where the hashes cover a name of the statement. -/
theorem theoremBNamed : SoundNamed := soundNamed
/-- The same where the salt covers less than the first message. -/
theorem theoremBSplit : SoundSplit := soundSplit
end Vrf.Vole.Cipher
