import Vrf.Ring.Cipher.Proof.SoundAes
import Vrf.Ring.Quantum.Proof.SoundTold
/-! # Soundness beside simulated proofs, in the suite Aes -/
noncomputable section
namespace Vrf.Ring
open Classical Common Qrom Select Vrf.Vole Setup
theorem aesErr_mono {W W' : ℝ} (h0 : 0 ≤ W) (l : W ≤ W') : aesErr W ≤ aesErr W' :=
  add_le_add (add_le_add (by gcongr) (chainBound_mono h0 l (by positivity) _)) (chainBound_mono h0 l (by positivity) _)
attribute [local irreducible] Vole.all Setup.span Setup.Aes.calls
theorem aes_patched {S : Setup} {ℓ : S.Lanes} {X M : Type} [Fintype X] (W₀) (u : S.Outputs ℓ X M) (a : S.Aes X M) (l g) :
    Patched (Book.holds l) (fun y => val g ((a.run u y).via (aesRoute u)))
      fun y => val g ((a.run u y).via fun z => ((a.told u W₀).ask (fun _ => none) l z).via (aesRoute u)) := fun y ky => by
  dsimp only
  by_cases c : y.common
  · rw [aes_common c, up, via_via, via_via]
    exact (congrArg (fun f => val g (Prog.via f _)) (funext fun _ => (via_call ..).trans ((congrArg _ (via_via ..)).trans (via_via ..)))).trans
      (blocks_patched l g (by exact fun _ => rfl) y ky)
  · rw [val_via, val_via]
    refine val_congr (o := Sum.isLeft) (fun z h => by rcases z with z | z | z; exacts [absurd h (by simp), rfl, rfl]) ?_
    have e (k x) : (aes128 u k x).Calls Sum.isLeft 0 := .call_zero rfl 0
    have f (k x) : (aes256 u k x).Calls Sum.isLeft 0 := .call_zero rfl 0
    have all {ι β : Type} {i : Fintype ι} {p : ι → Prog _ (Aes.Ans u) β} (h : ∀ x, (p x).Calls Sum.isLeft 0) :
      (Vole.all p).Calls Sum.isLeft 0 := calls_all (a := 0) h
    rcases y with _ | _ | ⟨z, _⟩
    · exact (c rfl).elim
    · exact (c rfl).elim
    · cases z
      case node => exact quiet_then (e ..) fun _ => quiet_then (e ..) fun _ => trivial
      case leaf => exact (all fun _ => e ..).map
      case one => exact (all fun _ => f ..).map
      case chi => exact all fun _ => (f ..).map
      all_goals exact (c rfl).elim
theorem aesSimSound : AesSimSound := fun S ℓ X M _ W₀ u a h n b G RG E B q d k m tb f => by
  have := told_le (Z := aesSuite u h n b) (a.told u W₀).query h (aes_made u h n b) (fun _ => rfl) (aes_cost u) (aesRoute_reads u)
    ((toldLifts S ℓ X M W₀ u).2 a) (aes_patched W₀ u a) tb f (aesErr_nonneg (work_nonneg ..)) fun pts p pl => aes_cheats u h n b pts tb pl
  rw [← calls_eq] at this
  refine this.trans (add_le_add_left (aesErr_mono (work_nonneg ..) (work_le _ _ ?_)) _)
  have : S.nv X M ≤ a.calls := by rw [calls_eq]; nlinarith
  norm_cast; nlinarith
end Vrf.Ring
