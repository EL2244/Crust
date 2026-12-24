import Vrf.Hash.SelfSalt.Proof.Apart
import Vrf.Hash.SelfSalt.Witness.Uses
/-! # Bias on late inputs for keys with distinct salts: the theorems -/
namespace Vrf.Hash.SelfSalt
open Classical Common Quantum.Textbook Vrf.Core Vrf.Hash.Bias
theorem allowed_refusing {w m L : ℕ} {D : Type} [Fintype D] {want : (Fin m → Key w) → Node → List (Shown m L D) → Prop} {ε}
    (h : Allowed L want ε) : Allowed L (refusing want) ε := fun k β C hC =>
  (pr_mono _ fun _ ⟨l, a, b⟩ => ⟨l, a, b.2⟩).trans (h k β C hC)
theorem Main.refuses : Refuses := fun w _ => by
  refine ⟨fun _ _ _ _ _ _ _ => .rfl, fun _ _ _ _ _ _ => allowed_refusing, fun X Msg e => ⟨fun inp want s => ?_, fun x =>
    ⟨allowed_refusing (noBeacon w X Msg e x).1, Law.calls_map.2 (noBeacon w X Msg e x).2.1, fun _ _ => trivial, sure fun g a ha => ?_⟩⟩⟩
  · refine le_antisymm ?_ (Env.pr_nonneg ..)
    rw [steers, rom_pr]
    refine ENNReal.toReal_le_of_le_ofReal le_rfl
      (le_trans (random_le (p' := (pure () : Code X Unit)) (φ' := fun _ => 0) fun g => ?_) (by simp))
    simp only [twice, fixed_seq, fixed_step, fixed_pure, PMF.pure_bind, mean_bind, mean_pure]
    exact mean_le _ fun _ _ => mean_le _ fun _ _ => (ind_neg fun a => absurd (@a.2.2.1 0 1 rfl) (by decide)).le
  simp only [earlyApart, early, output, oracle, fixed_seq, Bias.fixed_map, PMF.pure_map, fixed_step, fixed_pure, fixed_sample,
    fixed_mapM (fixed_shown e 2 _ _ _ g), show ∀ x, fixed g (call x : Code X Node) = .pure (g x) from fun _ => rfl, PMF.pure_bind,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ha
  obtain ⟨β, -, rfl⟩ := ha
  have : (0 : Half) ≠ 1 := fun h => absurd (congrFun h 0) (by decide)
  simp [refusing, Function.Injective, Fin.forall_fin_two, this, this.symm, shownAt, one_jump, skips, Move.skips, foretold, outOf,
    List.reduceOption]
theorem Main.unbiasedApart : UnbiasedApart ∧ Apart17 := ⟨SelfSalt.unbiasedApart,
    fun X Msg D _ e m L s q q' inp want ε A hL hq n al a b => by
  have := SelfSalt.unbiasedApart 17 X Msg D e m L s q q' inp want ε A hL n (allowed_refusing al) a b
  rw [show (256 : ℝ) ^ 17 = 2 ^ 136 by norm_num] at this
  exact le_trans this (by linarith [((figures q).1 hq).2])⟩
end Vrf.Hash.SelfSalt
