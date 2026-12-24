import NodeHiding.SplicePremiseTests
import NodeHiding.NamedChainRelease
/-! The program behind idealSplice sees a splice on the toy ledger. -/
open Classical
namespace NodeHiding.HidingResults
open PrunedLedger NodeHiding

theorem splice_seen : gameR ToySizeRuns.P ToySizeRuns.S toyE
    (sideHalting ToySizeRuns.P True (fun _ => false) true false spliced ⟨[], [], [], [], [], []⟩) ⟨[], [], []⟩ ⟨[], []⟩ = true := by
  have k : ∀ (A : Adv2 2) R h B, gameR ToySizeRuns.P ToySizeRuns.S toyE (rawSide ToySizeRuns.P false A R) h B = true →
      gameR ToySizeRuns.P ToySizeRuns.S toyE (side2 ToySizeRuns.P false A R) h B = true ∨
      gameR ToySizeRuns.P ToySizeRuns.S toyE (sideHalting ToySizeRuns.P True (fun _ => false) true false A R) h B = true := by
    intro A
    induction A with
    | out b => exact fun _ _ _ => .inl
    | move m k ih =>
      intro R h B
      simp only [rawSide, side2, sideHalting, gameR, askCm_run, true_and]
      generalize cmOf _ _ = cm
      by_cases g : Agree ToySizeRuns.P R cm m
      swap; · rw [if_neg (mt (agree_iff _ R cm m).mpr g)]; nofun
      by_cases c : ∃ ch ∈ chains m, ∃ x ∈ forms ch, R.Splice cm x.2
      · rw [if_pos (And.intro g c)]; exact fun _ => .inr rfl
      have f := And.intro g.1 (And.intro g.2.1 (fair_of ToySizeRuns.P (B := B) (hl := splice) (fun _ _ _ _ => And.left)
        g.2.2.choose_spec c))
      rw [if_pos ((agree_iff _ R cm m).mp g), if_pos f, if_neg fun e : _ ∧ _ => c e.2, if_pos f]
      exact ih _ _ _ _
    | _ => intro _ _ _; nofun
  exact (k _ _ _ _ (raw_spliced false)).resolve_left fun e => Bool.false_ne_true (rule_spliced.symm.trans e)
end NodeHiding.HidingResults
