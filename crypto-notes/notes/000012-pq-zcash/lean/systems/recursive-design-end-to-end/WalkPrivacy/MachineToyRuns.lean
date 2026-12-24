import WalkPrivacy.WitnessByteChecks
import WalkPrivacy.StrayFormBound
/-! Runs of 𝓜 on the toy ledger (one hash, fixed coins and seeds), by the kernel. -/
noncomputable section
namespace WalkPrivacy.WalkResults
open NodeHiding PrunedLedger WalkPrivacy World WalletModelTests
open PrunedLedger.Forge (forgesY)
variable {Dg Seed Sd Tb Key : Type} {cap : ℕ} (R : Rows Unit Unit Unit Dg Seed Sd Unit Tb Key Unit Unit cap) (s : Bool)
/-- the extractor's premise holds, 𝓜 outputs, extraction succeeds, no preimage; brk says whether the fixed program finds a break -/
def Shows (G : Hash ℕ) (W : WForm) (brk : Prop) : Prop := let w := world W; let a := Fin.ofNat 2000; let g := narrow ToySizeRuns.P
  (ext W).R ToySizeRuns.P ToySizeRuns.S G w ∧ (w.ends ToySizeRuns.P ToySizeRuns.S G R a g s coins sk).1.isFound ∧
  ¬ w.Fails ToySizeRuns.P ToySizeRuns.S G R a g s (ext W) coins sk ∧ ¬ w.Inverts ToySizeRuns.P ToySizeRuns.S G R a g s (ext W) coins sk ∧
  (w.Breaks ToySizeRuns.P ToySizeRuns.S G R a g s (ext W) coins sk ↔ brk)

/-- Each end of stray_forms occurs.  The form of a plan never released, with a listed nullifier and a signature that
no device gave: no break, and the forger wins.  A stranger's form under a hash on which nullifiers collide: a break. -/
theorem machine_runs : let W := StrayFormTests.form (env ToySizeRuns.H) s 1 (StrayFormTests.own (env ToySizeRuns.H)) [] 0
    Shows R s ToySizeRuns.H W False ∧ forgesY ToySizeRuns.P ToySizeRuns.H ToySizeRuns.S sk ((world W).forger ToySizeRuns.P ToySizeRuns.S ToySizeRuns.H R (Fin.ofNat 2000)
      (narrow ToySizeRuns.P) s (ext W) coins (keysOf ToySizeRuns.S ToySizeRuns.H sk)) [] [] = true ∧ Shows R s HEpoch (StrayFormTests.strange HEpoch) True := by
  have k : ∀ G W cl, seen G s W cl → Shows R s G W (¬ cl) := fun G W cl q => by
    obtain ⟨a, b⟩ := of_decide_eq_true q
    rw [← mirror_eq W s _ _ ((world W).seeded R () fun _ => ()) _ _ _ _ 0 (by simp [StrayFormTests.moves])] at b
    replace b := ((world W).M_run ToySizeRuns.P ToySizeRuns.S G R (Fin.ofNat 2000) s ToySizeRuns.P_ok _ (fun _ _ => (0, W)) coins sk).1.symm.trans b
    simp only [Shows, Fails, Inverts, Breaks]
    generalize (world W).ends ToySizeRuns.P ToySizeRuns.S G R (Fin.ofNat 2000) (narrow ToySizeRuns.P) s coins sk = e at b
    obtain ⟨_ | _ | ⟨R', h, m, o, Y⟩, l⟩ := e <;> try cases b
    obtain ⟨c, d⟩ := of_decide_eq_true b
    refine ⟨fun _ _ _ _ Y g _ _ _ => ⟨Eq.symm g, a⟩, rfl, fun ⟨_, _, _, _, _, e, n⟩ => n (by cases e; exact c), nofun, ?_⟩
    rw [d, ← clean_iff]
    show (∃ b ∈ (finder G (calls ToySizeRuns.P (host (env G)) h R' s W)).map Sum.inr, _) ↔ _
    rcases f : finder G (calls ToySizeRuns.P (host (env G)) h R' s W) with _ | b
    · simp
    · exact iff_of_true ⟨_, rfl, (finder_some f).1⟩ nofun
  have a := k _ _ _ (seenH s)
  have b := k _ _ _ (seenEpoch s)
  simp only [not_true, Bool.false_eq_true, not_false_eq_true] at a b
  exact ⟨a, ((stray_forms _ _ _ _ R _ s _ ToySizeRuns.P_ok (fun _ _ _ _ _ _ c => c.elim (fun ⟨a, b, v, m, c⟩ =>
    ⟨a, .inl ⟨b, v, List.mem_append_right _ m, .inl (.inl c.1)⟩⟩) fun ⟨a, r, m, t, c⟩ => ⟨a, .inr ⟨r, m, t, fun d => c d.2⟩⟩)
    a.1 _ _ a.2.1 a.2.2.1).resolve_left a.2.2.2.2.1).resolve_left a.2.2.2.1, b⟩
end WalkPrivacy.WalkResults
