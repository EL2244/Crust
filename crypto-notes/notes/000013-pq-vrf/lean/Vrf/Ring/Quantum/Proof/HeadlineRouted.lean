import Vrf.Ring.Quantum.Proof.HeadlineParts
import Vrf.Ring.Quantum.Proof.SoundHashed
import Vrf.Ring.Proof.SharedComplete
import Vrf.Ring.Proof.PresetsCode
/-! # The premises of the four parts, for the code's proof system on any routines for its hashes -/
noncomputable section
namespace Vrf.Ring.QHonest
open Common Classical Function Vrf.Qrom Vrf.Ideal Vrf.Nizk Vrf.Vole Vrf.Ring.Setup Vrf.Nizk.Digests Fintype
open scoped ENNReal
section
variable {W : Ideal.World} {K X M V T Z : Type} (S : Scheme W K X M V) {R : Z → Type} [∀ z, Fintype (R z)] [∀ z, Nonempty (R z)]
  {run : (z : S.Z) → Prog Z R (S.RZ z)} {tag : S.St × S.C → S.Pf → Prog S.Z S.RZ T}
theorem routed_brief {n s} {π : S.Pf × T} (v : Brief ((S.Γ.verify s π.1).via run) n) (t : Brief ((tag s π.1).via run) n) :
    Brief ((S.routed run tag).Γ.verify s π) (2 * n) := by
  simp only [via_bind, via_pure]
  refine ⟨noDraw_bind v.1 fun _ => noDraw_bind t.1 fun _ => ?_, v.2.bind_le (b := n + 0) (fun _ => t.2.bind fun _ => ?_) (by omega)⟩ <;> trivial
theorem routed_run (plain : ∀ y, NoDraw (run y)) (ht : ∀ s π, NoDraw (tag s π)) (g s w) :
    fixed g ((S.routed run tag).Γ.prove s w >>= fun π => π.elim (pure false) ((S.routed run tag).Γ.verify s)) =
      fixed (fun y => val g (run y)) (S.Γ.prove s w >>= fun π => π.elim (pure false) (S.Γ.verify s)) := by
  have r₁ {α : Type} (p : Prog _ S.RZ α) : fixed g (p.via run) = fixed (fun y => val g (run y)) p :=
    fixed_via (fun y => fixed_eq_val _ (plain y)) p
  have tg (G π) := fixed_eq_val G (ht s π)
  simp only [Math.fixed_seq, r₁, PMF.bind_bind]
  refine congrArg _ (funext fun π => ?_)
  rcases π with _ | π
  · exact PMF.pure_bind ..
  · simp only [Option.elim, Math.fixed_map, tg, PMF.pure_map, PMF.pure_bind, r₁, Math.fixed_seq, Math.fixed_pure, decide_true, Bool.and_true,
      PMF.bind_pure]
end
variable {S : Setup} {ℓ : S.Lanes} {X M Q : Type} {R : Q → Type} [∀ z, Fintype (R z)] [∀ z, Nonempty (R z)]
  {run : (y : S.Hash ℓ X M) → Prog Q R ((S.digests ℓ X M).Ans y)} {a b : ℕ} [Fintype X] (W₀ : Ideal.World)
omit [Fintype X] in
theorem ground_big (s π) : (S.ground X M s π).Calls big 4 := by
  refine (Prog.Calls.call_one _).bind (b := 3) fun σ => quiet_then (recover_quiet big_free σ π) fun y => ?_
  rcases y with _ | ⟨f, q⟩
  · trivial
  · exact Prog.Calls.bind (b := 0) ((Prog.Calls.call_one _).bind (b := 2) fun _ => (Prog.Calls.call_one _).bind (b := 1) fun _ =>
      quiet_then (.call_zero rfl 0) fun _ => quiet_then trivial fun _ => (Prog.Calls.call_one _).bind (b := 0) fun _ => .call_zero rfl 0)
      fun _ => .map (.call_zero rfl 0)
theorem verify_brief (c : Cost run a b) (s π) : Brief ((via W₀ run).Γ.verify s π) (2 * (a * S.nv X M + b * 4)) := by
  have t : Brief ((S.tag ℓ X M W₀ s π.1).via run) (a * S.nv X M + b * 4) :=
    ⟨noDraw_via c.plain (S.tag_plain ℓ X M W₀ s π.1), c.via (S.ground_brief X M s π.1).2 (ground_big ..)⟩
  have v := c.check (s, π.1)
  rw [← verify_eq (W₀ := W₀)] at v
  exact routed_brief (S.coded ℓ X M W₀) v t
theorem via_plain (c : Cost run a b) : (via W₀ run).Plain :=
  ⟨fun _ _ _ => trivial, fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial, fun s π => (verify_brief W₀ c s π).1⟩
theorem via_costs (o) : (via W₀ run).Costs o 1 2 0 0 := let c := S.coded_costs ℓ X M W₀ o; ⟨c.F, c.inst, c.wit, c.root⟩
theorem via_read {L : (via W₀ run).Listed} (hL : L.ring = (table _ Block S.N).spelled) : L.Read :=
  ⟨fun _ _ p _ e => List.mem_ofFn.2 ⟨p, e⟩, fun _ _ _ g g' e e' (r : g = g') => Members.spelled_one _ _ _ g (hL ▸ e) (hL ▸ r ▸ e')⟩
theorem via_nonempty (x : Nonempty X) (m : Nonempty M) (h : 0 < S.z.counters) : Nonempty ((via W₀ run).St × (via W₀ run).Pf) :=
  ⟨⟨(0 : Fin S.N → Block), x.some, m.some, 0⟩, ⟨Classical.arbitrary S.z.Sent, 0, 0, ([] : List S.Seed), fun _ => default,
      (), 0, (), fun _ => (), 0, 0, ⟨0, h⟩⟩, 0⟩

/-! ## No counter serves -/
variable (S ℓ X M) in
/-- All counters fail at the digest `h`. -/
def dead (h : S.z.D) : Prog (S.Point X M) Pt.Ans Prop := allOf (miss _ (Fits S.G S.tree S.cap) h) (List.finRange _)
omit [Fintype X] in
theorem dead_local (h) : (dead S X M h).Calls (·.digest.isNone) 0 :=
  calls_allOf fun i _ => calls_miss (by simp [Pt.digest, Pt.trial]) (by simp [Pt.digest, Pt.trial])
omit [Fintype X] in
theorem dead_plain (h) : NoDraw (dead S X M h) := noDraw_allOf (fun _ => noDraw_map _ (noDraw_lastCall _ _)) _
omit [Fintype X] in
theorem model_fails (hG : S.G.Exact) (hβ : LinearIndependent (ZMod 2) S.β) (g s w) (r : (S.outer X M).rel s w) :
    mean (fixed g ((S.system X M).prove s w >>= fun π => π.elim (pure false) ((S.system X M).verify s))) (fun ok => ind (ok = false)) ≤
      ind (∃ h, val g (dead S X M h)) := by
  have hT : (S.whole X M).ops.T.Correct (Fits S.G S.tree S.cap) :=
    wholeCorrect _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ => noDraw_call _
  obtain ⟨hP, -⟩ := Space.Chain.Known.facts (C := (S.whole X M).ops.C) (.inl rfl)
  have H : Searches (S.whole X M).ops (S.system X M) ((S.whole X M).ops.before (S.outer X M)) :=
    ⟨fun s w => Ops.system_prove .., fun g s w π r h => by
      obtain ⟨y, hy, h⟩ := (mem_fixed_bind g).1 h
      exact (congrArg (fixed g) (if_pos trivial)).trans (accepted _ _ _ _ _ _ hG (S.graded X M) hT (hashed_plain hP) g _ _
        (S.honest X M hβ s w r y (by simpa [sample, fixed] using hy)) π h)⟩
  have := H.fail_le hT (hashed_plain hP) (E := .fixed g) ⟨fun g' _ => g' = g, fun z _ _ r hr e => by
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ⟨e, by rw [e]⟩, fun _ => ⟨g, rfl⟩⟩
    (Φ := fun h _ => ind (val g (dead S X M h))) (fun _ _ _ => (mean_const ..).le)
    (fun h _ st => (ind_pos ((val_allOf ..).2 fun i _ => (val_map ..).mpr (st g rfl i))).ge) r ()
  rw [fixed_eq_lawWith, mean_map]
  exact this.trans (mean_le _ fun r _ => ind_mono fun h => ⟨_, h⟩)
theorem dead_rare (u : S.Outputs ℓ X M) (h) : (Env.random fun y => unif ((S.blocks ℓ X M u).Ans y)).Pr
    (((dead S X M h).via (S.digests ℓ X M).run).via (S.blocks ℓ X M u).run) ≤ S.stuck X M := by
  have := S.countable ℓ X M
  refine ((Blocks.pr_le (S.blocks_exact ℓ X M u) (P := fun _ => (dead S X M h).via (S.digests ℓ X M).run)
    (p := (dead S X M h).via (S.digests ℓ X M).run) ⟨up _, by simp [aside, Keeps.up_keeps], fun _ => Keeps.up_plug ..⟩).1
    fun g x => le_of_eq ?_).trans ?_
  · rw [fixed_via (f := g) fun z => (fixed_eq_val _ (run_plain u z)).trans (congrArg _ (Blocks.val_run (S.blocks_exact ℓ X M u) g x z))]
  have p0 : 0 ≤ 1 - valid S.G S.z (Fits S.G S.tree S.cap) := invalid_nonneg (X := (S.whole X M).X) (Fits S.G S.tree S.cap)
  rw [Setup.stuck, S.miss_eq]
  refine Env.pr_le_ofReal _ (pow_nonneg p0 _) ((Env.law_true ..).trans_le ((mean_pure ..).trans_le ?_))
  refine (odds_rest _ Pt.digest (by rintro ⟨_ | _, _⟩ <;> rfl) Pt.law (dead_local h) (T := fun _ => none) fun _ => rfl).trans_le ?_
  rw [dead, odds_allOf _ (fun z => z.trial.map Prod.snd) (fun i => calls_miss (by simp [Pt.trial]) (by simp [Pt.trial]))
    (List.nodup_finRange _), ENNReal.ofReal_pow p0]
  simp only [odds_miss]
  simp [valid]
theorem via_stalls (hG : S.G.Exact) (hβ : LinearIndependent (ZMod 2) S.β) (plain : ∀ y, NoDraw (run y)) {E₀ : Env Q R}
    (tb : Quantum.Tabled E₀ all) (rare : ∀ h, E₀.Pr (((dead S X M h).via (S.digests ℓ X M).run).via run) ≤ S.stuck X M) :
    Stalls (via W₀ run) E₀ (card S.z.D * S.stuck X M) := by
  let each' (h) := ((dead S X M h).via (S.digests ℓ X M).run).via run
  have at' (g h) : fixed g (each' h) = .pure (val (Setup.model fun y => val g (run y)) (dead S X M h)) := by
    rw [fixed_via (f := fun y => val g (run y)) fun y => fixed_eq_val _ (plain y),
      fixed_via (f := Setup.model fun y => val g (run y)) fun y => fixed_eq_val _ (Setup.noDraw_run _ y), fixed_eq_val _ (dead_plain h)]
  have any (g) := Math.fixed_anyOf g each' _ Finset.univ.toList fun h _ => at' g h
  refine ⟨Core.anyOf Finset.univ.toList each', (Core.Proof.pr_le_sum tb _ each' fun g => ?_).trans ?_, fun g s w r => ?_⟩
  · simp only [any, at', ← mean_ind_true, mean_pure]
    simpa using ind_exists_mem_le Finset.univ fun h => val (Setup.model fun y => val g (run y)) (dead S X M h)
  · exact (Finset.sum_le_card_nsmul _ _ _ fun h _ => rare h).trans_eq (by simp)
  refine le_trans (le_of_eq ?_) ((model_fails hG hβ (Setup.model fun y => val g (run y)) s w r).trans_eq (by simp [any]))
  refine congrArg (mean · _) ((routed_run (S.coded ℓ X M W₀) plain (S.tag_plain ℓ X M W₀) g s w).trans (Eq.trans (congrArg _ ?_)
    (fixed_via (fun y => fixed_eq_val _ (Setup.noDraw_run _ y)) _)))
  rw [via_bind]
  exact bind_congr fun π => by cases π <;> rfl
theorem via_correct {L : (via W₀ run).Listed} (hL : L.ring = (table _ Block S.N).spelled) (h : S.Sized) (plain : ∀ y, NoDraw (run y))
    {E₀ : Env Q R} (tb : Quantum.Tabled E₀ all) (rare : ∀ h, E₀.Pr (((dead S X M h).via (S.digests ℓ X M).run).via run) ≤ S.stuck X M) :
    L.Correct E₀ S.N (2 ^ 256 * S.stuck X M) := fun Y _ _ U A ring => by
  have := gaps_le L tb (via_stalls W₀ h.exact h.basis plain tb rare) A fun pk => leaves_mono (ring pk) fun c e => hL ▸ spelled_some e
  rwa [h.digest, Nat.cast_pow, Nat.cast_ofNat] at this
end Vrf.Ring.QHonest
