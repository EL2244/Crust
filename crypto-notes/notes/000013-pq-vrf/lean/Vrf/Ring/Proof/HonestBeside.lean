import Vrf.Ring.Statement.Beside
import Vrf.Ring.Proof.HonestForge
import Vrf.Ring.Proof.AnyKeyUnique
/-! # Correctness, and outputs of dishonest keys beside honest members -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
open scoped ENNReal
namespace Scheme
variable {W : Ideal.World} {K X M V Y α : Type} (S : Scheme W K X M V) {U : ℕ} (ω : W.Ω)
theorem both_calc (c : Calc W α) (T) : lawWith (both (W.g ω) S.ν) (up c.prog) T = .pure (c.val ω, T) :=
  (both_up ..).trans (by rw [Calc.runs, PMF.pure_map])
/-- The honest members as a host. -/
def members (k : Fin U → K) (c : S.Ask U) (T : Tab S.RZ) : PMF (c.Reply S × Tab S.RZ) :=
  lawWith (both (W.g ω) S.ν) (S.member k (S.keys ω k) c) T
theorem members_base (k : Fin U → K) (p : S.Base α) (T) : lawWith (S.members ω k) (S.base p) T = lawWith (both (W.g ω) S.ν) p T := by
  rw [base, lawWith_via]; congr 1; funext c T; cases c <;> simp only [lawWith_call, members, member]
theorem members_prove (k : Fin U → K) (i root p x m T) : S.members ω k (.prove i root p x m) T =
    if (S.T.opens root p (S.keys ω k i)).val ω then
      (lawWith (Common.ro S.ν) (S.Γ.prove (⟨root, x, m, S.vals ω k (i, some x)⟩, (S.inst ⟨root, x, m, S.vals ω k (i, some x)⟩).val ω)
        ((S.wit ⟨root, x, m, S.vals ω k (i, some x)⟩ (k i) p).val ω)) T).map fun r => (some (S.vals ω k (i, some x), r.1), r.2)
    else .pure (none, T) := by
  simp only [members, member, lawWith_seq, both_calc, PMF.pure_bind]
  split
  · simp only [lawWith_seq, both_calc, PMF.pure_bind, lawWith_map, prove, both_own]; rfl
  · rfl
theorem both_verify (s π T) : lawWith (both (W.g ω) S.ν) (S.verify s π) T =
    lawWith (Common.ro S.ν) (S.Γ.verify (s, (S.inst s).val ω) π) T := by
  simp only [verify, lawWith_seq, both_calc, PMF.pure_bind, both_own]
theorem correct_at [Fintype K] [Nonempty K] (A : S.Attacker U (S.Request U)) : S.real (S.gapped A) ≤ S.Γ.incomplete S.env (S.gapR A) := by
  rw [real_eq, System.incomplete, env, rom_pr, across]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one ..) (mean_mono _ fun ω _ => ?_)
  rw [mean_lawWith_seq, gapR, mean_lawWith_sample_seq]
  refine mean_mono _ fun k _ => ?_
  rw [lawWith_seq, lawWith_each (v := S.keys ω k) fun i => S.both_calc .., PMF.pure_bind, gapped, mean_lawWith_seq,
    mean_lawWith_seq, lawWith_via]
  refine mean_mono _ fun ⟨⟨i, root, p, x, m⟩, T⟩ _ => ?_
  simp only [mean_lawWith_seq, mean_lawWith_map, both_calc, mean_pure, lawWith_call, both_own, mean_lawWith_pure]
  refine (congrArg (mean · _) (S.members_prove ω k i root p x m T)).le.trans ?_
  split
  · rename_i o
    rw [mean_map]; refine mean_mono _ fun ⟨π, T'⟩ _ => ?_
    cases π
    · simpa [Option.elim, mean_lawWith_pure, vals] using (ind_pos (S.admits ω (x := x) (m := m) o []).1).ge
    · simp only [Option.elim, mean_lawWith_map]
      erw [members_base, both_verify]
      exact mean_mono _ fun _ _ => ind_mono fun h => ⟨(S.admits ω o []).1, h⟩
  · simp [Option.elim, mean_lawWith_pure, ind]

variable (f : Fin U × Option X → V) (pk : Fin U → V)
/-- The state without the two flags. -/
def strip (u : S.At) : S.At := ({ u.1 with lied := False, failed := False }, u.2)
theorem verify_lift (p : Prog S.Z S.RZ α) {s t : S.At} (h : S.strip s = S.strip t) :
    Lift (fun r r' => r.1 = r'.1 ∧ S.strip r.2 = S.strip r'.2) (lawWith (under (Common.ro S.ν) (S.Γ.query true)) p s)
      (lawWith (under (Common.ro S.ν) (S.Γ.query true)) p t) := by
  refine Lift.run (Inv := fun s t => S.strip s = S.strip t) (fun z ⟨⟨a, b, c, d, _, _⟩, T⟩ ⟨⟨a', b', c', d', _, _⟩, T'⟩ h => ?_) p h
  simp only [strip, Prod.mk.injEq, System.State.mk.injEq, and_true] at h
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
  simp only [under, System.query]
  split
  · simp only [lawWith_pure, PMF.pure_map]; exact Lift.pure ⟨rfl, rfl⟩
  · simp only [lawWith_map, PMF.map_comp]; exact Lift.same _ fun _ _ => ⟨rfl, rfl⟩
/-- The statement belongs to the proof, and was not simulated. -/
def New (l : List (S.St × S.C)) (u : S.Sub × S.St) : Prop :=
  u.2 = ⟨(S.T.root u.1.ring).val ω, u.1.x, u.1.m, u.1.v⟩ ∧ ∀ c, (u.2, c) ∉ l
theorem checks_lift (l : List (S.Sub × S.St)) : ∀ s t : S.At, S.strip s = S.strip t → (∀ u ∈ l, S.New ω t.1.simulated u) →
    Lift (fun r r' => S.strip r.2 = S.strip r'.2 ∧ (t.1.failed → r'.2.1.failed) ∧ (∀ e ∈ r'.1, ∀ g ∈ e.2.2, S.Valid ω e.1 g) ∧
        ∀ u, (u, true) ∈ r.1 → r'.2.1.failed ∨ ∃ e ∈ r'.1, e.1 = u ∧ e.2.2.isSome)
      (lawWith (S.shade ω true f pk) (forEach l fun u => (u.1, ·) <$> S.base (S.verify u.2 u.1.π)) s)
      (lawWith (S.host (RE := Vals U X V) ω f true) (forEach l fun u => (u.1, ·) <$> S.check u.2 u.1.π) t) := by
  induction l with
  | nil => exact fun s t h _ => Lift.pure ⟨h, id, by simp, by simp⟩
  | cons u l ih =>
    intro s t h n
    simp only [forEach_cons, lawWith_seq, lawWith_map, shade_verify, host_check, PMF.bind_map, PMF.map_comp]
    refine ((S.verify_lift _ h).mono (Rel₂ := fun r r' => r.1 = r'.1 ∧ S.strip r.2 = S.strip r'.2 ∧ r'.2.1.simulated = t.1.simulated)
      fun r _ r' hr' e => ⟨e.1, e.2, query_sim _ _ _ _ _ r' hr'⟩).bind fun r r' ⟨e₁, e₂, e₃⟩ => ?_
    refine (ih r.2 ((checked S.Γ true (u.2, (S.inst u.2).val ω) u.1.π t.1 r'.1 r'.2.1).2, r'.2.2) e₂
      fun v hv => e₃ ▸ n v (List.mem_cons_of_mem _ hv)).bind fun y y' ⟨h₁, h₂, h₃, h₄⟩ => Lift.pure ⟨h₁, fun h => h₂ (.inl h), ?_, ?_⟩
    · refine List.forall_mem_cons.2 ⟨fun g hg => ?_, h₃⟩
      obtain ⟨w, -, hw⟩ := Option.bind_eq_some_iff.1 (Option.mem_def.1 hg)
      split at hw <;> cases hw
      rename_i rel
      have := S.sound ω u.2 w rel
      rw [(n u List.mem_cons_self).1] at this
      exact ⟨rfl, this⟩
    · intro v hv
      rcases List.mem_cons.1 hv with e | hv
      · obtain ⟨rfl, ok⟩ := Prod.mk.inj e
        have ok : r'.1 = true := e₁ ▸ ok.symm
        rcases S.found_or ω u.2 u.1.π t.1 r'.2.1 (n u List.mem_cons_self).2 with fail | ⟨k, p, e, -⟩
        · exact .inl (h₂ (ok ▸ fail))
        · exact .inr ⟨_, List.mem_cons_self, rfl, by simp only [comp, ok, e]; rfl⟩
      · exact (h₄ v hv).imp_right fun ⟨e, he, h⟩ => ⟨e, List.mem_cons_of_mem _ he, h⟩
variable [Fintype Y] [Nonempty Y] (A : S.Crowd U Y)
theorem fresher_new : ∀ r ∈ (lawWith (S.shade ω true f pk) (S.fresher A pk) (first₀ S.Γ)).support,
    ∀ u ∈ r.1, S.New ω r.2.1.simulated u := by
  intro r hr
  rw [fresher, aside, lawWith_map, lawWith_serve, PMF.map_comp] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨⟨⟨a, l⟩, T, u⟩, hz, hy⟩ := mem_lawWith_seq.1 hy
  have i := S.noting_inv ω true f pk _ _ hz
  rw [lawWith_map] at hy
  erw [lawWith_forEach (v := fun u : S.Sub => (u, (⟨(S.T.root u.ring).val ω, u.x, u.m, u.v⟩ : S.St))) fun e => by
    erw [lawWith_map, keeps_up, shade_up, PMF.pure_map, PMF.pure_map], PMF.pure_map] at hy
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
  intro e he
  obtain ⟨he, n⟩ := List.mem_filter.1 he
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun c hc => of_decide_eq_true n (i _ hc)⟩
theorem crowd_lift : Lift (fun r r' => r.1 ∨ S.Opened ω (fun i => f (i, none)) r.2 → r'.2.1.failed ∨ S.StrayWin ω r'.1.2 ∨
      S.CollWin ω r'.1.2 ∨ (∃ u ∈ r'.1.2, ∃ g ∈ u.2.2, ∃ i, g.2.2 = r'.1.1 i) ∨ S.Opened ω r'.1.1 r'.2)
    (lawWith (S.shade ω true f fun i => f (i, none)) (S.crowded A fun i => f (i, none)) (first₀ S.Γ))
    (S.run (RE := Vals U X V) ω f true (S.sifted A)) := by
  simp only [crowded, run, sifted, lawWith_seq, run_simulated, PMF.bind_map, lawWith_map]
  intro F F' hF
  rw [mean_bind, mean_bind]
  refine mean_mono _ fun r hr => ?_
  refine Lift.bind (Rel' := _) (S.checks_lift ω f _ r.1 r.2 r.2 rfl (S.fresher_new ω f _ A r hr))
    (fun y y' ⟨h₁, _, hv, found⟩ => Lift.pure ?_) F F' hF
  rintro (⟨x, l, sub, lt⟩ | o)
  swap
  · refine .inr (.inr (.inr (.inr ?_)))
    have e := congrArg (fun u : S.At => (u.1.asked, u.1.sim)) h₁
    simp only [strip, Prod.mk.injEq] at e
    simpa only [Opened, e.1, e.2] using o
  by_contra no
  simp only [not_or] at no
  obtain ⟨n1, n2, n3, n4, -⟩ := no
  have : ∀ v : (l.map (·.v)).toFinset, ∃ e ∈ y'.1, ∃ g, e.2.2 = some g ∧ e.1.x = x ∧ e.1.v = v ∧
      g.2.2 ∈ (l.flatMap fun u => S.T.keys u.ring).toFinset.filter fun a => ∀ i, a ≠ f (i, none) := fun v => by
    obtain ⟨u, hu, ev⟩ := List.mem_map.1 (List.mem_toFinset.1 v.2)
    obtain ⟨e, he, eu, hf⟩ := (found u (sub u hu).1).resolve_left n1
    obtain ⟨g, hf⟩ := Option.isSome_iff_exists.1 hf
    refine ⟨e, he, g, hf, eu ▸ (sub u hu).2, eu ▸ ev, Finset.mem_filter.2
      ⟨List.mem_toFinset.2 (List.mem_flatMap.2 ⟨u, hu, ?_⟩), fun i h => n4 ⟨e, he, g, hf, i, h⟩⟩⟩
    by_contra out
    exact n2 (S.strayWin hv ⟨e, he, g, hf, eu ▸ out⟩)
  choose e he g hf ex ev mem using this
  refine lt.not_ge ?_
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_le_of_injective (fun v => ⟨_, mem v⟩) fun v v' i => Subtype.ext ?_
  have k : (g v).1 = (g v').1 := by
    by_contra ne
    exact n3 (S.collWin hv (he v) (he v') (hf v) (hf v') ne (congrArg Subtype.val i))
  rw [← ev v, ← ev v', ← (hv _ (he v) _ (hf v)).2.2, ← (hv _ (he v') _ (hf v')).2.2, k, ex, ex]
variable [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V]
omit [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V] in
theorem run_crowdPrf : mean (S.run (RE := Vals U X V) ω f true (S.sifted A >>= fun r =>
      ((∃ u ∈ r.2, ∃ f ∈ u.2.2, ∃ i, f.2.2 = r.1 i) ∨ ·) <$> S.opened r.1)) (fun r => ind r.1) =
    mean (S.run (RE := Vals U X V) ω f true (S.sifted A)) fun r =>
      ind ((∃ u ∈ r.1.2, ∃ g ∈ u.2.2, ∃ i, g.2.2 = r.1.1 i) ∨ S.Opened ω r.1.1 r.2) := by
  rw [run, mean_lawWith_seq]; simp only [mean_lawWith_map, run_opened, mean_pure]; rfl
theorem crowdPrf_ideal : prfIdeal (S.crowdPrf A) ≤ U * Fintype.card K / Fintype.card V := by
  rw [crowdPrf, prfIdeal_eq]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ S.blind_open)
  refine mean_mono _ fun ω _ => mean_mono _ fun f _ => (S.run_crowdPrf ..).le.trans ?_
  simp only [run, sifted, mean_lawWith_seq, run_simulated, mean_map, mean_lawWith_map]
  refine mean_le _ fun r _ => mean_le _ fun y hy => ind_mono ?_
  rintro (⟨u, hu, g, hg, i, e⟩ | ⟨i, h⟩)
  · refine (forall₂_right (mem_forEach (P := fun _ (b : S.Sub × S.Found) _ => ∀ g ∈ b.2.2, ∃ k, (S.F k none).val ω = g.2.2)
      (fun _ _ _ _ h _ _ => h) (fun a s r hr => ?_) _ _ y hy) u hu).elim fun _ h => ⟨i, e ▸ h.2 g hg⟩
    · rw [lawWith_map, host_check, PMF.map_comp] at hr
      obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      intro g hg
      obtain ⟨w, -, hw⟩ := Option.bind_eq_some_iff.1 (Option.mem_def.1 hg)
      split at hw <;> cases hw
      exact ⟨_, rfl⟩
  · obtain ⟨g, -, e⟩ := List.mem_map.1 h; exact ⟨i, _, e⟩
end Scheme
theorem outnumbered : Outnumbered := fun W K X M V Y _ _ _ _ _ _ _ S U A => by
  have h1 := S.zk_guessed (S.crowded A)
  have h2 := S.crowdPrf_ideal A
  have h4 := le_abs_self (prfReal S.F (S.crowdPrf A) - prfIdeal (S.crowdPrf A))
  have e1 : S.Γ.simExt S.env (S.crowdExt A) = _ := S.ext_eq _
  have e2 : stray S.T (S.crowdStray A) = _ :=
    (by simp only [stray, Scheme.crowdStray, bind_assoc, pure_bind]; rfl : _ = _).trans
      (S.closed_pr (S.sifted A) fun ω _ r => S.StrayWin ω r.2)
  have e3 : coll S.F (S.crowdColl A) = _ :=
    (by simp only [coll, Scheme.crowdColl, bind_assoc, pure_bind]; rfl : _ = _).trans
      (S.closed_pr (S.sifted A) fun ω _ r => S.CollWin ω r.2)
  have e4 : prfReal S.F (S.crowdPrf A) = _ := S.prfReal_eq ..
  suffices (Scheme.across fun ω k => mean (lawWith (S.shade ω true (S.vals ω k) (S.keys ω k)) (S.crowded A (S.keys ω k)) (first₀ S.Γ))
      fun r => ind (r.1 ∨ S.Opened ω (S.keys ω k) r.2)).toReal ≤ S.Γ.simExt S.env (S.crowdExt A) + stray S.T (S.crowdStray A)
      + coll S.F (S.crowdColl A) + prfReal S.F (S.crowdPrf A) by
    rw [System.slack, S.zk_real, prf]; linarith
  have n {β : W.Ω → (Fin U → K) → Type} (l : ∀ ω k, PMF (β ω k)) (P : ∀ ω k, β ω k → Prop) :
      (Scheme.across fun ω k => mean (l ω k) fun r => ind (P ω k r)) ≠ ⊤ := Scheme.across_ne fun _ _ => mean_ind_le_one ..
  rw [e1, e2, e3, e4, ← ENNReal.toReal_add (n _ _) (n _ _), ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨n _ _, n _ _⟩) (n _ _),
    ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨n _ _, n _ _⟩, n _ _⟩) (n _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨n _ _, n _ _⟩, n _ _⟩, n _ _⟩) ?_
  simp only [Scheme.across, ← mean_add, Scheme.run_crowdPrf]
  refine mean_mono _ fun ω _ => mean_mono _ fun k _ => ((S.crowd_lift ω (S.vals ω k) A).event fun _ _ => id).trans
    (mean_mono _ fun r _ => ?_)
  rw [add_assoc, add_assoc]
  exact (ind_or_le ..).trans (add_le_add le_rfl ((ind_or_le ..).trans (add_le_add le_rfl (ind_or_le ..))))
theorem correct : Correct := fun _ _ _ _ _ _ _ S _ A => S.correct_at A
end Vrf.Ring
