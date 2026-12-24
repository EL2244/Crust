import Vrf.Ring.Proof.AnyKeyGames
/-! # The owner's game against the run with the extractor -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
open scoped ENNReal
variable {W : Ideal.World} {K X M V Y B α : Type}
namespace Scheme
variable (S : Scheme W K X M V) (L : Labeller S.F) (ω : W.Ω)

theorem simLaw_world (z : W.Z) (u : S.Simd) :
    S.simLaw L ω (.other (.inl z)) u = .pure (W.g ω z, u.1, (z :: u.2.1.1, u.2.1.2), u.2.2) := by
  simp only [simLaw, under, System.idealHost, lawWith_map, lawWith_call, side, comLaw, PMF.pure_map]
theorem simLaw_present (p : Option X × V) (u : S.Simd) :
    S.simLaw L ω (.other (.inr p)) u = .pure ((), u.1, L.present ω p u.2.1, u.2.2) := by
  simp only [simLaw, under, System.idealHost, lawWith_map, lawWith_call, side, comLaw, PMF.pure_map]
theorem query_start (z : S.Z) (t : S.Γ.State) (h : t.sim = S.Γ.start) (T : Tab S.RZ) :
    lawWith (ro S.ν) (S.Γ.query true z t) T =
      (ro S.ν z T).map fun r => ((r.1, { t with asked := ⟨z, r.1⟩ :: t.asked, log := ⟨z, r.1⟩ :: t.log }), r.2) := by
  have : S.Γ.set t.sim z = none := h ▸ S.unset z
  simp only [System.query, this, lawWith_map, lawWith_call, if_true]
theorem simLaw_hash (z : S.Z) (u : S.Simd) (h : u.1.sim = S.Γ.start) : S.simLaw L ω (.hash z) u =
    (ro S.ν z u.2.2).map fun r => (r.1, { u.1 with asked := ⟨z, r.1⟩ :: u.1.asked, log := ⟨z, r.1⟩ :: u.1.log }, u.2.1, r.2) := by
  obtain ⟨t, s, T⟩ := u
  simp only [simLaw, under, System.idealHost, lawWith_own, S.query_start z t h, PMF.map_comp]; rfl
/-- Nothing is programmed or simulated. -/
def Clean (t : S.Γ.State) : Prop := t.sim = S.Γ.start ∧ t.simulated = []
theorem watched (p : Prog S.Z S.RZ α) (t : S.Γ.State) (h : S.Clean t) (T : Tab S.RZ) :
    Lift (fun r r' => r.1 = r'.1.1 ∧ r.2 = r'.2 ∧ S.Clean r'.1.2) (lawWith (ro S.ν) p T)
      (lawWith (ro S.ν) (p.serve (S.Γ.query true) t) T) := by
  rw [lawWith_under]
  refine Lift.map_right (Lift.run (Inv := fun T (u : S.Γ.State × Tab S.RZ) => T = u.2 ∧ S.Clean u.1) (fun z T u i => ?_) p ⟨rfl, h⟩)
  rw [under, S.query_start z _ i.2.1, PMF.map_comp, ← i.1]
  conv => arg 2; rw [← PMF.map_id (ro S.ν z T)]
  exact Lift.same _ fun r _ => ⟨rfl, rfl, i.2⟩
theorem sim_pub (c : Calc W α) (u : S.Simd) : ∀ r ∈ (lawWith (S.simLaw L ω) (S.pub c.prog) u).support,
    r.1 = c.val ω ∧ r.2.1 = u.1 ∧ r.2.2.1.2 = u.2.1.2 ∧ r.2.2.2 = u.2.2 :=
  mem_calc c (h := S.simLaw L ω) (Inv := fun v : S.Simd => v.1 = u.1 ∧ v.2.1.2 = u.2.1.2 ∧ v.2.2 = u.2.2) (fun z s i r hr => by
    rw [lawWith_call, simLaw_world] at hr
    cases (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨rfl, i⟩) ⟨rfl, rfl, rfl⟩

/-- An extracted key has this public key, with a path under the ring's root, and this value. -/
def Valid (u : S.Sub) (f : K × S.T.Path × V) : Prop := (S.F f.1 none).val ω = f.2.2 ∧
  (S.T.opens ((S.T.root u.ring).val ω) f.2.1 f.2.2).val ω ∧ (S.F f.1 (some u.x)).val ω = u.v
/-- One check with the extractor. -/
def item (u : S.Sub × Y) : S.Sim _ (Pres X V) (S.Sub × S.Found) := do
  let root ← S.pub (S.T.root u.1.ring).prog
  (u.1, ·) <$> S.check ⟨root, u.1.x, u.1.m, u.1.v⟩ u.1.π

variable [Fintype Y] [Nonempty Y] (β : PMF B)
theorem real_up (c : Calc W α) (s : S.Real Y B) : ∀ r ∈ (lawWith (S.ownerLaw β L ω) (S.lift (up c.prog)) s).support,
    r.1 = c.val ω ∧ r.2.1.2.2.2 = s.1.2.2.2 ∧ r.2.2 = s.2 := by
  rw [lift, up, via_via]
  exact mem_calc c (Inv := fun v : S.Real Y B => v.1.2.2.2 = s.1.2.2.2 ∧ v.2 = s.2) (fun z s i r hr => by
    erw [via_call, lawWith_call] at hr
    cases (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨rfl, i⟩) ⟨rfl, rfl⟩
theorem real_own (p : Prog S.Z S.RZ α) (s : S.Real Y B) : lawWith (S.ownerLaw β L ω) (S.lift (own p)) s =
    (lawWith (ro S.ν) p s.2).map fun r => (r.1, s.1, r.2) := by
  rw [lift, own, via_via, lawWith_via]
  exact (lawWith_abs (s.1, ·) (fun z T => by erw [via_call, lawWith_call]; rfl) p s.2).symm

/-- Labels and the proof system's oracles agree. -/
def Agree (s : S.Real Y B) (u : S.Simd) : Prop := s.1.2.2.2 = u.2.1.2 ∧ s.2 = u.2.2 ∧ S.Clean u.1
theorem item_lift (u : S.Sub × Y) (s : S.Real Y B) (t : S.Simd) (h : S.Agree s t) :
    Lift (fun r r' => S.Agree r.2 r'.2 ∧ (t.1.failed → r'.2.1.failed) ∧ r'.1.1 = u.1 ∧ (∀ f ∈ r'.1.2.2, S.Valid ω u.1 f) ∧
        ∀ u' ∈ r.1, u' = u ∧ (r'.2.1.failed ∨ r'.1.2.2.isSome))
      (lawWith (S.ownerLaw β L ω) (S.accept u) s) (lawWith (S.simLaw L ω) (S.item u) t) := by
  simp only [accept, item, verify, check, lawWith_seq, map_bind]
  refine Lift.left fun a ha => Lift.right fun a' ha' => ?_
  obtain ⟨e1, e2, e3⟩ := S.real_up L ω β _ s a ha
  obtain ⟨e1', e0', e2', e3'⟩ := S.sim_pub L ω _ t a' ha'
  rw [lift, via_bind, lawWith_seq, PMF.bind_bind, e1, e1']
  refine Lift.left fun b hb => Lift.right fun b' hb' => ?_
  obtain ⟨f1, f2, f3⟩ := S.real_up L ω β _ _ b hb
  obtain ⟨f1', f0', f2', f3'⟩ := S.sim_pub L ω _ _ b' hb'
  obtain ⟨c', t', s', T'⟩ := b'
  dsimp only at f1' f0' f2' f3'
  have eT : b.2.2 = T' := by rw [f3, e3, f3', e3', h.2.1]
  have et : t' = t.1 := f0'.trans e0'
  have es : b.2.1.2.2.2 = s'.2 := by rw [f2, e2, f2', e2', h.1]
  have := S.real_own L ω β (S.Γ.verify (⟨(S.T.root u.1.ring).val ω, u.1.x, u.1.m, u.1.v⟩, b.1) u.1.π) b.2
  rw [lift] at this
  rw [this, f1, eT, f1', et, lawWith_call]
  simp only [simLaw, under, System.idealHost, lawWith_map, lawWith_own, PMF.map_comp, PMF.bind_map]
  refine (S.watched _ t.1 h.2.2 T').bind fun r r' ⟨i1, i2, i3⟩ => ?_
  simp only [Function.comp, if_true, lawWith_pure]
  have new : ∀ u' ∈ (if r.1 = true then some u else none), u' = u ∧ r'.1.1 = true := fun u' e => by
    simp only [Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at e
    exact ⟨e.2.symm, i1 ▸ e.1⟩
  have ns : ∀ x, ∀ y ∈ t.1.simulated, ¬ S.Γ.same y x := by simp [h.2.2.2]
  generalize S.Γ.extract r'.1.2.log _ u.1.π = w
  cases w with
  | none =>
    simp only [lawWith_pure, PMF.pure_map]
    exact Lift.pure ⟨⟨es, i2, i3⟩, .inl, rfl, by simp, fun u' e => ⟨(new u' e).1, .inl (.inr ⟨⟨(new u' e).2, ns _⟩, by simp⟩)⟩⟩
  | some w =>
    dsimp only
    generalize (if r.1 = true then some u else none) = o at new
    split_ifs with hr
    · rw [lawWith_map, PMF.map_comp]
      refine Lift.map_right (Lift.of_supports fun x hx y hy => ?_)
      cases (PMF.mem_support_pure_iff ..).1 hx
      obtain ⟨g1, g0, g2, g3⟩ := S.sim_pub L ω _ _ y hy
      refine ⟨⟨es.trans g2.symm, i2.trans g3.symm, g0 ▸ i3⟩, fun f => g0 ▸ .inl f, rfl, ?_, fun u' e => ⟨(new u' e).1, .inr rfl⟩⟩
      rintro f ⟨⟩
      have := S.sound ω _ w hr
      exact ⟨g1.symm, g1 ▸ this.1, this.2⟩
    · simp only [lawWith_pure, PMF.pure_map]
      exact Lift.pure ⟨⟨es, i2, i3⟩, .inl, rfl, by simp,
        fun u' e => ⟨(new u' e).1, .inl (.inr ⟨⟨(new u' e).2, ns _⟩, by simpa using hr⟩)⟩⟩

/-- What the two runs share at the end. -/
def Ends (r : List (S.Sub × Y) × S.Real Y B) (r' : List (S.Sub × S.Found) × S.Simd) : Prop :=
  r.2.1.2.2.2 = r'.2.2.1.2 ∧ (∀ e ∈ r'.1, ∀ f ∈ e.2.2, S.Valid ω e.1 f) ∧
    ∀ u ∈ r.1, r'.2.1.failed ∨ ∃ e ∈ r'.1, e.1 = u.1 ∧ e.2.2.isSome
theorem items_lift (l : List (S.Sub × Y)) (s : S.Real Y B) (t : S.Simd) (h : S.Agree s t) :
    Lift (fun r r' => S.Agree r.2 r'.2 ∧ (t.1.failed → r'.2.1.failed) ∧ S.Ends ω (r.1.filterMap id, r.2) r')
      (lawWith (S.ownerLaw β L ω) (forEach l S.accept) s) (lawWith (S.simLaw L ω) (forEach l S.item) t) := by
  induction l generalizing s t with
  | nil => exact Lift.pure ⟨h, id, h.1, by simp, by simp⟩
  | cons u l ih =>
    simp only [forEach_cons, lawWith_seq]
    refine (S.item_lift L ω β u s t h).bind fun a a' ⟨i1, i2, i3, i4, i5⟩ => (ih _ _ i1).bind fun b b' ⟨j1, j2, j3, j4, j5⟩ => ?_
    refine Lift.pure ⟨j1, j2 ∘ i2, j3, ?_, fun v hv => ?_⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨i3 ▸ i4, j4⟩
    · obtain ⟨o, ho, e⟩ := List.mem_filterMap.1 hv
      rcases List.mem_cons.1 ho with rfl | ho
      · obtain ⟨rfl, k⟩ := i5 v e
        exact k.imp j2 fun k => ⟨_, List.mem_cons_self, i3, k⟩
      · exact (j5 v (List.mem_filterMap.2 ⟨o, ho, e⟩)).imp_right fun ⟨e, he, k⟩ => ⟨e, List.mem_cons_of_mem _ he, k⟩

theorem owner_lift (c : Act W.Z S.Z X V) (s : S.Real Y B) (t : (X × V → Option Y) × S.Simd)
    (h : s.1.1 = t.1 ∧ s.1.2.2 = t.2.2.1 ∧ S.Agree s t.2) :
    Lift (fun r r' => r.1 = r'.1 ∧ r.2.1.1 = r'.2.1 ∧ r.2.1.2.2 = r'.2.2.2.1 ∧ S.Agree r.2 r'.2.2)
      (S.ownerLaw β L ω c s) (under (S.simLaw L ω) (S.ownerSim β) c t) := by
  obtain ⟨⟨T, ev, sn⟩, tab⟩ := s
  obtain ⟨T', γ, sn', tab'⟩ := t
  obtain ⟨rfl, rfl, -, rfl, cl⟩ := h
  cases c with
  | world z =>
    simp only [ownerLaw, under, ownerSim, pub, via_call, lawWith_map, lawWith_call, simLaw_world, PMF.pure_map]
    exact Lift.pure ⟨rfl, rfl, rfl, rfl, rfl, cl⟩
  | hash z =>
    simp only [ownerLaw, under, ownerSim, lawWith_map, lawWith_call, S.simLaw_hash L ω z (γ, sn, tab) cl.1, PMF.map_comp]
    exact Lift.same _ fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, cl⟩
  | out x v =>
    simp only [ownerLaw, under, ownerSim, further, lawWith_call_seq, simLaw_present, PMF.pure_bind, lawWith_lookup, PMF.map_comp]
    exact Lift.same _ fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, cl⟩
  | «show» pk =>
    simp only [ownerLaw, under, ownerSim, further, lawWith_map, lawWith_call, simLaw_present, PMF.pure_map]
    exact Lift.pure ⟨trivial, rfl, rfl, rfl, rfl, cl⟩
  | coin =>
    simp only [ownerLaw, under, ownerSim, lawWith_map, lawWith_sample, PMF.map_comp]
    exact Lift.same _ fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, cl⟩

theorem extract_lift (A : S.Owner Y B) : Lift (S.Ends ω) (S.ownRun β L A ω) (S.joint L (S.extracted β A) ω) := by
  have e : S.accepted A = Prog.bind A (forEach · S.announce) >>= fun l => (·.filterMap id) <$> forEach l S.accept :=
    (Law.bind_assoc ..).symm
  rw [ownRun, joint, e, extracted, lawWith_seq, lawWith_seq, lawWith_under, PMF.bind_map]
  refine (Lift.run (S.owner_lift L ω β) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).bind fun r r' ⟨i, _, _, j⟩ => ?_
  rw [lawWith_map, i]
  conv => arg 3; rw [← PMF.map_id (Function.comp _ _ r')]
  exact Lift.map ((S.items_lift L ω β r'.1 _ _ j).mono fun _ _ _ _ k => k.2.2)
end Scheme

end Vrf.Ring
