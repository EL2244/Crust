import Vrf.Transparency.Quantum.Statement.Join
import Vrf.Nizk.Proof.Sum
import Vrf.Math.Tables
/-! The hybrid over shapes. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Function
variable {S W I G α : Type} {rel : S → W → Prop} {RG : G → Type} (A : I → Piece rel) (T : Testers A) (at' : S → Σ i, (A i).St)
  (wit : S → Option W) (i : I) (J : Finset I)
namespace Shapes
theorem telescope {O : Type} [LinearOrder O] (f : Finset O → ℝ) (s : Finset O) :
    |f ∅ - f s| ≤ ∑ o ∈ s, |f {j ∈ s | j < o} - f (insert o {j ∈ s | j < o})| := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    have n : a ∉ s := fun m => (h a m).false
    have e : {j ∈ insert a s | j < a} = s := by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨x, y⟩ => x.resolve_left y.ne, fun x => ⟨.inr x, h j x⟩⟩
    have e' : ∀ o ∈ s, {j ∈ insert a s | j < o} = {j ∈ s | j < o} := fun o m => by
      rw [Finset.filter_insert, if_neg (h o m).not_gt]
    rw [Finset.sum_insert n, e, Finset.sum_congr rfl fun o m => by rw [e' o m]]
    linarith [abs_sub_le (f ∅) (f s) (f (insert a s))]
/-- The shapes in `J` are simulated, and the others are real. -/
def mixed : (c : Ask G (Σ i, (A i).Z) S Unit) → (T.pi A at').σ × List S →
    World RG (Hash A) (c.Reply RG (Hash A) (Σ i, (A i).P) × (T.pi A at').σ × List S)
  | .other g, u => (·, u) <$> call (Sum.inl g)
  | .hash z, u => (·, u) <$> own (if z.1 ∈ J then
      (T.pi A at').answer u.1 (((T.pi A at').guess u.1 z).any fun x => x.1 ∈ u.2 ∧ wit x.1 = some x.2) z else call z)
  | .prove s _, u => (wit s).elim (pure (none, u)) fun w =>
      if (at' s).1 ∈ J then (fun r => (r.1, r.2, s :: u.2)) <$> own ((T.pi A at').simulate s u.1) else
      (fun π => (π.map (Sigma.mk _), u.1, s :: u.2)) <$> own ((part _ _).up ((A _).Γ.prove (at' s).2 ((A _).turn (at' s).2 w)))
abbrev down : (c : _ ⊕ (A i).Z) → World RG (Hash A) (Two (Rest A i RG) (A i).V c) := (part (fun i => (A i).V) i).down
theorem call_self (z : (A i).Z) : through (RG := RG) A i (call ⟨i, z⟩) = call (Ask.hash z) :=
  (via_call ..).trans (((part (fun i => (A i).V) i).hash_e ..).trans (id_map _))
def far {j} (h : j ≠ i) (z : (A j).Z) : Asker (Rest A i RG) (A i).V (A i).St Unit (A i).P ((A j).V z) :=
  call (R := Ask.Reply (Rest A i RG) (A i).V (A i).P) (Ask.other (Sum.inr (other (V := fun i => (A i).V) h z)))
theorem call_ne {j} (h : j ≠ i) (z : (A j).Z) : through (RG := RG) A i (call ⟨j, z⟩) = far A i h z :=
  (via_call ..).trans ((part (fun i => (A i).V) i).hash_rest _ _ (other h z))
theorem up_eq (p : Prog _ (A i).V α) : (part (fun i => (A i).V) i).up p = p.via fun z => call (R := Hash A) ⟨i, z⟩ :=
  congrArg p.via (funext fun _ => id_map _)
theorem up_ne {j} (h : j ≠ i) (p : Prog _ (A j).V α) : through (RG := RG) A i ((part (fun i => (A i).V) j).up p) =
    p.via (far A i h) := by
  rw [up_eq, through, via_via]; exact congrArg p.via (funext fun z => call_ne A i h z)
theorem through_map {β} (f : α → β) (p) : through (RG := RG) A i (f <$> p) = f <$> through A i p := via_map ..
theorem through_real (p : Prog _ (Hash A) α) (v) : ((through A i p).via (proving (A i).Γ v)).via (down (RG := RG) A i) = own p := by
  rw [through, via_via, via_via, own]
  refine congrArg p.via (funext fun ⟨j, z⟩ => ?_)
  by_cases h : j = i
  · subst h
    have := call_self (RG := RG) A j z
    rw [through, via_call] at this; rw [this]; exact id_map (call (R := Two RG (Hash A)) (Sum.inr ⟨j, z⟩))
  · have := call_ne (RG := RG) A i h z
    rw [through, via_call] at this; rw [this]; rfl
theorem through_away {j} (h : j ≠ i) (p : Prog _ (A j).V α) (v u) :
    ((through A i ((part (fun i => (A i).V) j).up p)).serve ((T i).host v) u).via (down (RG := RG) A i) =
      (·, u) <$> own ((part (fun i => (A i).V) j).up p) := by
  rw [up_ne A i h, serve_via, via_serve, up_eq, own, via_via, ← serve_still]; rfl
theorem answer_up {j} (z : (A j).Z) (u b) : (T.pi A at').answer u b ⟨j, z⟩ = (part (fun i => (A i).V) j).up ((T j).answer (u j) b z) := by
  rw [up_eq]
  show ((T j).set (u j) b z).elim _ _ = Prog.via _ (((T j).set (u j) b z).elim _ _)
  cases (T j).set (u j) b z <;> rfl
variable (hat : ∀ s, (A _).claim (at' s).2 = s)
include hat
theorem witAt_at {s t} (e : at' s = ⟨i, t⟩) : witAt A at' wit i t = (wit s).map ((A i).turn t) := by
  have := hat s
  rw [e] at this
  rw [witAt, show (A i).claim t = s from this, if_pos e]
theorem real_eq (B : Asker RG (Hash A) S Unit (Σ i, (A i).P) α) (n : i ∉ J) :
    ((against A T at' wit i J B).via (proving (A i).Γ (witAt A at' wit i))).via (down A i) =
      Prod.fst <$> B.serve (mixed A T at' wit J) ((T.pi A at').start, []) := by
  rw [against, via_map, via_map, via_serve, via_serve]
  refine congrArg (fun h => Prod.fst <$> B.serve h _) (funext₂ fun c u => ?_)
  rcases c with g | z | s
  · rfl
  · simp only [asks, mixed, via_map, through_real]
  simp only [asks, mixed]
  cases hw : wit s with
  | none => rfl
  | some w =>
  simp only [Option.elim_some]
  cases e : pick i (at' s) with
  | some t =>
    have e := pick_eq.1 e
    simp only [via_map, via_call, proving, witAt_at A at' wit i hat e, hw, Option.map_some, Option.elim_some, Into.own_down]
    rw [if_neg (by rwa [e])]
    generalize at' s = x at e; subst e; rfl
  | none => dsimp only; split <;> simp only [via_map, through_real]
theorem ideal_eq (B : Asker RG (Hash A) S Unit (Σ i, (A i).P) α) (n : i ∉ J) (J' : Finset I) (hJ : ∀ j, j ∈ J' ↔ j = i ∨ j ∈ J) :
    (Prod.fst <$> (against A T at' wit i J B).serve ((T i).host (witAt A at' wit i)) ((T i).start, [])).via (down A i) =
      Prod.fst <$> B.serve (mixed A T at' wit J') ((T.pi A at').start, []) := by
  let abs (u : (T.pi A at').σ × List S) : ((T.pi A at').σ × List S) × (T i).σ × List (A i).St :=
    ((update u.1 i (T i).start, u.2), u.1 i, u.2.filterMap fun s => pick i (at' s))
  rw [against, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map, via_map, via_serve]
  have := serve_abs abs (h := mixed (RG := RG) A T at' wit J') (h' := fun x u => Prog.via (down A i)
    ((fun r => (r.1.1, r.1.2, r.2)) <$> (asks A T at' wit i J x u.1).serve ((T i).host (witAt A at' wit i)) u.2)) (fun c u => ?_) B
    ((T.pi A at').start, [])
  · rw [show abs _ = (((T.pi A at').start, []), (T i).start, []) from Prod.ext (Prod.ext (update_eq_self ..) rfl) rfl] at this
    rw [← this, Functor.map_map]
  rcases c with g | ⟨j, z⟩ | s
  · rfl
  · simp only [asks, mixed, serve_map, via_map, Functor.map_map]
    by_cases h : j = i
    · subst h
      rw [if_pos ((hJ _).2 (.inl rfl)), if_neg n, call_self, serve_call, answer_up]
      simp only [Tester.host, via_map, Into.own_down, Functor.map_map]
      congr 4
      show ((T j).guess (u.1 j) z >>= _).any _ = ((T j).guess (u.1 j) z).any _
      rcases (T j).guess (u.1 j) z with _ | ⟨t, w⟩
      · rfl
      by_cases e : at' ((A j).claim t) = ⟨j, t⟩
      · have : t ∈ (u.2.filterMap fun s => pick j (at' s)) ↔ (A j).claim t ∈ u.2 := by
          refine ⟨fun m => ?_, fun m => List.mem_filterMap.2 ⟨_, m, pick_eq.2 e⟩⟩
          obtain ⟨s, m, k⟩ := List.mem_filterMap.1 m
          have := hat s
          rw [pick_eq.1 k] at this
          exact (show (A j).claim t = s from this) ▸ m
        simp only [Option.bind_eq_bind, Option.bind_some, e, if_true, Option.any_some, abs, this, witAt]
        refine decide_eq_decide.2 (and_congr_right fun _ => ?_)
        cases wit ((A j).claim t) with
        | none => simp
        | some v => simp [Equiv.eq_symm_apply]
      · simp [e, witAt]
    · have e : (⟨j, z⟩ : Σ i, (A i).Z).1 ∈ J' ↔ j ∈ J := by simp [h, hJ]
      have c : (call ⟨j, z⟩ : Prog _ (Hash A) _) = (part (fun i => (A i).V) j).up (call z) := by rw [up_eq, via_call]
      simp only [e, answer_up, c, ← apply_ite (part (fun i => (A i).V) j).up, through_away A T i h, Functor.map_map]
      simp only [abs, Testers.pi, update_of_ne h]
  simp only [asks, mixed]
  cases hw : wit s with
  | none => rfl
  | some w =>
  simp only [Option.elim_some]
  cases e : pick i (at' s) with
  | some t =>
    have e' := pick_eq.1 e
    rw [if_pos (by rw [e']; exact (hJ _).2 (.inl rfl))]
    simp only [serve_map, serve_call, Tester.host, witAt_at A at' wit i hat e', hw, Option.map_some, Option.isSome_some, if_true,
      via_map, Into.own_down, Functor.map_map, abs, List.filterMap_cons, e, Testers.pi, own, via_map]
    generalize at' s = x at e'; subst e'
    simp only [update_idem, update_self]
    exact congrArg _ (Into.own_down ..).symm
  | none =>
    have h : (at' s).1 ≠ i := fun k => by rw [pick, dif_pos k] at e; cases e
    have m : (at' s).1 ∈ J' ↔ (at' s).1 ∈ J := by simp [h, hJ]
    simp only [m]
    split
    · simp only [Testers.pi, through_map, serve_map, via_map, through_away A T i h, Functor.map_map, abs, update_of_ne h,
        List.filterMap_cons, e, update_of_ne h.symm, update_comm h, own_map]
    · simp only [serve_map, via_map, through_away A T i h, Functor.map_map, abs, List.filterMap_cons, e]
omit hat
theorem pr_down (E : Env G RG) (p : World (Rest A i RG) (A i).V Prop) :
    (beside E (.random fun z : Σ i, (A i).Z => (A z.1).law z.2)).Pr (p.via (down A i)) = (around A i E).Pr p := by
  have := (part (fun i => (A i).V) i).pr_down E (ν := (A i).law) (ν' := fun z : Σ i, (A i).Z => (A z.1).law z.2) (fun _ => PMF.map_id _) p
  simp only [Env.Pr, Math.law_beside, rom_law] at this ⊢
  exact this
theorem mixed_all [Fintype I] : mixed (RG := RG) A T at' wit Finset.univ = (T.pi A at').host wit := funext₂ fun c u => by
  rcases c with g | z | s
  · rfl
  · simp only [mixed, Tester.host, Finset.mem_univ, if_true]
  · simp only [mixed, Tester.host, Finset.mem_univ, if_true]; cases wit s <;> rfl
theorem mixed_none (B : Asker RG _ S Unit _ α) (u) : Prod.fst <$> B.serve (mixed (orIdle A) T.orIdle (place A) wit ∅) u =
    B.via (proving (joined A) wit) := by
  refine serve_fst (Inv := fun _ => True) (fun _ _ _ => Hop.leaves_true _) (fun c u _ => ?_) B trivial
  rcases c with g | z | s
  · exact (Functor.map_map ..).trans (id_map _)
  · exact (Functor.map_map ..).trans (id_map _)
  · simp only [mixed, proving, Finset.notMem_empty, if_false]
    cases wit s with
    | none => rfl
    | some w =>
      refine (Functor.map_map ..).trans ?_
      simp only [joined, System.comap, System.pi, toParts, pick_self, Option.elim_some, own_map]; rfl
theorem mixed_idle (J J' : Finset (Option I)) (h : ∀ j, some j ∈ J ↔ some j ∈ J') : mixed (RG := RG) (orIdle A) T.orIdle (place A) wit J =
    mixed (orIdle A) T.orIdle (place A) wit J' := funext₂ fun c u => by
  rcases c with g | ⟨_ | j, z⟩ | s
  · rfl
  · exact z.elim
  · simp only [mixed]; congr 2; split <;> split <;> first | rfl | simp_all
  · simp only [mixed, Testers.pi]
    cases wit s with
    | none => rfl
    | some w =>
    generalize place A s = x
    obtain ⟨_ | j, t⟩ := x
    · have : @update _ _ (fun _ _ => propDecidable _) u.1 none () = u.1 := @update_eq_self _ _ (fun _ _ => propDecidable _) ..
      have := congrArg (fun v => (pure (none, v, s :: u.2) : World RG (Hash (orIdle A)) (Option (Σ i, (orIdle A i).P) × _ × List S))) this
      simp only [Option.elim_some]
      split <;> split
      exacts [rfl, this, this.symm, rfl]
    · simp only [h]
/-- A false claim of the shape `i` is accepted. -/
def lie (i : I) (x : S × Σ o, (orIdle A o).P) : World RG (Hash (orIdle A)) Prop :=
  ((pick (some i) (place A x.1)).bind fun t => (pick (some i) x.2).map (t, ·)).elim (pure False) fun y => do
    let ok ← own ((part (fun i => (orIdle A i).V) (some i)).up ((A i).Γ.verify y.1 y.2))
    pure (ok = true ∧ ¬ ∃ w, (A i).r y.1 w)
theorem lie_le (E : Env G RG) (B d) : (beside E (.random (joinedLaw A))).Pr (B >>= lie A i) ≤
    (A i).Γ.sound (around (orIdle A) (some i) E) (claimant (orIdle A) (place A) (some i) d B) := by
  refine le_trans (Prog.Below.pr (.right _ fun x => ?_) _) ((congrArg _ ((via_bind ..).trans
    ((congrArg₂ _ (Into.world_down ..) rfl).trans (bind_map_left ..)))).symm.trans (pr_down (orIdle A) (some i) E _)).le
  unfold lie
  cases (pick (some i) (place A x.1)).bind fun t => (pick (some i) x.2).map (t, ·) with
  | none => exact below_of_not (p := pure False) id _
  | some y =>
    refine .of_same (.of_eq (Eq.symm ((via_bind ..).trans ?_)))
    exact congrArg₂ _ (Into.own_down ..) rfl
theorem lie_empty (E : Env _ _) (B : World RG _ _) (h : IsEmpty ((A i).St × (A i).P)) : E.Pr (B >>= lie A i) = 0 :=
  pr_zero _ (Hop.leaves_bind (Hop.leaves_true _) fun x _ => by
    unfold lie
    cases (pick (some i) (place A x.1)).bind fun t => (pick (some i) x.2).map (t, ·) with
    | none => exact id
    | some y => exact h.elim y)
theorem sound_le [Fintype I] (E : Env _ _) (B : World RG _ _) : (joined A).sound E B ≤ ∑ i, E.Pr (B >>= lie A i) := by
  cases isEmpty_or_nonempty I with
  | inl _ =>
    refine (pr_zero _ (Hop.leaves_bind (Hop.leaves_true _) fun x _ => ?_)).le.trans (by simp)
    obtain ⟨s, _ | j, π⟩ := x
    exacts [π.elim, (isEmptyElim j : False).elim]
  | inr ne =>
  refine pr_bind_le_sum _ B fun ⟨s, o, π⟩ => ?_
  rcases o with _ | j
  · exact π.elim
  refine ⟨j, ?_⟩
  show (own ((System.pi fun o => (orIdle A o).Γ).verify (place A s) ⟨some j, π⟩) >>= _).Below _
  have c := claim_place A s
  unfold lie
  generalize place A s = x at c
  obtain ⟨o, t⟩ := x
  by_cases h : some j = o
  · subst h
    simp only [System.pi, pick_self, Option.elim_some, Option.bind_some, Option.map_some]
    refine .right _ fun ok => .pure fun k => ⟨k.1, fun ⟨w, r⟩ => k.2 ⟨((A j).turn t).symm w, ?_⟩⟩
    exact c ▸ ((A j).iff t _).1 (by rwa [Equiv.apply_symm_apply])
  · refine below_of_not ?_ _
    simp only [System.pi, pick_ne h, Option.elim_none]
    exact fun k => nomatch k.1
end Shapes
open Shapes in
theorem joinAdds : JoinAdds := fun S W I G _ _ rel RG A T E => by
  refine ⟨fun wit B => ?_, fun B d => ?_⟩
  · let f (J : Finset (Option I)) := (beside E (.random (joinedLaw A))).Pr
      (Prod.fst <$> B.serve (mixed (orIdle A) T.orIdle (place A) wit J) ((joinedTester A T).start, []))
    have := telescope f Finset.univ
    have z (J J') (h : ∀ j, some j ∈ J ↔ some j ∈ J') : |f J - f J'| = 0 := by simp only [f, mixed_idle A T wit J J' h, sub_self, abs_zero]
    replace this := this.trans_eq ((Fintype.sum_option _).trans ((congrArg₂ (· + ·) (z _ _ (by simp)) rfl).trans (zero_add _)))
    simp only [f, mixed_all, mixed_none] at this
    refine this.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    have n : some i ∉ ({j | j < some i} : Finset (Option I)) := by simp
    have a := real_eq (orIdle A) T.orIdle (place A) wit (some i) _ (claim_place A) B n
    have b := ideal_eq (orIdle A) T.orIdle (place A) wit (some i) _ (claim_place A) B n _ fun _ => @Finset.mem_insert _ LinearOrder.toDecidableEq _ _ _
    exact congrArg₂ (fun x y => |x - y|) ((congrArg _ a.symm).trans (pr_down (orIdle A) (some i) E _))
      ((congrArg _ b.symm).trans (pr_down (orIdle A) (some i) E _))
  · exact (sound_le A _ B).trans (Finset.sum_le_sum fun i _ => lie_le A i E B _)
end Vrf.Transparency.Post
