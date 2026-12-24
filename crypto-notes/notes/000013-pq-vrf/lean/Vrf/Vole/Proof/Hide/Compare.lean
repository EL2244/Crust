import Vrf.Vole.Proof.Hide.Ahead
/-! # The prover with its entries drawn ahead, against the simulator -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Function
open scoped ENNReal
section General
variable {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z)
theorem fx_sample (l : PMF α) (f : α → Prog Z V Prop) : fixed g (sample l >>= f) True = mean l fun a => fixed g (f a) True := by
  simp only [← mean_ind_true]; exact mean_bind ..
theorem fx_ite (c : Prop) (p : Prog Z V Prop) : fixed g (if c then pure True else p) True = if c then 1 else fixed g p True := by
  split
  · exact PMF.pure_apply_self _
  · rfl
theorem noDraw_record {p : Prog Z V α} (h : NoDraw p) (L) : NoDraw (Nizk.record p L) := by
  induction p generalizing L with
  | ret a => trivial
  | draw => exact h.elim
  | ask z k ih => exact fun v => ih v (h v) _
theorem extends_atop_left {A B : Tab V} (h : ∀ z, A z ≠ none → B z = none) : Extends (cover g (atop A B)) A :=
  (extends_cover g _).left h
end General
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}
theorem noDraw_rounds' (k a h l) : NoDraw ((digests R X).rounds k a h l) := by
  induction k generalizing h l with
  | zero => trivial
  | succ k ih => exact noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => ih ..
namespace Setup
variable {ζ : Ending X} {A : Setup R X ζ} (s : A.St) (w : A.W) (sent : X.Sent) (σ : X.Salt)
theorem noDraw_tapes (c) (y : S.Leaves S.Seed) (hid : Fin S.τ → S.Com) : NoDraw (allD fun z : Σ i, Idx (S.n i) =>
    if z.2 = part c z.1 then pure (hid z.1, 0, 0) else A.O.leaf σ z.1 z.2 (y z.1 z.2)) :=
  noDraw_allD fun _ => noDraw_ite trivial (noDraw_call _)
theorem noDraw_seen (c o hid) : NoDraw (seen (A := A) σ c o hid) :=
  noDraw_bind (A.Y.plain σ (Classical.arbitrary _) 0 c o).2.2 fun _ => noDraw_map _ (noDraw_map _ (noDraw_tapes ..))
theorem noDraw_front (k) : NoDraw (front s w σ k) := by
  obtain ⟨o, -⟩ := (A.opening 0).support_nonempty
  exact noDraw_bind (A.Y.plain σ _ _ 0 o).1 fun _ =>
    noDraw_bind (noDraw_allD fun _ => noDraw_call _) fun _ => noDraw_bind (noDraw_all fun _ => noDraw_call _) fun _ =>
    noDraw_bind (noDraw_all fun _ => noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ =>
    noDraw_bind (noDraw_call _) fun _ => noDraw_bind (Chain.noDraw_rounds ζ.plain_chain ..) fun _ =>
    noDraw_bind (ζ.noDraw_chi _) fun _ => noDraw_bind (ζ.noDraw_third ..) fun _ => trivial
theorem noDraw_rest (k) : NoDraw (rest s w sent σ k) := by
  obtain ⟨o, -⟩ := (A.opening 0).support_nonempty
  exact noDraw_bind (noDraw_front ..) fun r => noDraw_map _ (ζ.noDraw_search (O := A.O) ζ.noDraw_last (fun c => (A.Y.plain σ _ _ c o).2.1) _)
theorem noDraw_body (plan i c o d) : NoDraw (body s sent σ plan i c o d) := by
  refine noDraw_bind (A.Y.plain σ (Classical.arbitrary _) 0 c o).2.2 fun y => ?_
  rcases y with _ | y
  · trivial
  refine noDraw_bind (noDraw_bind (noDraw_tapes ..) fun _ => noDraw_bind (noDraw_all fun _ => noDraw_call _) fun _ =>
    noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ =>
    noDraw_bind (noDraw_call _) fun _ => noDraw_bind (Chain.noDraw_rounds ζ.plain_chain ..) fun _ =>
    noDraw_bind (ζ.noDraw_chi _) fun _ => noDraw_bind (ζ.noDraw_third ..) fun _ => trivial) fun v => noDraw_bind ?_ fun _ => trivial
  refine noDraw_bind (A.Y.plain σ (Classical.arbitrary _) 0 _ _).2.2 fun y => ?_
  rcases y with _ | y
  · trivial
  · exact noDraw_bind (noDraw_tapes ..) fun _ => trivial
variable {s w sent σ} {plan : A.F.Plan} {i : Fin X.counters} {c : S.Chal} {o : A.T.Open} {d : S.Draws} {g : Tables R X}
/-- What the simulator's result says of the tables. -/
structure Ran (g : Tables R X) (s : A.St) (sent : X.Sent) (σ : X.Salt) (plan : A.F.Plan) (i : Fin X.counters) (c : S.Chal)
    (o : A.T.Open) (d : S.Draws) (f : A.Full) : Prop where
  seeds : val g (A.T.regrow σ c o) = some f.2.2.1
  view : val g (A.O.look (said s) σ c f.2.2.1 d) = f.2.2.2
  eq : f.1 = ⟨σ, A.O.shown d f.2.2.2 sent i o, f.2.2.2.lab, f.2.2.2.h, plan⟩
  draws : f.2.1 = d
  chal : f.1.π.later.c = c
theorem ran {f} (h : val g (body s sent σ plan i c o d) = some f) : Ran g s sent σ plan i c o d f := by
  rcases e : val g (A.T.regrow σ c o) with _ | y
  · simp only [body, val_bind, e] at h; cases h
  · rw [val_body sent e] at h
    cases h
    exact ⟨e, rfl, rfl, rfl, later_c _ rfl i⟩
theorem entries_ne {f : A.Full} {γ k z} (n : f.1.note = f.2.2.2.lab) (h : entries s w f γ z ≠ none) :
    (Job.mk s w f.1 k).hid γ.1 z ∨ (Job.mk s w f.1 k).ground z := by
  rcases atop_ne h with h | h
  · rcases atop_ne h with h | h
    · exact .inl ((early_ne h).imp_right .inl)
    · obtain ⟨e, rfl⟩ := put_ne h
      exact .inl (.inr (.inr ⟨_, e, by rw [← n]; rfl⟩))
  · exact .inr (install_ne h)
theorem early_kind {u y z} (h : early s w σ c o u y z ≠ none) : ¬ z.ground ∧ ¬ z.labelled := by
  rcases early_ne h with ⟨-, rfl⟩ | e | ⟨_, rfl⟩
  · exact ⟨id, id⟩
  · obtain ⟨_, _, rfl, -⟩ := A.Y.nodes_at _ _ _ _ _ _ e; exact ⟨id, id⟩
  · exact ⟨id, id⟩
theorem Extends.three {u y t l x} {H : Tb R X} (hH : ∀ z, H z ≠ none → z.ground)
    (h : Extends g (atop (atop (early s w σ c o u y) (put (labelAt s w σ t l) x)) H)) :
    Extends g (early s w σ c o u y) ∧ Extends g (put (labelAt s w σ t l) x) := by
  have := h.left fun z e => by_contra fun n => (atop_ne e).elim (fun e => (early_kind e).1 (hH z n)) fun e => by
    obtain ⟨_, rfl⟩ := put_ne e; exact hH _ n
  refine ⟨this.left fun z e => by_contra fun n => ?_, this.right⟩
  obtain ⟨_, rfl⟩ := put_ne n; exact (early_kind e).2 trivial
theorem install_ground {h : X.D} (z) (e : A.F.install plan h z ≠ none) : z.ground := by
  obtain ⟨_, rfl | rfl⟩ := install_ne e <;> trivial
variable [ζ.Fine] (hS : S.Exact) (hR : R.Graded (S.dm + 1)) (hx : R.Holds (said s) (A.x s w)) (hf : A.F.found plan = some (i, c))
  (ho : o ∈ (A.opening c).support)
include hS hR hx hf ho
theorem Ran.rest {f γ} (r : Ran g s sent σ plan i c o d f) (h : Extends g (entries s w f γ)) :
    let k := (A.Y.top (A.x s w ∘ .inl) c o γ.1, (Ops.explain (said s) (A.x s w) c d γ.2 f.2.2.2).2.1)
    Extends g (coinsTab s w σ k) ∧ val g (rest s w sent σ k) = some f.1.π := by
  obtain ⟨m, d', y, v⟩ := f
  have := r.chal
  obtain ⟨a, b, e, e', -⟩ := r
  dsimp only at e e'
  subst e e'
  simp only [entries] at h
  rw [this] at h
  obtain ⟨h1, h2⟩ := Extends.three install_ground h
  exact ⟨(early_parts h1).1, val_rest sent hS hR hx hf ho a b h1 h2 h.right⟩
variable (φ : Option (Proof A.O) → Run X R Prop) {O : Tb R X} {L : Nizk.Log (Pt.Ans (R := R) (X := X))} {k : ℕ}
theorem pointwise {f γ L'} (r : val g (Nizk.record (body s sent σ plan i c o d) L) = (some f, L'))
    (old : ∀ z, Logged L' z → O z = none)
    (new : ∀ z, (Job.mk s w f.1 k).hid γ.1 z ∨ (Job.mk s w f.1 k).ground z → ¬ Logged L' z ∧ O z = none) :
    let D := fun z => Logged L z ∨ O z ≠ none
    let y := Ops.explain (said s) (A.x s w) c d γ.2 f.2.2.2
    (¬ ∃ z, early s w σ c o γ.1 y z ≠ none ∧ D z) ∧
    fixed (cover g (atop O (early s w σ c o γ.1 y))) (veiled s w sent σ φ D plan c o γ.1 y) True =
      fixed (cover g (atop O (entries s w f γ))) (φ (some f.1.π)) True := by
  intro D y
  have sub : L ⊆ L' := by have := val_leaves g (record_grows (body s sent σ plan i c o d) L); rwa [r] at this
  have nD (z) (h) : ¬ D z := fun e => e.elim (fun ⟨x, a, b⟩ => (new z h).1 ⟨x, sub a, b⟩) fun e => e (new z h).2
  have b0 : val g (body s sent σ plan i c o d) = some f := by rw [← val_record g _ L, r]
  have same (H : Tb R X) (hH : ∀ z, H z ≠ none → entries s w f γ z ≠ none) : Ran (cover g (atop O H)) s sent σ plan i c o d f := by
    refine ran ((val_agree _ L fun z hz => cover_none (atop_eq_none.2 ⟨old z (by rwa [r] at hz), by_contra fun n => ?_⟩)).trans b0)
    exact (new z (entries_ne (by rw [(ran b0).eq]) (hH z n))).1 (by rwa [r] at hz)
  have r0 := ran b0
  obtain ⟨m, d', y', v⟩ := f
  have hc := r0.chal
  have e := r0.eq
  have e' := r0.draws
  dsimp only at e e'
  subst e
  obtain rfl := e'.symm
  have en : entries s w (⟨σ, A.O.shown d v sent i o, v.lab, v.h, plan⟩, d, y', v) γ = atop (atop (early s w σ c o γ.1 y) (put (labelAt s w σ v.t v.lab) y.2.2))
      (A.F.install plan v.h) := by simp only [entries]; rw [hc]; rfl
  rw [en] at same
  have up1 {A B : Tb R X} {z} (h : A z ≠ none) : atop A B z ≠ none := fun e => h (atop_eq_none.1 e).1
  have up2 {A B : Tb R X} {z} (h : B z ≠ none) : atop A B z ≠ none := fun e => h (atop_eq_none.1 e).2
  have own (z) (h : atop (atop (early s w σ c o γ.1 y) (put (labelAt s w σ v.t v.lab) y.2.2)) (A.F.install plan v.h) z ≠ none) :
      ¬ D z := nD z (entries_ne rfl (en ▸ h))
  refine ⟨fun ⟨z, a, b⟩ => own z (up1 (up1 a)) b, ?_⟩
  have rA := same _ fun z h => up1 (up1 h)
  have rB := same _ fun z h => up1 h
  have rC := same _ fun z h => h
  obtain ⟨_, _, _, hv⟩ := Ops.looks (O := A.O) (cover g (atop O (early s w σ c o γ.1 y))) (said s) σ c y' d
  rw [rA.view] at hv
  have sA : val (cover g (atop O (early s w σ c o γ.1 y))) (seen σ c o fun i => (y.1 i).1) = (y', v.t) := by
    simp only [seen, val_bind, val_map, rA.seeds, Option.getD_some, Ops.opened, val_allD, val_ite, val_pure]
    exact congrArg _ hv.t.symm
  have lA : labs s w c y.1 y.2.1 (y', v.t) = v.lab := by
    rw [labs, fixes_explain hS (fun i j e => if_neg e) (fun i => by rw [hv.t]; simp) fun i => if_pos rfl, hv.lab]
  have xB := Extends.three (H := fun _ => none) (fun _ h => (h rfl).elim)
    ((atop_empty _).symm ▸ (extends_cover g (atop O (atop (early s w σ c o γ.1 y) (put (labelAt s w σ v.t v.lab) y.2.2)))).right)
  have fB := (val_front hS hR hx hf ho rB.seeds rB.view xB.1 xB.2).1
  have fC := (rC.rest hS hR hx hf ho (γ := γ) (en ▸ (extends_cover g _).right)).2
  rw [veiled, fixed_bind_val _ (noDraw_seen ..), sA, lA, fx_ite, if_neg, fixed_patch, cover_atop, atop_assoc, planned,
    fixed_bind_val _ (noDraw_front ..), fB, fx_ite, if_neg, fixed_patch, cover_atop, atop_assoc,
    fixed_bind_val _ (noDraw_rest ..), fC, en]
  · rintro ⟨z, a, b⟩; exact nD z (.inr a) b
  · rintro ⟨z, ⟨e, rfl⟩, b⟩; exact own _ (up1 (up2 (put_full (labelAt_inj ..) _ e))) b
theorem compare (T : Tb R X) (Bad : Option A.Full × Nizk.Log (Pt.Ans (R := R) (X := X)) → A.Y.Rest × S.Left → Prop)
    (hB : ∀ f L' γ, ¬ Bad (some f, L') γ → (∀ z, Logged L' z → O z = none) ∧
      ∀ z, (Job.mk s w f.1 k).hid γ.1 z ∨ (Job.mk s w f.1 k).ground z → ¬ Logged L' z ∧ O z = none) :
    let D := fun z => Logged L z ∨ O z ≠ none
    mean (unif A.Y.Rest) (fun u => mean (unif S.Unseen) fun v => if ∃ z, early s w σ c o u v z ≠ none ∧ D z then 1 else
      sc Pt.law (veiled s w sent σ φ D plan c o u v) (atop (atop T O) (early s w σ c o u v))) ≤
    mean (unif S.Draws) fun d => mean (lawWith (ro Pt.law) (Nizk.record (body s sent σ plan i c o d) L) T) fun r =>
      mean (unif _) fun γ => if Bad r.1 γ then 1 else
        sc Pt.law (φ (r.1.1.map (·.1.π))) (atop r.2 (atop O (r.1.1.elim (fun _ => none) (entries s w · γ)))) := by
  intro D
  simp only [atop_assoc T, ← sc_patch, ← sc_ite, ← sc_sample, ← sc_bind]
  refine le_of_le_of_eq (sc_steady (V := Pt.Ans (R := R) (X := X)) Pt.law (q := sample (unif S.Draws) >>= fun d =>
    Nizk.record (body s sent σ plan i c o d) L >>= fun r => sample (unif (A.Y.Rest × S.Left)) >>= fun γ =>
      if Bad r γ then pure True else (φ (r.1.map (·.1.π))).via (patch (atop O (r.1.elim (fun _ => none) (entries s w · γ)))))
    fun g _ => ?_) (by rw [sc_sample]; simp only [sc_bind _ (Nizk.record _ _)])
  simp only [fx_sample, fixed_bind_val _ (noDraw_record (noDraw_body ..) _), fx_ite, fixed_patch]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (val_leaves g (A.Y.regrows σ c (found_ok hf).2 o ho))
  simp only [mean_explain A.O g (said s) (A.x s w) σ c y hS, mean_unif_prod (α := A.Y.Rest) (β := S.Left)]
  rw [mean_comm]
  refine mean_mono _ fun d _ => mean_mono _ fun u _ => mean_mono _ fun l _ => ?_
  have e := (val_record g (body s sent σ plan i c o d) L).trans (val_body sent hy)
  rcases h : val g (Nizk.record (body s sent σ plan i c o d) L) with ⟨_, L'⟩
  rw [h] at e
  cases e
  by_cases n : Bad (some (⟨σ, A.O.shown d (val g (A.O.look (said s) σ c y d)) sent i o, (val g (A.O.look (said s) σ c y d)).lab,
    (val g (A.O.look (said s) σ c y d)).h, plan⟩, d, y, val g (A.O.look (said s) σ c y d)), L') (u, l)
  · rw [if_pos n]
    split
    · rfl
    · exact PMF.coe_le_one ..
  · rw [if_neg n]
    obtain ⟨a, b⟩ := pointwise hS hR hx hf ho φ (γ := (u, l)) h (hB _ _ _ n).1 (hB _ _ _ n).2
    exact (if_neg a).trans_le b.le
end Setup
end Vrf.Vole
