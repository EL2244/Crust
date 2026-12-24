import Vrf.Transparency.Proof.Bytes.Hide.Veil
/-! # The same, on fixed tables -/
noncomputable section
namespace Vrf.Transparency.Bytes.Veil
open Classical Common Vrf.Vole Vrf.Vole.Gadget Vrf.Vole.Shape Vrf.Vole.Sound Function
open scoped ENNReal
variable {cap : ℕ} {S : Shape} {R : Rel S.K S.Wit S.Pad} {O : Ops R Pt (Ans cap)} {F : Faker O} {s : R.St} (Y : Veil O F s)
  (a : R.Say) (w : Bits S.Wit) (sent : O.Sent) (σ : O.Salt)
include Y in
theorem noDraw_seen (c o hid) : NoDraw (seen O σ c o hid) :=
  noDraw_bind (Y.fair.regrow ..).1 fun _ => noDraw_map _ (noDraw_map _ (Y.fair.tapes ..).1)
include Y in
theorem noDraw_front (k) : NoDraw (front s a w σ k) := by
  have H := Y.fair
  obtain ⟨m0, tell⟩ := a
  exact ((H.grow ..).bind fun _ => (Brief.allD fun _ => H.leaf ..).bind fun _ => (Brief.all fun _ => H.hash ..).bind fun _ =>
      (Brief.all fun _ => H.hash ..).bind fun _ => (H.first ..).bind fun _ => (H.one _).bind fun _ =>
      (H.second ..).bind fun _ => (H.rounds ..).bind fun _ => (H.chi _).bind fun _ => (H.third ..).bind fun _ => .pure _ 0).1
theorem noDraw_rest (k) : NoDraw (Y.rest a w sent σ k) := noDraw_bind (Y.noDraw_front ..) fun _ =>
  noDraw_map _ (Y.find_plain ..)
include Y in
theorem noDraw_body (plan : F.Plan) (i c o d) : NoDraw (body s a sent σ plan i c o d) := by
  have H := Y.fair
  refine noDraw_bind (H.regrow ..).1 fun y => ?_
  rcases y with _ | y
  · trivial
  exact noDraw_bind ((H.tapes ..).bind fun _ => (Brief.all fun _ => H.hash ..).bind fun _ => (H.first ..).bind fun _ => (H.one _).bind fun _ =>
    (H.second ..).bind fun _ => (H.rounds ..).bind fun _ => (H.chi _).bind fun _ => (H.third ..).bind fun _ => .pure _ 0).1
    fun v => noDraw_bind (Y.note_plain ..) fun _ => trivial
variable {Y a w sent σ} {plan : F.Plan} {i : Fin O.C.counters} {c : S.Chal} {o : O.T.Open} {d : S.Draws} {g : Full cap}
theorem entries_ne {f : Whole O F} {γ z} (n : Y.note f.1.note = f.2.2.2.lab) (h : Y.entries a w f γ z ≠ none) :
    Y.hid w f.1 γ.1 z ∨ Y.spot f.1.h z := by
  rcases atop_ne h with h | h
  · rcases atop_ne h with h | h
    · exact .inl ((early_ne h).imp_right .inl)
    · obtain ⟨e, rfl⟩ := Vole.put_ne h
      exact .inl (.inr (.inr ⟨e, by rw [n]⟩))
  · exact .inr (Y.install_ne _ _ _ h)
variable (hS : S.Exact) (hR : R.Graded (S.dm + 1)) (hx : R.Holds (s, a) w) (hf : F.found plan = some (i, c)) (ho : o ∈ (F.opening c).support)
include hS hR hx hf ho
variable (φ : Option (Proof O) → Run cap Prop) {H : Tb cap} {L : Nizk.Log (Ans cap)}
theorem pointwise {f γ L'} (r : val g (Nizk.record (body s a sent σ plan i c o d) L) = (some f, L'))
    (old : ∀ z, Logged L' z → H z = none) (new : ∀ z, Y.hid w f.1 γ.1 z ∨ Y.spot f.1.h z → ¬ Logged L' z ∧ H z = none) :
    let D := fun z => Logged L z ∨ H z ≠ none
    let y := unseen s a w c d f.2.2.2
    (¬ ∃ z, Y.early' σ c o γ y.1 z ≠ none ∧ D z) ∧
    fixed (cover g (atop H (Y.early' σ c o γ y.1))) (Y.veiled a w sent σ φ D plan c o γ y) True =
      fixed (cover g (atop H (Y.entries a w f γ))) (φ (some f.1.π)) True := by
  intro D y
  have sub : L ⊆ L' := by have := val_leaves g (record_grows (body s a sent σ plan i c o d) L); rwa [r] at this
  have nD (z) (h) : ¬ D z := fun e => e.elim (fun ⟨x, a, b⟩ => (new z h).1 ⟨x, sub a, b⟩) fun e => e (new z h).2
  have b0 : val g (body s a sent σ plan i c o d) = some f := by rw [← val_record g _ L, r]
  have r0 := Y.ran b0
  have same (H' : Tb cap) (hH : ∀ z, H' z ≠ none → Y.entries a w f γ z ≠ none) : Ran Y (cover g (atop H H')) a sent σ plan i c o d f := by
    refine Y.ran ((val_agree _ L fun z hz => cover_none (atop_eq_none.2 ⟨old z (by rwa [r] at hz), by_contra fun n => ?_⟩)).trans b0)
    exact (new z (entries_ne r0.note (hH z n))).1 (by rwa [r] at hz)
  obtain ⟨⟨σ', π, n, h', p'⟩, d', y', v⟩ := f
  have hc := r0.chal
  have hn := r0.note
  have e := r0.eq
  have e' := r0.draws
  dsimp only at e e' hn
  cases e
  obtain rfl := e'.symm
  have en : Y.entries a w (⟨σ, O.shown d v sent i o, n, v.h, plan⟩, d, y', v) γ =
      atop (atop (Y.early' σ c o γ y.1) (Y.marks w σ v.lab y.2.2 γ.2.2)) (F.install plan v.h) := by simp only [entries]; rw [hc]; rfl
  rw [en] at same
  have up1 {A B : Tb cap} {z} (h : A z ≠ none) : atop A B z ≠ none := fun e => h (atop_eq_none.1 e).1
  have up2 {A B : Tb cap} {z} (h : B z ≠ none) : atop A B z ≠ none := fun e => h (atop_eq_none.1 e).2
  have own (z) (h : atop (atop (Y.early' σ c o γ y.1) (Y.marks w σ v.lab y.2.2 γ.2.2)) (F.install plan v.h) z ≠ none) :
      ¬ D z := nD z (entries_ne hn (en ▸ h))
  refine ⟨fun ⟨z, a, b⟩ => own z (up1 (up1 a)) b, ?_⟩
  have rA := same _ fun z h => up1 (up1 h)
  have rB := same _ fun z h => up1 h
  have rC := same _ fun z h => h
  obtain ⟨_, _, _, hv⟩ := Ops.looks (O := O) (cover g (atop H (Y.early' σ c o γ y.1))) (s, a) σ c y' d
  rw [rA.view] at hv
  have sA : val (cover g (atop H (Y.early' σ c o γ y.1))) (seen O σ c o fun i => (y.1 i).1) = (y', v.t) := by
    simp only [seen, val_bind, val_map, rA.seeds, Option.getD_some, Ops.opened, val_allD, val_ite, val_pure]
    exact congrArg _ hv.t.symm
  have lA : labs w c y.1 y.2.1 (y', v.t) = v.lab := by
    simp only [y, unseen]
    rw [labs, fixes_explain hS (fun i j e => if_neg e) (fun i => by rw [hv.t]; simp) fun i => if_pos rfl, hv.lab]
  have xB := three (H := fun _ => none) (fun _ h => (h rfl).elim)
    ((atop_empty _).symm ▸ (extends_cover g (atop H (atop (Y.early' σ c o γ y.1) (Y.marks w σ v.lab y.2.2 γ.2.2)))).right)
  have fB := (val_front hS hR hx hf ho rB.seeds rB.view xB.1 xB.2).1.1
  have xC := (extends_cover g (atop H (atop (atop (Y.early' σ c o γ y.1) (Y.marks w σ v.lab y.2.2 γ.2.2)) (F.install plan v.h)))).right
  have fC := val_rest (sent := sent) hS hR hx hf ho rC.seeds rC.view (three (fun _ => Y.install_sort) xC).1 (three (fun _ => Y.install_sort) xC).2 xC.right
  rw [veiled, fixed_bind_val _ (Y.noDraw_seen ..), sA, lA, fx_ite, if_neg, fixed_patch, cover_atop, atop_assoc, planned,
    fixed_bind_val _ (Y.noDraw_front ..), fB, fx_ite, if_neg, fixed_patch, cover_atop, atop_assoc,
    fixed_bind_val _ (Y.noDraw_rest ..), fC, en]
  · rintro ⟨z, a, b⟩; exact nD z (.inr a) b
  · rintro ⟨z, ⟨e, rfl⟩, b⟩; exact own _ (up1 (up2 (put_full (Y.label_inj σ _) _ e))) b
theorem compare (T : Tb cap) (Bad : Option (Whole O F) × Nizk.Log (Ans cap) → Coin cap S → Prop)
    (hB : ∀ f L' γ, ¬ Bad (some f, L') γ → (∀ z, Logged L' z → H z = none) ∧
      ∀ z, Y.hid w f.1 γ.1 z ∨ Y.spot f.1.h z → ¬ Logged L' z ∧ H z = none) :
    let D := fun z => Logged L z ∨ H z ≠ none
    mean (unif (Coin cap S)) (fun γ => mean (unif S.Unseen) fun v => if ∃ z, Y.early' σ c o γ v.1 z ≠ none ∧ D z then 1 else
      sc (law cap) (Y.veiled a w sent σ φ D plan c o γ v) (atop (atop T H) (Y.early' σ c o γ v.1))) ≤
    mean (unif S.Draws) fun d => mean (lawWith (ro (law cap)) (Nizk.record (body s a sent σ plan i c o d) L) T) fun r =>
      mean (unif _) fun γ => if Bad r.1 γ then 1 else
        sc (law cap) (φ (r.1.1.map (·.1.π))) (atop r.2 (atop H (r.1.1.elim (fun _ => none) (Y.entries a w · γ)))) := by
  intro D
  simp only [atop_assoc T, ← sc_patch, ← sc_ite, ← sc_sample, ← sc_bind]
  refine le_of_le_of_eq (sc_steady (V := Ans cap) (law cap) (q := sample (unif S.Draws) >>= fun d =>
    Nizk.record (body s a sent σ plan i c o d) L >>= fun r => sample (unif (Coin cap S)) >>= fun γ =>
      if Bad r γ then pure True else (φ (r.1.map (·.1.π))).via (patch (atop H (r.1.elim (fun _ => none) (Y.entries a w · γ)))))
    fun g _ => ?_) (by rw [sc_sample]; simp only [sc_bind _ (Nizk.record _ _)])
  simp only [fx_sample, fixed_bind_val _ (noDraw_record (Y.noDraw_body ..) _), fx_ite, fixed_patch]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (val_leaves g (Y.regrows σ c (Y.found_ok _ _ _ hf).2 o ho))
  have one (l : S.Left) : l = Classical.arbitrary _ := Y.left.elim ..
  simp only [mean_explain O g (s, a) w σ c y hS]
  rw [mean_comm]
  refine mean_mono _ fun d _ => mean_mono _ fun γ _ => mean_le _ fun l _ => ?_
  rw [one l]
  have e := (val_record g (body s a sent σ plan i c o d) L).trans (val_body hy)
  rcases h : val g (Nizk.record (body s a sent σ plan i c o d) L) with ⟨_, L'⟩
  rw [h] at e
  cases e
  split
  · next n => exact (if_neg fun b => (pointwise hS hR hx hf ho φ (γ := γ) h (hB _ _ _ b).1 (hB _ _ _ b).2).1 n :
      (if ¬ _ then _ else (1 : ℝ≥0∞)) = 1).ge.trans_eq (ite_not ..)
  split
  · exact PMF.coe_le_one ..
  · next n => exact (pointwise hS hR hx hf ho φ (γ := γ) h (hB _ _ _ n).1 (hB _ _ _ n).2).2.le
omit hf ho in
/-- One request: the prover on the tables T with the entries H, against the simulator on T. -/
theorem one_step (T : Tb cap) (cover : ∀ z, T z ≠ none → Logged L z) (Bad : Option (Whole O F) × Nizk.Log (Ans cap) → Coin cap S → Prop)
    (h0 : ∀ γ, Bad (none, L) γ) (hB : ∀ f L' γ, ¬ Bad (some f, L') γ → (∀ z, Logged L' z → H z = none) ∧
      ∀ z, Y.hid w f.1 γ.1 z ∨ Y.spot f.1.h z → ¬ Logged L' z ∧ H z = none) :
    mean (unif (Word 128)) (fun ρ => mean (unif (S.Mask → Bits S.Spare)) fun k =>
      sc (law cap) (Y.root σ ρ >>= fun t => Y.rest a w sent σ (t, k) >>= φ) (atop T H)) ≤
    mean (lawWith (ro (law cap)) (Nizk.record (tail F s a sent σ) L) T) fun r => mean (unif _) fun γ => if Bad r.1 γ then 1 else
      sc (law cap) (φ (r.1.1.map (·.1.π))) (atop r.2 (atop H (r.1.1.elim (fun _ => none) (Y.entries a w · γ)))) := by
  refine (Y.ahead a w sent σ φ (fun z => Logged L z ∨ H z ≠ none) fun z e => (atop_ne e).imp_left (cover z)).trans ?_
  have step {α : Type} (μ : PMF α) (f : α → Run cap (Option (Whole O F))) (ψ) : mean (lawWith (ro (law cap)) (Nizk.record (sample μ >>= f) L) T) ψ =
      mean μ fun x => mean (lawWith (ro (law cap)) (Nizk.record (f x) L) T) ψ := mean_bind ..
  rw [tail, step]
  refine mean_mono _ fun plan _ => ?_
  rcases hf : F.found plan with _ | ⟨i, c⟩
  · exact le_mean _ fun r hr => le_mean _ fun γ _ => by rw [mem_lawWith_pure.1 hr]; exact (if_pos (h0 γ)).ge
  simp only [step, Option.elim]
  exact mean_mono _ fun o ho => compare hS hR hx hf ho φ T Bad hB
omit hf ho in
theorem one_step' (i₁ : Fintype (S.Mask → Bits S.Spare)) (i₂ : Fintype (Coin cap S)) (T : Tb cap) (cover : ∀ z, T z ≠ none → Logged L z) (Bad : Option (Whole O F) × Nizk.Log (Ans cap) → Coin cap S → Prop)
    (h0 : ∀ γ, Bad (none, L) γ) (hB : ∀ f L' γ, ¬ Bad (some f, L') γ → (∀ z, Logged L' z → H z = none) ∧
      ∀ z, Y.hid w f.1 γ.1 z ∨ Y.spot f.1.h z → ¬ Logged L' z ∧ H z = none) :
    mean (unif (Word 128)) (fun ρ => mean (@unif (S.Mask → Bits S.Spare) i₁ _) fun k =>
      sc (law cap) (Y.root σ ρ >>= fun t => Y.rest a w sent σ (t, k) >>= φ) (atop T H)) ≤
    mean (lawWith (ro (law cap)) (Nizk.record (tail F s a sent σ) L) T) fun r => mean (@unif _ i₂ _) fun γ => if Bad r.1 γ then 1 else
      sc (law cap) (φ (r.1.1.map (·.1.π))) (atop r.2 (atop H (r.1.1.elim (fun _ => none) (Y.entries a w · γ)))) := by
  have := one_step hS hR hx φ (sent := sent) (σ := σ) T cover Bad h0 hB
  rwa [Subsingleton.elim i₁ _, Subsingleton.elim i₂ _]
end Vrf.Transparency.Bytes.Veil
