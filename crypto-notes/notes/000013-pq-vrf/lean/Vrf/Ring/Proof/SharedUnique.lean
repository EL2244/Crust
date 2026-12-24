import Vrf.Ring.Proof.SharedForge
/-! # Part 1 in the shared games -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
open scoped ENNReal
section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → PMF (R x × σ)}
theorem forEach_via (k : (x : Q) → Prog Q' R' (R x)) (l : List α) (f : α → Prog Q R β) :
    (forEach l f).via k = forEach l fun a => (f a).via k := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [forEach_cons, via_bind, ih, via_pure]
theorem anyOf_law {f : α → Prog Q R Prop} {g : α → Prog Q R β} {P : β → Prop}
    (e : ∀ c s, lawWith h (f c) s = (lawWith h (g c) s).map fun r => (P r.1, r.2)) (l : List α) (s : σ) :
    lawWith h (Core.anyOf l f) s = (lawWith h (forEach l g) s).map fun r => (∃ e ∈ r.1, P e, r.2) := by
  induction l generalizing s with
  | nil => exact Eq.trans (by simp [Core.anyOf]) (PMF.pure_map (fun r : List β × σ => (∃ e ∈ r.1, P e, r.2)) ([], s)).symm
  | cons a l ih =>
    show lawWith h (f a >>= fun u => Core.anyOf l f >>= fun w => pure (u ∨ w)) s = _
    simp only [forEach_cons, lawWith_seq, e, ih, PMF.bind_map, PMF.map_bind, lawWith_pure, PMF.pure_map, comp, List.mem_cons,
      exists_eq_or_imp]
    rfl
theorem mapM_law (f : α → Prog Q R β) (l : List α) (s : σ) : lawWith h (l.mapM f) s =
    (lawWith h (forEach l fun a => (a, ·) <$> f a) s).map fun r => (r.1.map Prod.snd, r.2) := by
  induction l generalizing s with
  | nil => exact (PMF.pure_map (fun r : List (α × β) × σ => (r.1.map Prod.snd, r.2)) ([], s)).symm
  | cons a l ih =>
    simp only [List.mapM_cons, forEach_cons, lawWith_seq, ih, lawWith_map, PMF.bind_map, PMF.map_bind, lawWith_pure, PMF.pure_map, comp]
    rfl
end
namespace Scheme
variable {W : Ideal.World} {K X M V Y α : Type} {S : Scheme W K X M V} (L : S.Listed) [Fintype K] [Nonempty K]
  (ω : W.Ω) (H : X × V → Y)
def back : (c : Act W.Z S.Z X V) → Prog _ (S.Hashes Y) (Act.Reply S Y Unit c)
  | .world z => call (R := S.Hashes Y) (.inl (.inl z)) | .hash z => call (R := S.Hashes Y) (.inl (.inr z))
  | .out x v => S.out (x, v) | .show _ => pure () | .coin => pure ()
omit [Fintype K] [Nonempty K] in
theorem back_lift (p : S.Base α) : (S.lift p).via (back (Y := Y)) = up p := by
  rw [lift, via_via, up]; congr 1; funext c; cases c <;> exact via_call ..
theorem Listed.checks (l : List (L.vrf Y).Claim) (T) :
    Lift (fun r r' => r.2 = r'.2 ∧ r.1.map Prod.fst = l ∧
        ∀ e ∈ r.1, ∀ y ∈ e.2, ∃ u ∈ L.sub e.1, y = H (u.x, u.v) ∧ some (u, y) ∈ r'.1)
      (lawWith (beside (both (W.g ω) S.ν) H) (forEach l fun c => (c, ·) <$> (L.vrf Y).check c) T)
      (lawWith (beside (both (W.g ω) S.ν) H) (forEach ((l.filterMap L.sub).map fun u => (u, H (u.x, u.v)))
        fun u => (S.accept u).via back) T) := by
  induction l generalizing T with
  | nil => exact Lift.pure ⟨rfl, rfl, by simp⟩
  | cons c l ih =>
    intro F F' hF
    rw [forEach_cons, mean_lawWith_seq, mean_lawWith_map]
    refine (L.check_law ..).le.trans ?_
    rcases e : L.sub c with _ | u
    · rw [List.filterMap_cons_none e, Option.elim, mean_lawWith_seq]
      refine ih T _ _ fun r r' ⟨h₁, h₂, h₃⟩ => (mean_pure ..).le.trans (hF _ _ ⟨h₁, congrArg _ h₂, ?_⟩)
      exact List.forall_mem_cons.2 ⟨by simp, h₃⟩
    · have acc (φ) : mean (lawWith (beside (both (W.g ω) S.ν) H) ((S.accept (u, H (u.x, u.v))).via back) T) φ =
          mean (lawWith (Common.ro S.ν) (S.Γ.verify (stm ω u, (S.inst (stm ω u)).val ω) u.π) T)
            fun r => φ (if r.1 then some (u, H (u.x, u.v)) else none, r.2) := by
        simp only [accept, via_bind, back_lift, via_pure, mean_lawWith_seq, beside_up, both_calc, mean_pure, both_verify,
          mean_lawWith_pure]
        rfl
      simp only [List.filterMap_cons_some e, List.map_cons, forEach_cons, Option.elim, acc, mean_lawWith_seq, mean_lawWith_pure]
      refine mean_mono _ fun y _ => ih y.2 _ _ fun r r' ⟨h₁, h₂, h₃⟩ => hF _ _ ⟨h₁, congrArg (c :: ·) h₂, ?_⟩
      refine List.forall_mem_cons.2 ⟨fun z hz => ?_, fun a ha z hz => (h₃ a ha z hz).imp fun _ h =>
        ⟨h.1, h.2.1, List.mem_cons_of_mem _ h.2.2⟩⟩
      cases hy : y.1 <;> simp only [hy, Option.mem_def, if_true, Bool.false_eq_true, if_false, reduceCtorEq, Option.some.injEq] at hz ⊢
      subst hz
      exact ⟨u, e, rfl, List.mem_cons_self⟩
/-- The value of the true output. -/
def truthVal (pk : V) (x : X) : Option Y := ((anyLabeller S.F).label ω [] none pk).map fun k => H (x, (S.F k (some x)).val ω)
theorem truth_law (plain pk x T) : lawWith (beside (both (W.g ω) S.ν) H) ((S.truth Y plain).at' pk x) T =
    .pure (truthVal (S := S) ω H pk x, T) := by
  simp only [truth, lawWith_seq]
  rw [lawWith_forEach (v := fun k => (k, (S.F k none).val ω)) fun k => by
    simp only [lawWith_map, beside_up, both_calc, PMF.pure_map], PMF.pure_bind]
  have e : (fun k => (k, pk) ∈ Finset.univ.toList.map fun k => (k, (S.F k none).val ω)) = fun k => (S.F k none).val ω = pk := by
    funext k; simp
  simp only [truthVal, anyLabeller]
  by_cases h : ∃ k, (S.F k none).val ω = pk
  · have h' : ∃ k, (k, pk) ∈ Finset.univ.toList.map fun k => (k, (S.F k none).val ω) := by simpa using h
    have c : h'.choose = h.choose := by congr 1
    rw [dif_pos h, dif_pos h', c]
    simp only [lawWith_seq, beside_up, both_calc, PMF.pure_bind, lawWith_map]
    erw [beside_out, PMF.pure_map]; rfl
  · rw [dif_neg h, dif_neg (by simpa using h)]; rfl
variable [Fintype X] [Fintype V] [Fintype Y] [Nonempty Y] (A : Unit → Prog _ (S.Hashes Y) (List (L.vrf Y).Claim))
theorem Listed.owner_law (lab : Labeller S.F) (φ : List (S.Sub × Y) → ℝ≥0∞) :
    mean (S.ownRun (.pure ()) lab (L.toOwner A) ω) (fun r => φ r.1) = mean (unif (X × V → Y)) fun H =>
      mean (lawWith (beside (both (W.g ω) S.ν) H) (A ()) fun _ => none) fun l =>
        mean (lawWith (beside (both (W.g ω) S.ν) H) (forEach ((l.1.filterMap L.sub).map fun u => (u, H (u.x, u.v)))
          fun u => (S.accept u).via back) l.2) fun r => φ (r.1.filterMap id) := by
  have step (c : Act W.Z S.Z X V) (s : S.Real Y Unit) : (S.ownerLaw (.pure ()) lab ω c s).map (fun r => (r.1, r.2.1.1, r.2.2)) =
      lawWith (under (both (W.g ω) S.ν) (keeps fun _ : X × V => unif Y)) (back c) (s.1.1, s.2) := by
    cases c
    · simp only [ownerLaw, back, PMF.pure_map]; erw [lawWith_call, keeps_inl, PMF.pure_map]
    · simp only [ownerLaw, back, PMF.map_comp]; erw [lawWith_call, keeps_inl]; rfl
    · simp only [ownerLaw, back, PMF.map_comp, out]; erw [lawWith_call, keeps_inr]
      rename_i x v
      rcases e : s.1.1 (x, v) with _ | y
      · rw [look_none e, ro_none _ e]; simp only [PMF.map_comp]; congr 1
      · rw [look_some e, ro_some _ e]; simp only [PMF.pure_map]; rfl
    · exact PMF.pure_map ..
    · simp only [ownerLaw, PMF.pure_map]; rfl
  have := lawWith_abs (fun s : S.Real Y Unit => (s.1.1, s.2)) step (S.accepted (L.toOwner A))
    ((fun _ => none, [], [], fun _ => none), fun _ => none)
  refine ((mean_map _ _ fun r => φ r.1).symm.trans (congrArg (mean · _) (this.trans (lawWith_via ..).symm))).trans ?_
  refine (keeps_whole _ _ _ id (fun z F => mean_update z F) _ (fun r => φ r.1) _).trans ?_
  congr 1; funext H
  have self : ((A ()).via fun | .inl (.inl z) => S.act (.world z) | .inl (.inr z) => S.act (.hash z) | .inr a => S.act (.out a.1 a.2)).via
      back = A () := by
    rw [via_via]; refine Eq.trans ?_ (via_self _); congr 1; funext c; rcases c with (z | z) | a <;> exact via_call ..
  have ann (u : S.Sub) (T) : lawWith (beside (both (W.g ω) S.ν) H) ((S.announce u).via back) T = .pure ((u, H (u.x, u.v)), T) := by
    simp only [announce, via_bind, via_map, forEach_via, act, via_call, back, lawWith_seq, lawWith_map]
    erw [lawWith_forEach (v := fun _ => ()) fun _ => rfl, PMF.pure_bind, beside_out, PMF.pure_map]
  simp only [accepted, toOwner, via_bind, via_map, forEach_via, mean_lawWith_seq, mean_lawWith_map]
  erw [self]
  congr 1; funext l
  erw [lawWith_forEach fun u => ann u _, mean_pure]
  rfl
end Scheme
theorem present_any {W : Ideal.World} {K A V : Type} {F : Fn W K A V} (ω : W.Ω) (p : A × V) {s : Seen W K A V}
    (h : ∀ p l, s.2 p = some l → l = (anyLabeller F).label ω [] p.1 p.2) :
    ∀ q l, ((anyLabeller F).present ω p s).2 q = some l → l = (anyLabeller F).label ω [] q.1 q.2 := by
  intro q l e
  by_cases j : q = p
  · subst j
    unfold Labeller.present at e
    split at e
    · exact h q l e
    · simp only [update_self, Option.some.injEq] at e; exact e.symm
  · exact h q l ((present_ne _ ω s j).symm.trans e)
theorem sharedUnique : SharedUnique := fun W K X M V Y _ _ _ _ _ _ S L A => by
  refine ⟨fun plain => le_trans ?_ (unique W K X M V Y Unit S _ _ _), le_trans ?_ (few W K X M V Y Unit S _ _)⟩
  · rw [Core.Ring.wrong, Scheme.hashes_pr, Scheme.wrong, S.owned_eq]
    refine ENNReal.toReal_mono (mean_mean_ne_top _ _ _) (mean_mono _ fun ω _ => ?_)
    refine le_trans (le_trans (mean_mono _ fun H _ => ?_) (L.owner_law ω A (anyLabeller S.F) fun l => ind (∃ u ∈ l,
      ∀ pk ∈ S.T.keys u.1.ring, ¬ ∃ k, (anyLabeller S.F).label ω [] none pk = some k ∧ (S.F k (some u.1.x)).val ω = u.1.v)).ge)
      (mean_ind_mono _ fun r hr ⟨u, hu, h⟩ => ⟨u, hu, fun pk hp ⟨k, e, v⟩ => h pk hp ⟨k, ?_, v⟩⟩)
    · rw [mean_lawWith_seq]; refine mean_mono _ fun l _ => ?_
      rw [anyOf_law (g := fun c => (c, ·) <$> (L.vrf Y).check c)
        (P := fun e => e.2 ≠ none ∧ ¬ ∃ k ∈ e.1.1, e.2 = Scheme.truthVal (S := S) ω H k e.1.2.1) fun c s => ?_, mean_map]
      · refine (L.checks ω H l.1 l.2).event fun r r' ⟨_, _, h⟩ ⟨e, he, ne, no⟩ => ?_
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 ne
        obtain ⟨u, hu, rfl, m⟩ := h e he y hy
        obtain ⟨e₁, e₂, -⟩ := L.sub_eq hu
        refine ⟨_, List.mem_filterMap.2 ⟨_, m, rfl⟩, fun pk hp ⟨k, lab, v⟩ => no ⟨pk, (L.keys _ _ e₁ pk).1 hp, ?_⟩⟩
        rw [hy, Scheme.truthVal, lab, ← e₂, Option.map_some, v]
      · rw [lawWith_seq, lawWith_map, PMF.map_comp]; refine congrArg _ (funext fun v => ?_)
        rw [lawWith_seq, anyOf_law (g := fun k => pure k) (P := fun k => v.1 = Scheme.truthVal (S := S) ω H k c.2.1) fun k s => by
          erw [lawWith_map, Scheme.truth_law]; simp only [lawWith_pure, PMF.pure_map],
          lawWith_forEach (v := id) fun _ => rfl, PMF.pure_map, PMF.pure_bind, List.map_id]
        rfl
    · have := lawWith_inv (Inv := fun s : S.Real Y Unit => ∀ p l, s.1.2.2.2 p = some l → l = (anyLabeller S.F).label ω [] p.1 p.2)
        (S.ownerLaw_inv (.pure ()) (anyLabeller S.F) ω (I := fun _ lab => ∀ p l, lab p = some l → l = (anyLabeller S.F).label ω [] p.1 p.2)
          (fun _ s _ h _ _ => ?_) fun _ s _ h => ?_) _ (fun _ _ h => by cases h) r hr
      · exact (this _ _ e).symm
      · exact present_any ω _ h
      · exact present_any ω _ h
  · rw [Core.Ring.exceeds, Scheme.hashes_pr, Scheme.surplus, S.owned_eq]
    refine ENNReal.toReal_mono (mean_mean_ne_top _ _ _) (mean_mono _ fun ω _ => ?_)
    refine le_trans (mean_mono _ fun H _ => ?_) (L.owner_law ω A S.blank fun l => ind (∃ x, ∃ l' ⊆ l, (∀ u ∈ l', u.1.x = x) ∧
      (l'.flatMap fun u => S.T.keys u.1.ring).toFinset.card < (l'.map (·.1.v)).toFinset.card)).ge
    rw [mean_lawWith_seq]; refine mean_mono _ fun l _ => ?_
    simp only [mean_lawWith_seq, mapM_law, mean_map, mean_lawWith_pure]
    refine (L.checks ω H l.1 l.2).event fun r r' ⟨_, fst, h⟩ ⟨⟨x, hx⟩, lt⟩ => ?_
    refine ⟨x, (r'.1.filterMap id).filter fun u => ∃ c ∈ l.1, L.sub c = some u.1, List.filter_subset_self _, fun u hu => ?_,
      lt_of_le_of_lt (Finset.card_le_card fun a ha => ?_) (lt.trans_le ?_)⟩
    · obtain ⟨c, hc, e⟩ := of_decide_eq_true (List.mem_filter.1 hu).2
      exact (L.sub_eq e).2.1.trans (hx c hc)
    · obtain ⟨u, hu, ha⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 ha)
      obtain ⟨c, hc, e⟩ := of_decide_eq_true (List.mem_filter.1 hu).2
      exact List.mem_toFinset.2 (List.mem_flatMap.2 ⟨c, hc, (L.keys _ _ (L.sub_eq e).1 a).1 ha⟩)
    · refine le_trans (Finset.card_le_card fun y hy => ?_) (Finset.card_image_le (f := fun v => H (x, v)))
      obtain ⟨_, m, rfl⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 hy)
      obtain ⟨e, he, hy⟩ := List.mem_map.1 m
      obtain ⟨u, hu, rfl, m⟩ := h e he y hy
      have hc : e.1 ∈ l.1 := fst ▸ List.mem_map_of_mem he
      refine Finset.mem_image.2 ⟨u.v, List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.mem_filter.2
        ⟨List.mem_filterMap.2 ⟨_, m, rfl⟩, decide_eq_true ⟨_, hc, hu⟩⟩, rfl⟩), ?_⟩
      rw [(L.sub_eq hu).2.1, hx _ hc]
end Vrf.Ring
