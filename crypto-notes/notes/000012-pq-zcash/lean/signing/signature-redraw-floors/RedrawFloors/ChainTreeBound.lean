import RedrawFloors.ChainTreeSound
/-! The two verifiers of the chain tree: depth, completeness and forgeries. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
namespace Chain
open Tree (Node pre pre_zero Balanced rdL_run rdL_depth)
variable {L h w c : ℕ} {K K' C V Y M S : Type} [Fintype K] [Fintype K'] [Inhabited V]
variable {rV : Y → V} {rI : Y → Idx L h} {rD : Y → K' → Word c} {enc : V → K → Fin (w + 1)}
  {lst : V → C → K × Fin (w + 1)} {f : Cell L h w c K K' V M → Y} {H : Pos L h w c K K' → V}

omit [Fintype K] [Fintype K'] [Inhabited V] in
lemma root_zero (hL : 1 ≤ L) (idx : Idx L h) :
    (root 0 idx : Pos L h w c K K') = .mt (fun _ => none) 0 fun _ => false := by
  rw [root, if_pos (by omega), pre_zero]
omit [Fintype K] [Fintype K'] [Inhabited V] in
lemma root_last (idx : Idx L h) : (root L idx : Pos L h w c K K') = .fr idx := if_neg (lt_irrefl _)

/-! ## Adaptive -/
lemma climb_depth {D} (hD : ∀ x, ∑ g, (enc x g : ℕ) ≤ D) (pk) (idx : Idx L h) (x) : ∀ j r,
    (climb (c := c) (K' := K') (M := M) rV enc pk idx x j r).Depth (j * (D + h + 1))
  | 0, _ => trivial
  | j + 1, r => by
      unfold climb; split_ifs
      · exact (ev_depth _ _ _ (card_path (hD r)) fun a => climb_depth hD pk idx x j _).mono (le_of_eq (by ring))
      · trivial

lemma path_hon {z0 u s e val} (hH : ∀ p, rV (f (.node p (inp z0 H p))) = H p)
    (sol : Sol rV default f (path u s e)
      (put (fun g => H (.ch u s g (e g).rev), fun i => H (.mt u i.succ (sib i s)))) val) :
    val (.mt u 0 fun _ => false) = H (.mt u 0 fun _ => false) :=
  (sol.up hH (fun p hp => ⟨fun s => absurd s (path_kids hp).1, fun q hq hn => by
    rcases (path_kids hp).2 q hq with e | ⟨g, rfl⟩ | ⟨i, rfl⟩
    · exact absurd e hn
    · rfl
    · simp [put]⟩) _ (mem_path.2 (Or.inr ⟨0, congrArg _ (cut_zero _).symm⟩))).1

lemma climb_hon {z0 R idx d} (hH : ∀ p, rV (f (.node p (inp z0 H p))) = H p) : ∀ j ≤ L,
    (climb rV enc (H (root 0 idx)) idx (opening enc R idx d H).2.2.2 j (H (root j idx))).run f = true
  | 0, _ => by simp [climb, Q.run]
  | j + 1, hj => by
      obtain ⟨val, s, t⟩ := ev_spec (α := Bool) rV default f
        (path (pre j idx) (idx ⟨j, hj⟩) (enc (H (root (j + 1) idx)))) (put ((opening enc R idx d H).2.2.2 ⟨j, hj⟩))
      have e : val (root j idx) = H (root j idx) := by
        rw [root, if_pos (show j < L from hj)]; exact path_hon hH s
      rw [climb, dif_pos (show j < L from hj), (t _).1, e]
      exact climb_hon hH j (by omega)

lemma climb_ok (hA : Anti enc) {z a} {ms : List M} {idx x} : ∀ j r,
    (climb rV enc (HV rV a (root 0 idx)) idx x j r).run f = true →
    (∀ y ∈ (climb rV enc (HV rV a (root 0 idx)) idx x j r).calls f, Ok rV rI (OpT rV rI rD enc) z a ms f y) →
    r = HV rV a (root j idx)
  | 0, r, h1, _ => by simpa [climb, Q.run] using h1
  | j + 1, r, h1, h2 => by
      unfold climb at h1 h2
      split_ifs at h1 h2 with hj
      · obtain ⟨val, s, t⟩ := ev_spec (α := Bool) rV default f
          (path (pre j idx) (idx ⟨j, hj⟩) (enc r)) (put (x ⟨j, hj⟩))
        rw [(t _).1] at h1
        exact step hA ⟨j, hj⟩ (climb_ok hA j _ h1 fun y hy => h2 y (((t _).2 y).2 (Or.inr hy))) s.1
          fun p hp => h2 _ (((t _).2 _).2 (Or.inl ⟨p, hp, rfl⟩))
      · simp [Q.run] at h1

/-! ## Fixed queries -/
section check
variable [Nonempty Y] {X : Type} (T : Finset X) (ok : (X → Y) → Prop) (g : X → Y)
lemma check_run : (check T ok).run g = true ↔ ok fun x => if x ∈ T then g x else Classical.arbitrary Y := by
  rw [check, (rdL_run _ _ g _ _).1]; simp [Q.run]
lemma check_calls (x) : x ∈ (check T ok).calls g ↔ x ∈ T := by
  rw [check, (rdL_run _ _ g _ _).2]; simp [Q.calls]
lemma check_depth {n} (hn : T.card ≤ n) : (check T ok).Depth n :=
  (rdL_depth _ _ (n := 0) (fun _ => by exact trivial) _ _).mono (by simpa using hn)
end check

omit [Fintype K] [Fintype K'] in
lemma fits_cut [Nonempty Y] {T val} {A : Finset (Cell L h w c K K' V M)} (hA : cells M T val ⊆ A) :
    Fits rV T val (fun x => if x ∈ A then f x else Classical.arbitrary Y) ↔ Fits rV T val f :=
  forall₂_congr fun p hp => by simp only [if_pos (hA (mem_image_of_mem _ hp))]
omit [Fintype K] [Fintype K'] in
lemma fits_hon {z0 T val} (hH : ∀ p, rV (f (.node p (inp z0 H p))) = H p)
    (e : ∀ p ∈ T, val p = H p) (k : ∀ p ∈ T, ¬ Sec p ∧ ∀ q ∈ kids p, q ∈ T ∨ val q = H q) :
    Fits rV T val f := fun p hp => by
  rw [(inp_iff default z0 val H p).2 ⟨fun s => absurd s (k p hp).1, fun q hq =>
    ((k p hp).2 q hq).elim (e q) id⟩, hH, e p hp]

lemma fits_lev [Nonempty C] (hl : Lists enc lst) {z0 u s r y t} (hH : ∀ p, rV (f (.node p (inp z0 H p))) = H p)
    (hy : ∀ i, y i = H (.mt u i.succ (sib i s))) (ht : ∀ i, t i = H (.mt u i (cut i s))) :
    Fits rV (path u s (enc r)) (lev lst r s (fun a => H (.ch u s (lst r a).1 (lst r a).2), y, t)) f := by
  have e : ∀ g i, (enc r g).rev ≤ i → lev lst r s (fun a => H (.ch u s (lst r a).1 (lst r a).2), y, t)
      (.ch u s g i : Pos L h w c K K') = H (.ch u s g i) := fun g i hi => by
    simp only [lev, Function.invFun_eq ((hl r g i).1 hi)]
  refine fits_hon hH (fun p hp => ?_) fun p hp => ⟨(path_kids hp).1, fun q hq => ?_⟩
  · rcases mem_path.1 hp with ⟨g, i, hi, rfl⟩ | ⟨i, rfl⟩
    · exact e g i hi.le
    · simp [lev, ht]
  · rcases (path_kids hp).2 q hq with a | ⟨g, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl a
    · exact Or.inr (e g _ le_rfl)
    · exact Or.inr (by simp [lev, sib_ne, hy])

lemma fits_bot {z0 R idx d} (hH : ∀ p, rV (f (.node p (inp z0 H p))) = H p) :
    Fits rV (fpath idx d) (bot d (listing lst R idx d H).2.2.2.1) f := by
  refine fits_hon hH (fun p hp => ?_) fun p hp => ⟨(fpath_kids hp).1, fun q hq => ?_⟩
  · rcases mem_fpath.1 hp with ⟨g, i, rfl⟩ | rfl <;> simp [bot, listing]
  · rcases (fpath_kids hp).2 q hq with a | ⟨g, rfl⟩ | ⟨g, i, rfl⟩
    · exact Or.inl a
    · exact Or.inr rfl
    · exact Or.inr (by simp [bot, listing, sib_ne])

omit [Fintype K] [Fintype K'] [Inhabited V] in
lemma top_listing {R idx d} (j) : top (listing lst R idx d H) j = H (root j idx) := by
  unfold top root; split_ifs <;> simp [listing, cut_zero]

variable [Fintype V] [Fintype Y] [Nonempty Y] [Fintype M] [Nonempty M]

omit [Fintype V] [Fintype M] [Nonempty M] in
lemma verF_run [Nonempty C] (pk m R idx d b x) :
    ((CHAINF rV rI rD enc lst M).Ver pk m (R, idx, d, b, x)).run f = true ↔
      rD (f (.dig R idx m)) = d ∧ Fits rV (fpath idx d) (bot d b) f ∧ top (R, idx, d, b, x) 0 = pk ∧ ∀ j : Fin L,
        Fits rV (path (pre j idx) (idx j) (enc (top (R, idx, d, b, x) (j + 1))))
          (lev lst (top (R, idx, d, b, x) (j + 1)) (idx j) (x j)) f := by
  simp only [CHAINF, check_run]
  rw [if_pos (by simp), fits_cut (subset_union_right.trans subset_union_left)]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun j =>
    fits_cut (Subset.trans ?_ subset_union_right)
  exact subset_biUnion_of_mem (fun j : Fin L => cells M (path (pre j idx) (idx j)
    (enc (top (R, idx, d, b, x) (j + 1)))) (lev lst (top (R, idx, d, b, x) (j + 1)) (idx j) (x j))) (mem_univ j)

/-- Completeness follows from the run on honest values. -/
lemma complete_of {I K2 B2 : Type}
    (F : Graph.Frame (HP L h w c K K' M) (Cell L h w c K K' V M) V Y M I K2 B2 V V S)
    (hc : ∀ z a f m, (∀ p, f (F.cell z a p) = a p) → (F.sc.Ver (F.pkH a) m (F.sigH a m)).run f = true) (z f ρ) :
    F.sc.Acc z f ρ f := by
  obtain ⟨a, ha⟩ := F.exists_hon z f
  unfold Scheme.Acc Scheme.verT Scheme.pk Scheme.sk
  rw [F.gen_run z a f ha, F.sign_run z a f _ _ ha]
  exact hc z a f _ ha

theorem chain_forge_bound : ChainForgeBound := by
  intro L h w c K K' V Y M _ _ _ _ _ _ _ _ rV rI rD enc D r k k' v sh hk hk' hv
  subst hk hk' hv
  have vd : ∀ pk m s, ((CHAIN rV rI rD enc M).Ver pk m s).Depth (verCost L h c (Fintype.card K') D) :=
    fun pk m s => ⟨by unfold verCost; omega, fun _ => (ev_depth _ _ _ card_fpath fun _ =>
      climb_depth sh.depth _ _ _ _ _).mono (by unfold verCost; omega)⟩
  let F := frame (rV := rV) (rI := rI) (CHAIN rV rI rD enc M) rD False SGT (sigT rV rI rD (opening enc)) opT_ok
    (fun _ => rfl) rfl rfl (fun z a f m _ => sign_spec loc_opening z a f m) (sigT_sm loc_opening)
    fun z a ms m s f _ _ h1 h2 => by
      obtain ⟨val, so, t⟩ := ev_spec (α := Bool) rV default f (fpath s.2.1 (rD (f (.dig s.1 s.2.1 m))))
        (putF s.2.2.1)
      simp only [CHAIN, Q.run, Q.calls, List.mem_cons, (t _).1, (t _).2, ← root_zero sh.level s.2.1] at h1 h2 ⊢
      have e := climb_ok sh.anti L _ h1 fun y hy => h2 y (Or.inr (Or.inr hy))
      rw [root_last] at e
      exact ⟨_, Or.inl rfl, _, rfl, bottom_ok e so.1 fun p hp => h2 _ (Or.inr (Or.inl ⟨p, hp, rfl⟩))⟩
  refine ⟨⟨gen_depth, fun z m _ => sign_depth _ z m, vd⟩, ?_, complete_of F fun z a f m hf => ?_,
    bound_of sh F rfl rfl rfl id vd⟩
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]; ring
  · have hH : ∀ p, rV (f (.node p (inp (rV z) (HV rV a) p))) = HV rV a p := fun p => congrArg rV (hf (.n p))
    have e3 : f (.dig (rV (a (.salt m))) (rI (a (.ix m))) m) = a (.dig m) := hf (.dig m)
    obtain ⟨val, so, t⟩ := ev_spec (α := Bool) rV default f (fpath (rI (a (.ix m))) (rD (a (.dig m))))
      (putF (sigT rV rI rD (opening enc) a m).2.2.1)
    have e := (so.up hH (fun p hp => ⟨fun s => absurd s (fpath_kids hp).1, fun q hq hn => by
      rcases (fpath_kids hp).2 q hq with e | ⟨g, rfl⟩ | ⟨g, i, rfl⟩
      · exact absurd e hn
      · rfl
      · simp [putF, sigT, opening]⟩) _ (mem_fpath.2 (Or.inr rfl))).1
    change (ev rV default (fpath (rI (a (.ix m))) (rD (f (.dig (rV (a (.salt m))) (rI (a (.ix m))) m)))) _ _).run f = true
    rw [e3]
    refine (t _).1.trans ?_
    change (climb rV enc _ _ _ L (val (.fr (rI (a (.ix m)))))).run f = true
    rw [e, ← root_last]
    have := climb_hon (enc := enc) (R := rV (a (.salt m))) (idx := rI (a (.ix m))) (d := rD (a (.dig m))) hH L le_rfl
    rwa [root_zero sh.level] at this

theorem chain_fixed_bound : ChainFixedBound := by
  intro L h w c K K' C V Y M _ _ _ _ _ _ _ _ _ _ rV rI rD enc lst D r k k' v sh hl hk hk' hv
  subst hk hk' hv
  have vd : ∀ pk m s, ((CHAINF rV rI rD enc lst M).Ver pk m s).Depth (verCost L h c (Fintype.card K') D) :=
    fun pk m ⟨R, idx, d, b, x⟩ => check_depth _ _ ((card_union_le _ _).trans ((add_le_add
      ((card_union_le _ _).trans (add_le_add (card_singleton _).le (card_image_le.trans card_fpath)))
      (card_biUnion_le_card_mul _ _ _ fun _ _ => card_image_le.trans (card_path (sh.depth _)))).trans
      (by simp [verCost]; omega)))
  let F := frame (rV := rV) (rI := rI) (CHAINF rV rI rD enc lst M) rD False SGT (sigT rV rI rD (listing lst)) opT_ok
    (fun _ => rfl) rfl rfl (fun z a f m _ => sign_spec (loc_listing hl) z a f m) (sigT_sm (loc_listing hl))
    fun z a ms m ⟨R, idx, d, b, x⟩ f _ _ h1 h2 => by
      obtain ⟨rfl, a2, a3, a4⟩ := (verF_run ..).1 h1
      simp only [CHAINF, check_calls, mem_union, mem_singleton, mem_biUnion, mem_univ, true_and] at h2 ⊢
      have e : ∀ j ≤ L, top (R, idx, rD (f (.dig R idx m)), b, x) j = HV rV a (root j idx) := by
        intro j
        induction j with
        | zero => exact fun _ => a3.trans (by rw [root_zero sh.level])
        | succ j ih =>
          refine fun hj => step sh.anti ⟨j, hj⟩ ?_ (a4 _) fun p hp =>
            h2 _ (Or.inr ⟨⟨j, hj⟩, mem_image_of_mem _ hp⟩)
          rw [← ih (by omega), root, if_pos (show j < L from hj)]
          simp [lev, cut_zero, top, show j < L from hj]
      have e' := e L le_rfl
      rw [root_last, top, dif_neg (lt_irrefl _)] at e'
      exact ⟨_, Or.inl (Or.inl rfl), _, rfl, bottom_ok e' a2 fun p hp =>
        h2 _ (Or.inl (Or.inr (mem_image_of_mem _ hp)))⟩
  refine ⟨⟨gen_depth, fun z m _ => sign_depth _ z m, vd⟩, fun pk m ⟨R, idx, d, b, x⟩ f g => ?_, ?_,
    complete_of F fun z a f m hf => ?_, bound_of sh F rfl rfl rfl id vd⟩
  · ext y; simp only [CHAINF, List.mem_toFinset, check_calls]
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]; ring
  · have hH : ∀ p, rV (f (.node p (inp (rV z) (HV rV a) p))) = HV rV a p := fun p => congrArg rV (hf (.n p))
    have tl := top_listing (lst := lst) (H := HV rV a) (R := rV (a (.salt m))) (idx := rI (a (.ix m)))
      (d := rD (a (.dig m)))
    refine (verF_run ..).2 ⟨congrArg rD (hf (.dig m)), fits_bot (lst := lst) (R := rV (a (.salt m))) hH,
      (tl 0).trans (by rw [root_zero sh.level]; rfl), fun j => ?_⟩
    have := tl (j + 1)
    simp only [listing] at this
    simp only [this]
    exact fits_lev hl hH (fun _ => rfl) fun _ => rfl
end Chain
end PlainSigFloors
#print axioms PlainSigFloors.Chain.chain_forge_bound
#print axioms PlainSigFloors.Chain.chain_fixed_bound
