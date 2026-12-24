import Ledger.FinderTransfer
/-! Locality of forms, chains, runs, plans and Prove -/
namespace PrunedLedger
variable {P : Params} {H H' : Hash Nat} {S : Scheme Nat}

theorem cid (n : Nat) : (Nat.cast n : Nat) = n := rfl
theorem cpos (hP : P.Ok) {Y : Form} (h : N1 P Y) : 0 < Y.eff.c := by
  rw [h.2.2.2.1]; apply Nat.div_pos _ hP.C; have := h.1; omega
structure FormL (P : Params) (H H' : Hash Nat) (Y : WForm) : Prop where
  tx : Y.eff.tx H' = Y.eff.tx H
  w : ∀ an, ∀ j < Y.eff.c, WitL P H H' (Y.inst P an j) (Y.v j)
  witV : ∀ an, Y.WitV P H' an ↔ Y.WitV P H an
  ring : ∀ an, Ring P H' an Y ↔ Ring P H an Y
  ins : ∀ N ∈ Y.ins, FullL H H' N [Y.e, Y.e + 1]
  outs : Y.outs H' = Y.outs H
  makes : Y.makes H' = Y.makes H
  chg : 0 < Y.eff.c → Y.change.cm H' = Y.change.cm H
  mcm : 0 < Y.eff.c → ∀ t ∈ Y.makes H, t.cm H' = t.cm H
  grounds : Y.grounds H' = Y.grounds H
  bal : Bal H' Y ↔ Bal H Y
theorem WForm.locV {Y : WForm} (h : Agree H H' (Y.callsV P H)) : FormL P H H' Y := by
  simp only [WForm.callsV, Eff.calls, ag_append, ag_cons, ag_flat, List.mem_range] at h
  obtain ⟨⟨tx, pb, -⟩, hw⟩ := h
  have w : ∀ an, ∀ j < Y.eff.c, WitL P H H' (Y.inst P an j) (Y.v j) := fun an j hj => Wit.loc (hw j hj)
  have wv : ∀ an, Y.WitV P H' an ↔ Y.WitV P H an := fun an => forall₂_congr fun j hj => (w an j hj).v pb
  have ins : ∀ N ∈ Y.ins, FullL H H' N [Y.e, Y.e + 1] := fun N hN =>
    let ⟨j, hj, h⟩ := List.mem_flatMap.1 hN; (w 0 j (List.mem_range.1 hj)).ins N h
  have outs : Y.outs H' = Y.outs H := List.flatMap_congr fun j hj => (w 0 j (List.mem_range.1 hj)).outs
  have chg : 0 < Y.eff.c → Y.change.cm H' = Y.change.cm H := fun hc =>
    (w 0 (Y.eff.c - 1) (by omega)).chg (Y.fee, Y.cms) (by simp [Form.inst]; omega)
  refine ⟨tx, w, wv, fun an => and_congr_right' (wv an), ins, outs, by rw [WForm.makes, outs, WForm.makes], chg,
    fun hc t ht => ?_, ?_, by rw [Bal, outs, Bal]⟩
  · rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨j, hj, h⟩ := List.mem_flatMap.1 ht; exact (w 0 j (List.mem_range.1 hj)).ocm t h
    · rw [List.mem_singleton.1 ht]; exact chg hc
  · rw [WForm.grounds, pb, List.map_congr_left fun N hN => (ins N hN).cm, WForm.grounds]

structure RunL (P : Params) (H H' : Hash Nat) (R : Run Nat) : Prop where
  tx : R.eff.tx H' = R.eff.tx H
  msg : R.msg H' = R.msg H
  op : ∀ c ∈ R.cells, R.opening P H' c = R.opening P H c ∧ (R.opening P H c).rest H' = (R.opening P H c).rest H ∧
    (R.opening P H c).desc H' = (R.opening P H c).desc H
  rng : ∀ c ∈ R.cells, H' .rng [c.ζ, R.lo, R.hi] = H .rng [c.ζ, R.lo, R.hi]
  ak : ∀ c ∈ R.cells, ∀ b ∈ c.β, H' .ak [R.avk, b] = H .ak [R.avk, b]
  fee : ∀ c ∈ R.cells, ∀ f ∈ c.fee, f.κ H' = f.κ H
  act : ∀ c ∈ R.cells, ∀ a ∈ c.acts, a.N.tri H' = a.N.tri H ∧ (a.N.tri H).cm H' = (a.N.tri H).cm H
  ok : R.Ok P H' ↔ R.Ok P H
theorem Run.loc {R : Run Nat} (h : Agree H H' (R.calls P H)) : RunL P H H' R := by
  simp only [Run.calls, List.cons_append, List.nil_append, ag_append, ag_cons, ag_flat] at h
  obtain ⟨tx, m, hc⟩ := h
  have tx : R.eff.tx H' = R.eff.tx H := tx
  have fee : ∀ c ∈ R.cells, ∀ f ∈ c.fee, f.κ H' = f.κ H ∧
      H' .fee [f.κ H, f.w, f.cap] = H .fee [f.κ H, f.w, f.cap] := fun c h f hf => by
    have := (hc c h).2.2.1.2; rw [Option.mem_def.1 hf] at this
    simp only [ag_cons] at this; exact ⟨this.1, this.2.1⟩
  have op : ∀ c ∈ R.cells, R.opening P H' c = R.opening P H c := fun c h => by
    obtain ⟨a, b, ⟨⟨r, -⟩, -⟩, as⟩ := hc c h
    have : c.bArgs P H' = c.bArgs P H := by
      unfold DCell.bArgs; congr 1
      · exact List.map_congr_left fun x hx => by
          have := Note.loc (as x hx).2; rw [this.1, this.2]; exact (as x hx).1
      · cases hf : c.fee with
        | none => rfl
        | some f => simp only []; rw [(fee c h f hf).1]; exact (fee c h f hf).2
    unfold Run.opening; simp only [cid]; rw [a, (rk_loc r).2, this, b]
  refine ⟨tx, by rw [Run.msg, tx]; exact m, fun c h => ⟨op c h, Opening.loc (hc c h).2.2.1.1.2⟩,
    fun c h => (hc c h).1, fun c h => (rk_loc (hc c h).2.2.1.1.1).1, fun c h f hf => (fee c h f hf).1,
    fun c h a ha => Note.loc ((hc c h).2.2.2 a ha).2, and_congr_left' (and_congr_right' (and_congr_right'
      (and_congr_right' (forall₂_congr fun x hx => ?_))))⟩
  have h := List.fst_mem_of_mem_zipIdx hx
  rw [op _ h, (Opening.loc (hc _ h).2.2.1.1.2).2]
theorem WForm.locS {Y : WForm} (tx : Y.eff.tx H' = Y.eff.tx H) (h : Agree H H' (Y.callsS H)) :
    (Y.WitS P H' S ↔ Y.WitS P H S) ∧ ∀ runs avk, (∀ R ∈ runs, RunL P H H' R) →
      (NoForgery H' S runs avk Y ↔ NoForgery H S runs avk Y) := by
  simp only [WForm.callsS, ag_flat, List.mem_range] at h
  refine ⟨forall₂_congr fun j hj => by rw [tx]; exact (SWit.loc (h j hj)).2 _ _,
    fun runs avk hr => forall₂_congr fun j hj => ?_⟩
  rw [tx, (SWit.loc (P := P) (S := S) (h j hj)).1]
  exact forall₂_congr fun _ _ => exists_congr fun R => and_congr_right fun hR => by rw [(hr R hR).msg]

theorem forms_pub' (ch : WChain) : forms ch.pub = (forms ch).map fun x => (x.1, x.2.toForm) := by
  simp [forms, WChain.pub, List.zipIdx_map, List.flatMap_map, List.map_flatMap, Function.comp_def]
theorem forms_lt' {α} {ch : List (List α)} {x} (h : x ∈ forms ch) : x.1 < ch.length := by
  simp only [forms, List.mem_flatMap, List.mem_map] at h
  obtain ⟨b, hb, Y, _, rfl⟩ := h
  have := List.snd_lt_of_mem_zipIdx hb; simpa using this
theorem forms_snoc' {α} (ch : List (List α)) (b) : forms (ch ++ [b]) = forms ch ++ b.map fun Y => (ch.length, Y) := by
  simp [forms, List.zipIdx_append]
theorem pub_len' (ch : WChain) : ch.pub.length = ch.length := by simp [WChain.pub]
theorem ep_mem {α} {ch : List α} {ℓ f} (h : ℓ ≤ ch.length) (hf : f ≤ ep P ℓ + 1) : f ∈ epochs P ch := by
  have : ep P ℓ ≤ (ch.length - 1) / P.E := Nat.div_le_div_right (by omega)
  simp [epochs]; omega
theorem cred_loc' {ch : Chain} {N fs} (r : ∀ x ∈ forms ch, N2 P x.1 x.2) (h : FullL H H' N fs) (s : epochs P ch ⊆ fs) :
    Credited P H' ch N ↔ Credited P H ch N := by
  rw [Credited, h.cm]
  refine and_congr_right' (forall₂_congr fun a ha => ?_)
  simp only [shown, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨x, hx, p, _, rfl⟩ := ha
  have := r x hx; have l := forms_lt' hx
  rw [h.nf _ (s (ep_mem (ℓ := x.2.ℓ) (by omega) (by simp only; omega)))]
theorem cred_loc {ch : Chain} {N fs} (r : Rules P ch) (h : FullL H H' N fs) (s : epochs P ch ⊆ fs) :
    Credited P H' ch N ↔ Credited P H ch N := cred_loc' (fun x hx => (r.2.2.1 x hx).2.1) h s
theorem epochs_pub (ch : WChain) : epochs P ch.pub = epochs P ch := by simp [epochs, pub_len']

structure ChL (P : Params) (H H' : Hash Nat) (ch : WChain) : Prop where
  an : ∀ ℓ, AnL P H H' (ch.pub.take ℓ)
  f : ∀ x ∈ forms ch, FormL P H H' x.2
  witV : WitV P H' ch ↔ WitV P H ch
  wd : Wd P H' ch ↔ Wd P H ch
  spent : ∀ N ∈ spent ch, N.cm H' = N.cm H ∧ N.mk' H' = N.mk' H
  made : made H' ch = made H ch
  mcm : P.Ok → Rules P ch.pub → ∀ t ∈ PrunedLedger.made H ch, t.cm H' = t.cm H
  unspent : P.Ok → Rules P ch.pub → unspent H' ch = unspent H ch
  apart : Apart H' ch.pub ↔ Apart H ch.pub
theorem pub_mem {ch : WChain} {x} (h : x ∈ forms ch) : (x.1, x.2.toForm) ∈ forms ch.pub := by
  rw [forms_pub']; exact List.mem_map_of_mem h
theorem chain_loc {ch : WChain} (h : Agree H H' (callsV P H ch)) : ChL P H H' ch := by
  simp only [callsV, ag_append, ag_flat, List.mem_range] at h
  have an : ∀ ℓ, AnL P H H' (ch.pub.take ℓ) := fun ℓ => by
    have := anchor_loc (h.1 (min ℓ ch.length) (by omega))
    rwa [← pub_len', ← List.take_eq_take_min] at this
  have f : ∀ x ∈ forms ch, FormL P H H' x.2 := fun x hx => WForm.locV (h.2 x hx)
  have wv : WitV P H' ch ↔ WitV P H ch :=
    and_congr_right' (forall₂_congr fun x hx => by rw [(an _).an]; exact (f x hx).witV _)
  have sp : ∀ N ∈ spent ch, N.cm H' = N.cm H ∧ N.mk' H' = N.mk' H := fun N hN =>
    let ⟨x, hx, h⟩ := List.mem_flatMap.1 hN; ⟨((f x hx).ins N h).cm, ((f x hx).ins N h).mk'⟩
  have md : made H' ch = made H ch := List.flatMap_congr fun x hx => (f x hx).makes
  have mcm : P.Ok → Rules P ch.pub → ∀ t ∈ made H ch, t.cm H' = t.cm H := fun hP r t ht =>
    let ⟨x, hx, h⟩ := List.mem_flatMap.1 ht; (f x hx).mcm (cpos hP (r.2.2.1 _ (pub_mem hx)).1) t h
  refine ⟨an, f, wv, and_congr_left' wv, sp, md, mcm, fun hP r => ?_, ?_⟩
  · rw [unspent, md, List.map_congr_left fun N hN => (sp N hN).1]
    exact List.filter_congr fun t ht => by rw [mcm hP r t ht]
  · simp only [Apart, forms_pub', List.pairwise_map]
    exact List.Pairwise.iff_of_mem fun ha hb => by rw [(f _ ha).tx, (f _ hb).tx]

theorem Keys.loc {K : Keys Nat} {k N fs} (h : Agree H H' (K.calls H k N fs)) : K.full H' k N = K.full H k N ∧
    (N.tri H').cm H' = (N.tri H).cm H ∧ FullL H H' (K.full H k N) fs := by
  simp only [Keys.calls, List.cons_append, ag_cons, ag_append] at h
  exact ⟨by rw [Keys.full, h.1, Keys.full], by rw [(Note.loc h.2.1).1, (Note.loc h.2.1).2], Full.loc h.2.2⟩
theorem accept_loc {ch : Chain} {K : Keys Nat} {k N fs} (r : Rules P ch) (h : Agree H H' (K.calls H k N fs))
    (s : epochs P ch ⊆ fs) : Accept P H' K ch k N ↔ Accept P H K ch k N := by
  have := Keys.loc h
  rw [Accept, this.1, this.2.2.pk, cred_loc r this.2.2 s]

theorem oi_congr {α} {r s : α → α → Prop} [DecidableRel r] [DecidableRel s] (a : α) :
    ∀ l : List α, (∀ b ∈ l, r a b ↔ s a b) → l.orderedInsert r a = l.orderedInsert s a
  | [], _ => rfl
  | b :: l, h => by
    simp only [List.orderedInsert_cons, h b (by simp), oi_congr a l fun c hc => h c (by simp [hc])]
theorem sort_congr {α} {r s : α → α → Prop} [DecidableRel r] [DecidableRel s] :
    ∀ l : List α, (∀ a ∈ l, ∀ b ∈ l, r a b ↔ s a b) → l.insertionSort r = l.insertionSort s
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.insertionSort_cons]
    rw [sort_congr l fun b hb c hc => h b (by simp [hb]) c (by simp [hc])]
    exact oi_congr a _ fun b hb => h a (by simp) b (by simp [(List.mem_insertionSort _).1 hb])
section
variable {K : Keys Nat} {q : Req Nat} {z : Nat} {memo : List Nat}
theorem mem_num {x} (h : x ∈ (q.ins.map Sum.inl ++ q.outs.map Sum.inr).zipIdx) : x.2 < q.n ∧
    (∀ y, x.1 = .inl y → y ∈ q.ins) ∧ ∀ y, x.1 = .inr y → (y, x.2) ∈ q.outs.zipIdx q.ins.length := by
  refine ⟨by simpa [Req.n] using List.snd_lt_of_mem_zipIdx h, ?_⟩
  simp only [List.zipIdx_append, List.zipIdx_map, List.mem_append, List.mem_map, List.length_map,
    Nat.zero_add] at h
  rcases h with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · simpa using List.fst_mem_of_mem_zipIdx hy
  · simpa using hy
theorem plan_ins {c N} (hc : c ∈ (plan P H K q z id memo).cells) (hN : N ∈ c.ins) :
    ∃ x ∈ q.ins, N = K.full H x.1 x.2 := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
  obtain ⟨θ, h⟩ := mem_ins' hN
  obtain ⟨it, hi, e⟩ := List.mem_map.1 h
  obtain ⟨⟨y, i⟩, hx, rfl⟩ := List.mem_map.1 (List.mem_of_mem_drop (List.mem_of_mem_take hi))
  have := mem_num ((List.mem_insertionSort _).1 hx)
  rcases y with ⟨k, M⟩ | ⟨pk, v⟩ <;> simp at e
  exact ⟨_, this.2.1 _ rfl, e.1.symm⟩
theorem plan_loc {sig ch ℓ fee} (h : Agree H H' (planCalls P H K q z memo sig ch ℓ fee)) :
    plan P H' K q z id memo = plan P H K q z id memo := by
  simp only [planCalls, List.cons_append, List.nil_append, ag_append, ag_cons, ag_flat, ag_map, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨co, pb, rh, -⟩, ou⟩, hi⟩, ru⟩, -⟩ := h
  have hc : q.c P ≤ q.n + P.C - 1 := Nat.div_le_self _ _
  have hcC : q.c P * P.C ≤ q.n + P.C - 1 := Nat.div_mul_le_self _ _
  have co : ∀ r < 8, ∀ i, q.Uses P r i → coin H' K q z r i = coin H K q z r i := fun r hr i u =>
    co r hr i (List.mem_filter.2 ⟨List.mem_range.2 (by first | omega | (unfold Req.Uses at *; omega)), decide_eq_true u⟩)
  have ru := Run.loc ru
  have o : order H' K q z id = order H K q z id := sort_congr _ fun a ha b hb => by
    have := (mem_num ha).1; have := (mem_num hb).1
    rw [co 0 (by first | omega | (unfold Req.Uses at *; omega)) _ (by first | omega | (unfold Req.Uses at *; omega)), co 0 (by first | omega | (unfold Req.Uses at *; omega)) _ (by first | omega | (unfold Req.Uses at *; omega))]
  have g : ground H' K q z id = ground H K q z id := by
    unfold ground; rw [o]; split; · exact pb
    cases hx : (order H K q z id).findSome? _ with
    | none => rfl
    | some y =>
      obtain ⟨x, hx, e⟩ := List.exists_of_findSome?_eq_some hx
      exact (Keys.loc (hi y ((mem_num ((List.mem_insertionSort _).1 hx)).2.1 y (by simpa using e)))).2.1
  have cl : clearAt P H' K q z id = clearAt P H K q z id := by unfold clearAt; rw [o]
  have r : rho H' K q z id = rho H K q z id := by rw [rho, g, co 7 (by first | omega | (unfold Req.Uses at *; omega)) _ (by first | omega | (unfold Req.Uses at *; omega))]; exact rh
  have it : items H' K q z id = items H K q z id := by
    unfold items; rw [o]
    refine List.map_congr_left fun ⟨y, i⟩ hx => ?_
    have m := mem_num ((List.mem_insertionSort _).1 hx)
    have c : ∀ r, q.Uses P r i → coin H' K q z r i = coin H K q z r i := fun r hr => co r (by first | omega | (unfold Req.Uses at *; omega)) i hr
    have lt : i < q.n := m.1
    rcases y with ⟨k, M⟩ | ⟨pk, v⟩
    · simp only [c 1 (by first | omega | (unfold Req.Uses at *; omega)), (Keys.loc (hi _ (m.2.1 _ rfl))).1]
    · have := (List.mem_zipIdx (m.2.2 _ rfl)).1
      have := ou _ (m.2.2 _ rfl)
      simp only [c 1 (by first | omega | (unfold Req.Uses at *; omega)), c 2 (by first | omega | (unfold Req.Uses at *; omega)), c 3 (by first | omega | (unfold Req.Uses at *; omega)), c 4 (by first | omega | (unfold Req.Uses at *; omega)), r, this.1, this.2.1, this.2.2.1]
  have sp : ∀ j < q.c P, vacantβ P H' K q z id j = vacantβ P H K q z id j := fun j hj => by
    unfold vacantβ; rw [it]
    exact List.map_congr_left fun i hi => co 5 (by first | omega | (unfold Req.Uses at *; omega)) i (by
      have := List.mem_range.1 hi; have := Nat.mul_le_mul_right P.C hj
      simp [chunk, items, order, Nat.succ_mul, Req.Uses, Req.n] at *; omega)
  have d : ∀ j < q.c P, dcell P H' K q z id j = dcell P H K q z id j := fun j hj => by
    simp only [dcell, it, sp j hj, r, cl, co 6 (by first | omega | (unfold Req.Uses at *; omega)) j (by first | omega | (unfold Req.Uses at *; omega)), co 7 (by first | omega | (unfold Req.Uses at *; omega)) 0 (by first | omega | (unfold Req.Uses at *; omega)),
      co 7 (by first | omega | (unfold Req.Uses at *; omega)) 2 (by first | omega | (unfold Req.Uses at *; omega))]
  have mem : ∀ j < q.c P, dcell P H K q z id j ∈ (plan P H K q z id memo).run.cells := fun j hj =>
    List.mem_map_of_mem (List.mem_range.2 hj)
  have po : ∀ j < q.c P, popen P H' K q z id j = popen P H K q z id j := fun j hj => by
    rw [popen, d j hj]; exact (ru.op _ (mem j hj)).1
  have pc : ∀ j < q.c P, pcell P H' K q z id j = pcell P H K q z id j := fun j hj => by
    have a : H' .rng [coin H K q z 6 j, 0, q.c P] = H .rng [coin H K q z 6 j, 0, q.c P] := ru.rng _ (mem j hj)
    have b : (vacantβ P H K q z id j).map (fun b => H' .ak [K.avk, b]) =
        (vacantβ P H K q z id j).map fun b => H .ak [K.avk, b] :=
      List.map_congr_left fun b hb => ru.ak _ (mem j hj) b (List.mem_append_right _ hb)
    have c : (if j + 1 = q.c P then H' .own [coin H K q z 7 2, q.pks] else 0) =
        if j + 1 = q.c P then H .own [coin H K q z 7 2, q.pks] else 0 := by
      split
      · exact ru.fee _ (mem j hj) ⟨q.pks, coin H K q z 7 2, q.w, q.cap⟩ (by simp [dcell, *])
      · rfl
    simp only [pcell, it, sp j hj, r, cl, g, co 6 (by first | omega | (unfold Req.Uses at *; omega)) j (by first | omega | (unfold Req.Uses at *; omega)), co 7 (by first | omega | (unfold Req.Uses at *; omega)) 1 (by first | omega | (unfold Req.Uses at *; omega)),
      co 7 (by first | omega | (unfold Req.Uses at *; omega)) 2 (by first | omega | (unfold Req.Uses at *; omega)), po _ (Nat.mod_lt _ (by omega : 0 < q.c P)), cid, a, b, c]
  unfold plan
  simp only [Plan.mk.injEq, Run.mk.injEq, Eff.mk.injEq, true_and]
  refine ⟨List.map_congr_left fun j hj => pc j (List.mem_range.1 hj), ⟨List.map_congr_left fun j hj => ?_,
    List.map_congr_left fun j hj => d j (List.mem_range.1 hj)⟩, funext fun s => List.map_congr_left fun j hj => ?_⟩
  all_goals have hj := List.mem_range.1 hj
  · rw [po j hj]; exact (ru.op _ (mem j hj)).2.2
  · rw [po j hj, pc j hj, d j hj]; congr 1; exact (ru.op _ (mem j hj)).2.1
theorem evid_loc {ch : Chain} {N fs} (a : AnL P H H' ch) (h : FullL H H' N fs) (s : ∀ f < ep P ch.length, f ∈ fs) :
    evid P H' ch N = evid P H ch N := by
  unfold evid; simp only [h.cm, a.p1]; split
  · congr 1
    refine List.filterMap_congr fun f hf => ?_
    have : f < ep P ch.length := by have := List.mem_range'_1.1 hf; omega
    rw [h.nf f (s f this), a.rd _ f this]
  · rfl
theorem build_loc {sig ch ℓ fee} (h : Agree H H' (planCalls P H K q z memo sig ch ℓ fee))
    (a : AnL P H H' (ch.take ℓ)) (hc : 0 < q.c P) :
    build P H' (plan P H K q z id memo) sig (ch.take ℓ) fee = build P H (plan P H K q z id memo) sig (ch.take ℓ) fee := by
  simp only [planCalls, WForm.calls, ag_append, ag_flat] at h
  obtain ⟨⟨⟨-, hi⟩, -⟩, hv, -⟩ := h
  have f := WForm.locV hv
  have l1 : (plan P H K q z id memo).run.eff.c = q.c P := by simp [plan, Eff.c]
  have l2 : (plan P H K q z id memo).cells.length = q.c P := by simp [plan]
  have pi := @plan_ins P H K q z memo
  generalize plan P H K q z id memo = p at *
  have v : ∀ j (hj : j < p.cells.length), ((build P H p sig (ch.take ℓ) fee).v j).toCell = p.cells[j] := by
    intro j hj; simp [build, WForm.v, List.getD, hj]
  unfold build
  simp only [WForm.mk.injEq, Form.mk.injEq, true_and, and_true, a.rt, a.hist]
  refine ⟨⟨List.flatMap_congr fun c hc => List.map_congr_left fun x hx => ?_, ?_⟩, List.map_congr_left fun c hc => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
    have := (f.w 0 j (by show j < p.run.eff.c; omega)).act
    rw [v j hj] at this; exact (this x hx).2.2
  · have := f.chg (by show 0 < p.run.eff.c; omega)
    have e := v (p.run.eff.c - 1) (by omega)
    have e2 : p.cells.getD (p.run.eff.c - 1) default = p.cells[p.run.eff.c - 1]'(by omega) := by
      simp [List.getD, show p.run.eff.c - 1 < p.cells.length by omega]
    rw [e2, ← e]; exact this
  · congr 1
    refine List.map_congr_left fun N hN => ?_
    obtain ⟨x, hx, rfl⟩ := pi hc hN
    exact evid_loc a (Keys.loc (hi x hx)).2.2 fun f hf => ep_mem (ℓ := (ch.take ℓ).length) (by simp) (by omega)
end
end PrunedLedger
