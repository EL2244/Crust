import PrunedLedger.CoinPlans
import Ledger.Liveness
import Ledger.LiftedAnchorProofs
/-! Plans and evidence for a table of coins and for chains with rows -/
namespace PrunedLedger.M
variable {P : Params} {H : Hash Nat} {S : Scheme Nat} {K : Keys Nat} {q : Req Nat} {z : Nat → Nat → Nat}
  {dec : Nat → Nat} {memo : List Nat}

theorem order_perm : (order H K q z dec).Perm (q.ins.map Sum.inl ++ q.outs.map Sum.inr).zipIdx :=
  List.perm_insertionSort _ _
theorem order_fst : ((order H K q z dec).map (·.1)).Perm (q.ins.map Sum.inl ++ q.outs.map Sum.inr) := by
  simpa using (order_perm (H := H) (K := K) (q := q) (z := z) (dec := dec)).map Prod.fst
theorem order_len : (order H K q z dec).length = q.n := by simpa [Req.n] using order_perm.length_eq
theorem pitems_len : (pitems H K q z dec).length = q.n := by simp [pitems, order_len]
theorem order_inl {y i} (h : (Sum.inl y, i) ∈ order H K q z dec) : y ∈ q.ins := by
  simpa using order_fst.mem_iff.1 (List.mem_map_of_mem h)
theorem order_inr {y i} (h : (Sum.inr y, i) ∈ order H K q z dec) : y ∈ q.outs := by
  simpa using order_fst.mem_iff.1 (List.mem_map_of_mem h)
theorem item_ok (ok : q.Ok P H K) {it} (h : it ∈ pitems H K q z dec) :
    it.act.ak = H .ak [K.avk, it.β] ∧ it.d.spend = it.act.isSpend ∧ it.d.θ = it.act.θ ∧
    it.d.N.tri H = it.act.tri H (rho H K q z dec) ∧ it.d.N.v = it.act.v ∧ it.act.v ≤ P.M := by
  obtain ⟨⟨x, i⟩, hx, rfl⟩ := List.mem_map.1 h
  rcases x with ⟨k, N⟩ | ⟨pk, v⟩
  · have m := order_inl hx
    exact ⟨rfl, rfl, rfl, by simp only [Act.tri, Full.tri, full_note ok m], rfl, ok.2.2.2.1 _ m⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, ok.2.2.2.2.1 _ (order_inr hx)⟩
theorem items_net (ok : q.Ok P H K) :
    ((pitems H K q z dec).map fun i => i.act.net).sum = q.vb + q.w := by
  have : (pitems H K q z dec).map (fun i => i.act.net) = ((order H K q z dec).map (·.1)).map
      (Sum.elim (fun x => (x.2.v : Int)) fun x => -(x.2 : Int)) := by
    simp only [pitems, List.map_map]; apply List.map_congr_left
    rintro ⟨x | x, i⟩ _ <;> rfl
  rw [this, (order_fst.map _).sum_eq, ← ok.2.2.2.2.2.2.2.2.2.1]
  have a : ∀ l : List (Nat × Note Nat), (l.map fun x => (x.2.v : Int)).sum = (l.map (·.2.v)).sum := by
    intro l; induction l <;> simp_all
  have b : ∀ l : List (Nat × Nat), (l.map fun x => -(x.2 : Int)).sum = -((l.map (·.2)).sum : Nat) := by
    intro l; induction l <;> simp_all; ring
  simp only [List.map_append, List.map_map, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    List.sum_append, a, b]
  ring
theorem clear_ok (hP : P.Ok) (ok : q.Ok P H K) : clearAt P H K q z dec < q.c P ∧
    ((∃ N ∈ (pcell P H K q z dec (clearAt P H K q z dec)).ins, ground H K q z dec = N.cm H) ∨
      (q.id ≠ 0 ∧ ground H K q z dec = H .pub [q.id])) := by
  by_cases hid : q.id ≠ 0
  · simp [clearAt, ground, hid, Req.c_pos hP ok]
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (ok.2.2.2.2.2.2.2.2.2.2.resolve_right hid)
  obtain ⟨y, i, a, b⟩ := first_left (order H K q z dec) (by
    have : Sum.inl y ∈ (order H K q z dec).map (·.1) := order_fst.mem_iff.2 (by simp [hy])
    obtain ⟨x, hx, e⟩ := List.mem_map.1 this; exact ⟨y, x.2, e ▸ hx⟩)
  obtain ⟨lt, b⟩ := List.getElem?_eq_some_iff.1 b
  have m := mem_chunk hP lt; rw [b] at m
  simp only [clearAt, ground, if_neg hid, a]
  refine ⟨(Nat.div_lt_iff_lt_mul hP.C).2 (by rw [order_len] at lt; have := q.le_cC hP; omega), .inl
    ⟨K.full H y.1 y.2, Cell.mem_ins.2 ⟨coin H K q z 1 i, ?_⟩, ?_⟩⟩
  · simp only [pcell, pitems, chunk_map, List.map_map]; exact List.mem_map.2 ⟨_, m, rfl⟩
  · simp only [Full.cm, Full.tri, full_note ok (order_inl (chunk_sub m))]

theorem pcell_aks (ok : q.Ok P H K) (j) :
    (pcell P H K q z dec j).aks = (dcell P H K q z dec j).β.map fun b => H .ak [K.avk, b] := by
  simp only [pcell, dcell, Cell.aks, List.map_append, List.map_map]; congr 1
  exact List.map_congr_left fun it h => (item_ok ok (chunk_sub h)).1
theorem dcell_β (j) : (dcell P H K q z dec j).β.length = P.C := by
  have := chunk_len (P := P) (l := pitems H K q z dec) (j := j)
  simp [dcell, vacantβ]; omega
theorem popen_eq (hP : P.Ok) (ok : q.Ok P H K) {j} (hj : j < q.c P) : popen P H K q z dec j =
    (pcell P H K q z dec j).opening P H (if j = 0 then q.vb else 0) (j + 1 = q.c P) := by
  simp only [popen, Run.opening, Cell.opening, Opening.mk.injEq, Cell.rk, pcell_aks ok]
  refine ⟨rfl, ?_, rfl, ?_, ?_, rfl⟩
  · simp only [DCell.bArgs, Cell.bArgs]; congr 2
    · simp only [pcell, dcell, List.map_map]; apply List.map_congr_left; intro it h
      obtain ⟨_, a, b, c, _⟩ := item_ok ok (chunk_sub h); simp only [Function.comp, a, b, c]
    · by_cases l : j + 1 = q.c P <;> simp [pcell, dcell, l, FeeNote.κ]
  · have t := items_net (z := z) (dec := dec) ok
    have s : ∀ j, (((pitems H K q z dec).take ((j + 1) * P.C)).map fun i => i.act.net).sum =
        (((pitems H K q z dec).take (j * P.C)).map fun i => i.act.net).sum +
        ((chunk P (pitems H K q z dec) j).map fun i => i.act.net).sum := by
      intro j; rw [Nat.succ_mul, List.take_add]; simp [chunk]
    simp only [pcell, popen, Run.opening, dcell, Cell.net, pred_mod hj, List.map_map, Function.comp_def]
    rcases j with _ | j
    · rw [if_pos rfl, show q.c P - 1 + 1 = q.c P by omega,
        List.take_of_length_le (i := q.c P * P.C) (by rw [pitems_len]; exact q.le_cC hP), t, s]
      by_cases l : 0 + 1 = q.c P <;> simp only [l, Nat.zero_mul, List.take_zero, List.map_nil,
        List.sum_nil, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> omega
    · rw [s (j + 1)]
      have : ¬ j + 1 = q.c P := by omega
      by_cases l : j + 1 + 1 = q.c P <;> simp only [l, this, Nat.add_sub_cancel, Nat.succ_ne_zero,
        decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> omega
  · simp only [pcell, popen, Run.opening, dcell, Cell.owed, pred_mod hj]
    generalize clearAt P H K q z dec = k
    congr 1; rw [Bool.eq_iff_iff]
    rcases j with _ | j
    · simp; omega
    · by_cases h : j < k <;> simp [h] <;> omega

local notation "pl" => plan P H K q z dec memo
theorem plan_c : (pl).run.eff.c = q.c P := by simp [plan, Eff.c]
theorem plan_a {j} (hj : j < q.c P) : (pl).run.eff.a j = (popen P H K q z dec j).desc H := by
  simp [plan, Eff.a, List.getD, hj]
theorem plan_cell {j} (hj : j < q.c P) : (pl).cells.getD j default = pcell P H K q z dec j := by
  simp [plan, List.getD, hj]
theorem flat_items (hP : P.Ok) {β} (f : Item Nat → β) : ((List.range (q.c P)).flatMap fun j =>
    (chunk P (pitems H K q z dec) j).map f) = (pitems H K q z dec).map f := by
  rw [← List.map_flatMap, chunks_eq (by rw [pitems_len]; exact q.le_cC hP)]
/-- the device accepts the plan of an ok request under ok parameters, with its last fee and net q.vb -/
theorem plan_device (hP : P.Ok) (ok : q.Ok P H K) : (pl).run.D1 P H ∧ (pl).run.lastFee = some ⟨q.pks, z 7 2, q.w, q.cap⟩ ∧
    (pl).run.net = q.vb := by
  have hc := Req.c_pos hP ok
  have lf : (pl).run.lastFee = some ⟨q.pks, coin H K q z 7 2, q.w, q.cap⟩ := by
    simp [plan, Run.lastFee, List.getLast?_range, hc.ne', dcell, show q.c P - 1 + 1 = q.c P by omega]
  have net : (pl).run.net = q.vb := by
    have t := items_net (z := z) (dec := dec) ok
    rw [Run.net, lf]
    simp only [plan, List.flatMap_map, dcell, flat_items hP, List.map_map]
    rw [List.map_congr_left (g := fun i => i.act.net), t]
    · simp
    · intro it h; obtain ⟨_, a, _, _, b, _⟩ := item_ok ok h; simp [Act.net, a, b]
  refine ⟨⟨hc, plan_c.ge, by simp [plan], ?_⟩, lf, net⟩
  rintro ⟨c, j⟩ hx
  have := List.mem_zipIdx_iff_getElem?.1 hx
  simp only [plan, List.getElem?_map, Option.map_eq_some_iff] at this
  obtain ⟨i, hi, rfl⟩ := this
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
  simp only [List.length_range, List.getElem_range] at lt ⊢
  exact ⟨by simpa [dcell] using chunk_len, dcell_β _, (plan_a lt).symm⟩

variable {sig : Nat} {ch : Chain} {fee : Nat}
local notation "Y" => build P H (plan P H K q z dec memo) sig ch fee
theorem build_c : (Y).eff.c = q.c P := plan_c
theorem build_v {j} (hj : j < q.c P) : (Y).v j = ⟨pcell P H K q z dec j, rt P H ch, hist P H ch,
    (pcell P H K q z dec j).ins.map (evid P H ch)⟩ := by
  simp [build, WForm.v, plan, List.getD, hj]
theorem build_pairs (hP : P.Ok) : (Y).pairs =
    (pitems H K q z dec).map fun i => i.act.pair H (rho H K q z dec) (ep P ch.length) := by
  simp only [build, plan, List.flatMap_map, pcell, List.map_map]; exact flat_items hP _
theorem build_acts (hP : P.Ok) : (Y).acts = (pitems H K q z dec).map (·.act) := by
  rw [WForm.acts, build_c, ← flat_items hP]
  exact List.flatMap_congr fun j hj => by rw [build_v (List.mem_range.1 hj)]; rfl
theorem build_N1 (hP : P.Ok) (ok : q.Ok P H K) : N1 P (Y).toForm :=
  ⟨ok.1, ok.2.1, by rw [build_pairs hP]; simp [pitems_len, build, plan], build_c, ok.2.2.1⟩
theorem build_V (hP : P.Ok) (ok : q.Ok P H K) (he : ep P ch.length ≤ q.eb) (hf : fee ≤ q.cap) {j}
    (hj : j < q.c P) : let x := (Y).inst P (anchor P H ch) j; let w := (Y).v j
    V1 H x w ∧ V2 H x w ∧ V3 P H x w ∧ V4 H x w ∧ V5 P H x w ∧ V6 H x w := by
  have cl := clear_ok (z := z) (dec := dec) hP ok
  rw [build_v hj]
  simp only [Form.inst, build_c]
  refine ⟨rfl, ⟨Bool.toNat_le _, ?_, (plan_a (Nat.mod_lt _ (by omega))).symm⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_, fun _ => rfl, ?_⟩, ⟨?_, he, ?_⟩, ?_⟩
  · simp only [pcell, popen, Run.opening, dcell]; omega
  · rw [pcell_aks ok, List.length_map, dcell_β]
  · refine Eq.trans ?_ (plan_a hj).symm
    rw [popen_eq hP ok hj]; congr 2
    · split <;> rfl
    · by_cases l : j + 1 = q.c P <;> simp [l]
  · simp [pcell]
  · simp only [pcell, popen, Run.opening, dcell, pred_mod hj]; have := cl.1; simp; rintro rfl; simp; omega
  · intro h
    have e : j = clearAt P H K q z dec := by simpa [pcell] using h
    have g : (pcell P H K q z dec j).g = ground H K q z dec := by simp [pcell, e]
    refine ⟨by simp [pcell, e, rho], ?_⟩
    rw [g]; exact e ▸ cl.2
  · intro a ha; obtain ⟨it, h, rfl⟩ := List.mem_map.1 ha; exact (item_ok ok (chunk_sub h)).2.2.2.2.2
  · intro l hl
    simp only [Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at hl
    obtain ⟨e, rfl⟩ := hl
    have := ok.2.2.2.2.2.1; have := ok.2.2.2.2.2.2.1
    refine ⟨by simpa [pcell, e, build], by simpa [pcell, e], by simpa [pcell, e], ?_⟩
    simp only [build, plan_c, show q.c P - 1 = j by omega, plan_cell hj]
  · simp only [V6, build_pairs hP, chunk_map, pcell, List.map_map]; rfl
theorem build_ins (hP : P.Ok) : (Y).ins.Perm (q.ins.map fun x => K.full H x.1 x.2) := by
  have : (Y).ins = Cell.ins { (default : Cell Nat) with acts := (Y).acts } := by
    simp only [WForm.ins, WForm.acts, Cell.ins, List.filterMap_flatMap]
  rw [this, build_acts hP]
  have : Cell.ins { (default : Cell Nat) with acts := (pitems H K q z dec).map (·.act) } =
      ((order H K q z dec).map (·.1)).filterMap
        (Sum.elim (fun x => some (K.full H x.1 x.2)) fun _ => none) := by
    simp only [Cell.ins, pitems, List.filterMap_map]; apply List.filterMap_congr
    rintro ⟨x | x, i⟩ _ <;> rfl
  rw [this]
  refine (order_fst.filterMap _).trans (.of_eq ?_)
  simp [List.filterMap_map, Function.comp_def]
def CoinPlans.s : Act Nat → Option Nat | .out _ _ _ _ s => some s | _ => none
theorem build_ss (hP : P.Ok) (d : ∀ i < q.n, ∀ i' < q.n, z 2 i = z 2 i' → i = i') : ((Y).acts.filterMap CoinPlans.s).Nodup := by
  have nd : ((order H K q z dec).map (·.2)).Nodup :=
    (order_perm.map Prod.snd).nodup_iff.2 (by simp [List.nodup_range'])
  have lt : ∀ x ∈ order H K q z dec, x.2 < q.n := fun x m => by
    simpa [Req.n] using List.snd_lt_of_mem_zipIdx (order_perm.mem_iff.1 m)
  rw [build_acts hP, pitems, List.map_map, List.filterMap_map, List.Nodup, List.pairwise_filterMap]
  refine (List.pairwise_map.1 nd).imp_of_mem ?_
  rintro ⟨x | x, i⟩ ⟨y | y, k⟩ a b h <;> simp [CoinPlans.s, coin]
  exact fun e => h (d _ (lt _ a) _ (lt _ b) e)
theorem ss_psi (hH : Inj H) {X : WForm} (h : (X.acts.filterMap CoinPlans.s).Nodup) : ((X.outs H).map (·.ψ)).Nodup := by
  have : X.outs H = (X.racts.filter (!·.1.isSpend)).map fun x => x.1.tri H x.2 := by
    simp [WForm.outs, WForm.racts, Cell.outs, List.filter_flatMap, List.map_flatMap, List.filter_map, Function.comp_def]
  rw [X.acts_eq, List.filterMap_map, List.Nodup, List.pairwise_filterMap] at h
  rw [this, List.map_map, List.Nodup, List.pairwise_map, List.pairwise_filter]
  refine h.imp ?_
  rintro ⟨x | x, i⟩ ⟨y | y, k⟩ h <;> simp [Act.isSpend, Act.tri, hH.eq, CoinPlans.s] at h ⊢
  exact fun _ => h
abbrev Bnd (P : Params) (c : Chain) : Prop := c.length < 2 ^ P.d' ∧ ∀ b ∈ c, (leaves b).length ≤ P.ν
theorem F_len (hP : P.Ok) {ch : Chain} (h : Bnd P ch) (f) : (F P ch f).length ≤ P.E * P.ν :=
  (F_len' hP h.2 f).trans (Nat.mul_le_mul_right _ (by omega))

theorem readOf_ok (hP : P.Ok) {c : Chain} (hc : Bnd P c) {x f r} (hf : f < ep P c.length)
    (h : readOf P H c x f = some r) : r.Ok P H x f (hist P H c) ∧ x ∉ 0 :: F P c f := by
  simp only [readOf, Option.ite_none_left_eq_some, Option.map_eq_some_iff] at h
  obtain ⟨n, g, hg, rfl⟩ := h
  have p := List.find?_some hg; have m := List.mem_of_find?_eq_some hg
  simp only [decide_eq_true_eq] at p
  have e : (files P H c (ep P c.length)).getD f [] = file H (F P c f) := by simp [files, List.getD, hf]
  obtain ⟨a, b⟩ := paths_complete (P := P) (H .hn) (ls := files P H c (ep P c.length)) (i := f)
    (x := H .gap [g.1, g.2])
    (by have := hc.1; have := ep_le (P := P) (le_refl c.length); have := Nat.div_le_self c.length P.E
        simp [files]; omega) (by simpa [files])
    (by rw [e]; have := gaps_len (F P c f); have := F_len hP hc f; have := hP.cap; simp [file]; omega)
    (by rw [e]; exact List.mem_map.2 ⟨g, m, rfl⟩)
  exact ⟨⟨b, p.1, p.2, a⟩, by simp [n]; omega⟩
theorem evid_path (hP : P.Ok) {c : Chain} (hc : Bnd P c) {N : Full Nat} (h : born c (N.cm H) < c.length) :
    Climbs P (H .nd) (N.cm H) (evid P H c N).π (rt P H c) ∧
      (evid P H c N).birth P = born c (N.cm H) / P.E := by
  have e : (c.map leaves).getD (born c (N.cm H)) [] = leaves c[born c (N.cm H)] := by simp [List.getD, h]
  obtain ⟨a, b⟩ := paths_complete (P := P) (H .nd) (ls := c.map leaves) (i := born c (N.cm H)) (x := N.cm H)
    (by simpa using hc.1.le) (by simpa)
    (by rw [e]; have := hc.2 _ (List.getElem_mem h); have := hP.cap
        have := Nat.le_mul_of_pos_left P.ν (show 0 < P.E by have := hP.L; omega); omega)
    (by rw [e]; exact of_decide_eq_true (List.findIdx_getElem (w := h)))
  simp only [evid, Evid.birth, if_pos h]; exact ⟨a, by rw [b]⟩
theorem evid_iff (hP : P.Ok) {c : Chain} (hc : Bnd P c) {N : Full Nat} :
    (Climbs P (H .nd) (N.cm H) (evid P H c N).π (rt P H c) ∧ ∀ f < ep P c.length,
      (evid P H c N).birth P ≤ f → ∃ r ∈ (evid P H c N).reads, r.Ok P H (N.nf H f) f (hist P H c)) ↔
    Found P H c N := by
  by_cases h : born c (N.cm H) < c.length
  · obtain ⟨a, b⟩ := evid_path hP hc h
    rw [b]; simp only [evid, if_pos h, List.mem_filterMap, Found, List.mem_range'_1] at a ⊢
    constructor
    · refine fun g => ⟨h, fun f hf => ?_⟩
      obtain ⟨r, ⟨f', hf', e⟩, ok⟩ := g.2 f (by omega) hf.1
      have := readOf_ok hP hc (by omega) e
      rw [← ok.1, this.1.1]; exact this.2
    · refine fun g => ⟨a, fun f h1 h2 => ?_⟩
      obtain ⟨r, e⟩ := readOf_some (H := H) (g.2 f (by omega))
      exact ⟨r, ⟨f, by omega, e⟩, (readOf_ok hP hc h1 e).1⟩
  · have := hP.d; simp [evid, h, Climbs, Found]; omega
theorem ring_nForm (hP : P.Ok) (hH : Inj H) {an X} (r : LiftedAnchors.Ring P H an X) (a : (X.ins.map (·.mk' H)).Nodup)
    (b : ((X.outs H).map (·.ψ)).Nodup) : N3 X.toForm := by
  have po : PairsOk H X := r.pairs hP
  refine List.nodup_append.2 ⟨?_, by simp, fun w m u hu e => ?_⟩
  · rw [Form.shows, (po.perm.flatMap_right _).nodup_iff, List.flatMap_append, List.flatMap_map,
      List.flatMap_map, List.nodup_append]
    refine ⟨List.pairwise_flatMap.2 ⟨fun N _ => by simp [Full.nf_inj hH], (List.pairwise_map.1 a).imp
        fun n => by simp [Full.nf_inj hH, n]⟩, List.pairwise_flatMap.2 ⟨fun t m => by simp [cm_ne_out hH m],
        (List.pairwise_map.1 b).imp_of_mem fun {t u} m m' n => ?_⟩, fun x hx y hy => ?_⟩
    · have : t ≠ u := fun e => n (e ▸ rfl)
      simp [Tri.cm_inj hH, this, n, cm_ne_out hH m', (cm_ne_out hH m).symm]
    · obtain ⟨N, _, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨t, m, hy⟩ := List.mem_flatMap.1 hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact nf_ne_cm hH | exact nf_ne_out hH m
  · rw [List.mem_singleton.1 hu, (r.last hP).2.2.2] at e
    rcases po.shows.1 m with ⟨N, _, rfl | rfl⟩ | ⟨t, n, rfl | rfl⟩
    · exact nf_ne_cm hH e
    · exact nf_ne_cm hH e
    · obtain ⟨x, e1⟩ := outs_pad n
      obtain ⟨y, e2⟩ := r.change_psi hP
      rw [(Tri.cm_inj hH).1 e, e2, hH.eq] at e1; simp at e1
    · exact cm_ne_out hH n e.symm
end PrunedLedger.M
