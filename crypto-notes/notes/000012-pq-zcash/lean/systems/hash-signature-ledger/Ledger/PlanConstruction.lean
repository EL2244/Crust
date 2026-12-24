import Ledger.FormActions
/-! What holds of a plan by construction, for any H. -/
namespace PrunedLedger
variable {P : Params} {H : Hash Nat} {S : Scheme Nat} {K : Keys Nat} {q : Req Nat} {z : Nat}
  {dec : Nat → Nat} {memo : List Nat}

theorem order_perm : (order H K q z dec).Perm (q.ins.map Sum.inl ++ q.outs.map Sum.inr).zipIdx :=
  List.perm_insertionSort _ _
theorem order_fst : ((order H K q z dec).map (·.1)).Perm (q.ins.map Sum.inl ++ q.outs.map Sum.inr) := by
  simpa using (order_perm (H := H) (K := K) (q := q) (z := z) (dec := dec)).map Prod.fst
theorem order_len : (order H K q z dec).length = q.n := by simpa [Req.n] using order_perm.length_eq
theorem items_len : (items H K q z dec).length = q.n := by simp [items, order_len]
theorem order_inl {y i} (h : (Sum.inl y, i) ∈ order H K q z dec) : y ∈ q.ins := by
  simpa using order_fst.mem_iff.1 (List.mem_map_of_mem h)
theorem order_inr {y i} (h : (Sum.inr y, i) ∈ order H K q z dec) : y ∈ q.outs := by
  simpa using order_fst.mem_iff.1 (List.mem_map_of_mem h)
theorem full_note (ok : q.Ok P H K) {y} (h : y ∈ q.ins) : (K.full H y.1 y.2).note H = y.2 := by
  have := ok.2.2.2.2.2.2.2.2.1 y h
  simp only [Full.note, ← this]; rfl
theorem item_ok (ok : q.Ok P H K) {it} (h : it ∈ items H K q z dec) :
    it.act.ak = H .ak [K.avk, it.β] ∧ it.d.spend = it.act.isSpend ∧ it.d.θ = it.act.θ ∧
    it.d.N.tri H = it.act.tri H (rho H K q z dec) ∧ it.d.N.v = it.act.v ∧ it.act.v ≤ P.M := by
  obtain ⟨⟨x, i⟩, hx, rfl⟩ := List.mem_map.1 h
  rcases x with ⟨k, N⟩ | ⟨pk, v⟩
  · have m := order_inl hx
    exact ⟨rfl, rfl, rfl, by simp only [Act.tri, Full.tri, full_note ok m], rfl, ok.2.2.2.1 _ m⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, ok.2.2.2.2.1 _ (order_inr hx)⟩
theorem items_net (ok : q.Ok P H K) :
    ((items H K q z dec).map fun i => i.act.net).sum = q.vb + q.w := by
  have : (items H K q z dec).map (fun i => i.act.net) = ((order H K q z dec).map (·.1)).map
      (Sum.elim (fun x => (x.2.v : Int)) fun x => -(x.2 : Int)) := by
    simp only [items, List.map_map]; apply List.map_congr_left
    rintro ⟨x | x, i⟩ _ <;> rfl
  rw [this, (order_fst.map _).sum_eq, ← ok.2.2.2.2.2.2.2.2.2.1]
  have a : ∀ l : List (Nat × Note Nat), (l.map fun x => (x.2.v : Int)).sum = (l.map (·.2.v)).sum := by
    intro l; induction l <;> simp_all
  have b : ∀ l : List (Nat × Nat), (l.map fun x => -(x.2 : Int)).sum = -((l.map (·.2)).sum : Nat) := by
    intro l; induction l <;> simp_all; ring
  simp only [List.map_append, List.map_map, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    List.sum_append, a, b]
  ring
theorem chunk_sub {α} {l : List α} {j a} (h : a ∈ chunk P l j) : a ∈ l :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)
theorem chunk_len {α} {l : List α} {j} : (chunk P l j).length ≤ P.C := by simp [chunk]
theorem chunk_map {α β} (f : α → β) (l : List α) (j) : chunk P (l.map f) j = (chunk P l j).map f := by
  simp [chunk]
theorem mem_chunk (hP : P.Ok) {α} {l : List α} {i} (h : i < l.length) : l[i] ∈ chunk P l (i / P.C) := by
  have a := Nat.div_add_mod i P.C; have b := Nat.mod_lt i hP.C
  rw [Nat.mul_comm] at a
  apply List.mem_of_getElem? (i := i % P.C)
  simp [chunk, List.getElem?_take, b, a, h]
theorem Req.c_pos (hP : P.Ok) (ok : q.Ok P H K) : 0 < q.c P := by
  apply Nat.div_pos _ hP.C; have := ok.1; omega
theorem Req.le_cC (hP : P.Ok) : q.n ≤ q.c P * P.C := by
  have := Nat.div_add_mod (q.n + P.C - 1) P.C
  have := Nat.mod_lt (q.n + P.C - 1) hP.C
  rw [Nat.mul_comm, Req.c]; omega
theorem first_left {α β γ} : ∀ l : List ((α ⊕ β) × γ), (∃ y i, (Sum.inl y, i) ∈ l) →
    ∃ y i, l.findSome? (·.1.getLeft?) = some y ∧ l[l.findIdx (·.1.isLeft)]? = some (.inl y, i)
  | [], h => by simp at h
  | (.inl y, i) :: l, _ => ⟨y, i, rfl, by simp [List.findIdx_cons]⟩
  | (.inr y, i) :: l, h => by
    simpa [List.findIdx_cons, List.findSome?_cons] using first_left l (by simpa using h)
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
  · simp only [pcell, items, chunk_map, List.map_map]; exact List.mem_map.2 ⟨_, m, rfl⟩
  · simp only [Full.cm, Full.tri, full_note ok (order_inl (chunk_sub m))]

theorem pred_mod {j c : Nat} (h : j < c) : (j + c - 1) % c = if j = 0 then c - 1 else j - 1 := by
  split
  · subst j; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [show j + c - 1 = j - 1 + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
theorem pcell_aks (ok : q.Ok P H K) (j) :
    (pcell P H K q z dec j).aks = (dcell P H K q z dec j).β.map fun b => H .ak [K.avk, b] := by
  simp only [pcell, dcell, Cell.aks, List.map_append, List.map_map]; congr 1
  exact List.map_congr_left fun it h => (item_ok ok (chunk_sub h)).1
theorem dcell_β (j) : (dcell P H K q z dec j).β.length = P.C := by
  have := chunk_len (P := P) (l := items H K q z dec) (j := j)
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
    have s : ∀ j, (((items H K q z dec).take ((j + 1) * P.C)).map fun i => i.act.net).sum =
        (((items H K q z dec).take (j * P.C)).map fun i => i.act.net).sum +
        ((chunk P (items H K q z dec) j).map fun i => i.act.net).sum := by
      intro j; rw [Nat.succ_mul, List.take_add]; simp [chunk]
    simp only [pcell, popen, Run.opening, dcell, Cell.net, pred_mod hj, List.map_map, Function.comp_def]
    rcases j with _ | j
    · rw [if_pos rfl, show q.c P - 1 + 1 = q.c P by omega,
        List.take_of_length_le (i := q.c P * P.C) (by rw [items_len]; exact q.le_cC hP), t, s]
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
    (chunk P (items H K q z dec) j).map f) = (items H K q z dec).map f := by
  rw [← List.map_flatMap, chunks_eq (by rw [items_len]; exact q.le_cC hP)]
/-- the device accepts the plan of every valid request -/
theorem plan_device (hP : P.Ok) (ok : q.Ok P H K) : (pl).run.Ok P H := by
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
  refine ⟨⟨hc, plan_c.ge, by simp [plan], ?_⟩, fun _ => net.le, by simp [lf], fun _ => net.le⟩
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
    (items H K q z dec).map fun i => i.act.pair H (rho H K q z dec) (ep P ch.length) := by
  simp only [build, plan, List.flatMap_map, pcell, List.map_map]; exact flat_items hP _
theorem build_acts (hP : P.Ok) : (Y).acts = (items H K q z dec).map (·.act) := by
  rw [WForm.acts, build_c, ← flat_items hP]
  exact List.flatMap_congr fun j hj => by rw [build_v (List.mem_range.1 hj)]; rfl
theorem build_N1 (hP : P.Ok) (ok : q.Ok P H K) : N1 P (Y).toForm :=
  ⟨ok.1, ok.2.1, by rw [build_pairs hP]; simp [items_len, build, plan], build_c, ok.2.2.1⟩
theorem build_S (hS : S.Correct) {r} (hr : K.avk = S.pub r) (hs : sig = S.sign r ((pl).run.msg H)) :
    (Y).WitS P H S := by
  intro j hj; rw [build_c] at hj
  have : (Y).s j = ⟨K.avk, (pcell P H K q z dec j).γ,
      (popen P H K q z dec j).rest H, (dcell P H K q z dec j).β, 0, q.c P, sig⟩ := by
    simp [build, WForm.s, plan, List.getD, hj]
  rw [this]
  exact ⟨⟨dcell_β _, plan_a hj⟩, ⟨Nat.zero_le _, hj⟩, by rw [hs, hr]; exact hS _ _⟩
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
  have : Cell.ins { (default : Cell Nat) with acts := (items H K q z dec).map (·.act) } =
      ((order H K q z dec).map (·.1)).filterMap
        (Sum.elim (fun x => some (K.full H x.1 x.2)) fun _ => none) := by
    simp only [Cell.ins, items, List.filterMap_map]; apply List.filterMap_congr
    rintro ⟨x | x, i⟩ _ <;> rfl
  rw [this]
  refine (order_fst.filterMap _).trans (.of_eq ?_)
  simp [List.filterMap_map, Function.comp_def]
/-- pads differ because coins do -/
theorem build_pads (hP : P.Ok) (hH : Inj H) : (((Y).outs H).map (·.ψ)).Nodup := by
  have : (Y).outs H = ((items H K q z dec).filter (!·.act.isSpend)).map
      (·.act.tri H (rho H K q z dec)) := by
    rw [← chunks_eq (P := P) (l := items H K q z dec) (by rw [items_len]; exact q.le_cC hP),
      WForm.outs, build_c, List.filter_flatMap, List.map_flatMap]
    exact List.flatMap_congr fun j hj => by
      rw [build_v (List.mem_range.1 hj)]; simp [Cell.outs, pcell, List.filter_map, Function.comp_def]
  have nd : ((order H K q z dec).map (·.2)).Nodup :=
    (order_perm.map Prod.snd).nodup_iff.2 (by simp [List.nodup_range'])
  rw [this, items, List.filter_map, List.map_map, List.map_map, List.Nodup, List.pairwise_map,
    List.pairwise_filter]
  refine (List.pairwise_map.1 nd).imp ?_
  rintro ⟨x | x, i⟩ ⟨y | y, k⟩ h <;>
    simp [Act.isSpend, Act.tri, hH.eq, coin, coinArgs] at h ⊢
  exact h
end PrunedLedger
