import InBand.RecursiveScheme
import Ledger.ProveEvidence
/-! Plan and Evid for Ok' (the test of distinct cm is not used). -/
namespace PrivacyGame.Recursive
open PrunedLedger
variable {P : Params} {H : Hash Nat} {S : PrunedLedger.Scheme Nat} {K : Keys Nat} {q : Req Nat} {z : Nat}
  {dec : Nat → Nat} {memo : List Nat}
theorem full_note (ok : Ok' P H K q) {y} (h : y ∈ q.ins) : (K.full H y.1 y.2).note H = y.2 := by
  have := ok.2.2.2.2.2.2.2.2.1 y h
  simp only [Full.note, ← this]; rfl
theorem item_ok (ok : Ok' P H K q) {it} (h : it ∈ items H K q z dec) :
    it.act.ak = H .ak [K.avk, it.β] ∧ it.d.spend = it.act.isSpend ∧ it.d.θ = it.act.θ ∧
    it.d.N.tri H = it.act.tri H (rho H K q z dec) ∧ it.d.N.v = it.act.v ∧ it.act.v ≤ P.M := by
  obtain ⟨⟨x, i⟩, hx, rfl⟩ := List.mem_map.1 h
  rcases x with ⟨k, N⟩ | ⟨pk, v⟩
  · have m := order_inl hx
    exact ⟨rfl, rfl, rfl, by simp only [Act.tri, Full.tri, full_note ok m], rfl, ok.2.2.2.1 _ m⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, ok.2.2.2.2.1 _ (order_inr hx)⟩
theorem items_net (ok : Ok' P H K q) :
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
theorem c_pos (hP : P.Ok) (ok : Ok' P H K q) : 0 < q.c P := by
  apply Nat.div_pos _ hP.C; have := ok.1; omega
theorem clear_ok (hP : P.Ok) (ok : Ok' P H K q) : clearAt P H K q z dec < q.c P ∧
    ((∃ N ∈ (pcell P H K q z dec (clearAt P H K q z dec)).ins, ground H K q z dec = N.cm H) ∨
      (q.id ≠ 0 ∧ ground H K q z dec = H .pub [q.id])) := by
  by_cases hid : q.id ≠ 0
  · simp [clearAt, ground, hid, c_pos hP ok]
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
theorem pcell_aks (ok : Ok' P H K q) (j) :
    (pcell P H K q z dec j).aks = (dcell P H K q z dec j).β.map fun b => H .ak [K.avk, b] := by
  simp only [pcell, dcell, Cell.aks, List.map_append, List.map_map]; congr 1
  exact List.map_congr_left fun it h => (item_ok ok (chunk_sub h)).1
theorem popen_eq (hP : P.Ok) (ok : Ok' P H K q) {j} (hj : j < q.c P) : popen P H K q z dec j =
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
section
variable {sig : Nat} {ch : Chain} {fee : Nat}
local notation "Y" => build P H (plan P H K q z dec memo) sig ch fee
theorem build_V (hP : P.Ok) (ok : Ok' P H K q) (he : ep P ch.length ≤ q.eb) (hf : fee ≤ q.cap) {j}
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
end
theorem build_iff (hP : P.Ok) {c : Chain} (hc : Rules P c) (ok : Ok' P H K q) {sig fee} :
    (build P H (plan P H K q z dec memo) sig c fee).WitV P H (anchor P H c) ↔
    ep P c.length ≤ q.eb ∧ fee ≤ q.cap ∧ ∀ x ∈ (plan P H K q z dec memo).cells,
      (∀ N ∈ x.ins, Found P H c N) ∧
      (x.ins.map fun N => ep P c.length - born c (N.cm H) / P.E).sum ≤ P.K := by
  have hc0 := c_pos hP ok
  have key : ∀ (x : Cell Nat) (i : Inst), i.e = ep P c.length →
      let w : Wit := ⟨x, rt P H c, hist P H c, x.ins.map (evid P H c)⟩
      (V7 P H w ∧ V8 P H i w ↔ (∀ N ∈ x.ins, Found P H c N) ∧
        (x.ins.map fun N => ep P c.length - born c (N.cm H) / P.E).sum ≤ P.K) := by
    intro x i e w
    have s : w.spends = x.ins.map fun N => (N, evid P H c N) := by
      simp only [w, Wit.spends]; induction x.ins <;> simp_all
    have t : (∀ N ∈ x.ins, Found P H c N) → w.ev.map (·.reads.length) =
        x.ins.map fun N => ep P c.length - born c (N.cm H) / P.E := fun h => by
      simp only [w, List.map_map]; exact List.map_congr_left fun N m => evid_len (h N m)
    simp only [V7, V8, s, List.forall_mem_map, e]
    constructor
    · rintro ⟨⟨_, a⟩, b, d⟩
      have := fun N m => (evid_iff hP hc).1 ⟨a N m, b N m⟩
      exact ⟨this, t this ▸ d⟩
    · rintro ⟨a, d⟩
      have := fun N m => (evid_iff hP hc).2 (a N m)
      exact ⟨⟨by simp [w], fun N m => (this N m).1⟩, fun N m => (this N m).2, (t a).symm ▸ d⟩
  simp only [WForm.WitV, build_c]
  constructor
  · intro h
    have a := (h 0 hc0).2.2.2.2.1.2.1
    have b := ((h (q.c P - 1) (by omega)).2.2.2.2.1.2.2 (fee, _)
      (by simp only [Form.inst, build_c]; rw [if_pos (by omega)]; rfl)).1
    rw [build_v hc0] at a; rw [build_v (by omega)] at b
    refine ⟨a, by simpa [pcell, show q.c P - 1 + 1 = q.c P by omega] using b, fun x hx => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have hj := List.mem_range.1 hj
    have := (h j hj).2.2.2.2.2.2; rw [build_v hj] at this
    exact (key _ _ rfl).1 this
  · rintro ⟨a, b, h⟩ j hj
    obtain ⟨v1, v2, v3, v4, v5, v6⟩ := build_V (z := z) (dec := dec) (memo := memo) (sig := sig) hP ok a b hj
    refine ⟨v1, v2, v3, v4, v5, v6, ?_⟩
    rw [build_v hj]
    exact (key _ _ rfl).2 (h _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))
end PrivacyGame.Recursive
