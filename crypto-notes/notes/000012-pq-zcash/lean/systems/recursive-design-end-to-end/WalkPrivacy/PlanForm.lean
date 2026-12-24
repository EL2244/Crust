import WalkPrivacy.WitnessedForms
import WalkPrivacy.WalletRecord
/-! The form of a plan. -/
namespace WalkPrivacy
open PrunedLedger
variable {U : ℕ} {P : Params} {E : Env U ℕ} {e : Entry U ℕ} {ep fee : ℕ}
theorem pf_c : (pf P E e ep fee).eff.c = e.q.c P := plan_c
theorem pf_v {j} (hj : j < e.q.c P) : (pf P E e ep fee).v j = ⟨e.cell P E j, 0, 0, []⟩ := by
  simp [pf, WForm.v, Entry.plan, plan, List.getD, hj, Entry.cell]
theorem pairs_items (hP : P.Ok) (ep) : e.pairs P E ep = (items E.H (E.K e.a) e.q e.z e.dec).map
    fun i => i.act.pair E.H (rho E.H (E.K e.a) e.q e.z e.dec) ep := by
  simp only [Entry.pairs, Entry.plan, plan, List.flatMap_map, pcell, List.map_map]; exact flat_items hP _
theorem pf_ring (hP : P.Ok) (ok : e.q.Ok P E.H (E.K e.a)) (a : ep ≤ e.q.eb) (b : fee ≤ e.q.cap) :
    ValidForm P E.H (pf P E e ep fee) := by
  obtain ⟨ch, rfl⟩ : ∃ ch : Chain, PrunedLedger.ep P ch.length = ep := ⟨List.replicate (ep * P.E + P.L + 1) [], by
    rw [List.length_replicate, PrunedLedger.ep, show ep * P.E + P.L + 1 - 1 - P.L = ep * P.E by omega]
    exact Nat.mul_div_cancel _ (by have := hP.L; omega)⟩
  refine ⟨build_N1 (z := e.z) (dec := e.dec) (memo := e.q.text) (sig := 0) (ch := ch) (fee := fee) hP ok, fun j hj => ?_⟩
  rw [pf_c] at hj
  have := (build_V (z := e.z) (dec := e.dec) (memo := e.q.text) (sig := 0) hP ok a b hj).2
  rw [build_v hj] at this
  rw [pf_v hj, pf, ← built hP ok 0 ch fee]
  exact this
theorem pf_ins (hP : P.Ok) {N} (m : N ∈ (pf P E e ep fee).ins) : ∃ x ∈ e.q.ins, N = (E.K e.a).full E.H x.1 x.2 := by
  have : (pf P E e ep fee).ins = (build P E.H (e.plan P E) 0 [] 0).ins :=
    List.flatMap_congr fun j hj => by
      have hj : j < e.q.c P := pf_c (fee := fee) (ep := ep) ▸ List.mem_range.1 hj
      rw [pf_v hj, Entry.plan, build_v hj]; rfl
  obtain ⟨x, a, b⟩ := List.mem_map.1 ((build_ins hP).mem_iff.1 (this ▸ m))
  exact ⟨x, a, b.symm⟩
theorem pf_racts (ep') : e.pairs P E ep' = (pf P E e ep fee).racts.map fun x => x.1.pair E.H x.2 ep' := by
  rw [WForm.racts, pf_c, List.map_flatMap]
  simp only [Entry.pairs, Entry.plan, plan, List.flatMap_map]
  exact List.flatMap_congr fun j hj => by rw [pf_v (List.mem_range.1 hj), List.map_map]; rfl
theorem pf_last (c : 0 < e.q.c P) : (pf P E e ep fee).last.κs = E.H .own [e.co E 7 2, e.q.pks] ∧
    (pf P E e ep fee).last.w = e.q.w := by
  rw [WForm.last, pf_c, pf_v (by omega)]
  simp [Entry.cell, pcell, show e.q.c P - 1 + 1 = e.q.c P by omega, Entry.co]
theorem pf_out (hP : P.Ok) {i N} (o : e.out E i = some N) :
    (N.tri E.H).cm E.H ∈ words (pf P E e ep fee).toForm ∧ N.ψ ∈ words (pf P E e ep fee).toForm := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 o
  have m : (Sum.inr y, e.q.ins.length + i) ∈ order E.H (E.K e.a) e.q e.z e.dec :=
    order_perm.mem_iff.2 (List.mem_zipIdx_iff_getElem?.2 (by simp [List.getElem?_append, hy]))
  have k := pairs_items (E := E) (e := e) hP ep ▸ List.mem_map_of_mem (List.mem_map_of_mem m)
  exact ⟨List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, k, .head _⟩)),
    List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, k, .tail _ (.head _)⟩))⟩
theorem pf_psi (hP : P.Ok) (ok : e.q.Ok P E.H (E.K e.a)) {i N} (o : noteOf P E e i = some N) :
    N.ψ ∈ words (pf P E e ep fee).toForm ∧ ∃ a, N.rcm = E.H .co a ∧ (.co, a) ∈ keyCalls E e := by
  cases i with
  | none =>
    cases o
    exact ⟨List.mem_append_left _ (Eff.mem_A.2 ⟨_, by rw [pf_c]; have := Req.c_pos hP ok; omega, rfl⟩),
      _, rfl, List.mem_append_right _ (.head _)⟩
  | some i =>
    refine ⟨(pf_out hP o).2, ?_⟩
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 o
    exact ⟨_, rfl, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2
      ⟨i, List.mem_range.2 (List.getElem?_eq_some_iff.1 hy).1, rfl⟩))⟩
end WalkPrivacy
