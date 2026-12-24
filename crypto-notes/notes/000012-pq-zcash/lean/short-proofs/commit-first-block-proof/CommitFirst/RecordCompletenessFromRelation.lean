import CommitFirst.RecordCompleteness
/-! RelF reads cells, one and listed bits only; so completeness on records starts from any v with RelF. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst
open TowerField RowChecker CompiledCircuits LayoutChecks
theorem rel_norm {b B Cn r0 lk v x} (w : wfF B Cn r0 = true) (hl : lkOk B lk = true) (R : RelF b B Cn v x) :
    RelF b B Cn (vOf Cn lk fun j => if j / 1024 < Cn ∧ j % 1024 < B.d.RD then v j else 0#64) x := by
  have W := wf_of B Cn w
  simp only [wfF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_map] at w
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h2⟩, -⟩, -⟩, -⟩, h4⟩, -⟩, h5⟩, -⟩, h6⟩ := w
  generalize e : vOf Cn lk _ = u
  have c1 : ∀ j, j / 1024 < Cn ∧ r0 ≤ j % 1024 ∧ j % 1024 < B.d.RD → u j = v j := fun j c => by
    rw [← e, vOf, if_neg (by omega), if_neg (by omega), if_pos ⟨c.1, c.2.2⟩]
  have c2 : u (1024 * Cn) = v (1024 * Cn) := by rw [← e, vOf, if_pos rfl, R.one]
  have c3 : ∀ j, (∃ q ∈ B.BT, q[3]! = j) → u j = v j := by
    rintro _ ⟨q, m, rfl⟩
    have := h4 q m
    rw [← e, vOf, if_neg (by omega), if_pos this.1, of_decide_eq_true (List.all_eq_true.1 hl q m), if_pos ⟨this.2.2.1.1, this.2.2.1.2.2⟩, Nat.mod_eq_of_lt this.2.2.2, R.bits q m]
  have lc : ∀ {p q : ℕ → K} (l : Lc), (∀ a ∈ l, p a.1 = q a.1) → lcv p l = lcv q l := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih => intro h; rw [lcv, lcv, h a (.head _), ih fun y m => h y (.tail _ m)]
  have wf : WF B Cn u = WF B Cn v := funext₂ fun I k => congrArg _ (lc _ (by
    simp only [WB, Wl, List.forall_mem_append, List.forall_mem_map, List.mem_filter]
    exact ⟨⟨fun y m => c1 _ (h2 y m.1).1, fun _ _ => c2⟩, fun y m => c3 _ (h5 y m.1).2.2.2.2.2.2⟩))
  have g : ∀ k s I, ∀ a ∈ G B.d k s I, u a.1 = v a.1 := fun k s I a m => by
    obtain ⟨q, mq, n⟩ := List.mem_flatMap.1 m
    rw [atF0 W] at n
    obtain ⟨z, m', rfl⟩ := List.mem_map.1 (List.mem_ite_nil_right.1 n).2
    rcases ((h6 q mq).2 z m').2.2 with c | c | c
    exacts [c1 _ c, by dsimp only; rw [c, c2], c3 _ c]
  refine ⟨c2.trans R.one, fun q m => by rw [c3 _ ⟨q, m, rfl⟩, c1 _ (h4 q m).2.2.1, R.bits q m], wf ▸ R.gates, fun I l => ?_, fun i l => by rw [lc _ (g _ _ _), R.pub i l]⟩
  rw [← Gl_iff b _ ByteVerifier.hth W]
  simpa only [GlN, wf, fun k s => lc _ (g k s I)] using (Gl_iff b _ ByteVerifier.hth W I).2 (R.glue I l)
open ByteVerifier UniformProbability in
/-- **Completeness on records, from RelF** -/
theorem honest_rel {m : Img} (h : m.Ok) {k} (H : m.s.hon k) {v x} (R : RelF m.b (parseF m.b) (cnOf m.l) v x) (cid) :
    ∃ p : OP (Option Rec), (p.bind (chkR m.s cid m.b)).Dep (m.s.callsP k) ∧ Pr (fun G => p.run G = none) ≤ m.s.del k ∧
    ∀ G R, p.run G = some R → (chkR m.s cid m.b (some R)).run G = 0 ∧ ByteVerifier.d4 R.M[0]! 0 = ⟨⟨x 0⟩, ⟨x 1⟩, ⟨x 2⟩, ⟨x 3⟩⟩ :=
  honest h H x _ (fun _ c => if_neg fun d => c.elim d.1.not_ge d.2.not_ge) (rel_norm h.2.1 (Img.adm h).1.2 R) cid
end CommitFirst
#print axioms CommitFirst.honest_rel
