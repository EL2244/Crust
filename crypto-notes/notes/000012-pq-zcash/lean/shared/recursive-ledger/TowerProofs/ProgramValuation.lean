import TowerProofs.BatchRelationRows
/-! Under ssa, Prog.val satisfies the defining equation of every view and reads every committed variable from its place. -/
namespace TowerProofs.Rows
open TowerField
theorem setAll_size : ∀ (l : List (Nat × K)) (a : Array K), (setAll a l).size = a.size
  | [], _ => rfl
  | e :: l, a => (setAll_size l (a.setIfInBounds e.1 e.2)).trans (by simp)
theorem setAll_ne {x} : ∀ (l : List (Nat × K)) (a : Array K), x ∉ l.map (·.1) → (setAll a l).getD x 0 = a.getD x 0
  | [], _, _ => rfl
  | e :: l, a, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    refine (setAll_ne l (a.setIfInBounds e.1 e.2) h.2).trans ?_
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne (Ne.symm h.1)]
theorem setAll_mem {e} : ∀ (l : List (Nat × K)) (a : Array K), (l.map (·.1)).Pairwise (· ≠ ·) → e ∈ l → e.1 < a.size → (setAll a l).getD e.1 0 = e.2
  | d :: l, a, p, m, s => by
    simp only [List.map_cons, List.pairwise_cons] at p
    rcases List.mem_cons.1 m with rfl | m
    · refine (setAll_ne l (a.setIfInBounds e.1 e.2) fun h => p.1 _ h rfl).trans ?_
      simp [Array.getD_eq_getD_getElem?, s]
    · exact setAll_mem l _ p.2 m (by simpa using s)
theorem defs_fst (one v) (op : Op) : (defs one v op).map (·.1) = op.views := by
  unfold Op.views defs; split <;> simp [List.map_take, V3.l, BatchRelation.l]
theorem linv_congr {one v v' c} : ∀ ts : List (Nat × K), (∀ x ∈ ts.map (·.1), v x = v' x) → linv one v c ts = linv one v' c ts
  | [], _ => rfl
  | t :: ts, h => by rw [linv, linv, h t.1 (by simp), linv_congr ts fun x m => h x (List.mem_cons_of_mem _ m)]
theorem el_congr {v v' : Nat → K} {a : V3} (h : ∀ x ∈ a.l, v x = v' x) : el v a = el v' a := by
  simp only [V3.l, List.forall_mem_cons] at h; simp [el, h]
theorem terms_congr {v v' c} (hc : el v c = el v' c) : ∀ ts : List (Bool × V3 × V3), (∀ x ∈ ts.flatMap fun t => t.2.1.l ++ t.2.2.l, v x = v' x) → terms v c ts = terms v' c ts
  | [], _ => hc
  | t :: ts, h => by
    simp only [List.flatMap_cons, List.forall_mem_append] at h
    rw [terms, terms, terms_congr hc ts h.2, apply_ite (el v), apply_ite (el v'), el_congr h.1.1, el_congr h.1.2]
theorem defs_congr {one v v'} (op : Op) (h : ∀ x ∈ op.reads, v x = v' x) : defs one v op = defs one v' op := by
  unfold defs; split
  · rw [linv_congr _ h]
  · simp only [Op.reads, List.forall_mem_append] at h; rw [terms_congr (el_congr h.1) _ h.2]
  · rfl
theorem le_max (m) : ∀ l : List Nat, m ≤ l.foldr max m ∧ ∀ x ∈ l, x ≤ l.foldr max m
  | [] => ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | y :: l => have ⟨a, b⟩ := le_max m l
    ⟨Nat.le_trans a (Nat.le_max_right ..), List.forall_mem_cons.2 ⟨Nat.le_max_left .., fun x h => Nat.le_trans (b x h) (Nat.le_max_right ..)⟩⟩
theorem fold_ok {nv com one} : ∀ (l : List Op) (m) (a : Array K), a.size = nv → ssa nv com l m = true →
    let F := l.foldl (fun a op => setAll a (defs one (fun x => a.getD x 0) op)) a
    (∀ x, x ≤ m ∨ com x = true → F.getD x 0 = a.getD x 0) ∧ ∀ op ∈ l, ∀ e ∈ defs one (fun x => F.getD x 0) op, F.getD e.1 0 = e.2
  | [], _, _, _, _ => ⟨fun _ _ => rfl, fun _ h => nomatch h⟩
  | op :: l, m, a, s, h => by
    simp only [ssa, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨c, p⟩, t⟩ := h
    have ⟨i1, i2⟩ := fold_ok (one := one) l _ (setAll a (defs one (fun x => a.getD x 0) op)) ((setAll_size _ _).trans s) t
    have le := le_max m op.views
    refine ⟨fun x hx => (i1 x (hx.imp_left fun h => Nat.le_trans h le.1)).trans (setAll_ne _ _ ?_), List.forall_mem_cons.2 ⟨fun e he => ?_, i2⟩⟩
    · rw [defs_fst]; intro n; rcases hx with h | h
      · exact Nat.not_lt.2 h (c x n).1.2
      · rw [(c x n).1.1.2] at h; cases h
    · have v : e.1 ∈ op.views := defs_fst one _ op ▸ List.mem_map_of_mem he
      rw [List.foldl_cons, defs_congr (v' := fun x => a.getD x 0) op fun x hx => (i1 x (.inl (Nat.le_trans (Nat.le_of_lt ((c _ v).2 x hx)) (le.2 _ v)))).trans
        (setAll_ne _ _ (by rw [defs_fst]; exact fun n => Nat.lt_irrefl _ ((c _ n).2 x hx)))] at he
      exact (i1 _ (.inl (le.2 _ v))).trans (setAll_mem _ _ (by rw [defs_fst]; exact p) he (s ▸ (c _ v).1.1.1))
/-- the characterising equations -/
theorem val_spec {P : Prog} {com} (one f) (s : ssa P.nv com P.ops 0 = true) (p : (0 :: P.loc.map (·.1)).Pairwise (· < ·)) (c : ∀ e ∈ P.loc, com e.1 = true ∧ e.1 < P.nv) :
    P.val one f 0 = 0 ∧ (∀ e ∈ P.loc, P.val one f e.1 = rd f e.2) ∧ ∀ op ∈ P.ops, ∀ e ∈ defs one (P.val one f) op, P.val one f e.1 = e.2 := by
  have ⟨a, b⟩ := fold_ok (one := one) P.ops 0 (setAll (Array.replicate P.nv 0) (P.loc.map fun e => (e.1, rd f e.2))) (by simp [setAll_size]) s
  have q := List.pairwise_cons.1 p
  have m : (P.loc.map fun e => (e.1, rd f e.2)).map (·.1) = P.loc.map (·.1) := by simp
  refine ⟨(a 0 (.inl (Nat.le_refl _))).trans ((setAll_ne _ _ ?_).trans ?_), fun e he => (a _ (.inr (c e he).1)).trans ?_, b⟩
  · rw [m]; exact fun n => Nat.lt_irrefl _ (q.1 _ n)
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
  · exact setAll_mem (e := (e.1, rd f e.2)) _ _ (m ▸ q.2.imp Nat.ne_of_lt) (List.mem_map_of_mem he) (by simpa using (c e he).2)
end TowerProofs.Rows
