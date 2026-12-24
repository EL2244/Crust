import Validator.ValidatorProofs.LedgerTrees
/-! Held coins; no id is taken twice, off pairs. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.ExecLedger
/-- M holds the coins m, whose ids differ. -/
def Holds (M : Purse) (m : List (Str × ℕ)) : Prop := (∀ a v, M.1[a]? = some v → (a, v) ∈ m) ∧ (∀ z ∈ m, M.1.contains z.1) ∧ (m.map (·.1)).Nodup ∧
  M.2 = (m.map (·.2)).sum
theorem make_ok : ∀ (l : List (Str × ℕ)) {m M M'}, l.foldlM make1 M = some M' → Holds M m → Holds M' (m ++ l)
  | [], _, _, _, h, k => by cases h; simpa using k
  | z :: l, m, M, M', h, ⟨a, b, d, s⟩ => by
    rw [List.foldlM_cons, make1] at h
    split_ifs at h with u
    · cases h
    · rw [List.append_cons]
      refine make_ok l h ⟨fun x v e => ?_, fun x e => ?_, ?_, by simp [s]⟩
      · rw [Std.ExtHashMap.getElem?_insert] at e
        split_ifs at e with w
        · cases e; rw [← eq_of_beq w]; simp
        · exact List.mem_append_left _ (a x v e)
      · rw [Std.ExtHashMap.contains_insert, Bool.or_eq_true, beq_iff_eq]
        exact (List.mem_append.1 e).symm.imp (fun n => by rw [List.mem_singleton.1 n]) (b x)
      · rw [List.map_append]
        refine List.nodup_append.2 ⟨d, List.nodup_singleton _, fun x e y w q => ?_⟩
        obtain ⟨x, e', rfl⟩ := List.mem_map.1 e
        exact u ((q.trans (List.mem_singleton.1 w) : x.1 = z.1) ▸ b x e')
def tk (s : List (Str × ℕ)) (i : Str) := if s.any (·.1 = i) then some (s.eraseP (·.1 = i)) else none
theorem take_ok : ∀ (l : List Str) {m M M'}, l.foldlM take1 M = some M' → Holds M m → ∃ m', l.foldlM tk m = some m' ∧ Holds M' m'
  | [], _, _, _, h, k => by cases h; exact ⟨_, rfl, k⟩
  | i :: l, m, M, M', h, ⟨a, b, d, s⟩ => by
    obtain ⟨_, u, h⟩ := Option.bind_eq_some_iff.1 (List.foldlM_cons.symm.trans h)
    obtain ⟨v, u', rfl⟩ := Option.map_eq_some_iff.1 u
    obtain ⟨p, q, rfl⟩ := List.append_of_mem (a i v u')
    rw [List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons, ← List.map_append] at d
    have n : ∀ z ∈ p ++ q, z.1 ≠ i := fun z y e => d.1 (List.mem_map.2 ⟨z, y, e⟩)
    rw [List.foldlM_cons, tk, if_pos (by simp), List.eraseP_append_right _ fun z y => by simpa using n z (List.mem_append_left _ y), List.eraseP_cons_of_pos (by simp)]
    refine take_ok l h ⟨fun x w e => ?_, fun z y => ?_, d.2, by simp at s ⊢; omega⟩
    · rw [Std.ExtHashMap.getElem?_erase] at e
      split_ifs at e with t
      have := a x w e
      simp only [List.mem_append, List.mem_cons, Prod.mk.injEq, beq_iff_eq] at this t ⊢
      exact this.imp_right (·.resolve_left fun z => t z.1.symm)
    · rw [Std.ExtHashMap.contains_erase, b z (by simp only [List.mem_append, List.mem_cons] at y ⊢; tauto)]
      simpa using (n z y).symm
def after (m : List (Str × ℕ)) (l : List (ℕ × Move)) := l.foldlM (fun s m => (· ++ m.2.coins m.1) <$> m.2.ids.foldlM tk s) m
theorem move_ok : ∀ (l) {m M M'}, l.foldlM move1 M = some M' → Holds M m → ∃ m', after m l = some m' ∧ Holds M' m'
  | [], _, _, _, h, k => by cases h; exact ⟨_, rfl, k⟩
  | z :: l, m, M, M', h, k => by
    obtain ⟨_, u, h⟩ := Option.bind_eq_some_iff.1 (List.foldlM_cons.symm.trans h)
    obtain ⟨_, u, v⟩ := Option.bind_eq_some_iff.1 u
    obtain ⟨m', x, y⟩ := take_ok _ u k
    rw [after, List.foldlM_cons, x]
    exact move_ok l h (make_ok _ v y)
theorem tk_perm : ∀ (l : List Str) {m m'}, l.foldlM tk m = some m' → (m'.map (·.1) ++ l).Perm (m.map (·.1))
  | [], _, _, h => by cases h; simp
  | i :: l, m, m', h => by
    rw [List.foldlM_cons, tk] at h
    split_ifs at h with u
    · obtain ⟨z, v, w⟩ := List.any_eq_true.1 u
      obtain ⟨x, p, q, -, y, rfl, e⟩ := List.exists_of_eraseP (p := fun z : Str × ℕ => decide (z.1 = i)) v w
      have := tk_perm l h
      rw [e, List.map_append] at this
      rw [List.map_append, List.map_cons, of_decide_eq_true y]
      exact List.perm_middle.trans ((this.cons i).trans List.perm_middle.symm)
    · cases h
def ids (m : ℕ × Move) : List Str := (m.2.coins m.1).map (·.1)
/-- What V tests of the moves below height y. -/
def Sane (y : ℕ) (l : List (ℕ × Move)) : Prop := (∀ m ∈ l, m.2.Ok ∧ (0 < m.1 ∧ m.1 < 2 ^ 32 ∧ m.1 < y) ∧ (ids m).Nodup) ∧
  l.Pairwise fun a b => a.1 = b.1 → (ids a).Disjoint (ids b)
theorem fresh {S y} (s1 : No nmf S) (l : List (ℕ × Move)) : ∀ {m}, after [] l = some m → Sane y l → (∀ z ∈ l, ∀ s ∈ z.2.calls, S s) →
    (made l).Nodup ∧ (m.map (·.1) ++ l.flatMap (·.2.ids)).Perm (made l) := by
  induction l using List.reverseRecOn with
  | nil => rintro _ ⟨⟩ _ _; exact ⟨.nil, .nil⟩
  | append_singleton l z ih =>
    rintro m h ⟨a, b⟩ k
    simp only [after, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure] at h
    obtain ⟨m0, h0, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨m1, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [List.forall_mem_append, List.forall_mem_singleton] at a k
    obtain ⟨b1, -, b2⟩ := List.pairwise_append.1 b
    obtain ⟨n, p⟩ := ih h0 ⟨a.1, b1⟩ k.1
    have q : (m1.map (·.1) ++ (l.flatMap (·.2.ids) ++ z.2.ids)).Perm (made l) :=
      ((List.perm_append_comm.append_left _).trans (List.append_assoc .. ▸ (tk_perm _ h1).append_right _)).trans p
    simp only [made, List.flatMap_append, List.flatMap_singleton, List.map_append] at *
    refine ⟨List.nodup_append.2 ⟨n, a.2.2.2, ?_⟩, by
      rw [List.append_assoc]; exact (List.perm_append_comm.append_left _).trans (by rw [← List.append_assoc]; exact q.append_right _)⟩
    rintro i u0 _ v rfl
    obtain ⟨w, u, u'⟩ := List.mem_flatMap.1 u0
    refine b2 w u z (.head _) ?_ u' v
    simp only [Move.coins, List.map_map, List.mem_map, Function.comp] at u' v
    obtain ⟨x, -, rfl⟩ := u'
    obtain ⟨x', -, e⟩ := v
    obtain ⟨e1, e2⟩ := List.append_inj' e (by simp)
    have d := a.2.2.1; have d' := (a.1 w u).2.1
    have := le_inj (by split_ifs <;> omega) (by split_ifs <;> omega) e2
    split_ifs at this with c1 c2 c2 <;> try omega
    obtain ⟨r1, r2, r3⟩ := a.2.1 c1
    obtain ⟨t1, t2, t3⟩ := (a.1 w u).1 c2
    have f := s1.c32 (k.2 _ (r1.symm ▸ .head _)) (k.1 w u _ (t1.symm ▸ .head _)) (List.append_inj e1 (by simp)).1
    have f := s1.c32 (k.2 _ (r1.symm ▸ .tail _ (.head _))) (k.1 w u _ (t1.symm ▸ .tail _ (.head _))) (r2.symm.trans (f ▸ t2))
    obtain ⟨j, js⟩ := List.exists_mem_of_ne_nil _ c1
    exact absurd rfl ((List.nodup_append.1 (List.nodup_append.1 (q.nodup_iff.2 n)).2.1).2.2 j (List.mem_flatMap.2 ⟨w, u, t3 ▸ f ▸ r3 ▸ js⟩) j js)
end ByteValidator.ExecLedger
