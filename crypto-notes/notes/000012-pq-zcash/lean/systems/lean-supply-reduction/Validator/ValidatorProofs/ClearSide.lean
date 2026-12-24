import Validator.ValidatorProofs.LedgerAccepts
/-! The clear side: unspent coins, all mints, less all that left the pool, are covered by the subsidy. -/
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
      · rw [Std.HashMap.getElem?_insert] at e
        split_ifs at e with w
        · cases e; rw [← eq_of_beq w]; simp
        · exact List.mem_append_left _ (a x v e)
      · rw [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq]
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
    · rw [Std.HashMap.getElem?_erase] at e
      split_ifs at e with t
      have := a x w e
      simp only [List.mem_append, List.mem_cons, Prod.mk.injEq, beq_iff_eq] at this t ⊢
      exact this.imp_right (·.resolve_left fun z => t z.1.symm)
    · rw [Std.HashMap.contains_erase, b z (by simp only [List.mem_append, List.mem_cons] at y ⊢; tauto)]
      simpa using (n z y).symm
def after (m : List (Str × ℕ)) (l : List (List Str × List (Str × ℕ))) := l.foldlM (fun s m => (· ++ m.2) <$> m.1.foldlM tk s) m
theorem move_ok : ∀ (l) {m M M'}, l.foldlM move1 M = some M' → Holds M m → ∃ m', after m l = some m' ∧ Holds M' m'
  | [], _, _, _, h, k => by cases h; exact ⟨_, rfl, k⟩
  | z :: l, m, M, M', h, k => by
    obtain ⟨_, u, h⟩ := Option.bind_eq_some_iff.1 (List.foldlM_cons.symm.trans h)
    obtain ⟨_, u, v⟩ := Option.bind_eq_some_iff.1 u
    obtain ⟨m', x, y⟩ := take_ok _ u k
    rw [after, List.foldlM_cons, x]
    exact move_ok l h (make_ok _ v y)
variable {c : Cfg} {net : Net} {g : Log}
def Cov (c : Cfg) (s : LS) (l : List (List Str × List (Str × ℕ))) (n : ℕ) : Prop := (∃ m, after [] l = some m ∧ Holds s.purse m) ∧
  ((s.purse.2 + (s.ch.mints.map (·.v)).sum : ℕ) : ℤ) ≤ (c.sub * n : ℕ) + (s.ch.forms.map fun x => x.vbal + (x.fee : ℤ)).sum
theorem step_cov {s l n b s' k} (I : Cov c s l n) (h : s.step c net g b = some (s', k)) :
    ∃ l', (cols b >>= (moves c b s.ch.len).run') = some l' ∧ Cov c s' (l ++ l') (n + 1) ∧ s'.ch.len = s.ch.len + 1 := by
  obtain ⟨cs, hc, h⟩ := Option.bind_eq_some_iff.1 h
  iterate 12 obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨l', hl, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, hp, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
  simp only [spend, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, test_eq, exists_const] at hp
  obtain ⟨M, hM, le, rfl⟩ := hp
  obtain ⟨⟨m, x, y⟩, z⟩ := I
  refine ⟨l', by rw [hc]; exact hl, ⟨by rw [after, List.foldlM_append, ← after, x]; exact move_ok _ hM y, ?_⟩, rfl⟩
  simp only [List.map_append, List.sum_append, Nat.mul_succ]
  omega
theorem run_cov : ∀ (bs) {s l n s' ks}, Cov c s l n → LS.run c net g s bs = some (s', ks) →
    ∃ L, ((bs.zipIdx s.ch.len).mapM fun z => cols z.1 >>= (moves c z.1 z.2).run') = some L ∧ Cov c s' (l ++ L.flatten) (n + bs.length)
  | [], _, _, _, _, _, I, h => by cases h; exact ⟨[], rfl, by simpa using I⟩
  | b :: bs, s, l, n, _, _, I, h => by
    obtain ⟨⟨s1, k⟩, a, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨s2, ks⟩, u, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨l', x, y, z⟩ := step_cov I a
    obtain ⟨L, x', y'⟩ := run_cov bs y u
    exact ⟨l' :: L, by rw [List.zipIdx_cons, List.mapM_cons, x, ← z, x']; rfl, by
      rwa [List.flatten_cons, ← List.append_assoc, List.length_cons, Nat.add_comm bs.length, ← Nat.add_assoc]⟩
theorem split_sum (d n : ℕ) : ∀ l : List Mint, ((l.filter (·.t + d < n)).map (·.v)).sum + ((l.filter (n ≤ ·.t + d)).map (·.v)).sum = (l.map (·.v)).sum
  | [] => rfl
  | m :: l => by
    have := split_sum d n l
    simp only [List.filter_cons, decide_eq_true_eq]
    split_ifs <;> simp only [List.map_cons, List.sum_cons] <;> omega
end ByteValidator.ExecLedger
namespace ByteValidator
/-- **The clear side.** -/
theorem ledgerV_backed {c net g bs s ks} (h : ledgerV c net g bs = some (s, ks)) : ∃ ch ∈ parse c bs, ∃ u ∈ purse c bs,
    u + ch.pool c + (((ch.mints.filter (ch.len ≤ ·.t + c.delay)).map (·.v)).sum : ℕ) ≤ c.sub * bs.length := by
  obtain ⟨s0, a, b⟩ := Option.bind_eq_some_iff.1 h
  have e := (ExecLedger.init_ok a).2.1
  simp only [LS.init, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at a
  obtain ⟨-, -, _, -, rfl⟩ := a
  obtain ⟨L, x, ⟨m, w, y⟩, z⟩ := ExecLedger.run_cov (l := []) (n := 0) bs ⟨⟨[], rfl, by simp, nofun, .nil, rfl⟩, le_rfl⟩ b
  refine ⟨_, (ledgerV_all h).1.1, s.purse.2, ?_, ?_⟩
  · rw [purse, show List.mapM _ _ = some L from x]
    exact Option.bind_eq_some_iff.2 ⟨L, rfl, Option.bind_eq_some_iff.2 ⟨m, w, congrArg some y.2.2.2.symm⟩⟩
  · have := ExecLedger.split_sum c.delay s.ch.len s.ch.mints
    rw [Nat.zero_add] at z
    rw [Chain.pool, ← Nat.cast_mul]; omega
end ByteValidator
#print axioms ByteValidator.ledgerV_backed
