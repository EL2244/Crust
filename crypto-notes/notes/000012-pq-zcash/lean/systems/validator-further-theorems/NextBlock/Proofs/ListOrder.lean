import NextBlock.Proofs.ListSites
import NextBlock.Proofs.HostileLogSeal
import Acceptance.AcceptanceProofs.Join
import Authority.AuthorityProofs.SealItem
/-! Order and sid of a list; the tests of files at both steps. -/
set_option linter.deprecated false
namespace ByteValidator
theorem split_perm {α : Type} {p : α → Bool} {f : List α → List α} (h : ∀ l, (f l).Perm l) (l) : (split p f l).Perm l :=
  ((h _).append (h _)).trans (List.filter_append_perm _ _)
theorem sortL_perm (l) : (sortL l).Perm l := split_perm (split_perm fun _ => .rfl) l
theorem dups_nodup {α : Type} [BEq α] [LawfulBEq α] : ∀ n (l : List α), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => .nil
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons]
    exact List.nodup_cons.2 ⟨by simp, dups_nodup n _ ((List.length_filter_le _ _).trans (Nat.le_of_succ_le_succ h))⟩
theorem sort_ok {n l} {ts : List (List Str)} (h : ∀ i ∈ l, i.Ok (n i.st.step) ∧ i.st.recs ∈ ts) (u : l.length ≤ 8192) (t : ts.length ≤ 8 ∧ ∀ r ∈ ts, r.flatten.length < 2 ^ 32) :
    ListOk n (sortL l) := by
  have h' := fun i m => h i ((sortL_perm l).subset m)
  have s : ∀ r ∈ tabsOf (sortL l), ∃ i ∈ sortL l, i.st.recs = r := fun r m => List.mem_map.1 (List.mem_eraseDups.1 m)
  refine ⟨fun i m => (h' i m).1, ⟨(sortL_perm l).length_eq ▸ u, ?_⟩, ((dups_nodup _ _ le_rfl).subperm fun r m => let ⟨i, x, e⟩ := s r m; e ▸ (h' i x).2).length_le.trans t.1,
    fun r m => let ⟨i, x, e⟩ := s r m; e ▸ ⟨t.2 _ (h' i x).2, (h' i x).1.1.2.2⟩⟩
  have p := fun l : List Item => (split_perm (p := (·.pair)) (f := id) (fun _ => .rfl) l).subset
  have a : ∀ i ∈ split (·.pair) id (l.filter (·.st.step = 0)), i.st.step = 0 := fun i m => of_decide_eq_true (List.mem_filter.1 (p _ m)).2
  have b : ∀ i ∈ split (·.pair) id (l.filter fun i => !decide (i.st.step = 0)), i.st.step = 1 := fun i m => by
    have := List.mem_filter.1 (p _ m); have := (h i this.1).1.2.1.1; simp at *; omega
  rw [sortL, split, n0]
  generalize split _ _ _ = A at a ⊢
  generalize split _ _ _ = B at b ⊢
  rw [List.countP_append, List.countP_eq_length.2 fun i m => decide_eq_true (a i m), List.countP_eq_zero.2 fun i m => by simp [b i m], List.length_append, Nat.add_zero,
    Nat.add_sub_cancel_left, List.map_append, List.map_eq_replicate_iff.2 a, List.map_eq_replicate_iff.2 b]
theorem Tm.map_ok {α : Type} {f : α → Tm} {B} : ∀ l : List α, (∀ a ∈ l, (f a).Kd ∧ (f a).sz ≤ B) → Ok (l.map f) (l.length * B)
  | [], _ => ⟨nofun, Nat.zero_le _⟩
  | a :: l, h => have := map_ok l fun a m => h a (.tail _ m); ⟨List.forall_mem_cons.2 ⟨(h a (.head _)).1, this.1⟩,
    (Nat.add_le_add (h a (.head _)).2 this.2).trans_eq (by rw [List.length_cons, Nat.succ_mul, Nat.add_comm])⟩
theorem Tm.sid_any {n fd aty e l} (h : ListOk n l) (a : aty.length = 32) (u : ∀ i ∈ l, n i.st.step ≤ 2 ^ 20) : (sid fd aty e l).Kd ∧ (sid fd aty e l).sz ≤ 2 ^ 37 := by
  have t8 := h.2.2.1
  have b1 := bytes_ok (k := 118) (by decide) (shape e l (tabsOf l))
  have b6 : (shape e l (tabsOf l)).length ≤ 600 := by simp [shape, zf, List.length_flatMap]; omega
  have b2 := map_ok (f := fun rs : List Str => bytes 86 (zero 32 ++ rs.flatten)) (B := 2 ^ 33) _ fun r m =>
    (bytes_ok (by decide) _).imp_right (·.trans (by have := (h.2.2.2 r m).1; rw [List.length_append, zero_len]; omega))
  have b3 := tree_ok (k := 182) (by decide) (l := _ ++ List.replicate (8 - (tabsOf l).length) nil) (n := 2 ^ 36)
    ⟨List.forall_mem_append.2 ⟨b2.1, fun _ m => List.eq_of_mem_replicate m ▸ trivial⟩, by have := b2.2; simp [nil, sz] at this ⊢; omega⟩
  have b4 := tree_ok (k := 6) (by decide) (map_ok (f := item aty (tabsOf l)) (B := 2 ^ 21) l fun i m => by
    obtain ⟨f, -, x1, x2, x3⟩ := h.1 i m
    have x5 := Stmt.head_len f
    have s := f.2.1
    have := u i m
    have c3 := bytes_ok (k := 38) (by decide) (i.st.head ++ i.st.stub ++ i.co)
    have c4 := bytes_ok (k := 70) (by decide) (aty ++ i.st.m ++ le 4 i.st.g ++ i.st.as ++ i.ac)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, List.length_append, le_len] at s c3 c4
    cases p : i.pair <;> simp only [item, p, Kd, sz, nil, c3, c4, if_true, Bool.false_eq_true, if_false, and_true] at x2 x3 ⊢ <;> exact ⟨by decide, by omega⟩)
  have b5 := bytes_ok (k := 166) (by decide) (zero 33)
  have := h.2.1.1
  simp only [Ok, List.forall_mem_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_append, List.length_map, List.length_replicate, zero_len] at b3 b4 b5
  simp only [sid, Kd, sz, b1, b3, b4, b5, and_true]
  exact ⟨by decide, by omega⟩
attribute [local irreducible] Tables.census Tables.ok SealFront.Prog.wf
theorem Pr_case {Ω : Type} [Fintype Ω] {E A : Ω → Prop} {p : Prop} {ε} (a : Pr (fun r => A r ∧ ¬ p) ≤ ε) (h : ∀ r, E r → A r) (b : p → Pr E ≤ ε) : Pr E ≤ ε :=
  (em p).elim b fun n => (Pr_le fun r e => ⟨h r e, n⟩).trans a
theorem Pr_none {Ω : Type} [Fintype Ω] {E : Ω → Prop} (h : ∀ r, ¬ E r) : Pr E ≤ 1 / 2 ^ 125 := (Pr_le (A := fun _ => False) h).trans (by simp [Pr, mean])
attribute [local irreducible] PFile.agree PFile.agreeA PFile.agreeLaid PFile.fixedOk PFile.fixedLaid PFile.fixedA SealFront.covers Files.fixed Tables.censusFacts in
/-- One failing test is enough. -/
theorem full_one (fl : Files Lib) : Pr (fun r => (fl.tests r ∧ fl.fixedCoins ∧ fl.agree3 (xR r) (wR r)) ∧ ¬ fl.Full) ≤ 1 / 2 ^ 125 := by
  have t := fun {u v : Bool} (h : (u && v) = true) => Bool.and_eq_true_iff.1 h
  exact Pr_case (eqA _ _ _ _) (fun r x => (t (t (t x.1.1).1).1).2) fun a1 => Pr_case (eqA _ _ _ _) (fun r x => (t (t x.1.1).1).2) fun a2 =>
    Pr_case (eqATest _ _ _ _) (fun r x => (t x.1.1).2) fun a3 => Pr_case (eqLaid _ _ _ _ true) (fun r x => ⟨(t (t (t (t x.1.1).1).1).2).1, (t (t x.1.2.1).1).2, (t x.1.2.2).1⟩) fun a4 =>
    Pr_case (eqLaid _ _ _ _ false) (fun r x => ⟨(t (t (t x.1.1).1).2).1, (t x.1.2.1).2, (t x.1.2.2).2⟩) fun a5 => Pr_none fun r x =>
    x.2 ⟨⟨(t (t (t (t x.1.1).1).1).1).1, x.1.2.1⟩, ⟨(t (t (t (t x.1.1).1).1).2).1, (t (t (t x.1.1).1).2).1, (t (t x.1.1).2).1⟩, ⟨a1, a2, a3⟩,
      fun x w => Bool.and_eq_true_iff.2 ⟨a4 x w, a5 x w⟩⟩
theorem full_both (c) (fl : Files Lib) : Pr (fun r => (theM.ok c fl r ∧ fl.testHonest r) ∧ ¬ ∀ s ≤ fl.x.two.toNat, (fl.on s).Full) ≤ 1 / 2 ^ 125 := by
  by_cases h : ∀ s ≤ fl.x.two.toNat, (fl.on s).Full
  · exact Pr_none fun _ x => x.2 h
  obtain ⟨s, l, y⟩ : ∃ s, s ≤ fl.x.two.toNat ∧ ¬ (fl.on s).Full := by simpa using h
  refine (Pr_le fun r x => ?_).trans (full_one (fl.on s))
  have b := Bool.and_eq_true_iff.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 x.1.2).2 s (List.mem_range.2 (Nat.lt_succ_of_le l)))
  exact ⟨⟨(ok_on x.1.1).2 s l, (Bool.and_eq_true_iff.1 b.1).2, b.2⟩, y⟩
theorem Pr_list {Ω α : Type} [Fintype Ω] {E : α → Ω → Prop} {ε : ℝ} : ∀ l : List α, (∀ a ∈ l, Pr (E a) ≤ ε) → Pr (fun r => ∃ a ∈ l, E a r) ≤ l.length * ε
  | [], _ => by simp [Pr, mean]
  | a :: l, h => (Pr_or fun _ ⟨b, m, x⟩ => (List.mem_cons.1 m).imp (fun e : b = a => (e ▸ x : E a _)) fun m => (⟨b, m, x⟩ : ∃ a ∈ l, E a _)).trans
    ((add_le_add (h a (.head _)) (Pr_list l fun b m => h b (.tail _ m))).trans_eq (by rw [List.length_cons]; push_cast; ring))
/-- Whatever branch is picked after the coin: files that pass V's tests and testHonest are Full at their steps, but for 1/2^113. -/
theorem full_all (c) (nf : Nets Lib) : Pr (fun r => nf.ok theM c r ∧ ∃ fl ∈ nf.k0 :: nf.ks, fl.testHonest r ∧ ¬ ∀ s ≤ fl.x.two.toNat, (fl.on s).Full) ≤ 1 / 2 ^ 113 := by
  by_cases n : nf.ks.length < 2 ^ 12
  · refine (Pr_le fun r ⟨o, fl, m, x⟩ => ⟨fl, m, ⟨List.all_eq_true.1 (Bool.and_eq_true_iff.1 o).2 fl m, x.1⟩, x.2⟩).trans ((Pr_list _ fun fl _ => full_both c fl).trans ?_)
    have : (nf.ks.length : ℝ) + 1 ≤ 2 ^ 12 := by exact_mod_cast n
    rw [List.length_cons]; push_cast; linarith
  · exact (Pr_none fun r x => n (of_decide_eq_true (Bool.and_eq_true_iff.1 x.1).1).1).trans (by norm_num)
theorem test3_ok {fl : Files Lib} {r} (h : fl.testHonest r) : fl.coversBoth ∧ ∀ s ≤ fl.x.two.toNat, (fl.at s).tb.full fl.x.ap.hm := (Bool.and_eq_true_iff.1 h).imp_right fun a s l =>
  (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (List.all_eq_true.1 a s (List.mem_range.2 (Nat.lt_succ_of_le l)))).1).1
end ByteValidator
#print axioms ByteValidator.full_all
