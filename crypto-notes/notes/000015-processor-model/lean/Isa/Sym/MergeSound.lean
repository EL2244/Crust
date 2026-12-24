import Isa.Sym.Merge
import Isa.Sym.Sound
/-! # Soundness of the join of two outcomes -/
namespace Isa.Sym
open Core X86

theorem foldl_strip (fn : Nat → List W → List W) : ∀ (l : List Stmt) (v : Array W),
    (stripAsserts l).foldl (Stmt.exec fn) v = l.foldl (Stmt.exec fn) v
  | [], _ => rfl
  | s :: r, v => by
    have := foldl_strip fn r
    cases s <;> simp only [stripAsserts, List.filter_cons, isAssert, Bool.not_true, Bool.not_false, ite_true,
      List.foldl_cons, Bool.false_eq_true, ite_false] at * <;> first | exact this _ | exact this v

theorem atAssert_eq : ∀ {l p a r}, atAssert l = some (p, a, r) → l = p ++ .assert a :: r ∧ p.all (!isAssert ·) = true
  | [], _, _, _, h => by cases h
  | s :: l, p, a, r, h => by
    have step : ∀ s : Stmt, isAssert s = false → ((atAssert l).map fun x => (s :: x.1, x.2)) = some (p, a, r) →
        s :: l = p ++ .assert a :: r ∧ p.all (!isAssert ·) = true := by
      intro s hs h
      obtain ⟨⟨p', a', r'⟩, e, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      obtain ⟨e1, e2⟩ := atAssert_eq e
      exact ⟨by rw [e1]; rfl, by simp only [List.all_cons, hs, e2]; rfl⟩
    cases s with
    | assert x => cases h; exact ⟨rfl, rfl⟩
    | _ => exact step _ rfl h

theorem foldl_size (fn : Nat → List W → List W) : ∀ (l : List Stmt) (v : Array W),
    (l.foldl (Stmt.exec fn) v).size = v.size + nodeCount l
  | [], _ => rfl
  | s :: r, v => by rw [List.foldl_cons, foldl_size fn r, Stmt.exec_size, nodeCount]; omega

theorem sat_drop {F σ} : ∀ (p q : List Stmt) (i : Nat), Sat F σ i (p ++ q) → Sat F σ (i + nodeCount p) q
  | [], _, _, h => h
  | s :: p, q, i, h => by
    have := sat_drop p q _ h.2
    rwa [nodeCount, ← Nat.add_assoc]

theorem ok_strip {F σ} {l : List Stmt} (h : Ok F σ (stripAsserts l)) (ha : ∀ a, .assert a ∈ l → a.eval σ ≠ 0) : Ok F σ l := by
  intro s hs
  cases s with
  | assert a => exact ha a hs
  | _ => exact h _ (List.mem_filter.2 ⟨hs, rfl⟩)

theorem no_assert {l : List Stmt} (h : l.all (!isAssert ·) = true) (a : Atom) : .assert a ∉ l := fun m => by
  simpa [isAssert] using List.all_eq_true.1 h _ m

/-- What the two outcomes assume. -/
theorem branchOf_spec {A B : Fn} {a : Atom} (h : branchOf A B = some a) (n : B.nIn = A.nIn)
    (wb : wfBody B.nIn B.body = true) (F : Calls) (x : List W) :
    (A.Pre F x ↔ Ok F (A.nodes F.fn x) (stripAsserts A.body) ∧ a.eval (A.nodes F.fn x) ≠ 0) ∧
    (B.Pre F x ↔ Ok F (B.nodes F.fn x) (stripAsserts B.body) ∧ a.eval (A.nodes F.fn x) = 0) := by
  unfold branchOf at h
  split at h
  case h_2 => cases h
  rename_i pa a' ra pb b rb ea eb
  split at h
  case isFalse => cases h
  rename_i hc
  cases h
  obtain ⟨rfl, rfl, lt, na, nb⟩ := hc
  obtain ⟨ea, pa0⟩ := atAssert_eq ea
  obtain ⟨eb, pb0⟩ := atAssert_eq eb
  have sub : ∀ {l σ}, Ok F σ l → Ok F σ (stripAsserts l) := fun h s hs => h s (List.mem_filter.1 hs).1
  have same : ∀ i, i < A.nIn + nodeCount pa → B.nodes F.fn x i = A.nodes F.fn x i := by
    intro i hi
    simp only [Fn.nodes, ea, eb, n, List.append_assoc]
    rw [List.foldl_append (l := pa), List.foldl_append (l := pa)]
    have hs : i < (pa.foldl (Stmt.exec F.fn) ((List.range A.nIn).map (x.getD · 0)).toArray).size := by
      rw [foldl_size]; simpa using hi
    rw [foldl_exec_old _ _ _ _ hs, foldl_exec_old _ _ _ _ hs]
  have eqz : B.nodes F.fn x (A.nIn + nodeCount pa) = W.ofBool (a.eval (A.nodes F.fn x) = 0) := by
    have s := B.nodes_sat F x wb
    rw [eb, List.append_assoc, n] at s
    have := (sat_drop pa _ _ s).1
    simp only [Stmt.Sat, Op.eval] at this
    rw [this, Atom.eval_congr same lt]
  refine ⟨⟨fun h => ⟨sub h, h (.assert a) (by rw [ea]; simp)⟩, fun h => ok_strip h.1 fun y hy => ?_⟩,
    ⟨fun h => ⟨sub h, ?_⟩, fun h => ok_strip h.1 fun y hy => ?_⟩⟩
  · rw [ea] at hy
    rcases List.mem_append.1 hy with m | m
    · exact absurd m (no_assert pa0 y)
    · rcases List.mem_cons.1 m with e | m
      · cases e; exact h.2
      · exact absurd m (no_assert na y)
  · have : B.nodes F.fn x (A.nIn + nodeCount pa) ≠ 0 := h (.assert (.n _)) (by rw [eb]; simp)
    rw [eqz] at this
    by_cases z : a.eval (A.nodes F.fn x) = 0
    · exact z
    · exact absurd (by rw [decide_eq_false z]; rfl) this
  · rw [eb] at hy
    rcases List.mem_append.1 hy with m | m
    · exact absurd m (no_assert pb0 y)
    · rcases List.mem_cons.1 m with e | m
      · cases e
        show B.nodes F.fn x (A.nIn + nodeCount pa) ≠ 0
        rw [eqz, decide_eq_true h.2]; decide
      · exact absurd m (no_assert nb y)

theorem sat_muxes {F σ c} : ∀ (k t e i : Nat), Sat F σ i (muxes c t e k) →
    ∀ j, j < k → σ (i + j) = if σ c = 0 then σ (e + j) else σ (t + j)
  | 0, _, _, _, _, _, h => by omega
  | k + 1, t, e, i, h, j, hj => by
    cases j with
    | zero => exact h.1
    | succ j =>
      have := sat_muxes k (t + 1) (e + 1) (i + 1) h.2 j (by omega)
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using this

theorem wf_muxes {c} : ∀ (k t e i : Nat), c < i → t < i → e < i → wfBody i (muxes c t e k) = true
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, t, e, i, a, b, d => by
    simp only [muxes, wfBody, Stmt.atoms, List.all_cons, Atom.lt, List.all_nil, Stmt.width, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨a, b, d⟩, wf_muxes k _ _ _ (by omega) (by omega) (by omega)⟩

theorem nodes_range (F : Calls) (f : Fn) (x : List W) :
    f.nodes F.fn ((List.range f.nIn).map (x.getD · 0)) = f.nodes F.fn x := by
  have : (List.range f.nIn).map (((List.range f.nIn).map (x.getD · 0)).getD · 0) = (List.range f.nIn).map (x.getD · 0) := by
    refine List.map_inj_left.2 fun i hi => ?_
    simp [List.getD_eq_getElem?_getD, List.mem_range.1 hi]
  simp only [Fn.nodes, this]

theorem joinFn_spec (F : Calls) (n k t e : Nat) (x : List W) :
    let y := (List.range n).map (x.getD · 0)
    (joinFn n k t e).eval F x = (List.range k).map (fun j =>
      if (F.fn t y).getD 0 0 = 0 then (F.fn e y).getD j 0 else (F.fn t y).getD (j + 1) 0) ∧
    ((joinFn n k t e).Pre F x ↔ F.pre t y ∧ F.pre e y) := by
  intro y
  have wf : wfBody (joinFn n k t e).nIn (joinFn n k t e).body = true := by
    have : (nodesFrom 0 n).all (·.lt n) = true := by simp [nodesFrom, Atom.lt]
    have t2 : (nodesFrom 0 n).all (·.lt (n + (k + 1))) = true := by
      simp only [nodesFrom, List.all_map, List.all_eq_true, List.mem_range, Function.comp, Atom.lt, decide_eq_true_eq]
      omega
    simp only [joinFn, wfBody, Stmt.atoms, Stmt.width, this, t2, Bool.true_and]
    cases k with
    | zero => rfl
    | succ k => exact wf_muxes _ _ _ _ (by omega) (by omega) (by omega)
  have s := (joinFn n k t e).nodes_sat F x wf
  generalize hσ : (joinFn n k t e).nodes F.fn x = σ at s
  have args : (nodesFrom 0 n).map (·.eval σ) = y := by
    simp only [nodesFrom, List.map_map, y]
    refine List.map_inj_left.2 fun i hi => ?_
    simp only [Function.comp, Atom.eval, Nat.zero_add, ← hσ]
    exact Fn.nodes_in F _ x i (List.mem_range.1 hi)
  obtain ⟨s1, s2, s3⟩ := s
  simp only [Stmt.Sat, args, joinFn, Stmt.width] at s1 s2 s3
  refine ⟨?_, ?_⟩
  · simp only [Fn.eval, hσ]
    simp only [joinFn, nodesFrom, List.map_map]
    refine List.map_inj_left.2 fun j hj => ?_
    have hj := List.mem_range.1 hj
    have := sat_muxes _ _ _ _ s3 j hj
    simp only [Function.comp, Atom.eval]
    rw [show n + 2 * k + 1 + j = n + (k + 1) + k + j by omega, this, ← s1 0 (by omega), ← s1 (j + 1) (by omega),
      ← s2 j hj, show n + k + 1 + j = n + (k + 1) + j by omega, show n + 1 + j = n + (j + 1) by omega]
    rfl
  · simp only [Fn.Pre, hσ]
    constructor
    · intro h
      exact ⟨args ▸ h (.app t _ _) (List.mem_cons_self ..), args ▸ h (.app e _ _) (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
    · intro h s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · simpa only [Stmt.Ok, args] using h.1
      rcases List.mem_cons.1 hs with rfl | hs
      · simpa only [Stmt.Ok, args] using h.2
      have : ∀ k c t e, s ∈ muxes c t e k → s.Ok F σ := by
        intro k c
        induction k with
        | zero => intro _ _ h; cases h
        | succ k ih =>
          intro t e h
          rcases List.mem_cons.1 h with rfl | h
          · trivial
          · exact ih _ _ h
      exact this _ _ _ _ hs

theorem range_getD (l : List W) : (List.range l.length).map (l.getD · 0) = l := by
  apply List.ext_getElem <;> simp
  intro i h; simp [h]

/-- The meaning of a join: it is `A` where `A`'s assumptions hold and `B` where `B`'s do. -/
structure Joins (F : Calls) (A B M : Fn) : Prop where
  left : ∀ x, A.Pre F x → M.eval F x = A.eval F x
  right : ∀ x, B.Pre F x → M.eval F x = B.eval F x
  cover : ∀ x, M.Pre F x → A.Pre F x ∨ B.Pre F x

theorem joinOk_parts {ca cb c A B T E M t e} (h : joinOk ca cb c A B T E M t e = true) :
    ∃ a, branchOf A B = some a ∧ T = thenFn A a ∧ E = elseFn B ∧ M = joinFn A.nIn A.outs.length t e ∧
      B.nIn = A.nIn ∧ B.outs.length = A.outs.length ∧ wfBody B.nIn B.body = true ∧
      c = { ca with post := c.post } ∧ c = { cb with post := c.post } ∧
      ca.coarser c.post = true ∧ cb.coarser c.post = true ∧ c.pub = List.range A.nIn := by
  unfold joinOk at h
  split at h
  · cases h
  rename_i a ea
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, _⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  exact ⟨a, ea, h1, h2, h3, h4, h5, h7, h8, h9, h10, h11, h12⟩

section
variable {ca cb c : Contract} {A B T E M : Fn} {t e : Nat} {F : Calls}

theorem join_eval (h : joinOk ca cb c A B T E M t e = true)
    (ht : ∀ x, F.fn t x = T.eval F x) (he : ∀ x, F.fn e x = E.eval F x) :
    ∃ a, branchOf A B = some a ∧ ∀ x, M.eval F x = if a.eval (A.nodes F.fn x) = 0 then B.eval F x else A.eval F x := by
  obtain ⟨a, ea, rfl, rfl, rfl, n, k, -⟩ := joinOk_parts h
  refine ⟨a, ea, fun x => ?_⟩
  have e1 : F.fn t ((List.range A.nIn).map (x.getD · 0)) = a.eval (A.nodes F.fn x) :: A.eval F x := by
    rw [ht, ← nodes_range F A x]
    simp only [Fn.eval, thenFn, List.map_cons, Fn.nodes, foldl_strip]
    have := nodes_range F A x
    simp only [Fn.nodes] at this
    rw [this]
  have e2 : F.fn e ((List.range A.nIn).map (x.getD · 0)) = B.eval F x := by
    rw [he, ← n]
    have := nodes_range F B x
    simp only [Fn.nodes] at this
    simp only [Fn.eval, elseFn, Fn.nodes, foldl_strip, this]
  rw [(joinFn_spec F _ _ t e x).1, e1, e2]
  have la : (A.eval F x).length = A.outs.length := by simp [Fn.eval]
  have lb : (B.eval F x).length = A.outs.length := by simp [Fn.eval, k]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  split
  · rw [← lb, range_getD]
  · rw [← la, range_getD]

theorem join_pre (h : joinOk ca cb c A B T E M t e = true) (x : List W) :
    M.Pre F x ↔ F.pre t ((List.range A.nIn).map (x.getD · 0)) ∧ F.pre e ((List.range A.nIn).map (x.getD · 0)) := by
  obtain ⟨a, ea, rfl, rfl, rfl, -⟩ := joinOk_parts h
  exact (joinFn_spec F _ _ t e x).2

theorem join_split (h : joinOk ca cb c A B T E M t e = true)
    (ht : ∀ x, F.pre t x → T.Pre F x) (he : ∀ x, F.pre e x → E.Pre F x) {a} (ea : branchOf A B = some a)
    (x : List W) (m : M.Pre F x) :
    (a.eval (A.nodes F.fn x) ≠ 0 → A.Pre F x) ∧ (a.eval (A.nodes F.fn x) = 0 → B.Pre F x) := by
  have m' := (join_pre h x).1 m
  obtain ⟨a', ea', rfl, rfl, rfl, n, k, wb, -⟩ := joinOk_parts h
  obtain rfl : a' = a := Option.some.inj (ea'.symm.trans ea)
  have sp := branchOf_spec ea n wb F x
  have p1 := ht _ m'.1
  have p2 := he _ m'.2
  have na := nodes_range F A x
  have nb := nodes_range F B x
  simp only [Fn.nodes] at na nb
  rw [← n] at p2
  simp only [Fn.Pre, thenFn, elseFn, Fn.nodes, foldl_strip, na, nb] at p1 p2
  exact ⟨fun z => sp.1.2 ⟨p1, z⟩, fun z => sp.2.2 ⟨p2, z⟩⟩

/-- A join assumes nothing if the functions that its parts call assume nothing. -/
theorem join_total (h : joinOk ca cb c A B T E M t e = true)
    (ht : ∀ x, T.Pre F x → F.pre t x) (he : ∀ x, E.Pre F x → F.pre e x)
    (tot : ∀ f args k, .app f args k ∈ A.body ++ B.body → ∀ x, F.pre f x) (x : List W) : M.Pre F x := by
  have key : ∀ {l : List Stmt} {σ}, (∀ s ∈ l, s ∈ A.body ++ B.body) → Ok F σ (stripAsserts l) := by
    intro l σ sub s hs
    obtain ⟨m, na⟩ := List.mem_filter.1 hs
    cases s with
    | app f args k => exact tot f args k (sub _ m) _
    | assert a => cases na
    | _ => trivial
  refine (join_pre h x).2 ?_
  obtain ⟨a, -, rfl, rfl, -⟩ := joinOk_parts h
  exact ⟨ht _ (key fun _ m => List.mem_append_left _ m), he _ (key fun _ m => List.mem_append_right _ m)⟩

theorem joinOk_joins (h : joinOk ca cb c A B T E M t e = true)
    (ht : (∀ x, F.fn t x = T.eval F x) ∧ ∀ x, F.pre t x → T.Pre F x)
    (he : (∀ x, F.fn e x = E.eval F x) ∧ ∀ x, F.pre e x → E.Pre F x) : Joins F A B M := by
  obtain ⟨a, ea, ev⟩ := join_eval h ht.1 he.1
  obtain ⟨_, _, _, _, _, n, _, wb, -⟩ := joinOk_parts h
  refine ⟨fun x p => ?_, fun x p => ?_, fun x m => ?_⟩
  · rw [ev, ite_eq_right ((branchOf_spec ea n wb F x).1.1 p).2]
  · rw [ev, ite_eq_left ((branchOf_spec ea n wb F x).2.1 p).2]
  · have := join_split h ht.2 he.2 ea x m
    by_cases z : a.eval (A.nodes F.fn x) = 0
    · exact .inr (this.2 z)
    · exact .inl (this.1 z)

/-- If both outcomes of a branch meet their contracts, the code meets the common contract, in which every input
is public, and computes the selection of their results, for inputs that meet the conditions of the merged function. -/
theorem joinOk_valid {env p} (h : joinOk ca cb c A B T E M t e = true)
    (ht : (∀ x, F.fn t x = T.eval F x) ∧ ∀ x, F.pre t x → T.Pre F x)
    (he : (∀ x, F.fn e x = E.eval F x) ∧ ∀ x, F.pre e x → E.Pre F x)
    (va : Valid env p ca (A.eval F) (A.Pre F)) (vb : Valid env p cb (B.eval F) (B.Pre F)) :
    Valid env p c (M.eval F) (M.Pre F) := by
  have J := joinOk_joins h ht he
  obtain ⟨a, ea, -, -, -, -, -, -, e1, e2, c1, c2, pub⟩ := joinOk_parts h
  have va := va.weaken c1
  have vb := vb.weaken c2
  rw [← e1] at va
  rw [← e2] at vb
  refine Valid.cases (fun y => decide (a.eval (A.nodes F.fn y) = 0)) fun b => ?_
  have sp := join_split h ht.2 he.2 ea
  cases b with
  | false =>
    have : ∀ x, (M.Pre F x ∧ decide (a.eval (A.nodes F.fn (c.pub.map (x.getD · 0))) = 0) = false) → A.Pre F x :=
      fun x hx => (sp x hx.1).1 (by simpa only [pub, nodes_range, decide_eq_false_iff_not] using hx.2)
    exact va.mono this fun x hx => J.left x (this x hx)
  | true =>
    have : ∀ x, (M.Pre F x ∧ decide (a.eval (A.nodes F.fn (c.pub.map (x.getD · 0))) = 0) = true) → B.Pre F x :=
      fun x hx => (sp x hx.1).2 (by simpa only [pub, nodes_range, decide_eq_true_eq] using hx.2)
    exact vb.mono this fun x hx => J.right x (this x hx)

/-- A valid contract in the form that callers use. -/
theorem Valid.use {env p} {fn : Fn} {f k : Nat} (v : Valid env p c (fn.eval F) (fn.Pre F))
    (hf : (∀ x, F.fn f x = fn.eval F x) ∧ ∀ x, F.pre f x → fn.Pre F x) : Use.Valid env p F ⟨f, c, fn.nIn, k⟩ :=
  Isa.Valid.mono v (fun x hx => by simpa only [Fn.Pre, nodes_take] using hf.2 _ hx)
    fun x _ => by rw [hf.1]; simp only [Fn.eval, nodes_take]

end

end Isa.Sym
