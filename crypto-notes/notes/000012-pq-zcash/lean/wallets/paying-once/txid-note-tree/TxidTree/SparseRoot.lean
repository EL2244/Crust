import TxidTree.BlockLayout
/-! The sparse root: node(0, 0) := 0 in rt. Places stay heights. V's climb is the same. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.TxidNoteTree
open Safe
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par)
def sp : Ops W := { o with H := fun t xs => if t = DomainTagNumber.nd ∧ xs = [zero o, zero o] then zero o else o.H t xs }
abbrev rs (d : Nat) (xs : List W) : W := root (sp o) DomainTagNumber.nd d xs
def In (D : List (Call W)) (c : Call W) : Prop := c = (DomainTagNumber.nd, [zero o, zero o]) ∨ c ∈ D
def Sub (A D : List (Call W)) : Prop := ∀ c ∈ A, In o D c
def blkS (dB : Nat) (b : List (Mem W)) : W := rs o dB (b.map (Mem.word o P))
def rtS (dB dH : Nat) (bs : List (List (Mem W))) : W := rs o dH (bs.map (blkS o P dB))
/-- the node's calls; node(0, 0) is no call -/
structure NodeS (D : List (Call W)) (dB dH : Nat) (bs : List (List (Mem W))) : Prop where
  top : Sub o (rc (sp o) dH (bs.map (blkS o P dB))) D
  blk : ∀ b ∈ bs, Sub o (rc (sp o) dB (b.map (Mem.word o P))) D
  mem : ∀ b ∈ bs, ∀ y ∈ b, y.calls o P ⊆ D
variable {o P} {D : List (Call W)} {f : U}
theorem rs_nil (d) : rs o d [] = zero o := by cases d <;> rfl
theorem sp00 : (sp o).H DomainTagNumber.nd [zero o, zero o] = zero o := if_pos ⟨rfl, rfl⟩
theorem rs_succ (d xs) : rs o (d+1) xs = (sp o).H DomainTagNumber.nd [rs o d (xs.take (2^d)), rs o d (xs.drop (2^d))] := by
  cases xs; simp [rs_nil, sp00]; rfl
theorem rc_succ {d xs} (h : Sub o (rc (sp o) (d+1) xs) D) : In o D (DomainTagNumber.nd, [rs o d (xs.take (2^d)), rs o d (xs.drop (2^d))]) ∧ Sub o (rc (sp o) d (xs.take (2^d))) D ∧ Sub o (rc (sp o) d (xs.drop (2^d))) D := by
  cases xs with
  | nil => simp only [List.take_nil, List.drop_nil, rs_nil]; exact ⟨.inl rfl, by cases d <;> nofun, by cases d <;> nofun⟩
  | cons y r =>
    simp only [Sub, rc, rootIn, List.cons_append, List.map_cons, List.map_append, List.forall_mem_cons, List.forall_mem_append] at h; exact h
theorem sp_real (nc : NC o.H (zero o) D) {a b c d} (x : In o D (DomainTagNumber.nd, [a, b])) (y : (DomainTagNumber.nd, [c, d]) ∈ D) (e : (sp o).H DomainTagNumber.nd [a, b] = o.H DomainTagNumber.nd [c, d]) : a = c ∧ b = d := by
  simp only [sp] at e; split at e
  · exact (nc.ne y e.symm).elim
  · next k => simpa using (nc.args (x.resolve_left fun z => k ⟨trivial, (Prod.mk.inj z).2⟩) y e).2
theorem sp_inj (nc : NC o.H (zero o) D) {a b c d} (x : In o D (DomainTagNumber.nd, [a, b])) (y : In o D (DomainTagNumber.nd, [c, d])) (e : (sp o).H DomainTagNumber.nd [a, b] = (sp o).H DomainTagNumber.nd [c, d]) : a = c ∧ b = d := by
  by_cases k : [c, d] = [zero o, zero o]
  · by_cases j : [a, b] = [zero o, zero o]
    · simpa using j.trans k.symm
    · have := sp_real nc y (x.resolve_left fun z => j (Prod.mk.inj z).2) (e.symm.trans (if_neg fun z => j z.2)); exact ⟨this.1.symm, this.2.symm⟩
  · exact sp_real nc x (y.resolve_left fun z => k (Prod.mk.inj z).2) (e.trans (if_neg fun z => k z.2))
/-- the node's climb of T_f, with node(0, 0) = 0: also an empty epoch has its path -/
theorem subS (nc : NC o.H (zero o) D) {a x} : ∀ {k xs} {p : Path W Bool}, p.length = k → Sub o (climbCalls (sp o) DomainTagNumber.nd x p) D → Sub o (rc (sp o) (a + k) xs) D →
    (val (sp o)).climb DomainTagNumber.nd x p = rs o (a + k) xs → x = rs o a ((xs.drop (ofBits (p.map (·.1)) * 2^a)).take (2^a)) := by
  intro k; induction k with
  | zero => intro xs p l _ _ e; cases List.eq_nil_of_length_eq_zero l; simpa [ofBits, root_take, Alg.climb] using e
  | succ k ih =>
    intro xs p l c r e
    obtain rfl | ⟨p, ⟨b, s⟩, rfl⟩ := List.eq_nil_or_concat p; cases l
    rw [List.concat_eq_append] at *
    have lp : p.length = k := by simpa using l
    simp only [Sub, climbCalls, calls_append, tag, List.map_append, List.forall_mem_append, ← climb_eq, AppendTrees.calls, List.map_cons, List.forall_mem_cons] at c
    have lt : ofBits (p.map (·.1)) < 2^k := by rw [ofBits_eq, ← lp]; exact AppendTrees.idx_lt p
    have ix : ofBits ((p ++ [(b, s)]).map (·.1)) = ofBits (p.map (·.1)) + 2^k * b.toNat := by simp only [ofBits_eq, AppendTrees.idx_append, lp, AppendTrees.idx, Nat.mul_zero, Nat.add_zero]
    have r := rc_succ (d := a + k) r
    rw [climb_app, ← Nat.add_assoc, rs_succ] at e; rw [ix]
    have pw : 2^(a+k) = 2^k * 2^a := by rw [Nat.pow_add, Nat.mul_comm]
    cases b
    · rw [ih lp c.1 r.2.1 (sp_inj nc c.2.1 r.1 e).1, List.drop_take, List.take_take, Nat.min_eq_left]; simp
      have := Nat.mul_le_mul_right (2^a) (Nat.succ_le_of_lt lt); rw [Nat.succ_mul] at this; omega
    · rw [ih lp c.1 r.2.2 (sp_inj nc c.2.1 r.1 e).2, List.drop_drop, pw]; simp [Nat.add_mul, Nat.add_comm]
theorem climb_sp (nc : NC o.H (zero o) D) : ∀ {p : Path W Bool} {x}, x ≠ zero o → climbCalls o DomainTagNumber.nd x p ⊆ D →
    (val (sp o)).climb DomainTagNumber.nd x p = (val o).climb DomainTagNumber.nd x p ∧ climbCalls (sp o) DomainTagNumber.nd x p = climbCalls o DomainTagNumber.nd x p
  | [], _, _, _ => ⟨rfl, rfl⟩
  | (b, s) :: p, x, n, c => by
    simp only [climbCalls, AppendTrees.calls, tag, List.map_cons, List.cons_subset, climb_eq, AppendTrees.climb, List.foldl_cons] at c ⊢
    have e : AppendTrees.step (nd (sp o) DomainTagNumber.nd) x (b, s) = AppendTrees.step (nd o DomainTagNumber.nd) x (b, s) := by
      cases b <;> simp [AppendTrees.step, nd, sp, n]
    have := climb_sp nc (p := p) (x := AppendTrees.step (nd o DomainTagNumber.nd) x (b, s)) (by rw [AppendTrees.step_arg]; exact nc.ne c.1) c.2
    simp only [climbCalls, tag, climb_eq, AppendTrees.climb] at this
    rw [e, this.1, this.2]; exact ⟨rfl, rfl⟩
theorem leafS (nc : NC o.H (zero o) D) {α} {g : α → W} {x k} {ys : List α} {p : Path W Bool} (l : p.length = k) (c : climbCalls o DomainTagNumber.nd x p ⊆ D) (r : Sub o (rc (sp o) k (ys.map g)) D)
    (e : (val o).climb DomainTagNumber.nd x p = rs o k (ys.map g)) (nz : x ≠ zero o) : ∃ y, ys[ofBits (p.map (·.1))]? = some y ∧ x = g y := by
  have s := climb_sp nc nz c
  have := subS nc (a := 0) l (fun y m => .inr (c (s.2 ▸ m))) (by simpa using r) (by simpa [s.1] using e)
  rw [rs, root_take, Nat.pow_zero, Nat.mul_one, ← List.map_drop] at this
  cases q : ys.drop (ofBits (p.map (·.1))) with
  | nil => rw [q] at this; exact (nz this).elim
  | cons y t => rw [q] at this; exact ⟨y, by rw [← List.head?_drop, q]; rfl, this⟩
theorem pathS_sound {dB dH bs ci} {n : NP W} (nc : NC o.H (zero o) D) (N : NodeS o P D dB dH bs) (c0 : (DomainTagNumber.cm, ci) ∈ D) (c : n.callsB o (o.H DomainTagNumber.cm ci) ⊆ D)
    (h : n.okB o (dB + dH) (o.H DomainTagNumber.cm ci) (rtS o P dB dH bs) = true) : ∃ h b, bs[h]? = some b ∧ o.H DomainTagNumber.cm ci ∈ b.flatMap (Mem.leaves o) ∧
      ofBits ((n.p3.drop (dB + P.lgE)).map (·.1)) = h / 2^P.lgE := by
  simp only [NP.okB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  simp only [NP.callsB, List.append_subset, List.cons_subset] at c
  obtain ⟨⟨⟨⟨cq, cw, _⟩, c1⟩, c2⟩, c3⟩ := c; obtain ⟨⟨hk, l⟩, e⟩ := h
  have nz := (climb_Cl .here c2).nz nc (by obtain ⟨_, _, m, _, e⟩ := w_ty c0 cw; exact e ▸ nc.ne m)
  rw [← List.take_append_drop dB n.p3] at c3 e; rw [climb_app] at e
  simp only [climbCalls, calls_append, tag, List.map_append, List.append_subset, ← climb_eq] at c3
  obtain ⟨b, q, e⟩ := leafS nc (k := dH) (by simp [l]) c3.2 N.top e ((climb_Cl .here c3.1).nz nc nz)
  have mb := List.mem_of_getElem? q
  obtain ⟨y, r, e2⟩ := leafS nc (k := dB) (by simp [l]) c3.1 (N.blk b mb) e nz
  have m := List.mem_of_getElem? r
  exact ⟨_, b, q, List.mem_flatMap.2 ⟨y, m, low_sound nc c0 cq cw c1 c2 hk (N.mem b mb y m) e2⟩, by rw [← bits_drop, List.map_drop, List.map_drop, List.drop_drop]⟩
/-- the posted top extends the base chain of records -/
theorem rec_link {files : Nat → List W} {w Z} (h : Z = topQuad o (sortW o (files w))) : linkQuad (val o) (chQuad o false files w) (.ofNat w) (.ofNat w) Z = chQuad o false files (w + 1) := by
  rw [chQuad, h]; rfl
end LedgerRules.ChainCircuits.TxidNoteTree
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.rec_link
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.pathS_sound
