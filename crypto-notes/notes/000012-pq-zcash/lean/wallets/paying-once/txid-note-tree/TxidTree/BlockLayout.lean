import TxidTree.EpochCoverage
/-! The layout of the page's tree edit. A block's root is the root of its members' words, with the mints at position 0. rt, span and Lift are those of the recursive ledger. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.TxidNoteTree
open Safe
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par)
def Mem.word (m : Mem W) : W := tree o DomainTagNumber.wb (m.ids o P)
def Mem.calls (m : Mem W) : List (Call W) := tc o DomainTagNumber.wb (m.ids o P) ++ m.low o P
def rc (d : Nat) (l : List W) : List (Call W) := (rootIn o DomainTagNumber.nd d l).map (DomainTagNumber.nd, ·)
def blkR (dB : Nat) (b : List (Mem W)) : W := root o DomainTagNumber.nd dB (b.map (Mem.word o P))
def rtB (dB dH : Nat) (bs : List (List (Mem W))) : W := root o DomainTagNumber.nd dH (bs.map (blkR o P dB))
def blkCalls (dB : Nat) (b : List (Mem W)) : List (Call W) := rc o dB (b.map (Mem.word o P)) ++ b.flatMap (Mem.calls o P)
def nodeCalls (dB dH : Nat) (bs : List (List (Mem W))) : List (Call W) := rc o dH (bs.map (blkR o P dB)) ++ bs.flatMap (blkCalls o P dB)
def NP.M (n : NP W) (cm : W) : W := (val o).climb DomainTagNumber.wb (n.w o cm) n.p2
def NP.okB (n : NP W) (d : Nat) (cm rt : W) : Bool := (n.kind == 1 || n.kind == 2 || n.q.contains cm) && n.p3.length == d && (val o).climb DomainTagNumber.nd (n.M o cm) n.p3 == rt
def NP.callsB (n : NP W) (cm : W) : List (Call W) := [(DomainTagNumber.wc, n.q), (DomainTagNumber.wtx, n.wIn o cm)] ++ climbCalls o DomainTagNumber.wt (o.H DomainTagNumber.wc n.q) n.p1 ++
  climbCalls o DomainTagNumber.wb (n.w o cm) n.p2 ++ climbCalls o DomainTagNumber.nd (n.M o cm) n.p3
/-- fixed depth; the bit marks the leftmost spine, whose leaf is skipped. any: the deletion, skip at every place -/
inductive OpD (D : List (Call W)) (any : Bool) (Lf : W → List W → Prop) : Nat → Bool → W → List W → Prop
  | zero {d k} : OpD D any Lf d k (zero o) []
  | skip {x k} : (k || any) = true → OpD D any Lf 0 k x []
  | leaf {x l k} : Lf x l → OpD D any Lf 0 k x l
  | node {d k a b l r} : (DomainTagNumber.nd, [a, b]) ∈ D → OpD D any Lf d k a l → OpD D any Lf d false b r → OpD D any Lf (d+1) k (o.H DomainTagNumber.nd [a, b]) (l ++ r)
def CovB (D : List (Call W)) (any : Bool) (f : U) (dB lgE : Nat) : W → List W → Prop :=
  OpD o D false (OpD o D any (Op o D DomainTagNumber.wb (LfW o D f)) dB true) lgE false
def Mem.filed (f : U) (m : Mem W) : List W := m.bodies.flatMap (Body.filed f)
def filedB (f : U) (e : List (List (Mem W))) : List W := e.flatMap (·.flatMap (Mem.filed f))
variable {o P} {D : List (Call W)} {f : U}
theorem root_take (t) : ∀ d (xs : List W), root o t d (xs.take (2^d)) = root o t d xs
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | d+1, [] => by simp
  | d+1, x :: r => by
    have p : 0 < 2^d := Nat.pow_pos (by decide)
    obtain ⟨n, e⟩ : ∃ n, 2^(d+1) = n + 1 := ⟨2^(d+1) - 1, by omega⟩
    have : root o t (d+1) ((x :: r).take (2^(d+1))) = o.H t [root o t d (((x :: r).take (2^(d+1))).take (2^d)), root o t d (((x :: r).take (2^(d+1))).drop (2^d))] := by rw [e]; rfl
    rw [this, List.take_take, List.drop_take, Nat.min_eq_left (by omega), show 2^(d+1) - 2^d = 2^d by omega, root_take t d (List.drop ..)]; rfl
/-- a word that climbs k steps to a root of depth a + k is the subtree that the bits name -/
theorem sub (nc : NC o.H (zero o) D) {a x} : ∀ {k xs} {p : Path W Bool}, p.length = k → climbCalls o DomainTagNumber.nd x p ⊆ D → rc o (a + k) xs ⊆ D →
    (val o).climb DomainTagNumber.nd x p = root o DomainTagNumber.nd (a + k) xs → x = root o DomainTagNumber.nd a ((xs.drop (ofBits (p.map (·.1)) * 2^a)).take (2^a)) := by
  intro k; induction k with
  | zero => intro xs p l _ _ e; cases List.eq_nil_of_length_eq_zero l; simpa [ofBits, root_take, Alg.climb] using e
  | succ k ih =>
    intro xs p l c r e
    obtain rfl | ⟨p, ⟨b, s⟩, rfl⟩ := List.eq_nil_or_concat p; cases l
    rw [List.concat_eq_append] at *
    have lp : p.length = k := by simpa using l
    simp only [climbCalls, calls_append, tag, List.map_append, List.append_subset, ← climb_eq, AppendTrees.calls, List.map_cons, List.cons_subset] at c
    have lt : ofBits (p.map (·.1)) < 2^k := by rw [ofBits_eq, ← lp]; exact AppendTrees.idx_lt p
    have ix : ofBits ((p ++ [(b, s)]).map (·.1)) = ofBits (p.map (·.1)) + 2^k * b.toNat := by simp only [ofBits_eq, AppendTrees.idx_append, lp, AppendTrees.idx, Nat.mul_zero, Nat.add_zero]
    rw [climb_app] at e; rw [ix]
    have pw : 2^(a+k) = 2^k * 2^a := by rw [Nat.pow_add, Nat.mul_comm]
    cases xs with
    | nil => cases b <;> exact (nc.ne c.2.1 e).elim
    | cons y t =>
      simp only [rc, rootIn, Nat.add_eq, List.cons_append, List.map_cons, List.map_append, List.cons_subset, List.append_subset] at r
      cases b
      · rw [ih lp c.1 r.2.1 (List.cons.inj (nc.args c.2.1 r.1 e).2).1, List.drop_take, List.take_take, Nat.min_eq_left]; simp
        have := Nat.mul_le_mul_right (2^a) (Nat.succ_le_of_lt lt); rw [Nat.succ_mul] at this; omega
      · rw [ih lp c.1 r.2.2 (List.cons.inj (List.cons.inj (nc.args c.2.1 r.1 e).2).2).1, List.drop_drop, pw]; simp [Nat.add_mul, Nat.add_comm]
theorem leaf_at (nc : NC o.H (zero o) D) {α} {g : α → W} {x k} {ys : List α} {p : Path W Bool} (l : p.length = k) (c : climbCalls o DomainTagNumber.nd x p ⊆ D) (r : rc o k (ys.map g) ⊆ D)
    (e : (val o).climb DomainTagNumber.nd x p = root o DomainTagNumber.nd k (ys.map g)) (nz : x ≠ zero o) : ∃ y, ys[ofBits (p.map (·.1))]? = some y ∧ x = g y := by
  have := sub nc (a := 0) l c (by simpa using r) (by simpa using e)
  rw [root_take, Nat.pow_zero, Nat.mul_one, ← List.map_drop] at this
  cases q : ys.drop (ofBits (p.map (·.1))) with
  | nil => rw [q] at this; exact (nz this).elim
  | cons y t => rw [q] at this; exact ⟨y, by rw [← List.head?_drop, q]; rfl, this⟩
theorem Cl.nz (nc : NC o.H (zero o) D) {t x y} (h : Cl o D t x y) (n : x ≠ zero o) : y ≠ zero o := by
  rcases h.inv with rfl | ⟨_, _, _, k, _, _, rfl⟩; exact n; exact nc.ne k
theorem body_c {bs b} (c : Mem.calls o P (.stamp bs) ⊆ D) (m : b ∈ bs) : (DomainTagNumber.wtx, wIn o P b) ∈ D ∧ sideCalls o (b.pairs.map (·.1)) ⊆ D ∧ sideCalls o (b.pairs.map (·.2)) ⊆ D := by
  have : (DomainTagNumber.wtx, wIn o P b) :: (sideCalls o (b.pairs.map (·.1)) ++ sideCalls o (b.pairs.map (·.2))) ⊆ D := fun x k => c (List.mem_append_right _ (List.mem_flatMap.2 ⟨b, m, k⟩))
  simpa only [List.cons_subset, List.append_subset] using this
theorem ids_c {y : Mem W} (c : y.calls o P ⊆ D) : ∀ z ∈ y.ids o P, Ty o D DomainTagNumber.wb z := by
  cases y <;> intro z m <;> obtain ⟨b, m', rfl⟩ := List.mem_map.1 m
  · exact ⟨_, _, (body_c c m').1, by decide, rfl⟩
  · exact ⟨_, _, c (List.mem_append_right _ (List.mem_map_of_mem m')), by decide, rfl⟩
theorem bits_drop (n) : ∀ l : List Bool, ofBits (l.drop n) = ofBits l / 2^n := by
  induction n with
  | zero => simp
  | succ n ih => intro l; cases l with
    | nil => simp [ofBits]
    | cons b r => rw [List.drop_succ_cons, ih, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]; congr 1; cases b <;> simp [ofBits] <;> omega
theorem w_ty {ci} {n : NP W} (c0 : (DomainTagNumber.cm, ci) ∈ D) (cw : (DomainTagNumber.wtx, n.wIn o (o.H DomainTagNumber.cm ci)) ∈ D) : Ty o D DomainTagNumber.wb (n.w o (o.H DomainTagNumber.cm ci)) := by
  unfold NP.w; split; exact ⟨_, _, c0, by decide, rfl⟩; exact ⟨_, _, cw, by decide, rfl⟩
theorem low_sound {ci} {n : NP W} {y : Mem W} (nc : NC o.H (zero o) D) (c0 : (DomainTagNumber.cm, ci) ∈ D) (cq : (DomainTagNumber.wc, n.q) ∈ D) (cw : (DomainTagNumber.wtx, n.wIn o (o.H DomainTagNumber.cm ci)) ∈ D)
    (c1 : climbCalls o DomainTagNumber.wt (o.H DomainTagNumber.wc n.q) n.p1 ⊆ D) (c2 : climbCalls o DomainTagNumber.wb (n.w o (o.H DomainTagNumber.cm ci)) n.p2 ⊆ D) (hk : (n.kind = 1 ∨ n.kind = 2) ∨ o.H DomainTagNumber.cm ci ∈ n.q)
    (cy : y.calls o P ⊆ D) (e2 : n.M o (o.H DomainTagNumber.cm ci) = y.word o P) : o.H DomainTagNumber.cm ci ∈ y.leaves o := by
  have tw := w_ty c0 cw; have k2 := climb_Cl .here c2
  have mw := typed nc tw (fun x k => cy (List.mem_append_left _ k)) (ids_c cy) (by unfold NP.M at e2; rwa [e2] at k2)
  cases y <;> obtain ⟨b, mb, eb⟩ := List.mem_map.1 mw <;> unfold NP.w at eb <;> split at eb
  · exact absurd (nc.args (body_c cy mb).1 c0 eb).1 (by decide)
  · obtain ⟨k0, k1, _⟩ := body_c cy mb
    have z := (nc.args k0 cw eb).2; simp only [wIn, NP.wIn, List.cons.injEq] at z
    refine List.mem_flatMap.2 ⟨b, mb, ?_⟩; unfold Body.leaves
    by_cases k : n.kind = 1
    · simp [z.2.1, k]
    · have mq := typed nc ⟨_, _, cq, by decide, rfl⟩ (fun x j => k1 (List.mem_append_right _ j)) (side_ty k1) (by
        have := climb_Cl .here c1; have z := z.2.2.2.2.1; rw [if_neg k] at z; rwa [← z] at this)
      obtain ⟨u, mu, eu⟩ := List.mem_map.1 mq
      have := (nc.args (k1 (List.mem_append_left _ (List.mem_map_of_mem mu))) cq eu).2
      obtain ⟨v, mv, rfl⟩ := List.mem_map.1 mu
      have j := (hk.resolve_left (by omega)); rw [← this] at j
      rcases List.mem_append.1 j with j | j
      · exact List.mem_append_left _ (chunks_mem mv j)
      · exact (nc.ne c0 (List.eq_of_mem_replicate j)).elim
  · exact eb ▸ List.mem_map_of_mem mb
  · exact absurd (nc.args (cy (List.mem_append_right _ (List.mem_map_of_mem mb))) cw eb).1 (by decide)
/-- Typed paths. A cm that passes the path is one of the leaves of block h; the bits from dB + lgE up are h's epoch. -/
theorem pathB_sound {dB dH bs ci} {n : NP W} (nc : NC o.H (zero o) D) (N : nodeCalls o P dB dH bs ⊆ D) (c0 : (DomainTagNumber.cm, ci) ∈ D) (c : n.callsB o (o.H DomainTagNumber.cm ci) ⊆ D)
    (h : n.okB o (dB + dH) (o.H DomainTagNumber.cm ci) (rtB o P dB dH bs) = true) : ∃ h b, bs[h]? = some b ∧ o.H DomainTagNumber.cm ci ∈ b.flatMap (Mem.leaves o) ∧
      ofBits ((n.p3.drop (dB + P.lgE)).map (·.1)) = h / 2^P.lgE := by
  simp only [NP.okB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  simp only [NP.callsB, List.append_subset, List.cons_subset] at c
  obtain ⟨⟨⟨⟨cq, cw, _⟩, c1⟩, c2⟩, c3⟩ := c; obtain ⟨⟨hk, l⟩, e⟩ := h
  have tw : Ty o D DomainTagNumber.wb (n.w o (o.H DomainTagNumber.cm ci)) := by unfold NP.w; split; exact ⟨_, _, c0, by decide, rfl⟩; exact ⟨_, _, cw, by decide, rfl⟩
  have k2 := climb_Cl .here c2
  have nz := k2.nz nc (by obtain ⟨_, _, m, _, e⟩ := tw; exact e ▸ nc.ne m)
  rw [← List.take_append_drop dB n.p3] at c3 e; rw [climb_app] at e
  simp only [climbCalls, calls_append, tag, List.map_append, List.append_subset, ← climb_eq] at c3
  simp only [nodeCalls, List.append_subset] at N
  obtain ⟨b, q, e⟩ := leaf_at nc (k := dH) (by simp [l]) c3.2 N.1 e ((climb_Cl .here c3.1).nz nc nz)
  have cb : blkCalls o P dB b ⊆ D := fun x k => N.2 (List.mem_flatMap.2 ⟨b, List.mem_of_getElem? q, k⟩)
  obtain ⟨y, r, e2⟩ := leaf_at nc (k := dB) (by simp [l]) c3.1 (fun x k => cb (List.mem_append_left _ k)) e nz
  have m := List.mem_of_getElem? r
  have cy : y.calls o P ⊆ D := fun x k => cb (List.mem_append_right _ (List.mem_flatMap.2 ⟨y, m, k⟩))
  refine ⟨_, b, q, List.mem_flatMap.2 ⟨y, m, ?_⟩, by rw [← bits_drop, List.map_drop, List.map_drop, List.drop_drop]⟩
  exact low_sound nc c0 cq cw c1 c2 hk cy e2
theorem OpD.inv {Lf d k x l} (h : OpD o D false Lf d k x l) : (x = ChainCircuits.zero o ∧ l = []) ∨ (d = 0 ∧ (k = true ∧ l = [] ∨ Lf x l)) ∨
    ∃ e a b p q, d = e + 1 ∧ (DomainTagNumber.nd, [a, b]) ∈ D ∧ OpD o D false Lf e k a p ∧ OpD o D false Lf e false b q ∧ x = o.H DomainTagNumber.nd [a, b] ∧ l = p ++ q := by
  cases h with
  | zero => exact .inl ⟨rfl, rfl⟩
  | skip a => exact .inr (.inl ⟨rfl, .inl ⟨by simpa using a, rfl⟩⟩)
  | leaf a => exact .inr (.inl ⟨rfl, .inr a⟩)
  | node a b c => exact .inr (.inr ⟨_, _, _, _, _, rfl, a, b, c, rfl, rfl⟩)
theorem opd_root {β Lf} {g : β → W} {v : β → List W} (nc : NC o.H (zero o) D) (z0 : Lf (zero o) []) (z1 : ∀ l, Lf (zero o) l → l = []) : ∀ {d k} {ys : List β} {l}, ys.length ≤ 2^d →
    rc o d (ys.map g) ⊆ D → (∀ y ∈ ys, ∀ l, Lf (g y) l → l = v y) → (k = true → ∀ y ∈ ys.head?, v y = []) → OpD o D false Lf d k (root o DomainTagNumber.nd d (ys.map g)) l → l = ys.flatMap v := by
  have nil : ∀ d k l, OpD o D false Lf d k (zero o) l → l = [] := fun d k l h => by
    rcases h.inv with e | ⟨_, e | e⟩ | ⟨_, _, _, _, _, _, m, _, _, e, _⟩; exact e.2; exact e.2; exact z1 _ e; exact (nc.ne m e.symm).elim
  intro d; induction d with
  | zero => intro k ys l n _ u hd h; match ys, n with
    | [], _ => exact nil _ _ _ h
    | [y], _ =>
      rcases h.inv with e | ⟨_, e | e⟩ | ⟨_, _, _, _, _, e, _⟩
      · have : g y = zero o := e.1
        simpa [e.2] using (u y (by simp) [] (this ▸ z0)).symm
      · simp [e.2, hd e.1 y rfl]
      · simpa using u y (by simp) _ e
      · cases e
    | _ :: _ :: _, n => simp at n
  | succ d ih => intro k ys l n c u hd h; cases ys with
    | nil => exact nil _ _ _ h
    | cons y r =>
      simp only [rc, rootIn, List.cons_append, List.map_cons, List.map_append, List.cons_subset, List.append_subset] at c
      rw [← List.map_cons, ← List.map_take, ← List.map_drop] at c
      have E : root o DomainTagNumber.nd (d+1) ((y :: r).map g) = o.H DomainTagNumber.nd [root o DomainTagNumber.nd d (((y :: r).take (2^d)).map g), root o DomainTagNumber.nd d (((y :: r).drop (2^d)).map g)] := by
        rw [List.map_take, List.map_drop]; rfl
      rw [E] at h
      rcases h.inv with e | ⟨e, _⟩ | ⟨_, _, _, _, _, e0, m, p, q, e, rfl⟩
      · exact (nc.ne c.1 e.1).elim
      · cases e
      · cases e0; have := (nc.args c.1 m e).2; simp only [List.cons.injEq, and_true] at this
        rw [← this.1] at p; rw [← this.2] at q
        rw [ih (List.length_take_le ..) c.2.1 (fun y m => u y (List.mem_of_mem_take m)) (fun t x m => hd t x (by rw [List.head?_take] at m; split at m; cases m; exact m)) p,
          ih (k := false) (by rw [List.length_drop, Nat.pow_succ] at *; omega) c.2.2 (fun y m => u y (List.mem_of_mem_drop m)) nofun q, ← List.flatMap_append, List.take_append_drop]
theorem mem_exact (nc : NC o.H (zero o) D) (ni : ∀ e a e' a', (val o).n2 e a = (val o).n2 e' a' → e = e') {y : Mem W} {l} (cy : y.calls o P ⊆ D)
    (z : ∀ b ∈ y.bodies, ∀ g ∈ b.pairs, g.1 ≠ zero o ∧ g.2 ≠ zero o) (h : Op o D DomainTagNumber.wb (LfW o D f) (y.word o P) l) : l = y.filed f := by
  have tl : ∀ x l, LfW o D f x l → Ty o D DomainTagNumber.wb x := fun _ _ ⟨_, _, _, _, _, _, _, m, e, _⟩ => ⟨_, _, m, by decide, e⟩
  cases y with
  | mints cs =>
    rw [op_tree (v := fun _ => []) nc tl (fun x k => cy (List.mem_append_left _ k)) (fun b mb => ⟨ids_c cy _ (List.mem_map_of_mem mb), fun l ⟨_, _, _, _, _, _, _, k, u, _⟩ =>
      absurd (nc.args (cy (List.mem_append_right _ (List.mem_map_of_mem mb))) k u).1 (by decide)⟩) h]
    exact List.flatMap_eq_nil_iff.2 fun _ _ => rfl
  | stamp bs =>
    refine op_tree nc tl (fun x k => cy (List.mem_append_left _ k)) (fun b mb => ⟨ids_c cy _ (List.mem_map_of_mem mb), fun l ⟨e, _, _, _, _, _, _, k, u, h⟩ => ?_⟩) h
    obtain ⟨k0, k1, k2⟩ := body_c cy mb
    have w := (nc.args k0 k u).2; simp only [wIn, List.cons.injEq] at w
    obtain ⟨w0, _, _, _, rfl, rfl, _⟩ := w; obtain rfl := ni _ _ _ _ w0
    have z := z b mb
    unfold Body.filed; split at h <;> simp only [*, ite_true, ite_false]
    · exact op_side nc k1 (fun m => by obtain ⟨g, m, e⟩ := List.mem_map.1 m; exact (z g m).1 e) h
    · exact op_side nc k2 (fun m => by obtain ⟨g, m, e⟩ := List.mem_map.1 m; exact (z g m).2 e) h
/-- what the node's own tests give: the cap on members, no bodies at place 0, no shown word 0 -/
def Wf (o : Ops W) (dB : Nat) (b : List (Mem W)) : Prop := b.length ≤ 2^dB ∧ (∀ y ∈ b.head?, y.bodies = []) ∧ ∀ y ∈ b, ∀ x ∈ y.bodies, ∀ g ∈ x.pairs, g.1 ≠ zero o ∧ g.2 ≠ zero o
theorem covB_exact (nc : NC o.H (zero o) D) (ni : ∀ e a e' a', (val o).n2 e a = (val o).n2 e' a' → e = e') {dB k} {ep : List (List (Mem W))} {l} (n : ep.length ≤ 2^k)
    (N : nodeCalls o P dB k ep ⊆ D) (wf : ∀ b ∈ ep, Wf o dB b) (h : CovB o D false f dB k (rtB o P dB k ep) l) : l = filedB f ep := by
  simp only [nodeCalls, List.append_subset] at N
  have z1 : ∀ l, Op o D DomainTagNumber.wb (LfW o D f) (zero o) l → l = [] := fun l h => mem_exact (P := P) (y := .stamp []) nc ni (by simp [Mem.calls, tc, Mem.ids, Mem.low, rootIn]) nofun h
  have blk : ∀ b : List (Mem W), blkCalls o P dB b ⊆ D → Wf o dB b → ∀ l, OpD o D false (Op o D DomainTagNumber.wb (LfW o D f)) dB true (blkR o P dB b) l → l = b.flatMap (Mem.filed f) := fun b cb w l h =>
    opd_root nc .zero z1 w.1 (fun x k => cb (List.mem_append_left _ k)) (fun y m l h => mem_exact nc ni (fun x k => cb (List.mem_append_right _ (List.mem_flatMap.2 ⟨y, m, k⟩))) (w.2.2 y m) h)
      (fun _ y m => by rw [Mem.filed, w.2.1 y m]; rfl) h
  exact opd_root (k := false) nc .zero (fun l h => blk [] (by cases dB <;> simp [blkCalls, rc, rootIn]) ⟨by simp, nofun, nofun⟩ l (by cases dB <;> exact h)) n N.1
    (fun b m => blk b (fun x k => N.2 (List.mem_flatMap.2 ⟨b, m, k⟩)) (wf b m)) nofun h
/-- The record: x climbs to rt at place f, opens to L, and L passes the top. Then the words of s, t, u, v are the top of the base file. -/
theorem recordB_sound (od : Gap.Ord o.lt) (nc : NC o.H (zero o) D) (ni : ∀ e a e' a', (val o).n2 e a = (val o).n2 e' a' → e = e') {dB dE} {bs : List (List (Mem W))} {x L S M l s t u v rs}
    {p : Path W Bool} : let ep := (bs.drop (f.toNat * 2^P.lgE)).take (2^P.lgE)
    rc o (P.lgE + dE) (bs.map (blkR o P dB)) ⊆ D → nodeCalls o P dB P.lgE ep ⊆ D → (∀ b ∈ ep, Wf o dB b) → p.length = dE → ofBits (p.map (·.1)) = f.toNat → climbCalls o DomainTagNumber.nd x p ⊆ D →
    (val o).climb DomainTagNumber.nd x p = rtB o P dB (P.lgE + dE) bs → S.Perm (filedB f ep) → S.Nodup → one o ∉ S → S.length < M → CovB o D false f dB P.lgE x L →
    s.calls o ++ t.calls o ++ u.calls o ++ v.calls o ⊆ D → (∀ g ∈ L, rdCalls (rs g) ⊆ D) → top o no M l s t u v L rs = true →
    [s.word o, t.word o, u.word o, v.word o] = topQuad o (sortW o S) := by
  intro ep r N wf lp ix c e pm nd n1 fm h ct cq k
  have := sub nc lp c r e; rw [ix, ← List.map_drop, ← List.map_take] at this; subst this
  obtain rfl := covB_exact nc ni (List.length_take_le ..) N wf h
  rw [sortW_eq o od, Gap.sort_perm od pm, ← sortW_eq o od]
  refine rec_exact od nc (pm.length_eq ▸ fm) (pm.nodup_iff.1 nd) (fun m => ?_) (fun m => n1 (pm.mem_iff.2 m)) ct cq k
  obtain ⟨a, ma, k⟩ := List.mem_flatMap.1 m; obtain ⟨y, my, k⟩ := List.mem_flatMap.1 k; obtain ⟨b, mb, k⟩ := List.mem_flatMap.1 k; obtain ⟨g, mg, k⟩ := List.mem_map.1 k
  have := (wf a ma).2.2 y my b mb g mg; split at k; exact this.1 k; exact this.2 k
theorem opd_live {β Lf any} {g : β → W} {v : β → List W} : ∀ {d k} {ys : List β}, ys.length ≤ 2^d → rc o d (ys.map g) ⊆ D →
    (∀ y ∈ ys.tail, Lf (g y) (v y) ∨ any = true ∧ v y = []) → (∀ y ∈ ys.head?, Lf (g y) (v y) ∨ (k || any) = true ∧ v y = []) → OpD o D any Lf d k (root o DomainTagNumber.nd d (ys.map g)) (ys.flatMap v)
  | 0, _, [], _, _, _, _ => .zero
  | 0, _, [y], _, _, _, h => by
    rcases h y rfl with h | h
    · simpa [root] using OpD.leaf h
    · simpa [root, h.2] using OpD.skip h.1
  | 0, _, _ :: _ :: _, n, _, _, _ => by simp at n
  | d+1, _, [], _, _, _, _ => .zero
  | d+1, k, y :: r, n, c, h, hd => by
    simp only [rc, rootIn, List.cons_append, List.map_cons, List.map_append, List.cons_subset, List.append_subset] at c
    rw [← List.map_cons, ← List.map_take, ← List.map_drop] at c
    obtain ⟨j, e⟩ : ∃ j, 2^d = j + 1 := ⟨2^d - 1, by have : 0 < 2^d := Nat.pow_pos (by decide); omega⟩
    have dr : ∀ x ∈ (y :: r).drop (2^d), x ∈ r := fun x m => by rw [e] at m; exact List.mem_of_mem_drop (l := r) m
    have := OpD.node c.1 (opd_live (k := k) (List.length_take_le ..) c.2.1 (fun x m => h x (by rw [e] at m; exact List.mem_of_mem_take (l := r) m)) (by rw [e]; exact hd))
      (opd_live (by rw [List.length_drop, Nat.pow_succ] at *; omega) c.2.2 (fun x m => h x (dr x (List.mem_of_mem_tail m))) fun x m => by simpa using h x (dr x (List.mem_of_mem_head? m)))
    rwa [← List.flatMap_append, List.take_append_drop, List.map_take, List.map_drop] at this
theorem covB_gen {any dB k} {ep : List (List (Mem W))} {v : Mem W → List W} (n : ep.length ≤ 2^k) (N : nodeCalls o P dB k ep ⊆ D) (cap : ∀ b ∈ ep, b.length ≤ 2^dB)
    (hd : ∀ b ∈ ep, ∀ y ∈ b.head?, v y = []) (tl : ∀ b ∈ ep, ∀ y ∈ b.tail, y.calls o P ⊆ D → Op o D DomainTagNumber.wb (LfW o D f) (y.word o P) (v y) ∨ any = true ∧ v y = []) :
    CovB o D any f dB k (rtB o P dB k ep) (ep.flatMap (·.flatMap v)) := by
  simp only [nodeCalls, List.append_subset] at N
  have : ∀ b ∈ ep, OpD o D any (Op o D DomainTagNumber.wb (LfW o D f)) dB true (blkR o P dB b) (b.flatMap v) := fun b m =>
    have cb : blkCalls o P dB b ⊆ D := fun x k => N.2 (List.mem_flatMap.2 ⟨b, m, k⟩)
    opd_live (cap b m) (fun x k => cb (List.mem_append_left _ k))
      (fun y my => tl b m y my fun x k => cb (List.mem_append_right _ (List.mem_flatMap.2 ⟨y, List.mem_of_mem_tail my, k⟩))) fun y my => .inr ⟨rfl, hd b m y my⟩
  exact opd_live n N.1 (fun b m => .inl (this b (List.mem_of_mem_tail m))) fun b m => .inl (this b (List.mem_of_mem_head? m))
/-- an honest builder has the opening if places above 0 hold stamps -/
theorem covB_live {dB k} {ep : List (List (Mem W))} (n : ep.length ≤ 2^k) (N : nodeCalls o P dB k ep ⊆ D) (wf : ∀ b ∈ ep, Wf o dB b) (st : ∀ b ∈ ep, ∀ y ∈ b.tail, ∃ bs, y = .stamp bs) :
    CovB o D false f dB k (rtB o P dB k ep) (filedB f ep) := by
  refine covB_gen n N (fun b m => (wf b m).1) (fun b m y my => by rw [Mem.filed, (wf b m).2.1 y my]; rfl) fun a m y my cy => .inl ?_
  obtain ⟨bs, rfl⟩ := st a m y my
  refine op_live (by rw [Mem.ids, List.length_map]; exact tree_fits _) (fun x k => cy (List.mem_append_left _ k)) fun b mb => ?_
  obtain ⟨k0, k1, k2⟩ := body_c cy mb; have z := (wf a m).2.2 _ (List.mem_of_mem_tail my) b mb
  refine ⟨_, _, _, _, _, _, _, k0, rfl, ?_⟩
  unfold Body.filed; split
  · exact side_live k1 fun m => by obtain ⟨g, m, e⟩ := List.mem_map.1 m; exact (z g m).1 e
  · exact side_live k2 fun m => by obtain ⟨g, m, e⟩ := List.mem_map.1 m; exact (z g m).2 e
/-- deletion: skip at any place, and every epoch opens to the empty list -/
theorem skip_any_omits {dB k} {ep : List (List (Mem W))} (n : ep.length ≤ 2^k) (N : nodeCalls o P dB k ep ⊆ D) (cap : ∀ b ∈ ep, b.length ≤ 2^dB) : CovB o D true f dB k (rtB o P dB k ep) [] := by
  have := covB_gen (any := true) (f := f) (v := fun _ => []) n N cap (fun _ _ _ _ => rfl) fun _ _ _ _ _ => .inr ⟨rfl, rfl⟩
  rwa [List.flatMap_eq_nil_iff.2 fun _ _ => List.flatMap_eq_nil_iff.2 fun _ _ => rfl] at this
theorem has_path (t) {d} {xs : List W} {x} (m : x ∈ xs) (n : xs.length ≤ 2^d) : ∃ p : Path W Bool, p.length = d ∧ (val o).climb t x p = root o t d xs := by
  obtain ⟨i, h, rfl⟩ := List.getElem_of_mem m
  exact ⟨pathOf o t d xs i, by simp, by rw [← climb_pathOf o t d xs i h (by omega)]; simp [List.getD_eq_getElem?_getD, h]⟩
theorem mem_chunks {α} {x : α} : ∀ {n} {l : List α}, l.length ≤ 4 * n → x ∈ l → ∃ q ∈ chunks 4 n l, x ∈ q
  | 0, l, n, m => by cases l; cases m; simp at n
  | k+1, l, n, m => by
    rw [← List.take_append_drop 4 l] at m; rcases List.mem_append.1 m with m | m
    · exact ⟨_, List.mem_cons_self .., m⟩
    · obtain ⟨q, a, b⟩ := mem_chunks (n := k) (by rw [List.length_drop]; omega) m; exact ⟨q, List.mem_cons_of_mem _ a, b⟩
theorem chunks_len {α} : ∀ n (l : List α), (chunks 4 n l).length = n | 0, _ => rfl | n+1, l => by simp [chunks, chunks_len n]
theorem dep_le {n k : Nat} (h : n ≤ 2^k) : (2 * n - 1).log2 ≤ k := by
  by_cases z : n = 0; simp [z]
  have := (Nat.log2_lt (n := 2 * n - 1) (k := k + 1) (by omega)).2 (by rw [Nat.pow_succ]; omega); omega
/-- every leaf has a path, within k1 and k2 passable steps -/
theorem pathB_live {dB dH k1 k2 h : Nat} {bs : List (List (Mem W))} {b y x} (q : bs[h]? = some b) (hh : h < 2^dH) (cap : b.length ≤ 2^dB) (m : y ∈ b) (mx : x ∈ y.leaves o)
    (c2 : (y.ids o P).length ≤ 2^k2) (c1 : ∀ z ∈ y.bodies, (z.pairs.length + 3) / 4 ≤ 2^k1) : ∃ n : NP W, n.okB o (dB + dH) x (rtB o P dB dH bs) = true ∧
      n.p1.length ≤ k1 ∧ n.p2.length ≤ k2 ∧ ofBits ((n.p3.drop dB).map (·.1)) = h := by
  obtain ⟨pa, la, ea⟩ := has_path (o := o) DomainTagNumber.nd (List.mem_map_of_mem (f := Mem.word o P) m) (by simpa using cap)
  have lt := (List.getElem?_eq_some_iff.1 q).1
  have eb := climb_pathOf o DomainTagNumber.nd dH (bs.map (blkR o P dB)) h (by simpa using lt) hh
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, q, Option.map_some, Option.getD_some] at eb
  have fin : ∀ n : NP W, n.p3 = pa ++ pathOf o DomainTagNumber.nd dH (bs.map (blkR o P dB)) h → n.M o x = y.word o P → (n.kind == 1 || n.kind == 2 || n.q.contains x) = true →
      n.okB o (dB + dH) x (rtB o P dB dH bs) = true ∧ ofBits ((n.p3.drop dB).map (·.1)) = h := fun n a c d => by
    refine ⟨by simp only [NP.okB, d, a, c, climb_app, ea, List.length_append, la, pathOf_length, beq_self_eq_true, Bool.true_and, beq_iff_eq]; exact eb, ?_⟩
    rw [a, ← la, List.drop_left, bits_pathOf _ _ _ _ _ hh]
  cases y with
  | mints cs =>
    obtain ⟨p2, l2, e2⟩ := has_path (o := o) DomainTagNumber.wb mx (tree_fits _)
    have := fin ⟨2, [], x, x, x, x, x, x, [], p2, _⟩ rfl e2 rfl
    exact ⟨_, this.1, Nat.zero_le _, l2 ▸ dep_le c2, this.2⟩
  | stamp zs =>
    obtain ⟨z, mz, mx⟩ := List.mem_flatMap.1 mx
    obtain ⟨p2, l2, e2⟩ := has_path (o := o) DomainTagNumber.wb (List.mem_map_of_mem (f := wid o P) mz) (tree_fits _)
    rcases List.mem_append.1 mx with mx | mx
    · obtain ⟨u, mu, xu⟩ := mem_chunks (n := ((z.pairs.map (·.1)).length + 3) / 4) (by omega) mx
      obtain ⟨p1, l1, e1⟩ := has_path (o := o) DomainTagNumber.wt (List.mem_map_of_mem (f := o.H DomainTagNumber.wc) (List.mem_map_of_mem (f := padSplit o) mu)) (tree_fits _)
      have := fin ⟨0, padSplit o u, (val o).n2 z.x z.fee, z.cmF, zero o, z.m o P, x, side o (z.pairs.map (·.2)), p1, p2, _⟩ rfl
        (by simp only [NP.M, NP.w, NP.wIn, e1]; exact e2) (by simp [padSplit, xu])
      exact ⟨_, this.1, l1 ▸ dep_le (by simpa [chunks_len] using c1 z mz), l2 ▸ dep_le c2, this.2⟩
    · cases List.mem_singleton.1 mx
      have := fin ⟨1, [], (val o).n2 z.x z.fee, z.cmF, zero o, z.m o P, side o (z.pairs.map (·.1)), side o (z.pairs.map (·.2)), [], p2, _⟩ rfl
        (by simp only [NP.M, NP.w, NP.wIn, ite_true]; rw [if_neg (by decide)]; exact e2) (by simp)
      exact ⟨_, this.1, Nat.zero_le _, l2 ▸ dep_le c2, this.2⟩
/-- a live row of the base child (checks gapIn and 10) whose leaf block holds g is a presence read under its top block -/
theorem rowQuad_Rd {d cv c g} {r : Row W U Bool} (o1 : P.off .gapIn = false) (o2 : P.off (.slot 10) = false) (h : P.ok (rowQuad (val o) P cv d c r) = true) (lv : r.b (val o) 0 = true) (m : g ∈ r.q (val o) 0)
    (cs : ∀ l ≤ d, (if l = 0 then DomainTagNumber.leaf else DomainTagNumber.quad, r.q (val o) l) ∈ D) : ∃ z ∈ r.q (val o) (d+1), Rd o D g z := by
  simp only [Par.ok, rowQuad, o1, o2, Bool.false_or, List.all_append, List.all_flatMap, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.all_cons, List.map_cons, List.map_nil,
    Chk.ok, lv, List.all_nil, and_true] at h
  have pk : ∀ l, r.pick (val o) l ∈ r.q (val o) (l+1) := fun l => by
    simp only [Row.pick, Row.q, val, Nat.mul_add, Nat.add_assoc]; split <;> split <;> simp
  have : ∀ l ≤ d, ∃ z ∈ r.q (val o) (l+1), Rd o D g z := fun l => by
    induction l with
    | zero =>
      intro _; have k1 : o.H DomainTagNumber.leaf (r.q (val o) 0) = r.pick (val o) 0 := eq_of_beq (h.2 0 (by omega)).1
      exact ⟨_, pk 0, k1 ▸ .leaf (cs 0 (by omega)) m⟩
    | succ l ih =>
      intro n; obtain ⟨z, mz, rz⟩ := ih (by omega); have k := h.2 (l+1) (by omega)
      cases e : r.pass (val o) d (l+1) <;> rw [e] at k
      · have k1 : o.H DomainTagNumber.quad (r.q (val o) (l+1)) = r.pick (val o) (l+1) := eq_of_beq k.1
        exact ⟨_, pk _, k1 ▸ .node (cs (l+1) n) mz rz⟩
      · simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at k
        exact ⟨z, by unfold Row.q at mz ⊢; rw [k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2]; exact mz, rz⟩
  exact this d (Nat.le_refl _)
end LedgerRules.ChainCircuits.TxidNoteTree
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.pathB_live
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.rowQuad_Rd
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.pathB_sound
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.covB_exact
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.recordB_sound
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.covB_live
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.skip_any_omits
