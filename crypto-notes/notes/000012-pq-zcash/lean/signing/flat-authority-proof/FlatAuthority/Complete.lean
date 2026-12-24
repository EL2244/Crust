import FlatAuthority.Sound
/-! Lemma I', converse: masks whose policies are met by at most r signatures have a witness. -/
namespace SealedCell.Flat
open TowerField Leaf
variable (E : Env) (Q : Qy → Prop)

/-- A member's signature, with its leaf and path. -/
structure Row where
  (kd uw : Dg)
  path : Cell.Path2
  sig : Nat → K
/-- The opening of a policy, with the signatures that meet it. -/
structure Quorum where
  t : K
  kr : Dg
  s : Mask
  rows : List Row
/-- A mask and class, with the policies of its cells. -/
structure Group where
  mask : K
  k : Fin 3
  qs : List Quorum

def Quorum.pol (q : Quorum) : Dg := ev E (com2 E "pol" (polM E q.t q.kr) q.s)
def Row.OK (kr msg : Dg) (a : Row) : Prop := climb E pn (ev E (plQ a.kd a.uw)) a.path 4 = kr ∧ E.Vf a.kd msg a.sig ∧
  Q (plQ a.kd a.uw) ∧ All Q (climbQ E pn (ev E (plQ a.kd a.uw)) a.path 4)
/-- t >= 1 valid signatures, listed by rising seat -/
def Quorum.OK (msg : Dg) (q : Quorum) : Prop := q.rows.length = q.t.toNat ∧ q.rows ≠ [] ∧
  (q.rows.Pairwise fun a b => idxOf a.path 4 < idxOf b.path 4) ∧ (∀ a ∈ q.rows, a.OK E Q q.kr msg) ∧
  All Q (com2Q E "pol" (polM E q.t q.kr) q.s)
def Group.OK (m : Fin 3 → Dg) (rk : Nat → Dg) (g : Group) : Prop := g.mask.toNat < 2 ^ 32 ∧ g.qs ≠ [] ∧ Q (msgQ (m g.k) g.mask.toNat) ∧
  (∀ q ∈ g.qs, q.OK E Q (ev E (msgQ (m g.k) g.mask.toNat))) ∧
  ∀ i, g.mask.getLsbD i → ∃ q0 ∈ g.qs, ∃ q1 ∈ g.qs, ∃ s, rk i = ev E (com2 E "rk" ((q0.pol E).l ++ (q1.pol E).l) s) ∧
    All Q (com2Q E "rk" ((q0.pol E).l ++ (q1.pol E).l) s)
/-- The number of signatures, one for each seat of each policy of each mask. -/
def Group.size (g : Group) : Nat := (g.qs.map (·.rows.length)).sum
def union : List Group → K → K
  | [], c => c
  | g :: G, c => union G (c ||| g.mask)

/-- The clauses that concern check j and its predecessor. -/
structure Good (w : Wit) (j : Nat) : Prop where
  sig : E.Vf (w.c j).kd (ev E ((w.c j).msgIn w.m)) (w.c j).sig
  q : All Q ((w.c j).Q E w.m)
  low : (w.c j).mask.toNat < 2 ^ 32
  new : (w.c j).nm → (w.c j).nw ∧ (w.c j).mask &&& w.cov j = 0
  old : ¬ (w.c j).nm → 0 < j ∧ (w.c j).mask = (w.c (j-1)).mask ∧ (w.c j).x = (w.c (j-1)).x ∧ (w.c j).y = (w.c (j-1)).y
  one : (w.c j).nw → w.n j = 1
  more : ¬ (w.c j).nw → (w.c j).pol E = (w.c (j-1)).pol E ∧ (w.c (j-1)).seat < (w.c j).seat ∧ w.n j = w.n (j-1) + 1
def Pre (w : Wit) (j : Nat) : Prop := ∀ i < j, Good E Q w i
/-- Some check below j has this mask and policy, and has reached its threshold. -/
def Has (w : Wit) (j : Nat) (mask : K) (pol : Dg) : Prop := ∃ i < j, (w.c i).mask = mask ∧ (w.c i).pol E = pol ∧ w.n i = (w.c i).t
/-- w' agrees with w below j -/
def Ext (w w' : Wit) (j : Nat) : Prop := w'.m = w.m ∧ w'.rk = w.rk ∧ ∀ i < j, w'.c i = w.c i ∧ w'.n i = w.n i
def push (w : Wit) (j : Nat) (c : Check) (n : K) : Wit :=
  { w with c := fun i => if i = j then c else w.c i, n := fun i => if i = j then n else w.n i }
/-- The last check below j has the mask and class of g. -/
def Last (w : Wit) (j : Nat) (g : Group) : Prop := 0 < j ∧ (w.c (j-1)).mask = g.mask ∧ (w.c (j-1)).x = (g.k == 1) ∧ (w.c (j-1)).y = (g.k == 2)
def mkCheck (g : Group) (q : Quorum) (a : Row) (nw nm : Bool) : Check := ⟨g.mask, g.k == 1, g.k == 2, nw, nm, q.t, a.kd, a.uw, a.path, a.sig, q.s⟩

variable {E Q}
theorem Ext.refl {w j} : Ext w w j := ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
theorem Ext.trans {a b c i j} (x : Ext a b i) (y : Ext b c j) (l : i ≤ j) : Ext a c i :=
  ⟨y.1.trans x.1, y.2.1.trans x.2.1, fun k g => ⟨((y.2.2 k (by omega)).1).trans (x.2.2 k g).1, ((y.2.2 k (by omega)).2).trans (x.2.2 k g).2⟩⟩
theorem Ext.cov {w w' j} (x : Ext w w' j) : ∀ i ≤ j, w'.cov i = w.cov i
  | 0, _ => rfl
  | i+1, l => by simp only [Wit.cov, x.cov i (by omega), (x.2.2 i (by omega)).1]
theorem Ext.pre {w w' j} (x : Ext w w' j) (h : Pre E Q w j) : Pre E Q w' j := fun i l => by
  obtain ⟨a, b, c, d, e, f, g⟩ := h i l
  obtain ⟨u, v⟩ := x.2.2 i l; obtain ⟨u', v'⟩ := x.2.2 (i-1) (by omega)
  constructor <;> simp only [u, v, u', v', x.1, x.cov i (by omega)] <;> assumption
theorem Ext.has {w w' i j k p} (x : Ext w w' i) (h : Has E w i k p) (l : i ≤ j) : Has E w' j k p :=
  have ⟨a, b, c⟩ := h; ⟨a, by omega, by rwa [(x.2.2 a b).1, (x.2.2 a b).2]⟩
theorem push_ext {w j c n} : Ext w (push w j c n) j := ⟨rfl, rfl, fun i l => by simp [push, Nat.ne_of_lt l]⟩
theorem push_c {w j c n} : (push w j c n).c j = c ∧ (push w j c n).n j = n := by simp [push]
theorem Pre.succ {w j} (h : Pre E Q w j) (g : Good E Q w j) : Pre E Q w (j+1) := fun i l => by
  by_cases e : i = j
  · exact e ▸ g
  · exact h i (by omega)
theorem mk_cls {g q a nw nm} : (mkCheck g q a nw nm).cls = g.k := by
  have : ∀ k : Fin 3, (if (k == 2) = true then 2 else if (k == 1) = true then 1 else 0) = k := by decide
  exact this g.k

theorem push_good {w : Wit} {j} {g : Group} {q : Quorum} {a : Row} {nw nm : Bool} {n} (lo : g.mask.toNat < 2 ^ 32) (qm : Q (msgQ (w.m g.k) g.mask.toNat))
    (o : Row.OK E Q q.kr (ev E (msgQ (w.m g.k) g.mask.toNat)) a) (qp : All Q (com2Q E "pol" (polM E q.t q.kr) q.s))
    (new : nm → nw ∧ g.mask &&& w.cov j = 0) (old : ¬ nm → Last w j g) (one : nw → n = 1)
    (more : ¬ nw → 0 < j ∧ q.pol E = (w.c (j-1)).pol E ∧ (w.c (j-1)).seat < idxOf a.path 4 ∧ n = w.n (j-1) + 1) :
    Good E Q (push w j (mkCheck g q a nw nm) n) j ∧ (mkCheck g q a nw nm).pol E = q.pol E := by
  have em : (mkCheck g q a nw nm).msgIn w.m = msgQ (w.m g.k) g.mask.toNat := by rw [Check.msgIn, mk_cls]; rfl
  have ek : (mkCheck g q a nw nm).kr E = q.kr := o.1
  have ep : (mkCheck g q a nw nm).pol E = q.pol E := by rw [Check.pol, ek]; rfl
  have x := @push_ext w j (mkCheck g q a nw nm) n
  refine ⟨⟨?_, ?_, ?_, ?_, fun z => ?_, ?_, fun z => ?_⟩, ep⟩ <;> simp only [push_c] at *
  · exact em ▸ o.2.1
  · simp only [All, Check.Q, List.forall_mem_append, List.forall_mem_cons]
    exact ⟨⟨⟨em ▸ qm, o.2.2.1, by simp⟩, o.2.2.2⟩, ek ▸ qp⟩
  · exact lo
  · rw [x.cov j (Nat.le_refl _)]; exact new
  · obtain ⟨a, b, c, d⟩ := old z; rw [(x.2.2 (j-1) (by omega)).1]; exact ⟨a, b.symm, c.symm, d.symm⟩
  · exact one
  · obtain ⟨a, b, c, d⟩ := more z; rw [(x.2.2 (j-1) (by omega)).1, (x.2.2 (j-1) (by omega)).2, ep]; exact ⟨b, c, d⟩

/-- The rest of a run. -/
theorem push_rows {g : Group} {q : Quorum} {m} (lo : g.mask.toNat < 2 ^ 32) (qm : Q (msgQ (m g.k) g.mask.toNat))
    (qp : All Q (com2Q E "pol" (polM E q.t q.kr) q.s)) : ∀ (A : List Row) (w : Wit) j, w.m = m → Pre E Q w j → Last w j g →
    (w.c (j-1)).pol E = q.pol E → (w.c (j-1)).t = q.t → (w.n (j-1)).toNat + A.length = q.t.toNat →
    (A.Pairwise fun a b => idxOf a.path 4 < idxOf b.path 4) →
    (∀ a ∈ A, (w.c (j-1)).seat < idxOf a.path 4 ∧ a.OK E Q q.kr (ev E (msgQ (m g.k) g.mask.toNat))) →
    ∃ w', Ext w w' j ∧ Pre E Q w' (j + A.length) ∧ w'.cov (j + A.length) = w.cov j ∧ Last w' (j + A.length) g ∧ Has E w' (j + A.length) g.mask (q.pol E)
  | [], w, j, _, h, l, p, t, n, _, _ => ⟨w, .refl, h, rfl, l, j-1, by have := l.1; simp; omega, l.2.1, p, by rw [t]; exact BitVec.eq_of_toNat_eq n⟩
  | a :: A, w, j, e, h, l, p, t, n, s, o => by
    subst e
    rw [List.pairwise_cons] at s; rw [List.forall_mem_cons] at o; rw [List.length_cons] at n
    obtain ⟨g1, g2⟩ := push_good (w := w) (j := j) (nw := false) (nm := false) (n := w.n (j-1) + 1) lo qm o.1.2 qp nofun (fun _ => l) nofun
      fun _ => ⟨l.1, p.symm, o.1.1, rfl⟩
    have x := @push_ext w j (mkCheck g q a false false) (w.n (j-1) + 1)
    have lt := q.t.isLt
    obtain ⟨w', a1, a2, a3, a4, a5⟩ := push_rows lo qm qp A (push w j (mkCheck g q a false false) (w.n (j-1) + 1)) (j+1) rfl ((x.pre h).succ g1) (by simp [Last, push_c, mkCheck])
      (by simpa [push_c] using g2) (by simp [push_c, mkCheck]) (by simp only [Nat.add_sub_cancel, push_c, BitVec.toNat_add]; simp; omega) s.2
      fun b mb => ⟨by simpa [push_c, mkCheck, Check.seat] using s.1 b mb, (o.2 b mb).2⟩
    rw [show j + 1 + A.length = j + (a :: A).length by simp; omega] at a2 a3 a4 a5
    exact ⟨w', x.trans a1 (by omega), a2, by rw [a3, Wit.cov, push_c.1, x.cov j (Nat.le_refl _)]; rfl, a4, a5⟩

theorem push_quorum {g : Group} {q : Quorum} {w : Wit} {j} {nm : Bool} (lo : g.mask.toNat < 2 ^ 32) (qm : Q (msgQ (w.m g.k) g.mask.toNat))
    (o : q.OK E Q (ev E (msgQ (w.m g.k) g.mask.toNat))) (h : Pre E Q w j) (new : nm → g.mask &&& w.cov j = 0) (old : ¬ nm → Last w j g) :
    ∃ w', Ext w w' j ∧ Pre E Q w' (j + q.rows.length) ∧ w'.cov (j + q.rows.length) = (if nm then w.cov j ||| g.mask else w.cov j) ∧
      Last w' (j + q.rows.length) g ∧ Has E w' (j + q.rows.length) g.mask (q.pol E) := by
  obtain ⟨n, ne, s, r, qp⟩ := o
  obtain ⟨a, A, e⟩ := List.exists_cons_of_ne_nil ne; rw [e] at n s r ⊢
  rw [List.pairwise_cons] at s; rw [List.forall_mem_cons] at r; rw [List.length_cons] at n
  obtain ⟨g1, g2⟩ := push_good (w := w) (j := j) (nw := true) (nm := nm) (n := 1) lo qm r.1 qp (fun z => ⟨rfl, new z⟩) old (fun _ => rfl) (fun z => absurd rfl z)
  have x := @push_ext w j (mkCheck g q a true nm) 1
  obtain ⟨w', a1, a2, a3, a4, a5⟩ := push_rows lo qm qp A (push w j (mkCheck g q a true nm) 1) (j+1) rfl ((x.pre h).succ g1) (by simp [Last, push_c, mkCheck])
    (by simpa [push_c] using g2) (by simp [push_c, mkCheck]) (by simp only [Nat.add_sub_cancel, push_c]; simp; omega) s.2
    fun b mb => ⟨by simpa [push_c, mkCheck, Check.seat] using s.1 b mb, r.2 b mb⟩
  rw [show j + 1 + A.length = j + (a :: A).length by simp; omega] at a2 a3 a4 a5
  exact ⟨w', x.trans a1 (by omega), a2, by rw [a3, Wit.cov, push_c.1, x.cov j (Nat.le_refl _)]; rfl, a4, a5⟩

theorem push_quorums {g : Group} {m} (lo : g.mask.toNat < 2 ^ 32) (qm : Q (msgQ (m g.k) g.mask.toNat)) :
    ∀ (S : List Quorum) (w : Wit) j, w.m = m → (∀ q ∈ S, q.OK E Q (ev E (msgQ (m g.k) g.mask.toNat))) → Pre E Q w j → Last w j g →
    ∃ w', Ext w w' j ∧ Pre E Q w' (j + (S.map (·.rows.length)).sum) ∧ w'.cov (j + (S.map (·.rows.length)).sum) = w.cov j ∧
      ∀ q ∈ S, Has E w' (j + (S.map (·.rows.length)).sum) g.mask (q.pol E)
  | [], w, j, _, _, h, _ => ⟨w, .refl, h, rfl, by simp⟩
  | q :: S, w, j, e, o, h, l => by
    subst e; rw [List.forall_mem_cons] at o
    obtain ⟨w1, a1, a2, a3, a4, a5⟩ := push_quorum (nm := false) lo qm o.1 h nofun fun _ => l
    obtain ⟨w2, b1, b2, b3, b4⟩ := push_quorums lo qm S w1 _ a1.1 o.2 a2 a4
    simp only [List.map_cons, List.sum_cons, ← Nat.add_assoc]
    exact ⟨w2, a1.trans b1 (by omega), b2, b3.trans a3, List.forall_mem_cons.2 ⟨b1.has a5 (by omega), b4⟩⟩

theorem push_groups {m rk} : ∀ (G : List Group) (w : Wit) j, w.m = m → (∀ g ∈ G, g.OK E Q m rk ∧ g.mask &&& w.cov j = 0) →
    (G.Pairwise fun g g' => g'.mask &&& g.mask = 0) → Pre E Q w j →
    ∃ w', Ext w w' j ∧ Pre E Q w' (j + (G.map Group.size).sum) ∧ w'.cov (j + (G.map Group.size).sum) = union G (w.cov j) ∧
      ∀ g ∈ G, ∀ q ∈ g.qs, Has E w' (j + (G.map Group.size).sum) g.mask (q.pol E)
  | [], w, j, _, _, _, h => ⟨w, .refl, h, rfl, by simp⟩
  | g :: G, w, j, e, o, d, h => by
    subst e; rw [List.forall_mem_cons] at o; rw [List.pairwise_cons] at d
    obtain ⟨⟨⟨lo, ne, qm, oq, -⟩, dj⟩, o⟩ := o
    obtain ⟨q, S, e⟩ := List.exists_cons_of_ne_nil ne; rw [e, List.forall_mem_cons] at oq
    obtain ⟨w1, a1, a2, a3, a4, a5⟩ := push_quorum (nm := true) lo qm oq.1 h (fun _ => dj) fun z => absurd rfl z
    obtain ⟨w2, b1, b2, b3, b4⟩ := push_quorums lo qm S w1 _ a1.1 oq.2 a2 a4
    rw [a3, if_pos rfl] at b3
    obtain ⟨w3, c1, c2, c3, c4⟩ := push_groups G w2 _ (b1.1.trans a1.1)
      (fun g' x => ⟨(o g' x).1, by rw [b3, BitVec.and_or_distrib_left, (o g' x).2, d.1 g' x]; rfl⟩) d.2 b2
    simp only [List.map_cons, List.sum_cons, Group.size, e, ← Nat.add_assoc, List.forall_mem_cons] at *
    exact ⟨w3, (a1.trans b1 (by omega)).trans c1 (by omega), c2, by rw [c3, b3]; rfl,
      ⟨c1.has (b1.has a5 (Nat.le_add_right _ _)) (by omega), fun q x => c1.has (b4 q x) (by omega)⟩, c4⟩

/-- Copies of the last check, with nw = 1 and nm = 0. -/
theorem pad {w : Wit} {j} (l : 0 < j) (h : Pre E Q w j) : ∀ d, ∃ w', Ext w w' j ∧ Pre E Q w' (j + d) ∧ w'.cov (j + d) = w.cov j
  | 0 => ⟨w, .refl, h, rfl⟩
  | d+1 => by
    obtain ⟨v, a, b, c⟩ := pad l h d
    have x := @push_ext v (j+d) { v.c (j+d-1) with nw := true, nm := false } 1
    have g := b (j+d-1) (by omega)
    refine ⟨_, a.trans x (by omega), (x.pre b).succ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    iterate 4 (simp only [push_c]; first | exact g.sig | exact g.q | exact g.low | exact nofun)
    · simp only [push_c, (x.2.2 (j+d-1) (by omega)).1]; exact fun _ => ⟨by omega, trivial, trivial, trivial⟩
    · simp [push_c]
    · simp [push_c]
    · rw [← Nat.add_assoc, Wit.cov, push_c.1, x.cov _ (Nat.le_refl _)]; exact c

theorem union_bit {i} : ∀ G c, (union G c).getLsbD i = true ↔ c.getLsbD i = true ∨ ∃ g ∈ G, g.mask.getLsbD i = true
  | [], c => by simp [union]
  | g :: G, c => by simp [union, union_bit G, or_assoc]

theorem low_bit {a : K} (h : a.toNat < 2 ^ 32) {i} (b : a.getLsbD i = true) : i < 32 := bit_lt h b

/-- Lemma I', converse. One or more disjoint masks, each with a class and at least one policy, whose policies are met
by at most r signatures in all, have a witness for their union, and it hashes only the given openings. -/
theorem complete {r m rk} {G : List Group} (r16 : r ≤ 16) (ne : G ≠ []) (o : ∀ g ∈ G, g.OK E Q m rk)
    (d : G.Pairwise fun g g' => g'.mask &&& g.mask = 0) (n : (G.map Group.size).sum ≤ r) :
    ∃ w, Rel E r w ∧ All Q (w.Qin E r) ∧ w.m = m ∧ w.rk = rk ∧ w.cov r = union G 0 := by
  obtain ⟨w1, a1, a2, a3, a4⟩ := push_groups G ⟨m, rk, fun _ => ⟨0, false, false, false, false, 0, Z, Z, fun _ => default, fun _ => 0, (Z, Z, Z)⟩, fun _ => 0, fun _ => false, fun _ _ => 0, fun _ => (Z, Z, Z)⟩ 0 rfl
    (fun g x => ⟨o g x, by simp [Wit.cov]⟩) d nofun
  simp only [Nat.zero_add, Wit.cov] at a2 a3 a4
  have pos : 0 < (G.map Group.size).sum := by
    obtain ⟨g, G, rfl⟩ := List.exists_cons_of_ne_nil ne
    obtain ⟨q, x⟩ := List.exists_mem_of_ne_nil _ (o g (.head _)).2.1
    obtain ⟨i, l, -⟩ := a4 g (.head _) q x; omega
  obtain ⟨w, b1, b2, b3⟩ := pad pos a2 (r - (G.map Group.size).sum)
  rw [Nat.add_sub_cancel' n] at b2 b3; rw [a3] at b3
  have em : w.m = m := b1.1.trans a1.1
  have er : w.rk = rk := b1.2.1.trans a1.2.1
  have cell : ∀ i, ∃ (p : Bool → Fin 16) (s : Mask), (union G 0).getLsbD i = true →
      (∀ l, (p l).val < r ∧ (w.c (p l)).mask.getLsbD i = true ∧ w.n (p l) = (w.c (p l)).t) ∧
      rk i = ev E (com2 E "rk" (((w.c (p false)).pol E).l ++ ((w.c (p true)).pol E).l) s) ∧
      All Q (com2Q E "rk" (((w.c (p false)).pol E).l ++ ((w.c (p true)).pol E).l) s) := fun i => by
    by_cases b : (union G 0).getLsbD i = true
    · obtain ⟨g, x, y⟩ := ((union_bit G 0).1 b).resolve_left (by simp)
      obtain ⟨q0, x0, q1, x1, s, e, q⟩ := (o g x).2.2.2.2 i y
      obtain ⟨j0, l0, m0, p0, n0⟩ := b1.has (a4 g x q0 x0) n
      obtain ⟨j1, l1, m1, p1, n1⟩ := b1.has (a4 g x q1 x1) n
      refine ⟨fun l => if l then ⟨j1, by omega⟩ else ⟨j0, by omega⟩, s, fun _ => ⟨fun l => ?_, ?_⟩⟩
      · cases l
        · exact ⟨l0, m0 ▸ y, n0⟩
        · exact ⟨l1, m1 ▸ y, n1⟩
      · show rk i = ev E (com2 E "rk" (((w.c j0).pol E).l ++ ((w.c j1).pol E).l) s) ∧ All Q (com2Q E "rk" (((w.c j0).pol E).l ++ ((w.c j1).pol E).l) s)
        rw [p0, p1]; exact ⟨e, q⟩
    · exact ⟨fun _ => 0, (Z, Z, Z), fun z => absurd z b⟩
  choose p s hp using cell
  let v : Wit := { w with beta := (union G 0).getLsbD, ptr := p, srk := s }
  have cv : ∀ j, v.cov j = w.cov j := fun j => (show Ext w v j from ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩).cov j (Nat.le_refl _)
  have rin : ∀ i, v.beta i → v.rkIn E r i = ((w.c (p i false)).pol E).l ++ ((w.c (p i true)).pol E).l := fun i b => by
    rw [Wit.rkIn, p_eq v b, p_eq v b, if_pos ((hp i b).1 false).1, if_pos ((hp i b).1 true).1]
  have pt : ∀ i l j, v.e i l j = true → j < r ∧ (w.c j).mask.getLsbD i = true ∧ w.n j = (w.c j).t := fun i l j e => by
    simp only [Wit.e, Bool.and_eq_true, beq_iff_eq] at e; exact e.2 ▸ (hp i e.1).1 l
  refine ⟨v, fun k => ?_, fun y x => ?_, em, er, (cv r).trans b3⟩
  · cases k
    · exact fun j l => (b2 j l).sig
    · have g := b2 0 (by omega)
      have nm : (w.c 0).nm = true := Classical.byContradiction fun z => absurd (g.old z).1 (by omega)
      exact ⟨(g.new nm).1, nm⟩
    · exact fun j l z => ((b2 j l).new z).1
    · exact fun j l z => cv j ▸ ((b2 j l).new z).2
    · exact fun j l z => ((b2 (j+1) (by omega)).old z).2
    · exact fun j l => (b2 j l).one
    · exact fun j l z => ((b2 (j+1) (by omega)).more z).1
    · exact fun j l z => ((b2 (j+1) (by omega)).more z).2.1
    · exact fun j l z => ((b2 (j+1) (by omega)).more z).2.2
    · show v.cov r = _
      rw [cv, b3]; apply BitVec.eq_of_getLsbD_eq; intro i l; rw [word_bit]
      show _ = (_ && _ && (union G 0).getLsbD i)
      cases b : (union G 0).getLsbD i
      · simp
      · obtain ⟨g, x, y⟩ := ((union_bit G 0).1 b).resolve_left (by simp)
        simp [l, low_bit (o g x).1 y]
    · intro i _ b; rw [rin i b]; exact er ▸ (hp i b).2.1
    · intro j l; refine (kmul_eq_zero _ _).2 (Classical.or_iff_not_imp_right.2 fun z => u_zero v fun i _ s => ?_)
      exact Bool.eq_false_iff.2 fun e => z (BitVec.xor_eq_zero_iff.2 (pt i s j e).2.2)
    · intro j l; apply BitVec.eq_of_getLsbD_eq; intro b lb
      have lw : ∀ k, 32 ≤ k → (v.c j).mask.getLsbD k = false := fun k z =>
        Bool.eq_false_iff.2 fun y => by have := low_bit (b2 j l).low y; omega
      obtain ⟨i, s, li, rfl⟩ : ∃ i, ∃ s : Bool, i < 32 ∧ b = i + 32 * s.toNat := by
        by_cases g : b < 32
        · exact ⟨b, false, g, rfl⟩
        · exact ⟨b - 32, true, by omega, by simp; omega⟩
      have t : (kmul (v.c j).mask 0x100000001).getLsbD (i + 32 * s.toNat) = (v.c j).mask.getLsbD i := by
        cases s; exact (twice_bit lw li).1; exact (twice_bit lw li).2
      rw [BitVec.getLsbD_and, BitVec.getLsbD_not, t, u_bit v s li]
      cases e : v.e i s j
      · simp
      · have : (v.c j).mask.getLsbD i = true := (pt i s j e).2.1
        rw [this]; simp
    · exact fun j _ l => u_zero v fun i _ s => Bool.eq_false_iff.2 fun e => by have := (pt i s j e).1; omega
  · rcases List.mem_append.1 x with x | x
    · obtain ⟨j, l, x⟩ := List.mem_flatMap.1 x; exact (b2 j (List.mem_range.1 l)).q y x
    · obtain ⟨i, l, x⟩ := List.mem_flatMap.1 x; have b := (List.mem_filter.1 l).2
      rw [rin i b] at x; exact (hp i b).2.2 y x

/-- The empty set has a witness, given one valid signature on the empty mask. -/
theorem complete_empty {r m rk k kd sig} (r1 : 1 ≤ r) (r16 : r ≤ 16) (v : E.Vf kd (ev E (msgQ (m k) 0)) sig) :
    ∃ w, Rel E r w ∧ w.m = m ∧ w.rk = rk ∧ w.cov r = 0 := by
  obtain ⟨w, a, -, b⟩ := complete (E := E) (Q := fun _ => True) (m := m) (rk := rk)
    (G := [⟨0, k, [⟨1, climb E pn (ev E (plQ kd Z)) (fun _ => default) 4, (Z, Z, Z), [⟨kd, Z, fun _ => default, sig⟩]⟩]⟩]) r16 (by simp)
    (List.forall_mem_singleton.2 ⟨show 0 < 2 ^ 32 by omega, by simp, trivial, List.forall_mem_singleton.2
      ⟨rfl, by simp, by simp, List.forall_mem_singleton.2 ⟨rfl, v, trivial, fun _ _ => trivial⟩, fun _ _ => trivial⟩, by simp⟩)
    (by simp) (by simpa [Group.size] using r1)
  exact ⟨w, a, by simpa [union] using b⟩

/-- The same for the object that a validator asks for. -/
theorem complete_obj {r m rk} {G : List Group} (r16 : r ≤ 16) (ne : G ≠ []) (o : ∀ g ∈ G, g.OK E Q m rk)
    (d : G.Pairwise fun g g' => g'.mask &&& g.mask = 0) (n : (G.map Group.size).sum ≤ r)
    (q : All Q [snQ (ev E (partQ (union G 0).toNat (ev E (scQ m)) (ev E (rQ rk)))) Z, partQ (union G 0).toNat (ev E (scQ m)) (ev E (rQ rk)), rQ rk, scQ m]) :
    Obj E Q r (ev E (snQ (ev E (partQ (union G 0).toNat (ev E (scQ m)) (ev E (rQ rk)))) Z)) := by
  obtain ⟨w, a, b, rfl, rfl, e⟩ := complete r16 ne o d n
  rw [← e] at q ⊢
  exact .inl ⟨w, a, List.forall_mem_append.2 ⟨q, b⟩, rfl⟩
end SealedCell.Flat
