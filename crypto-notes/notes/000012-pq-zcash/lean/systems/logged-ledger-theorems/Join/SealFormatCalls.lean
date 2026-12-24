import Join.LazySealOracle
/-! The calls of the seal's formats to G', one constructor a kind. Counters, levels, indices, sid in nodes and nonces are plain
fields that these tests do not compare: a superset of V's. -/
open Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger
open TapeTheorems
/-- Nested calls of at most three digests: byte trees, items, the shape, sid. -/
inductive Tm3 (Lb : Type) where
  | c0 (l : Lb)
  | c1 (l : Lb) (a : Tm3 Lb)
  | c2 (l : Lb) (a b : Tm3 Lb)
  | c3 (l : Lb) (a b c : Tm3 Lb)
/-- con: nested constants; round: all parts j of one input are one point. -/
inductive Sq (Lb Wd Bk Lab : Type) where
  | con (l : Lb) (ks : List Lab)
  | absorb (ix : ℕ) (st : Lab) (d : Wd)
  | root (ix : ℕ) (st rt : Lab) (t : ℕ)
  | round (ix g : ℕ) (st : Lab) (d : Wd) (nonce : ℕ)
  | col (lv left q : ℕ) (first : Bool) (cv : Lab) (b : Bk)
  | node (lv ht ix : ℕ) (sid l r : Lab)
namespace Sq
variable {Lb Wd Bk Lab Sh : Type}
def flds : Sq Lb Wd Bk Lab → List Lab
  | con _ ks => ks.take 3
  | absorb _ st _ => [st]
  | root _ st rt _ => [st, rt]
  | round _ _ st _ _ => [st]
  | col _ _ _ _ cv _ => [cv]
  | node _ _ _ _ l r => [l, r]
variable (tm : Sh → Tm3 Lb) (g : Sq Lb Wd Bk Lab → Lab → Prop)
inductive Ev : Tm3 Lb → Lab → Prop
  | c0 {l k} : g (con l []) k → Ev (.c0 l) k
  | c1 {l a x k} : Ev a x → g (con l [x]) k → Ev (.c1 l a) k
  | c2 {l a b x y k} : Ev a x → Ev b y → g (con l [x, y]) k → Ev (.c2 l a b) k
  | c3 {l a b c x y z k} : Ev a x → Ev b y → Ev c z → g (con l [x, y, z]) k → Ev (.c3 l a b c) k
/-- From a state back to sid = tm x, or to the round before: roots (newest first) and words absorbed since. -/
inductive Back : Lab → Option Lab → List Lab → Option Sh × List Wd → Prop
  | sid {x k} : Ev g (tm x) k → Back k none [] (some x, [])
  | rnd {i b st d n k} : g (round i b st d n) k → Back k (some k) [] (none, [])
  | abs {i st d k p rs s} : g (absorb i st d) k → Back st p rs s → Back k p rs (s.1, s.2 ++ [d])
  | root {i st rt t k p rs s} : g (root i st rt t) k → Back st p rs s → Back k p (rt :: rs) s
inductive Says : Sq Lb Wd Bk Lab → Option Lab → Lab → Option Sh × List Wd → Prop
  | mk {i b st d n p rs s} : Back tm g st p rs s → Says (round i b st d n) p (rs.headD st) (s.1, s.2 ++ [d])
/-- A column is a chain of blocks; a node at height h + 1 goes on by bit h of the position. -/
inductive Opens (q : ℕ) : Lab → List Bk → Prop
  | first {v n i cv b k} : g (col v n i true cv b) k → Opens q k [b]
  | next {v n i cv b k c} : g (col v n i false cv b) k → Opens q cv c → Opens q k (c ++ [b])
  | node {v h i s l r k c} : g (node v (h + 1) i s l r) k → Opens q (bif q.testBit h then r else l) c → Opens q k c
variable {tm g}
theorem Ev.con {t k} (h : Ev g t k) : ∃ l ks, g (con l ks) k := by cases h <;> exact ⟨_, _, ‹_›⟩
theorem Ev.inj (b : Bij g) {t k} (h : Ev g t k) : ∀ {t'}, Ev g t' k → t = t' := by
  induction h with
  | c0 e => rintro _ (e' | ⟨_, e'⟩ | ⟨_, _, e'⟩ | ⟨_, _, _, e'⟩) <;> cases b.2 _ _ _ e e'; rfl
  | c1 _ e i => rintro _ (e' | ⟨x, e'⟩ | ⟨_, _, e'⟩ | ⟨_, _, _, e'⟩) <;> cases b.2 _ _ _ e e'; rw [i x]
  | c2 _ _ e i j => rintro _ (e' | ⟨_, e'⟩ | ⟨x, y, e'⟩ | ⟨_, _, _, e'⟩) <;> cases b.2 _ _ _ e e'; rw [i x, j y]
  | c3 _ _ _ e i j m => rintro _ (e' | ⟨_, e'⟩ | ⟨_, _, e'⟩ | ⟨x, y, z, e'⟩) <;> cases b.2 _ _ _ e e'; rw [i x, j y, m z]
theorem Back.uniq (it : Function.Injective tm) (b : Bij g) {k p rs s} (h : Back tm g k p rs s) :
    ∀ {p' rs' s'}, Back tm g k p' rs' s' → p = p' ∧ rs = rs' ∧ s = s' := by
  induction h with
  | sid e =>
    obtain ⟨_, _, c⟩ := e.con
    rintro _ _ _ (e' | e' | e' | e')
    exacts [it (e.inj b e') ▸ ⟨rfl, rfl, rfl⟩, (nomatch b.2 _ _ _ c e'), (nomatch b.2 _ _ _ c e'), (nomatch b.2 _ _ _ c e')]
  | rnd e =>
    rintro _ _ _ (e' | e' | e' | e')
    exacts [e'.con.elim fun _ x => x.elim fun _ x => (nomatch b.2 _ _ _ x e), ⟨rfl, rfl, rfl⟩, (nomatch b.2 _ _ _ e e'), (nomatch b.2 _ _ _ e e')]
  | abs e _ i =>
    rintro _ _ _ (e' | e' | ⟨e', x⟩ | e')
    · exact e'.con.elim fun _ x => x.elim fun _ x => nomatch b.2 _ _ _ x e
    all_goals cases b.2 _ _ _ e e'
    obtain ⟨rfl, rfl, rfl⟩ := i x; exact ⟨rfl, rfl, rfl⟩
  | root e _ i =>
    rintro _ _ _ (e' | e' | e' | ⟨e', x⟩)
    · exact e'.con.elim fun _ x => x.elim fun _ x => nomatch b.2 _ _ _ x e
    all_goals cases b.2 _ _ _ e e'
    obtain ⟨rfl, rfl, rfl⟩ := i x; exact ⟨rfl, rfl, rfl⟩
variable {g' : Sq Lb Wd Bk Lab → Lab → Prop} {t : Lab → Prop} (c : ∀ w k, g w k → t k → g' w k ∧ ∀ k' ∈ w.flds, t k')
include c
theorem Ev.reach {a k} (h : Ev g a k) : t k → Ev g' a k := by
  induction h with
  | c0 e => exact fun u => .c0 (c _ _ e u).1
  | c1 _ e i => exact fun u => .c1 (i ((c _ _ e u).2 _ (.head _))) (c _ _ e u).1
  | c2 _ _ e i j => exact fun u => .c2 (i ((c _ _ e u).2 _ (.head _))) (j ((c _ _ e u).2 _ (.tail _ (.head _)))) (c _ _ e u).1
  | c3 _ _ _ e i j m =>
    exact fun u => .c3 (i ((c _ _ e u).2 _ (.head _))) (j ((c _ _ e u).2 _ (.tail _ (.head _))))
      (m ((c _ _ e u).2 _ (.tail _ (.tail _ (.head _))))) (c _ _ e u).1
theorem Back.reach {k p rs s} (h : Back tm g k p rs s) : t k → Back tm g' k p rs s ∧ (∀ x ∈ rs, t x) ∧ ∀ x ∈ p, t x := by
  induction h with
  | sid e => exact fun u => ⟨.sid (e.reach c u), nofun, nofun⟩
  | rnd e => exact fun u => ⟨.rnd (c _ _ e u).1, nofun, fun _ x => Option.some.inj x ▸ u⟩
  | abs e _ i => exact fun u => (i ((c _ _ e u).2 _ (.head _))).imp_left (.abs (c _ _ e u).1)
  | root e _ i =>
    exact fun u => (i ((c _ _ e u).2 _ (.head _))).imp (.root (c _ _ e u).1)
      (.imp_left fun x => List.forall_mem_cons.mpr ⟨(c _ _ e u).2 _ (.tail _ (.head _)), x⟩)
omit c
variable (Wd Bk) in
/-- The format: any one-to-one nested term tm for the hashing step. -/
def wires [Fintype Lab] {A : Type} [Fintype A] (it : Function.Injective tm) (ν : Law A) (lab : A → Lab)
    (unif : ∀ k, ν.P (lab · = k) ≤ 1 / Fintype.card Lab) : Wires A ℕ (List Bk) (Option Sh × List Wd) where
  W := Sq Lb Wd Bk Lab
  Lab := Lab
  ν := ν
  lab := lab
  unif := unif
  flds := flds
  three w := by cases w <;> simp [flds]
  Opens g k q := Opens g q k
  Says := Says tm
  reachO g g' t c k q x u h := by
    induction h with
    | first e => exact .first (c _ _ e u).1
    | next e _ i => exact .next (c _ _ e u).1 (i ((c _ _ e u).2 _ (.head _)))
    | node e _ i => exact .node (c _ _ e u).1 (i ((c _ _ e u).2 _ (by cases q.testBit _ <;> simp [flds])))
  reachS g g' t c w p k s u h := by
    obtain ⟨h⟩ := h
    obtain ⟨x, y, z⟩ := h.reach c (u _ (.head _))
    refine ⟨.mk x, ?_, z⟩
    rename_i rs _
    cases rs; exacts [u _ (.head _), y _ (.head _)]
  uniqO g k q x x' b h := by
    induction h generalizing x' with
    | first e => rintro (e' | e' | e') <;> cases b.2 _ _ _ e e'; rfl
    | next e _ i => rintro (e' | ⟨e', y⟩ | e') <;> cases b.2 _ _ _ e e'; rw [i _ y]
    | node e _ i => rintro (e' | e' | ⟨e', y⟩) <;> cases b.2 _ _ _ e e'; exact i _ y
  uniqS g w p k s p' k' s' b := by
    rintro ⟨h⟩ ⟨h'⟩
    obtain ⟨rfl, rfl, rfl⟩ := h.uniq it b h'
    exact ⟨rfl, rfl, rfl⟩
end Sq
end LoggedLedger
