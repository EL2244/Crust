import LedgerRules.QuadHistorySlot
import LedgerRules.LiveBridge
import Batteries.Data.List.Perm
/-! A file record proved by anyone is the current record. Up = local rules on facts (lo, hi, members); off k deletes rule k. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.TxidNoteTree
open Safe
variable {W : Type} [DecidableEq W] (o : Ops W)
abbrev one : W := oneQuad (val o)
/-- a builder's opening of a file node -/
inductive Tq (W : Type) | nil | leaf (a b c d : W) | quad (s t u v : Tq W)
def Tq.word : Tq W → W
  | .nil => zero o | .leaf a b c d => o.H DomainTagNumber.leaf [a, b, c, d] | .quad s t u v => o.H DomainTagNumber.quad [s.word, t.word, u.word, v.word]
def Tq.calls : Tq W → List (Call W)
  | .nil => [] | .leaf a b c d => [(DomainTagNumber.leaf, [a, b, c, d])]
  | .quad s t u v => (DomainTagNumber.quad, [s.word o, t.word o, u.word o, v.word o]) :: (s.calls ++ t.calls ++ u.calls ++ v.calls)
def Tq.kids : Tq W → List W | .quad s t u v => [s.word o, t.word o, u.word o, v.word o] | _ => []
def cnt (l : List W) : Nat := (l.filter (· ≠ one o)).length
variable (off : Nat → Bool)
def join (x y : W × W × Nat) : Option (W × W × Nat) := if (off 3 && !o.lt y.1 x.2.1 || x.2.1 == y.1) then some (x.1, y.2.1, x.2.2 + y.2.2) else none
/-- 1 order in a leaf, 2 a hashed node does not start at all-ones, 3 neighbours overlap, 9 one depth -/
def up : Nat → Tq W → Option (W × W × Nat)
  | _, .nil => some (one o, one o, 0)
  | l, .leaf a b c d => if (off 9 || l == 0) && (off 1 || !o.lt b a && !o.lt c b && !o.lt d c) && (off 2 || a != one o) then some (a, d, cnt o [b, c, d]) else none
  | 0, .quad .. => none
  | l+1, .quad s t u v => (up l s).bind fun a => (up l t).bind fun b => (up l u).bind fun c => (up l v).bind fun d =>
      if off 2 || a.1 != one o then (join o off a b).bind fun x => (join o off x c).bind fun y => join o off y d else none
/-- a presence read: leaf block, then the blocks above, the last being Z (passed levels dropped) -/
def rdUp : W → List (List W) → List W → Bool
  | x, [], Z => Z.contains x
  | x, q :: r, Z => q.contains x && rdUp (o.H DomainTagNumber.quad q) r Z
def rd (Z : List W) (g : W) (r : List W × List (List W)) : Bool := r.1.contains g && rdUp o (o.H DomainTagNumber.leaf r.1) r.2 Z
def rdCalls (r : List W × List (List W)) : List (Call W) := (DomainTagNumber.leaf, r.1) :: r.2.map (DomainTagNumber.quad, ·)
/-- the top: 4 starts at 0, 5 ends at all-ones, 6 least depth, 7 count (mod M, as in a circuit), 8 a read a word, 10 depth bound -/
def top (M l : Nat) (s t u v : Tq W) (F : List W) (rs : W → List W × List (List W)) : Bool :=
  (up o off (l+1) (.quad s t u v)).any (fun x => (off 4 || x.1 == zero o) && (off 5 || x.2.1 == one o) && (off 7 || x.2.2 % M == F.length % M)) && (off 10 || 3 * 4^(l+1) ≤ M) &&
  (off 6 || l == 0 || t.word o != zero o) && (off 8 || F.all fun g => rd o [s.word o, t.word o, u.word o, v.word o] g (rs g))

abbrev no : Nat → Bool := fun _ => false
def ws : Nat → Tq W → List W
  | l, .nil => .replicate (3 * 4^l) (one o) | _, .leaf _ b c d => [b, c, d] | 0, .quad .. => []
  | l+1, .quad s t u v => ws l s ++ ws l t ++ ws l u ++ ws l v
variable {o}
theorem join_some {x y z} (h : join o no x y = some z) : x.2.1 = y.1 ∧ z = (x.1, y.2.1, x.2.2 + y.2.2) := by
  unfold join at h; split at h <;> simp_all
theorem up_quad {l s t u v x} (h : up o no (l+1) (.quad s t u v) = some x) : ∃ a b c d e i j k m, up o no l s = some (a, b, i) ∧ up o no l t = some (b, c, j) ∧
    up o no l u = some (c, d, k) ∧ up o no l v = some (d, e, m) ∧ a ≠ one o ∧ x = (a, e, i + j + k + m) := by
  simp only [up, Option.bind_eq_some_iff] at h
  obtain ⟨⟨a, b, i⟩, p, ⟨b', c, j⟩, q, ⟨c', d, k⟩, r, ⟨d', e, m⟩, w, h⟩ := h
  split at h
  · next n =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, h1, _, h2, h3⟩ := h
    obtain ⟨e1, rfl⟩ := join_some h1; obtain ⟨e2, rfl⟩ := join_some h2; obtain ⟨e3, rfl⟩ := join_some h3
    simp only at e1 e2 e3; subst e1 e2 e3
    exact ⟨a, b, c, d, e, i, j, k, m, p, q, r, w, by simpa using n, rfl⟩
  · cases h
theorem up_leaf {l a b c d x} (h : up o no l (.leaf a b c d) = some x) :
    l = 0 ∧ o.lt b a = false ∧ o.lt c b = false ∧ o.lt d c = false ∧ a ≠ one o ∧ x = (a, d, cnt o [b, c, d]) := by
  unfold up at h; split at h <;> simp_all
structure Good (lo hi : W) (k : Nat) (l : List W) : Prop where
  s : Gap.Sorted o.lt (lo :: l)
  le : ∀ x ∈ lo :: l, o.lt hi x = false
  m : hi ∈ l
  k : k = cnt o l
theorem Good.app (od : Gap.Ord o.lt) {a b c i j l r} (x : Good (o := o) a b i l) (y : Good (o := o) b c j r) : Good (o := o) a c (i + j) (l ++ r) := by
  have ys := List.pairwise_cons.1 y.s
  refine ⟨?_, fun z m => ?_, List.mem_append_right _ y.m, by simp [x.k, y.k, cnt]⟩
  · exact List.pairwise_append.2 ⟨x.s, ys.2, fun p m q n => od.neg (x.le p m) (ys.1 q n)⟩
  · rcases List.mem_append.1 (show z ∈ (a :: l) ++ r from m) with m | m
    · exact od.neg (x.le z m) (y.le b (by simp))
    · exact y.le z (by simp [m])
theorem good (od : Gap.Ord o.lt) : ∀ {t l a b k}, up o no l t = some (a, b, k) → Good (o := o) a b k (ws o l t) ∧ (ws o l t).length = 3 * 4^l
  | .nil, l, a, b, k, h => by
    simp only [up, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have p : 0 < 4^l := Nat.pow_pos (by decide)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, by simp [ws]⟩
    · simp [ws, Gap.Sorted, List.pairwise_replicate, od.irr]
    · simp [ws, od.irr]
    · simp [ws]; omega
    · simp [ws, cnt]
  | .leaf a b c d, l, _, _, _, h => by
    obtain ⟨rfl, p, q, r, _, e⟩ := up_leaf h; cases e
    have := od.neg p q; have := od.neg q r; have := od.neg (od.neg p q) r
    refine ⟨⟨?_, ?_, ?_, rfl⟩, rfl⟩ <;> simp [ws, Gap.Sorted, od.irr, *]
  | .quad s t u v, 0, _, _, _, h => by simp [up] at h
  | .quad s t u v, l+1, _, _, _, h => by
    obtain ⟨a, b, c, d, e, i, j, k, m, p, q, r, w, _, x⟩ := up_quad h; cases x
    have p := good od p; have q := good od q; have r := good od r; have w := good od w
    exact ⟨((p.1.app od q.1).app od r.1).app od w.1, by simp [ws, p.2, q.2, r.2, w.2]; omega⟩
theorem seq_ne {ks : List W} (z : zero o ≠ one o) (n : one o ∉ ks) (i) : seqQuad o ks i ≠ one o ↔ i ≤ ks.length := by
  unfold seqQuad; rw [List.getD_eq_getElem?_getD]
  cases e : (zero o :: ks)[i]? with
  | none => have := List.getElem?_eq_none_iff.1 e; simp at this ⊢; omega
  | some y =>
    have m := List.mem_of_getElem? e; have := (List.getElem?_eq_some_iff.1 e).1
    simp only [List.length_cons] at this
    refine ⟨fun _ => by omega, fun _ h => ?_⟩
    simp only [Option.getD_some] at h; subst h; rcases List.mem_cons.1 m with m | m
    · exact z m.symm
    · exact n m
theorem range4 (b n : Nat) : List.range' (b + 1) (n * 4) = List.range' (b + 1) n ++ List.range' (b + n + 1) n ++ List.range' (b + n + n + 1) n ++ List.range' (b + n + n + n + 1) n := by
    rw [show n * 4 = n + n + n + n by omega, ← List.range'_append_1, ← List.range'_append_1, ← List.range'_append_1,
      show b + 1 + n = b + n + 1 by omega, show b + 1 + (n + n) = b + n + n + 1 by omega, show b + 1 + (n + n + n) = b + n + n + n + 1 by omega]
theorem split4 {g : Nat → W} {b n} {p q r s : List W} (lp : p.length = n) (lq : q.length = n) (lr : r.length = n)
    (h : (List.range' (b + 1) (n * 4)).map g = p ++ q ++ r ++ s) : (List.range' (b + 1) n).map g = p ∧ (List.range' (b + n + 1) n).map g = q ∧
    (List.range' (b + n + n + 1) n).map g = r ∧ (List.range' (b + n + n + n + 1) n).map g = s := by
  rw [range4] at h; simp only [List.map_append] at h
  obtain ⟨h, h4⟩ := List.append_inj h (by simp [*]); obtain ⟨h, h3⟩ := List.append_inj h (by simp [*]); obtain ⟨h1, h2⟩ := List.append_inj h (by simp [*])
  exact ⟨h1, h2, h3, h4⟩
theorem fit (od : Gap.Ord o.lt) {ks : List W} (z : zero o ≠ one o) (n : one o ∉ ks) : ∀ {t l a b k p}, up o no l t = some (a, b, k) → seqQuad o ks (3 * 4^l * p) = a →
    (List.range' (3 * 4^l * p + 1) (3 * 4^l)).map (seqQuad o ks) = ws o l t → t.word o = nodeQuad o ks l p ∧ seqQuad o ks (3 * 4^l * p + 3 * 4^l) = b ∧
      (t.kids o = [] ∨ t.kids o = four (nodeQuad o ks (l - 1)) (4 * p))
  | .nil, l, a, b, k, p, h, e, w => by
    simp only [up, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have c : ¬ 3 * 4^l * p ≤ ks.length := fun c => (seq_ne z n _).2 c e
    have c' : ¬ p * 4^l ≤ ks.length / 3 := by rw [Nat.mul_assoc, Nat.mul_comm (4^l)] at c; omega
    refine ⟨?_, Classical.byContradiction fun x => by have := (seq_ne z n _).1 x; omega, .inl rfl⟩
    cases l <;> simp only [nodeQuad, Tq.word] <;> rw [if_neg (by simpa using c')]
  | .leaf a b c d, l, _, _, _, p, h, e, w => by
    obtain ⟨rfl, _, _, _, x, y⟩ := up_leaf h; cases y
    simp only [Nat.pow_zero, Nat.mul_one, ws, List.range', List.map_cons, List.map_nil, List.cons.injEq] at e w ⊢
    have := (seq_ne z n _).1 (e ▸ x)
    refine ⟨?_, w.2.2.1, .inl rfl⟩
    simp only [nodeQuad, Tq.word, four]; rw [if_pos (by omega), e, w.1, w.2.1, w.2.2.1]
  | .quad s t u v, 0, _, _, _, _, h, _, _ => by simp [up] at h
  | .quad s t u v, l+1, _, _, _, p, h, e0, w0 => by
    obtain ⟨a, b, c, d, e, i, j, k, m, hs, ht, hu, hv, x, y⟩ := up_quad h; cases y
    have c0 := (seq_ne z n _).1 (e0 ▸ x)
    have E : ∀ r, 3 * 4^l * (4 * p + r) = 3 * 4^(l+1) * p + 3 * 4^l * r := fun r => by rw [Nat.pow_succ, Nat.mul_add]; congr 1; ac_rfl
    rw [show 3 * 4^(l+1) = 3 * 4^l * 4 by rw [Nat.pow_succ]; omega] at w0 e0 E ⊢
    obtain ⟨w1, w2, w3, w4⟩ := split4 (good od hs).2 (good od ht).2 (good od hu).2 w0
    have e1 := E 0; have e2 := E 1; have e3 := E 2; have e4 := E 3
    have r1 := fit od z n (p := 4 * p) hs (by rw [← e0]; congr 1) (by rw [← w1]; congr 2; exact congrArg (· + 1) e1)
    have r2 := fit od z n (p := 4 * p + 1) ht (by rw [← r1.2.1]; congr 1) (by rw [← w2]; congr 2; omega)
    have r3 := fit od z n (p := 4 * p + 2) hu (by rw [← r2.2.1]; congr 1) (by rw [← w3]; congr 2; omega)
    have r4 := fit od z n (p := 4 * p + 3) hv (by rw [← r3.2.1]; congr 1) (by rw [← w4]; congr 2; omega)
    refine ⟨?_, by rw [← r4.2.1]; congr 1; omega, .inr (by simp only [Tq.kids, four, Nat.add_sub_cancel, r1.1, r2.1, r3.1, r4.1])⟩
    simp only [nodeQuad, Tq.word, four]
    rw [if_pos (by rw [Nat.mul_assoc, Nat.mul_comm (4^(l+1))] at c0; omega), r1.1, r2.1, r3.1, r4.1]
/-- g sits in a leaf below x, by calls of D -/
inductive Rd (o : Ops W) (D : List (Call W)) (g : W) : W → Prop
  | leaf {q} : (DomainTagNumber.leaf, q) ∈ D → g ∈ q → Rd o D g (o.H DomainTagNumber.leaf q)
  | node {q x} : (DomainTagNumber.quad, q) ∈ D → x ∈ q → Rd o D g x → Rd o D g (o.H DomainTagNumber.quad q)
theorem rdUp_Rd {D g Z} : ∀ {r x}, r.map (DomainTagNumber.quad, ·) ⊆ D → Rd o D g x → rdUp o x r Z = true → ∃ z ∈ Z, Rd o D g z
  | [], x, _, a, h => ⟨x, by simpa [rdUp] using h, a⟩
  | q :: r, x, s, a, h => by
    simp only [rdUp, Bool.and_eq_true, List.contains_iff_mem] at h
    exact rdUp_Rd (fun _ m => s (List.mem_cons_of_mem _ m)) (.node (s (by simp)) h.1 a) h.2
theorem rd_Rd {D g Z r} (s : rdCalls r ⊆ D) (h : rd o Z g r = true) : ∃ z ∈ Z, Rd o D g z := by
  simp only [rd, Bool.and_eq_true, List.contains_iff_mem] at h
  exact rdUp_Rd (fun _ m => s (List.mem_cons_of_mem _ m)) (.leaf (s (by simp [rdCalls])) h.1) h.2
theorem Rd.inv {D g x} (h : Rd o D g x) : (∃ q, (DomainTagNumber.leaf, q) ∈ D ∧ g ∈ q ∧ x = o.H DomainTagNumber.leaf q) ∨ ∃ q y, (DomainTagNumber.quad, q) ∈ D ∧ y ∈ q ∧ Rd o D g y ∧ x = o.H DomainTagNumber.quad q := by
  cases h with
  | leaf a b => exact .inl ⟨_, a, b, rfl⟩
  | node a b c => exact .inr ⟨_, _, a, b, c, rfl⟩
theorem kids_mem (od : Gap.Ord o.lt) {g l s t u v a b k y} {Q : W → Prop} (h : up o no (l+1) (.quad s t u v) = some (a, b, k)) (m : y ∈ (Tq.quad s t u v).kids o) (q : Q y)
    (ih : ∀ r ∈ [s, t, u, v], ∀ a b k, up o no l r = some (a, b, k) → Q (r.word o) → g ∈ a :: ws o l r) : g ∈ a :: ws o (l+1) (.quad s t u v) := by
  obtain ⟨a, b, c, d, e, i, j, k, _, hs, ht, hu, hv, _, x⟩ := up_quad h; cases x
  have m1 := (good od hs).1.m; have m2 := (good od ht).1.m; have m3 := (good od hu).1.m
  simp only [Tq.kids, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  · have := ih s (by simp) _ _ _ hs q; simp only [ws, List.mem_cons, List.mem_append] at this ⊢; grind
  · have := ih t (by simp) _ _ _ ht q; simp only [ws, List.mem_cons, List.mem_append] at this ⊢; grind
  · have := ih u (by simp) _ _ _ hu q; simp only [ws, List.mem_cons, List.mem_append] at this ⊢; grind
  · have := ih v (by simp) _ _ _ hv q; simp only [ws, List.mem_cons, List.mem_append] at this ⊢; grind
theorem rd_mem (od : Gap.Ord o.lt) {D g} (nc : NC o.H (zero o) D) : ∀ {t : Tq W} {l a b k}, t.calls o ⊆ D → up o no l t = some (a, b, k) → Rd o D g (t.word o) → g ∈ a :: ws o l t
  | .nil, _, _, _, _, _, _, r => by rcases r.inv with ⟨_, m, _, e⟩ | ⟨_, _, m, _, _, e⟩ <;> exact (nc.ne m e.symm).elim
  | .leaf a b c d, l, _, _, _, s, h, r => by
    obtain ⟨rfl, _, _, _, _, y⟩ := up_leaf h; cases y
    have c0 : (DomainTagNumber.leaf, [a, b, c, d]) ∈ D := s (by simp [Tq.calls])
    rcases r.inv with ⟨_, m, x, e⟩ | ⟨_, _, m, _, _, e⟩
    · rw [← (nc.args c0 m e).2] at x; exact x
    · exact absurd (nc.args c0 m e).1 (by decide)
  | .quad s t u v, 0, _, _, _, _, h, _ => by simp [up] at h
  | .quad s t u v, l+1, _, _, _, c, h, r => by
    have c0 : (DomainTagNumber.quad, (Tq.quad s t u v).kids o) ∈ D := c (by simp [Tq.calls, Tq.kids])
    simp only [Tq.calls, List.cons_subset, List.append_subset] at c
    rcases r.inv with ⟨_, m, x, e⟩ | ⟨_, _, m, x, r, e⟩
    · exact absurd (nc.args c0 m e).1 (by decide)
    · rw [← (nc.args c0 m e).2] at x
      have i1 := fun a b k => rd_mem od (g := g) nc (t := s) (l := l) (a := a) (b := b) (k := k) c.2.1.1.1
      have i2 := fun a b k => rd_mem od (g := g) nc (t := t) (l := l) (a := a) (b := b) (k := k) c.2.1.1.2
      have i3 := fun a b k => rd_mem od (g := g) nc (t := u) (l := l) (a := a) (b := b) (k := k) c.2.1.2
      have i4 := fun a b k => rd_mem od (g := g) nc (t := v) (l := l) (a := a) (b := b) (k := k) c.2.2
      refine kids_mem od (Q := Rd o D g) h x r fun y m => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl <;> assumption
theorem tail_ones (od : Gap.Ord o.lt) : ∀ {l : List W}, Gap.Sorted o.lt l → (∀ x ∈ l, o.lt (one o) x = false) →
    l = l.filter (· ≠ one o) ++ .replicate (l.length - cnt o l) (one o)
  | [], _, _ => rfl
  | x :: r, s, h => by
    have s := List.pairwise_cons.1 s
    by_cases e : x = one o
    · have a : ∀ y ∈ x :: r, y = one o := fun y m => by
        rcases List.mem_cons.1 m with rfl | m; exact e
        refine Classical.byContradiction fun n => ?_
        have := s.1 y m; have := h y (List.mem_cons_of_mem _ m); rcases od.tot _ _ n with c | c <;> simp_all
      have f : (x :: r).filter (· ≠ one o) = [] := List.filter_eq_nil_iff.2 fun y m => by simp [a y m]
      rw [cnt, f]; exact List.eq_replicate_iff.2 ⟨rfl, a⟩
    · have ih := tail_ones od s.2 fun y m => h y (List.mem_cons_of_mem _ m)
      have f : (x :: r).filter (· ≠ one o) = x :: r.filter (· ≠ one o) := by simp [e]
      rw [cnt, f, List.length_cons, List.length_cons, Nat.add_sub_add_right]; exact congrArg (x :: ·) ih
theorem seq_pad (ks : List W) (n) : (List.range' 1 (ks.length + n)).map (seqQuad o ks) = ks ++ .replicate n (one o) := by
  refine List.ext_getElem (by simp) fun i a b => ?_
  simp only [List.getElem_map, List.getElem_range', seqQuad, Nat.one_mul, Nat.add_comm 1, List.getD_cons_succ, List.getElem_append]
  split <;> simp [List.getD_eq_getElem?_getD, *]
theorem dep_eq {n l : Nat} (a : n < 4^(l+1)) (b : l = 0 ∨ 4^l ≤ n) : n.log2 / 2 = l := by
  have e : ∀ k, 4^k = 2^(2*k) := fun k => by rw [Nat.pow_mul]
  by_cases z : n = 0
  · subst z; rcases b with rfl | b; rfl; have : 0 < 4^l := Nat.pow_pos (by decide); omega
  · have := (Nat.log2_lt z).2 (e _ ▸ a)
    rcases b with rfl | b; omega
    have := (Nat.le_log2 z).2 (e _ ▸ b); omega
/-- Any builder: the top that passes is the top of the sorted file, unless the calls hold a collision or a preimage of 0. -/
theorem rec_exact (od : Gap.Ord o.lt) {D} (nc : NC o.H (zero o) D) {M l s t u v F rs} (fm : F.length < M) (nd : F.Nodup) (nz : zero o ∉ F) (n1 : one o ∉ F)
    (c : s.calls o ++ t.calls o ++ u.calls o ++ v.calls o ⊆ D) (cr : ∀ g ∈ F, rdCalls (rs g) ⊆ D) (h : top o no M l s t u v F rs = true) :
    [s.word o, t.word o, u.word o, v.word o] = topQuad o (sortW o F) := by
  simp only [top, Bool.and_eq_true, Option.any_eq_true, Bool.false_or, beq_iff_eq, Bool.or_eq_true, List.all_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨a, b, k⟩, h, ⟨rfl, rfl⟩, hk⟩, hm⟩, h6⟩, h8⟩ := h
  have z : zero o ≠ one o := by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, x, y⟩ := up_quad h; cases y; exact x
  obtain ⟨G, len⟩ := good od h
  simp only [List.append_subset] at c
  have sub : F ⊆ (ws o (l+1) (.quad s t u v)).filter (· ≠ one o) := fun g m => by
    obtain ⟨y, my, r⟩ := rd_Rd (cr g m) (h8 g m)
    have := kids_mem od (g := g) (Q := Rd o D g) h my r fun y m a b k p q => rd_mem od nc (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl <;> simp [c]) p q
    rcases List.mem_cons.1 this with rfl | this; exact (nz m).elim
    exact List.mem_filter.2 ⟨this, by simpa using fun e : g = one o => n1 (e ▸ m)⟩
  have ss := (List.pairwise_cons.1 G.s).2
  have tl := tail_ones od ss fun x m => G.le x (List.mem_cons_of_mem _ m)
  have lt : cnt o (ws o (l+1) (.quad s t u v)) < 3 * 4^(l+1) := len ▸ List.length_filter_lt_length_iff_exists.2 ⟨_, G.m, by simp⟩
  rw [Nat.mod_eq_of_lt fm, Nat.mod_eq_of_lt (by have := G.k; simp only; omega)] at hk
  have pm := (List.subperm_of_subset nd sub).perm_of_length_le (Nat.le_of_eq (G.k.symm.trans hk))
  have ke : (ws o (l+1) (.quad s t u v)).filter (· ≠ one o) = sortW o F := by
    refine List.Perm.eq_of_pairwise (le := fun a b => o.lt b a = false) (fun a b _ _ p q => ?_) (ss.filter _) (sortW_sorted o od F) (pm.symm.trans (sortW_perm o F).symm)
    refine Classical.byContradiction fun e => ?_
    rcases od.tot _ _ e with s | s
    · rw [q] at s; cases s
    · rw [p] at s; cases s
  rw [cnt, ke] at tl lt; rw [len] at tl
  generalize hks : sortW o F = ks at *
  have n : one o ∉ ks := fun m => n1 ((sortW_perm o F).mem_iff.1 (hks ▸ m))
  have f := (fit od z n (p := 0) h rfl (by rw [tl, ← seq_pad]; congr 2; omega)).2.2.resolve_left (by simp [Tq.kids])
  have d : depQuad ks = l := dep_eq (by omega) (h6.imp id fun x => by
    have e : t.word o = nodeQuad o ks l 1 := by simp only [Tq.kids, four, List.cons.injEq] at f; exact f.2.1
    rw [e] at x; cases l <;> simp only [nodeQuad] at x <;> split at x <;> simp_all)
  rw [topQuad, d]; exact f
/-! Completeness: the true file has an opening that passes, and a read for each word. -/
variable (o) in
def bld (ks : List W) : Nat → Nat → Tq W
  | 0, p => if p ≤ ks.length / 3 then .leaf (seqQuad o ks (3*p)) (seqQuad o ks (3*p+1)) (seqQuad o ks (3*p+2)) (seqQuad o ks (3*p+3)) else .nil
  | l+1, p => if p * 4^(l+1) ≤ ks.length / 3 then .quad (bld ks l (4*p)) (bld ks l (4*p+1)) (bld ks l (4*p+2)) (bld ks l (4*p+3)) else .nil
theorem bld_up {ks : List W} (z : zero o ≠ one o) (n : one o ∉ ks) (st : ∀ i, o.lt (seqQuad o ks (i+1)) (seqQuad o ks i) = false) : ∀ l p,
    up o no l (bld o ks l p) = some (seqQuad o ks (3 * 4^l * p), seqQuad o ks (3 * 4^l * (p+1)), min ks.length (3 * 4^l * (p+1)) - min ks.length (3 * 4^l * p))
  | 0, p => by
    have e : ∀ i, (seqQuad o ks i = one o) = (ks.length < i) := fun i => by have := seq_ne z n i; apply propext; grind
    unfold bld; split
    · have := st (3*p); have := st (3*p+1); have := st (3*p+2)
      simp only [up, cnt, List.filter_cons, ne_eq, Nat.pow_zero, Nat.mul_one, Nat.mul_add, *]
      rw [if_pos (by simp [e]; omega)]; simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      by_cases ks.length < 3*p+1 <;> by_cases ks.length < 3*p+2 <;> by_cases ks.length < 3*p+3 <;> simp [*] <;> omega
    · simp only [up, Nat.pow_zero, Nat.mul_one]
      rw [(e _).mpr (by omega), (e _).mpr (by omega)]; simp; omega
  | l+1, p => by
    have e : ∀ i, (seqQuad o ks i = one o) = (ks.length < i) := fun i => by have := seq_ne z n i; apply propext; grind
    have E : ∀ r, 3 * 4^(l+1) * r = 3 * 4^l * (4 * r) := fun r => by rw [Nat.pow_succ]; ac_rfl
    have E' : 3 * 4^(l+1) * p = 3 * (p * 4^(l+1)) := by ac_rfl
    unfold bld; split
    · simp only [up, bld_up z n st, Option.bind_some, join, Bool.false_and, Bool.false_or, beq_self_eq_true, ite_true]
      rw [if_pos (by simp [e]; rw [← E]; omega), E, E]; simp only [Nat.mul_add, Option.some.injEq, Prod.mk.injEq, true_and]
      exact ⟨by congr 1; omega, by omega⟩
    · simp only [up]
      rw [(e _).mpr (by omega), (e _).mpr (by rw [Nat.mul_add]; omega)]; simp [Nat.mul_add]; omega
variable (o) in
/-- the read of g in t -/
def Tq.find (g : W) : Tq W → Option (List W × List (List W))
  | .nil => none | .leaf a b c d => if g ∈ [b, c, d] then some ([a, b, c, d], []) else none
  | .quad s t u v => ((s.find g).or ((t.find g).or ((u.find g).or (v.find g)))).map fun r => (r.1, r.2 ++ [[s.word o, t.word o, u.word o, v.word o]])
theorem rdUp_snoc {q Z : List W} (m : o.H DomainTagNumber.quad q ∈ Z) : ∀ {r x}, rdUp o x r q = true → rdUp o x (r ++ [q]) Z = true
  | [], x, h => by simpa [rdUp, m] using h
  | a :: r, x, h => by simp only [rdUp, List.cons_append, Bool.and_eq_true] at h ⊢; exact ⟨h.1, rdUp_snoc m h.2⟩
theorem find_rd {g} : ∀ {t : Tq W} {r Z}, t.find o g = some r → t.word o ∈ Z → rd o Z g r = true
  | .nil, _, _, h, _ => by cases h
  | .leaf .., _, _, h, m => by simp only [Tq.find] at h; split at h <;> cases h; simp_all [rd, rdUp, Tq.word]
  | .quad s t u v, _, Z, h0, m => by
    obtain ⟨r, h, rfl⟩ := Option.map_eq_some_iff.1 h0
    have : rd o [s.word o, t.word o, u.word o, v.word o] g r = true := by
      simp only [Option.or_eq_some_iff] at h
      rcases h with h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩ <;> exact find_rd h (by simp)
    simp only [rd, Bool.and_eq_true] at this ⊢; exact ⟨this.1, rdUp_snoc m this.2⟩
theorem find_some {g} (n : g ≠ one o) : ∀ {t : Tq W} {l}, g ∈ ws o l t → (t.find o g).isSome = true
  | .nil, _, h => by simp [ws, n] at h
  | .leaf .., _, h => by simp only [ws] at h; simp only [Tq.find, h, ite_true]; rfl
  | .quad .., 0, h => by simp [ws] at h
  | .quad s t u v, l+1, h => by
    simp only [ws, List.mem_append] at h; simp only [Tq.find, Option.isSome_map, Option.isSome_or, Bool.or_eq_true]
    rcases h with ((h | h) | h) | h <;> simp [find_some n h]
theorem bld_ws {ks : List W} (z : zero o ≠ one o) (n : one o ∉ ks) : ∀ l p, ws o l (bld o ks l p) = (List.range' (3 * 4^l * p + 1) (3 * 4^l)).map (seqQuad o ks) := by
  have nil : ∀ l p, ¬ p * 4^l ≤ ks.length / 3 → ws o l .nil = (List.range' (3 * 4^l * p + 1) (3 * 4^l)).map (seqQuad o ks) := fun l p c => by
    refine Eq.symm (by
      simp only [ws]; refine List.eq_replicate_iff.2 ⟨by simp, fun x m => ?_⟩
      obtain ⟨i, m', rfl⟩ := List.mem_map.1 m; have := List.mem_range'_1.1 m'
      have E' : 3 * 4^l * p = 3 * (p * 4^l) := by ac_rfl
      exact Classical.byContradiction fun x => by have := (seq_ne z n _).1 x; omega)
  intro l; induction l with
  | zero => intro p; unfold bld; split; simp [ws, List.range']; exact nil 0 p (by simp only [Nat.pow_zero]; omega)
  | succ l ih =>
    intro p; unfold bld; split
    · have E : 3 * 4^l * (4 * p) = 3 * 4^l * 4 * p := by ac_rfl
      rw [show 3 * 4^(l+1) = 3 * 4^l * 4 by rw [Nat.pow_succ]; omega, range4]
      simp only [ws, ih, List.map_append, Nat.mul_add, E]; congr 1; congr 1; congr 1
      all_goals congr 2; omega
    · exact nil _ p ‹_›
theorem seq_step (od : Gap.Ord o.lt) (en : Ends o) {ks : List W} (s : Gap.Sorted o.lt ks) (i) : o.lt (seqQuad o ks (i+1)) (seqQuad o ks i) = false := by
  have lo : ∀ x, o.lt x (zero o) = false := fun x => if e : x = zero o then e ▸ od.irr _ else od.asy ((en x).1 e)
  have hi : ∀ x, o.lt (one o) x = false := fun x => if e : x = one o then e ▸ od.irr _ else od.asy ((en x).2 e)
  have s' : Gap.Sorted o.lt (zero o :: ks) := List.pairwise_cons.2 ⟨fun x _ => lo x, s⟩
  unfold seqQuad; by_cases c : i + 1 < (zero o :: ks).length
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem c, List.getElem?_eq_getElem (by omega)]
    exact List.pairwise_iff_getElem.1 s' i (i+1) _ _ (by omega)
  · rw [List.getD_eq_getElem?_getD (i := i+1), List.getElem?_eq_none (by omega)]; exact hi _
/-- an honest builder passes (no hash output is 0) -/
theorem rec_live (od : Gap.Ord o.lt) (en : Ends o) (z : zero o ≠ one o) {F : List W} (n1 : one o ∉ F) {M} : let ks := sortW o F; let b := bld o ks (depQuad ks)
    (∀ a ∈ (b 1).calls o, o.H a.1 a.2 ≠ zero o) → 3 * 4^(depQuad ks + 1) ≤ M → ∃ rs, top o no M (depQuad ks) (b 0) (b 1) (b 2) (b 3) F rs = true := by
  intro ks b nz hm
  have n : one o ∉ ks := fun m => n1 ((sortW_perm o F).mem_iff.1 m)
  have ln : ks.length = F.length := (sortW_perm o F).length_eq
  have e : ∀ k, 4^k = 2^(2*k) := fun k => by rw [Nat.pow_mul]
  have hi : ks.length / 3 < 4^(depQuad ks + 1) := by
    rw [e]; exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by unfold depQuad; omega))
  have q : Tq.quad (b 0) (b 1) (b 2) (b 3) = bld o ks (depQuad ks + 1) 0 := by simp [bld, b]
  refine ⟨fun g => ((((b 0).find o g).or (((b 1).find o g).or (((b 2).find o g).or ((b 3).find o g)))).getD ([], [])), ?_⟩
  simp only [top, q, bld_up z n (seq_step od en (sortW_sorted o od F)), Option.any_some, Bool.and_eq_true, Bool.false_or, beq_iff_eq, Bool.or_eq_true, List.all_eq_true, bne_iff_ne, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨rfl, Classical.byContradiction fun x => by have := (seq_ne z n _).1 x; omega⟩, by congr 1; omega⟩, hm⟩, ?_⟩, fun g m => ?_⟩
  · cases d : depQuad ks with
    | zero => exact .inl rfl
    | succ l =>
      have c : 1 * 4^(l+1) ≤ ks.length / 3 := by
        have z : ks.length / 3 ≠ 0 := fun z => by simp [depQuad, z] at d
        rw [Nat.one_mul, e]; exact (Nat.le_log2 z).1 (by unfold depQuad at d; omega)
      simp only [b, d, bld, if_pos c] at nz ⊢; exact .inr (nz _ (List.mem_cons_self ..))
  · have gm : g ∈ ws o (depQuad ks + 1) (bld o ks (depQuad ks + 1) 0) := by
      rw [bld_ws z n, Nat.mul_zero, show 3 * 4^(depQuad ks + 1) = ks.length + (3 * 4^(depQuad ks + 1) - ks.length) by omega, seq_pad]
      exact List.mem_append_left _ ((sortW_perm o F).mem_iff.2 m)
    have := find_some (fun e : g = one o => n1 (e ▸ m)) gm
    rw [← q, Tq.find, Option.isSome_map] at this; obtain ⟨r, h⟩ := Option.isSome_iff_exists.1 this
    rw [h]; simp only [Option.or_eq_some_iff] at h
    rcases h with h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩ <;> exact find_rd h (by simp)
end LedgerRules.ChainCircuits.TxidNoteTree
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.rec_exact
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.rec_live
