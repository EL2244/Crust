import RecursiveNode.RecursiveNode
/-! The recursive design: truth and soundness with rl, and the gadget lemmas for El. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe List
local macro "exacts" "[" a:term "," b:term "]" : tactic => `(tactic| ((· exact $a); (· exact $b)))
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth) (us : List (Step W)) (D : Cs W) (Sg : SPub W U → SWit W U Bool → Prop) (X : Call W → Prop)
/-- true elements under the anchor a: an S item needs Sg; so is a word typed ok, lk or ra that has X -/
inductive El (a : W) : W → Prop
  | z : El a (zero o)
  | v {x w ls} : .v x w ∈ us → ls ⊆ lifts us → unlift o P a ls = some x.anc → El a (x.D (val o))
  | s {y w} : .s y w ∈ us → Sg y w → El a (itemS (val o) y)
  | sn (g) {l r} : El a l → El a r → (tg g, [l, r]) ∈ D → El a (o.H (tg g) [l, r])
  | k {c} : c ∈ D → c.1 ∈ [1030, 1050, 1051, 1074, 1072] → X c → El a (hc o c)
def HeldSig (lk : W → W → Bool) (K : SPub W U → Option W) : Fact W → Prop
  | .s y => (∃ w, .s y w ∈ us ∧ Sg y w) ∨ ∃ k, K y = some k ∧ lk (itemS (val o) y) k
  | f => Held o P Hs Au us f
variable {o P Hs Au us D Sg X} {a b t u v : W} (c : RecursiveRows.Cx o P Hs Au us D)
local notation "E" => El o P us D Sg X
theorem E_ite {p : Prop} [Decidable p] (h : E a u) (k : E a v) : E a (if p then u else v) := by split <;> assumption
theorem level_el {dup d} : ∀ l j, (level o dup d l j).2.2 ⊆ D → (∀ x ∈ l, E a x) → ∀ x ∈ (level o dup d l j).1, E a x
  | p :: q :: r, j, s, h => by
    simp only [level, cons_subset, forall_mem_cons] at *
    exact ⟨E_ite (.sn false h.1 h.2.1 s.1) h.1, level_el r _ s.2 h.2.2⟩
  | [p], j, s, h => by
    cases dup <;> simp only [level, forall_mem_singleton, ite_true, cons_subset, Bool.false_eq_true, ite_false] at *
    exacts [h, .sn false h h s.1]
  | [], _, _, _ => by simp [level]
theorem tree_el {dup d} : ∀ n l j, (tree o dup d n l j).2 ⊆ D → (∀ x ∈ l, E a x) → E a (tree o dup d n l j).1
  | n + 1, p :: q :: r, j, s, h => by
    simp only [tree, append_subset] at *; exact tree_el n _ _ s.2 (level_el _ _ s.1 h)
  | 0, [], _, _, _ | _ + 1, [], _, _, _ => .z
  | 0, p :: _, _, _, h | _ + 1, [p], _, _, h => h p (.head _)
theorem chain_el : ∀ l (x : W), (chain o x l).2 ⊆ D → E a x → (∀ y ∈ l, E a y.1) → E a (chain o x l).1
  | [], _, _, h, _ => h
  | y :: l, x, s, h, k => by
    simp only [chain, cons_subset, forall_mem_cons] at *; exact chain_el l _ s.2 (E_ite (.sn true h k.1 s.1) h) k.2
theorem copies_el {n} : ∀ f l (u : W), (copies o n f l u).2.2 ⊆ D → (copies o n f l u).2.1 → E a u → (∀ y ∈ l, E a y.1) → E a (copies o n f l u).1
  | [], _, _, _, _, h, _ => h
  | f :: r, l, u, s, q, h, k => by
    simp only [copies, append_subset, Bool.and_eq_true, beq_iff_eq] at *
    exact copies_el r _ _ s.2 q.2 (chain_el _ _ s.1 (q.1 ▸ h) fun y m => k y (mem_of_mem_take m)) fun y m => k y (mem_of_mem_drop m)
theorem El.lift {l} (m : l ∈ lifts us) (q : unlift o P a [l] = some b) (h : E b t) : E a t := by
  induction h with
  | z => exact .z | s m q => exact .s m q | k m i q => exact .k m i q | sn g _ _ m p r => exact .sn g p r m
  | v n s e => exact .v n (cons_subset.2 ⟨m, s⟩) ((unlift_cons q).trans e)
include c
/-- no V leaf lies under the anchor 0 -/
theorem El.free (h : E (zero o) t) : E a t := by
  induction h with
  | z => exact .z | s m q => exact .s m q | k m i q => exact .k m i q | sn g _ _ m p r => exact .sn g p r m
  | @v x w ls n s e =>
    exfalso
    cases ls with
    | nil =>
      have r := c.lv n
      simp only [R, unlift, Option.bind_some, Option.isSome_ite, Bool.and_eq_true, Par.ok, V, cons_append, all_cons, c.on, Chk.ok, Bool.false_or] at r
      have r := eq_of_beq (a := x.anc) r.2.1
      exact c.nc.nz _ (c.sub _ n (.tail _ (.tail _ (.head _)))) (((Option.some.inj e).trans (r.trans (anc_eq c ..))).symm)
    | cons l r =>
      obtain ⟨y, m, q⟩ := mem_flatMap.1 (s (.head _))
      cases y with
      | n g rs w' =>
        obtain ⟨k, -, rfl⟩ := mem_map.1 q
        simp only [unlift, Option.ite_none_right_eq_some, Bool.and_eq_true, Par.ok, Lift, all_cons, c.on, Chk.ok, Bool.false_or] at e
        have r := eq_of_beq (a := zero o) e.1.2.1
        exact c.nc.nz _ (c.sub _ m (.head _)) (r.trans (anc_eq c ..)).symm
      | _ => cases q
/-- a true word read as a call of D -/
theorem El.read {k ws} (m : (k, ws) ∈ D) (h : E a t) (e : t = o.H k ws) :
    (∃ x w ls, .v x w ∈ us ∧ ls ⊆ lifts us ∧ unlift o P a ls = some x.anc ∧ (k, ws) = dvC o x) ∨ (∃ y w, .s y w ∈ us ∧ Sg y w ∧ (k, ws) = dsC o y) ∨
    (∃ g l r, E a l ∧ E a r ∧ (k, ws) = (tg g, [l, r])) ∨ k ∈ [1030, 1050, 1051, 1074, 1072] ∧ X (k, ws) := by
  cases h with
  | z => exact (c.nc.ne m e.symm).elim
  | v n s q => exact .inl ⟨_, _, _, n, s, q, c.nc.inj _ m _ (c.sub _ n (.tail _ (.head _))) e.symm⟩
  | s n q => exact .inr (.inl ⟨_, _, n, q, c.nc.inj _ m _ (c.sub _ n (.tail _ (.head _))) e.symm⟩)
  | sn g p q n => exact .inr (.inr (.inl ⟨g, _, _, p, q, c.nc.inj _ m _ n e.symm⟩))
  | k n i q => cases c.nc.inj _ m _ n e.symm; exact .inr (.inr (.inr ⟨i, q⟩))
theorem El.open (g) (m : (tg g, [u, v]) ∈ D) (h : E a (o.H (tg g) [u, v])) : E a u ∧ E a v := by
  obtain ⟨_, _, _, -, -, -, e⟩ | ⟨_, _, -, -, e⟩ | ⟨_, _, _, p, q, e⟩ | ⟨e, -⟩ := h.read c m rfl
  · cases g <;> cases e
  · cases g <;> cases e
  · cases (Prod.mk.inj e).2; exact ⟨p, q⟩
  · cases g <;> exact absurd e (by decide)
theorem ups_el : ∀ p (v : W), (ups o v p).2 ⊆ D → (∃ x ∈ (ups o v p).1, E a x) → E a v
  | [], _, _, h => by simpa [ups] using h
  | y :: p, v, s, ⟨x, m, h⟩ => by
    simp only [ups, cons_subset, mem_cons] at s m
    obtain rfl | m := m
    · exact h
    · have := ups_el p _ s.2 ⟨x, m, h⟩; have s := s.1
      unfold pair at this s; split at this <;> simp only [*, ite_true, ite_false, Bool.false_eq_true] at s
      exacts [(El.open c _ s this).2, (El.open c _ s this).1]
theorem slot_el {lax d} {s : Slot W} (k : s.ok o lax d u) (q : (ups o s.v s.p).2 ⊆ D) (h : E a u) : E a s.v := by
  simp only [Slot.ok, Bool.and_eq_true, beq_iff_eq, all_eq_true, Bool.or_eq_true (_ == _), contains_iff_mem] at k
  obtain ⟨i, l, e⟩ := getElem_of_mem (k.1.2.elim (fun e => count_pos_iff.1 (e ▸ Nat.one_pos)) (·.2))
  have l' : i < (ups o s.v s.p).1.length := by rw [ups_len]; omega
  have := k.2 _ (getElem_mem (l := s.stop.zip (ups o s.v s.p).1) (n := i) (by rw [length_zip]; omega))
  simp only [getElem_zip, e, Bool.not_true, Bool.false_or, beq_iff_eq] at this
  exact ups_el c _ _ q ⟨_, getElem_mem l', this ▸ h⟩
theorem walk_el {lax e0 e1} : ∀ l (x y q : W), walkC l ⊆ D → walk o lax e0 e1 l x y q → E a x → E a y → E a q
  | [], _, _, _, _, k, h, g => by
    simp only [walk, Bool.and_eq_true, beq_iff_eq] at k; exact k.2 ▸ E_ite h (E_ite g .z)
  | p :: l, x, y, q, s, k, h, g => by
    simp only [walk, walkC, flatMap_cons, cons_append, nil_append, cons_subset, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at s k
    obtain ⟨⟨⟨⟨-, k1⟩, k2⟩, k3⟩, k⟩ := k
    have A : p.a = true → E a p.p ∧ E a p.v := fun e => El.open c true s.1 (k1.resolve_left (by simp [e]) ▸ h : E a (ls o p.p p.v))
    have B : p.b = true → E a p.p ∧ E a p.v := fun e => El.open c true s.1 (k2.resolve_left (by simp [e]) ▸ g : E a (ls o p.p p.v))
    have := walk_el l _ _ _ s.2.2 k (by split; exacts [(A ‹_›).1, h]) (by split; exacts [(B ‹_›).1, g])
    split at this
    · obtain ⟨n, rfl⟩ := k3.resolve_left (by simp [*])
      refine .sn true this ?_ s.2.1
      cases e : p.a
      exacts [(B (by simpa [e] using n)).2, (A e).2]
    · exact this
theorem un_el : ∀ l g (x : W), (l.map fun y => (tls, [y.2.1, y.2.2])) ⊆ D → unOk o g x l → (g → E a x) → ∀ y ∈ l, E a (if y.1 then y.2.2 else zero o)
  | [], _, _, _, _, _ => by simp
  | y :: l, g, x, s, k, h => by
    simp only [unOk, map_cons, cons_subset, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', forall_mem_cons] at *
    have A : y.1 = true → E a y.2.1 ∧ E a y.2.2 := fun e => let q := k.1.resolve_left (by simp [e]); El.open c true s.1 (q.2 ▸ h q.1 : E a (ls o y.2.1 y.2.2))
    exact ⟨by split; exacts [(A ‹_›).2, .z], un_el l _ _ s.2 k.2 fun e => (A e).1⟩
/-- a true root -/
def Tru (o : Ops W) (P : Par) (us : List (Step W)) (D : Cs W) (Sg : SPub W U → SWit W U Bool → Prop) (X : Call W → Prop) (r : W) : Prop := r = zero o ∨ ∃ t a, r = o.H DomainTagNumber.it [t, a] ∧ (DomainTagNumber.it, [t, a]) ∈ D ∧ El o P us D Sg X a t
theorem Tru.read (m : (DomainTagNumber.it, [t, a]) ∈ D) (h : Tru o P us D Sg X (o.H DomainTagNumber.it [t, a])) : E a t := by
  obtain e | ⟨_, _, e, n, h⟩ := h
  · exact (c.nc.nz _ m e).elim
  · cases (c.nc.args m n e).2; exact h
theorem kid_el {g rs w q r} (m : .n g rs w ∈ us) (n : q ∈ w.kids) (s : q.calls o g ⊆ D) (k : q.ok o P g w r) (h : Tru o P us D Sg X r) : E w.x (q.val o g).1 := by
  simp only [Kid.ok, Kid.calls, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, cons_append, cons_subset, append_subset] at k s
  obtain ⟨⟨⟨⟨⟨rfl, k1⟩, k2⟩, -⟩, -⟩, k⟩ := k
  have h := h.read c s.1
  have h : E w.x q.t := by
    obtain e | e := k2
    · exact h.lift (mem_flatMap.2 ⟨_, m, mem_map_of_mem n⟩) (k1.resolve_left (by omega))
    · split at e
      exacts [El.free c (e ▸ h), e ▸ h]
  have s2 := s.2.2
  unfold Kid.val at s2 ⊢; split
  · exact h
  · rw [ite_eq_right ‹_›] at s2; exact tree_el _ _ _ s2 (forall_mem_map.2 (un_el c _ _ _ s.2.1 k fun _ => h))
omit c in
theorem getD_el {l : List β} {f : β → W} {i d} (h : ∀ x ∈ l, E a (f x)) (y : E a (f d)) : E a (f (l.getD i d)) := by
  rw [getD_eq_getElem?_getD]; cases e : l[i]?
  exacts [y, h _ (mem_of_getElem? e)]
theorem node_el {g rs w} (m : .n g rs w ∈ us) (k : w.ok o P g rs) (h : ∀ r ∈ rs, Tru o P us D Sg X r) : E w.x (w.t o g) := by
  have s := c.sub _ m
  simp only [Step.calls, Wit.calls, cons_append, cons_subset, append_subset, Wit.ok, Bool.and_eq_true, beq_iff_eq, all_eq_true] at s k
  obtain ⟨-, -, ⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩ := s
  obtain ⟨⟨⟨l1, l2⟩, k1⟩, k⟩ := k
  have ts : ∀ x ∈ w.ts o g, E w.x x := forall_mem_map.2 fun q n => by
    obtain ⟨i, l, rfl⟩ := getElem_of_mem n
    have z := getElem_mem (l := rs.zip w.kids) (n := i) (by rw [length_zip]; omega)
    rw [getElem_zip] at z
    exact kid_el c m n (fun _ y => s1 (mem_flatMap.2 ⟨_, n, y⟩)) (k1 _ z) (h _ (getElem_mem _))
  have wk : ∀ {x y}, w.walks o g x y → E w.x x → E w.x y → E w.x w.out := fun q => walk_el c _ _ _ _ s6 (Bool.and_eq_true_iff.1 q).2
  have top : (0 < g.walk ∧ g.slots = 0 → E w.x w.out) → E w.x (w.top o g).1 := fun z => by
    have : ∀ t : W × Cs W, (t = if 0 < g.walk ∧ g.slots = 0 then (w.out, []) else tree o false false g.k (w.ts o g) w.join) → t.2 ⊆ D → E w.x t.1 := by
      rintro _ rfl s; split
      · exact z ‹_›
      · rw [ite_eq_right ‹_›] at s; exact tree_el _ _ _ s ts
    simp only [Wit.top] at s2 ⊢; split
    · rw [ite_eq_left ‹_›, append_subset] at s2
      exact E_ite (chain_el _ _ s2.2 .z fun y n => ts _ (of_mem_zip n).1) (this _ rfl s2.1)
    · rw [ite_eq_right ‹_›] at s2; exact this _ rfl s2
  unfold Wit.t; split
  · rw [ite_eq_left ‹_›, Bool.or_eq_true, beq_iff_eq] at k
    exact top fun z => wk (k.resolve_left (by omega)) (getD_el (f := id) ts .z) (getD_el (f := id) ts .z)
  · rw [ite_eq_right ‹_›] at k
    simp only [Bool.and_eq_true, beq_iff_eq, all_eq_true] at k
    have sv : ∀ y ∈ w.sv, E w.x y.1 := forall_mem_map.2 fun q n =>
      slot_el c (k.1.2 q n) (fun _ y => s3 (mem_flatMap.2 ⟨_, n, y⟩)) (k.1.1.1 ▸ top fun z => absurd z.2 ‹_›)
    have k := k.2
    split
    · rw [ite_eq_left ‹_›] at k
      exact wk k (getD_el sv .z) (chain_el _ _ s4 (E_ite (getD_el sv .z) .z) fun y n => sv y (mem_of_mem_drop n))
    · rw [ite_eq_right ‹_›] at k; exact copies_el _ _ _ s5 (Bool.and_eq_true_iff.1 k).2 .z sv
theorem El.down (e : E a t) (h : Below o D u t) : E a u := by
  induction h with
  | refl => exact e | l g m _ ih => exact ih (e.open c g m).1 | r g m _ ih => exact ih (e.open c g m).2
/-- two lists, the second true where the first is -/
def Imp (Q : W → Prop) : List W → List W → Prop
  | x :: l, y :: r => (Q x → Q y) ∧ Imp Q l r | [], [] => True | _, _ => False
theorem level_imp : ∀ l r j, Imp (E a) l r → (level o false false l j).2.2 ⊆ D → (level o false false r j).2.2 ⊆ D →
    Imp (E a) (level o false false l j).1 (level o false false r j).1 ∧ (level o false false l j).2.1 = (level o false false r j).2.1
  | [], [], _, _, _, _ => ⟨trivial, rfl⟩
  | [_], [_], _, h, _, _ => ⟨h, rfl⟩
  | _ :: _ :: l, _ :: _ :: r, j, h, p, q => by
    have i := level_imp l r j.tail h.2.2 (cons_subset.1 p).2 (cons_subset.1 q).2
    refine ⟨⟨?_, i.1⟩, i.2⟩; split
    exacts [fun e => have e := El.open c false (p (.head _)) e; .sn false (h.1 e.1) (h.2.1 e.2) (q (.head _)), h.1]
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => h.elim
  | [_], _ :: _ :: _, _, h, _, _ | _ :: _ :: _, [_], _, h, _, _ => h.2.elim
theorem tree_imp : ∀ n l r j, Imp (E a) l r → (tree o false false n l j).2 ⊆ D → (tree o false false n r j).2 ⊆ D → E a (tree o false false n l j).1 → E a (tree o false false n r j).1
  | n + 1, _ :: _ :: _, _ :: _ :: _, j, h, p, q => by
    simp only [tree, append_subset] at p q ⊢
    have i := level_imp c _ _ j h p.1 q.1
    rw [← i.2] at q ⊢; exact tree_imp n _ _ _ i.1 p.2 q.2
  | 0, [], [], _, _, _, _ | _ + 1, [], [], _, _, _, _ => id
  | 0, _ :: _, _ :: _, _, h, _, _ | _ + 1, [_], [_], _, h, _, _ => h.1
  | _, [], _ :: _, _, h, _, _ | _, _ :: _, [], _, h, _, _ => h.elim
  | _ + 1, [_], _ :: _ :: _, _, h, _, _ | _ + 1, _ :: _ :: _, [_], _, h, _, _ => h.2.elim
omit c
theorem imp_map {Q : W → Prop} {f g : β → W} : ∀ l : List β, (∀ x ∈ l, Q (f x) → Q (g x)) → Imp Q (l.map f) (l.map g)
  | [], _ => trivial
  | x :: l, h => ⟨h x (.head _), imp_map l fun y m => h y (.tail _ m)⟩
/-- the rows so far, sorted by place; each place is set in the mask -/
def Good (o : Ops W) (sg : W → W → Bool) (d : Nat) (D : Cs W) (kr msg : W) (l : U) (s : List (Rb W)) : Prop := (s.map (·.place (val o))).Pairwise (· < ·) ∧
  ∀ r ∈ s, r.shape = (2, 0, 0, d) ∧ (r.under (val o) kr).2.ok ∧ (sg (r.key (val o)) msg ∧ rowC o [r] ⊆ D) ∧ l.toNat.testBit (r.place (val o)).toNat
def OkT (o : Ops W) (sg : W → W → Bool) (d : Nat) (alg : U) (D : Cs W) (n l : U) (msg au : W) : Prop := ∃ t kr hv s, au = hc o (polC o d alg t kr hv) ∧ polC o d alg t kr hv ∈ D ∧ 1 ≤ t ∧ t.toNat = n.toNat + s.length ∧ Good o sg d D kr msg l s
theorem ins {f : β → U} (r : β) : ∀ s : List β, (s.map f).Pairwise (· < ·) → (∀ x ∈ s, f x ≠ f r) → ∃ u : List β, (u.map f).Pairwise (· < ·) ∧ u.length = s.length + 1 ∧ ∀ x ∈ u, x = r ∨ x ∈ s
  | [], _, _ => ⟨[r], by simp, rfl, by simp⟩
  | y :: s, p, n => by
    have ⟨a, q⟩ := pairwise_cons.1 p
    by_cases c : f r < f y
    · exact ⟨r :: y :: s, pairwise_cons.2 ⟨forall_mem_cons.2 ⟨c, fun x m => UInt64.lt_trans c (a x m)⟩, p⟩, rfl, fun x m => mem_cons.1 m⟩
    obtain ⟨u, b, e, m⟩ := ins r s q fun x k => n x (.tail _ k)
    refine ⟨y :: u, pairwise_cons.2 ⟨forall_mem_map.2 fun x k => ?_, b⟩, congrArg (· + 1) e, forall_mem_cons.2 ⟨.inr (.head _), fun x k => (m x k).imp_right (.tail _)⟩⟩
    obtain rfl | k := m x k
    · exact UInt64.lt_of_le_of_ne (UInt64.not_lt.1 c) (n y (.head _))
    · exact a _ (mem_map_of_mem k)
theorem bit_lt {l : U} {p} (h : l.toNat.testBit p) : p < 64 := (Nat.pow_lt_pow_iff_right (by decide)).1 (Nat.lt_of_le_of_lt (Nat.ge_two_pow_of_testBit h) l.toNat_lt)
variable {sg lk rr : W → W → Bool} {d : Nat} {alg : U} (hd : d < 64)
theorem rows_idle {kr msg y} : ∀ rs n l, rs.any (·.1) = false → rows o sg d kr msg rs n l = some y → y = (n, l)
  | [], _, _, _, e => (Option.some.inj e).symm
  | (a, r, m) :: rs, n, l, i, e => by
    simp only [any_cons, Bool.or_eq_false_iff] at i; cases i.1
    exact rows_idle rs n l i.2 (Option.ite_none_right_eq_some.1 e).2
include hd
theorem rows_ok {kr msg y} : ∀ rs n l s, rows o sg d kr msg rs n l = some y → rowC o (rs.map (·.2.1)) ⊆ D → Good o sg d D kr msg l s →
    ∃ s', Good o sg d D kr msg y.2 s' ∧ n.toNat + s.length = y.1.toNat + s'.length
  | [], _, _, s, e, _, g => by cases e; exact ⟨s, g, rfl⟩
  | (a, r, m) :: rs, n, l, s, e, c, g => by
    replace c : rowC o [r] ⊆ D ∧ rowC o (rs.map (·.2.1)) ⊆ D := by simpa only [rowC, map_cons, flatMap_cons, flatMap_nil, append_nil, append_subset] using c
    simp only [rows, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq] at e
    cases a
    · exact rows_ok rs _ _ s e.2 c.2 g
    obtain ⟨⟨⟨e1, e2⟩, e3⟩, e⟩ := e
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at e3
    obtain ⟨⟨⟨u, rfl⟩, p⟩, b, q⟩ := e3
    obtain ⟨t, t1, t2, t3⟩ := ins (f := (·.place (val o))) r s g.1 fun x k z => by have := (g.2 x k).2.2.2; rw [show x.place (val o) = _ from z, q] at this; cases this
    have z : (UInt64.ofNat (l.toNat ||| 2 ^ (r.place (val o)).toNat)).toNat = l.toNat ||| 2 ^ (r.place (val o)).toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.or_lt_two_pow l.toNat_lt (Nat.pow_lt_pow_right (by decide) b))]
    obtain ⟨s', g', f⟩ := rows_ok rs _ _ t e c.2 ⟨t1, fun x k => by
      rw [ite_eq_left rfl, z, Nat.testBit_or]
      obtain rfl | k := t3 x k
      · exact ⟨e1, u, ⟨e2, c.1⟩, by simp⟩
      · exact let ⟨a, b, c, e⟩ := g.2 x k; ⟨a, b, c, by simp [e]⟩⟩
    refine ⟨s', g', ?_⟩
    rw [ite_eq_left rfl, UInt64.toNat_sub_of_le _ _ p] at f; rw [UInt64.le_iff_toNat_le] at p; simp at f p; omega
theorem okt_signed {z y} {w : SWit W U Bool} {g : Gw W} (k : OkT o sg d alg D 0 z g.msg g.au) (b : (R o P Hs box (.s y) (.s w)).isSome) (a : g.au = w.au) (m : g.msg = w.msg (val o) P y) :
    ∃ t ≤ 2 ^ d, ∀ r, t ≤ r → r < 2 ^ 64 → Signed o P Hs sg d alg D r y w := by
  obtain ⟨t, kr, hv, s, u, pc, c, f, p, q⟩ := k
  refine ⟨t.toNat, by simpa [f] using few _ 0 p (forall_mem_map.2 fun r m => ⟨Nat.zero_le _, (place_lt hd (q r m).1).2⟩) (Nat.zero_le _), fun r h h' => ?_⟩
  rw [UInt64.le_iff_toNat_le] at c
  obtain _ | ⟨x, s⟩ := s
  · simp at f c; omega
  have q : ∀ v ∈ x :: (s ++ replicate (r - t.toNat) x), _ := fun v n => q v (by simp only [mem_cons, mem_append, mem_replicate] at n ⊢; grind)
  simp only [UInt64.toNat_zero, length_cons] at f
  simp only [R, Option.isSome_ite, Bool.and_eq_true, Par.ok, S, box, append_nil] at b
  refine ⟨⟨[kr, hv], [t], [], []⟩, x :: (s ++ replicate (r - t.toNat) x), _, ite_eq_left ?_, fun v n => ?_, pc,
    fun _ n => let ⟨v, n, i⟩ := mem_flatMap.1 n; (q v n).2.2.1.2 (mem_flatMap.2 ⟨v, .head _, i⟩)⟩
  · simp only [Bool.and_eq_true, Par.ok, S, all_append]
    refine ⟨⟨b.1.1, beq_iff_eq.2 (congrArg (_ :: ·) (eq_replicate_iff.2 ⟨by simp; omega, forall_mem_map.2 fun v n => (q v n).1⟩))⟩, b.2, all_eq_true.2 fun v n => Bool.or_eq_true_iff.2 (.inr ?_)⟩
    have : allOk (quorumMet (val o) alg d w.au (⟨[kr, hv], [t], [], []⟩ :: x :: (s ++ replicate (r - t.toNat) x))) := by
      simp only [quorumMet, allOk, forall_mem_cons]
      exact ⟨beq_iff_eq.2 (a.symm.trans u), (q x (.head _)).2.1, rise_ex (t := t) (kr := kr) _ 1 _ (by simp; omega) (by simp; omega) (fun v n => (q v (.tail _ n)).2.1)
        (by rw [show t.toNat - 1 = s.length by omega, take_left]; exact p)⟩
    exact this v n
  · split at n
    · cases n
    · obtain ⟨v, n', rfl⟩ := mem_map.1 n; exact (m ▸ (q v n').2.2.1.1 : sg _ (w.msg (val o) P y))
def Xk (o : Ops W) (us : List (Step W)) (D : Cs W) (Sg : SPub W U → SWit W U Bool → Prop) (sg : W → W → Bool) (d : Nat) (alg : U) (lk rr : W → W → Bool) (c : Call W) : Prop := (∃ n l m a, c = okC o n l m a ∧ OkT o sg d alg D n l m a) ∨
  (∃ f k, c = (1050, [f, k]) ∧ (lk f k ∨ ∃ y w, .s y w ∈ us ∧ Sg y w ∧ f = itemS (val o) y)) ∨ (∃ f k, c = (1051, [f, k]) ∧ rr f k) ∨ ∃ b w, c = (cond b 1072 1074, w)
variable (nj : ChainCircuits.NumInj o)
include nj c
theorem core_ok {w y} (s : coreC o d alg w ⊆ D) (e : core o sg d alg w = some y) (h : w.on → El o P us D Sg (Xk o us D Sg sg d alg lk rr) a w.x) : OkT o sg d alg D y.1 y.2 w.msg w.au := by
  simp only [core, coreC, cons_subset, Option.ite_none_right_eq_some, Bool.and_eq_true] at s e
  obtain ⟨⟨⟨e2, e3⟩, e4⟩, e⟩ := e
  cases z : w.on <;> simp only [z, Bool.false_or, Bool.false_and, Bool.true_and, Bool.not_true, beq_iff_eq, decide_eq_true_eq, ite_true, Bool.false_eq_true, ite_false, Bool.or_eq_true, Bool.not_eq_true'] at e2 e3 e4 e
  · obtain ⟨q, g, f⟩ := rows_ok hd _ _ _ [] e s.2.2 ⟨.nil, by simp⟩; exact ⟨_, _, _, q, e4, s.2.1, e3, f, g⟩
  obtain ⟨_, _, _, -, -, -, q⟩ | ⟨_, _, -, -, q⟩ | ⟨_ | _, _, _, -, -, q⟩ | ⟨-, ⟨n, l, m, a, q, p3⟩ | ⟨_, _, q, -⟩ | ⟨_, _, q, -⟩ | ⟨_ | _, _, q⟩⟩ := (h z).read c s.1 e2 <;> cases (Prod.mk.inj q).1
  simp only [okC, Prod.mk.injEq, cons.injEq, true_and, and_true] at q
  obtain ⟨rfl, rfl, -⟩ := nj.pk q.1; obtain ⟨-, rfl, rfl⟩ := q
  obtain i | i := e4
  · cases rows_idle _ _ _ i e; exact p3
  obtain ⟨t, kr, hv, u, a, b, k, f, g⟩ := p3
  cases (cons.inj (cons.inj (Prod.mk.inj (c.nc.inj _ b _ s.2.1 (a.symm.trans i))).2).2).1
  obtain ⟨q, g, f'⟩ := rows_ok hd _ _ _ u e s.2.2 g
  exact ⟨t, _, hv, q, a, b, k, f.trans f', g⟩
omit hd nj in
/-- rl of Hu, less its head: given true l words and a true state word -/
theorem hu_el {kid w} {h : Hu W} (m : (StStep.u kid w h).base ⊆ us) (q : (StStep.u kid w h).own o d alg ⊆ D) (k : w.ok o P lk kid) (z : Tru o P us D Sg X kid)
    (f : E w.x w.t → (∀ x ∈ w.lv, x.e → X x.dl) ∧ E w.x (stU (val o) h.v h.d h.g h.k)) : Tru o P us D Sg X ((StStep.u kid w h).root o) := by
  simp only [Re.ok, StStep.own, Bool.and_eq_true, beq_iff_eq, cons_append, cons_subset, append_subset] at k q
  obtain ⟨⟨⟨⟨k1, k2⟩, k4⟩, k7⟩, -⟩ := k; obtain ⟨q1, q2, q3, ⟨⟨⟨q4, q6⟩, q7⟩, q8⟩, -⟩ := q
  have e : E w.x w.t := Tru.read c q1 (by rw [← k2]; exact .inr ⟨_, _, rfl, c.sub _ (m (.head _)) (.tail _ (.head _)), node_el c (m (.head _)) k1 (forall_mem_singleton.2 z)⟩)
  have t : E w.x (w.out o).1 := tree_imp c _ _ _ _ (imp_map _ fun x n z => by
    unfold Le.out; split
    · have s : E w.x (hc o x.dl) := .k (q8 (mem_flatMap.2 ⟨_, n, .tail _ (.head _)⟩)) (.tail _ (.head _)) ((f e).1 x n ‹_›)
      exact E_ite s (.sn false z s (q8 (mem_flatMap.2 ⟨_, n, .head _⟩)))
    · exact z) q6 q7 (k7 ▸ slot_el c k4 q4 e :)
  exact .inr ⟨_, _, rfl, q2, E_ite (.sn false (f e).2 t q3) t⟩
/-- truth of the elements; f: the file's S leaves are Signed (sig_signed) -/
theorem truth {r} (hr : 2 ^ d ≤ r ∧ r < 2 ^ 64) : ∀ l : List (StStep W), (∀ s ∈ l, s.base ⊆ us ∧ s.own o d alg ⊆ D) → (∀ y w, .baseStep (.s y w) ∈ l → Signed o P Hs sg d alg D r y w) → valid o P Hs sg d alg lk rr l →
    ∀ z ∈ l.map (·.root o), Tru o P us D (Signed o P Hs sg d alg D r) (Xk o us D (Signed o P Hs sg d alg D r) sg d alg lk rr) z
  | [], _, _, _ => nofun
  | s :: l, m, f, k => by
    have ⟨k, k'⟩ := Bool.and_eq_true_iff.1 k; have ⟨⟨m, q⟩, m'⟩ := forall_mem_cons.1 m
    have ih := truth hr l m' (fun y w z => f y w (.tail _ z)) k'
    refine forall_mem_cons.2 ⟨?_, ih⟩
    cases s with
    | baseStep s =>
      have m := m (.head _); have q := c.sub _ m
      refine .inr ⟨_, _, rfl, ?_⟩
      cases s with
      | v x w => exact ⟨q (.head _), .v m (nil_subset _) rfl⟩
      | s y w => exact ⟨q (.head _), .s m (f _ _ (.head _))⟩
      | n g rs w =>
        simp only [StStep.ok, Step.ok, Bool.and_eq_true, all_eq_true, contains_iff_mem] at k
        exact ⟨q (.tail _ (.head _)), node_el c m k.2 fun r n => ih r (k.1 r n)⟩
    | g w y =>
      simp only [StStep.ok, StStep.own, Bool.and_eq_true, beq_iff_eq, cons_subset] at k q
      simp only [StStep.root]
      split
      · exact .inl rfl
      obtain ⟨t, kr, hv, u, a, b, p, e, g⟩ := core_ok (a := w.ca) (Sg := Signed o P Hs sg d alg D r) (lk := lk) (rr := rr) c hd nj q.2.2.2 k.2 fun z => by
        have k := k.1; split at k
        · rw [eq_of_beq k]; exact .z
        · simp only [z, Bool.and_eq_true, contains_iff_mem, Bool.true_or, Bool.not_true, Bool.false_or, beq_iff_eq] at k; exact Tru.read c q.1 (by rw [← k.2]; exact ih _ k.1)
      refine .inr ⟨_, _, rfl, q.2.2.1, .k q.2.1 (.head _) (.inl ⟨_, _, _, _, rfl, t, kr, hv, u, a, b, p, e, g.1, fun r n => ?_⟩)⟩
      obtain ⟨p, q, x, y⟩ := g.2 r n
      refine ⟨p, q, x, ?_⟩
      split
      · rw [show (0 - 1 : U).toNat = 2 ^ 64 - 1 from rfl, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (bit_lt y)
      · exact y
    | r kid w y =>
      simp only [StStep.ok, Rl.ok, StStep.own, Bool.and_eq_true, beq_iff_eq, cons_append, cons_subset, append_subset, contains_iff_mem, all_eq_true] at k q
      obtain ⟨k0, ⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩ := k; obtain ⟨q1, q2, ⟨⟨⟨⟨q3, q4⟩, q5⟩, q6⟩, q7⟩, q8⟩ := q
      have h : El o P us D (Signed o P Hs sg d alg D r) (Xk o us D (Signed o P Hs sg d alg D r) sg d alg lk rr) w.x w.t := Tru.read c q1 (by rw [← k2]; exact .inr ⟨_, _, rfl, c.sub _ (m (.head _)) (.tail _ (.head _)), node_el c (m (.head _)) k1 (forall_mem_singleton.2 (ih _ k0))⟩)
      have g := core_ok c hd nj q5 k6 fun _ => k5 ▸ slot_el c k3 q3 h
      refine .inr ⟨_, _, rfl, q2, tree_imp c _ _ _ _ (imp_map _ fun x n z => ?_) q6 q7 (k7 ▸ slot_el c k4 q4 h :)⟩
      unfold Lf.out; split
      · next e =>
        have p := (k8 x n).2; simp only [e, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at p
        obtain ⟨_, i, j⟩ := okt_signed hd (p.1.1 ▸ g) (k8 x n).1 p.1.2 p.2
        have m := m (.tail _ (mem_map_of_mem (mem_filter.2 ⟨n, e⟩))); have j := j r (Nat.le_trans i hr.1) hr.2
        have s : El o P us D _ (Xk o us D (Signed o P Hs sg d alg D r) sg d alg lk rr) w.x (x.it o) := E_ite (.k (q8 (mem_flatMap.2 ⟨_, n, .tail _ (.head _)⟩)) (.tail _ (.head _)) (.inr (.inl ⟨_, _, rfl, .inr ⟨_, _, m, j, rfl⟩⟩))) (.s m j)
        exact E_ite s (.sn false z s (q8 (mem_flatMap.2 ⟨_, n, .head _⟩)))
      · exact z
    | l f kw => exact .inr ⟨_, _, rfl, q (.head _), .k (c := (1050, _)) (q (.tail _ (.head _))) (by simp) (.inr (.inl ⟨_, _, rfl, .inl k⟩))⟩
    | a u =>
      simp only [StStep.ok, StStep.own, cons_append, cons_subset, append_subset, all_eq_true] at k q
      exact .inr ⟨_, _, rfl, q.1, chain_el _ _ q.2.1 .z (forall_mem_map.2 fun x n => .k (c := (1051, _)) (q.2.2 (mem_map_of_mem n)) (by simp) (.inr (.inr (.inl ⟨_, _, rfl, k x n⟩))))⟩
    | e kid w =>
      simp only [StStep.ok, Re.ok, StStep.own, Bool.and_eq_true, beq_iff_eq, cons_append, cons_subset, append_subset, contains_iff_mem, all_eq_true] at k q
      obtain ⟨k0, ⟨⟨⟨k1, k2⟩, k4⟩, k7⟩, k8⟩ := k; obtain ⟨q1, q2, ⟨⟨q4, q6⟩, q7⟩, q8⟩ := q
      have h : El o P us D (Signed o P Hs sg d alg D r) (Xk o us D (Signed o P Hs sg d alg D r) sg d alg lk rr) w.x w.t := Tru.read c q1 (by rw [← k2]; exact .inr ⟨_, _, rfl, c.sub _ (m (.head _)) (.tail _ (.head _)), node_el c (m (.head _)) k1 (forall_mem_singleton.2 (ih _ k0))⟩)
      refine .inr ⟨_, _, rfl, q2, tree_imp c _ _ _ _ (imp_map _ fun x n z => ?_) q6 q7 (k7 ▸ slot_el c k4 q4 h :)⟩
      unfold Le.out; split
      · next e =>
        have p := k8 x n; simp only [e, Bool.not_true, Bool.false_or] at p
        have s : El o P us D (Signed o P Hs sg d alg D r) (Xk o us D (Signed o P Hs sg d alg D r) sg d alg lk rr) w.x (hc o x.dl) := .k (q8 (mem_flatMap.2 ⟨_, n, .tail _ (.head _)⟩)) (.tail _ (.head _)) (.inr (.inl ⟨_, _, rfl, .inl p⟩))
        exact E_ite s (.sn false z s (q8 (mem_flatMap.2 ⟨_, n, .head _⟩)))
      · exact z
    | u kid w h =>
      simp only [StStep.ok, Bool.and_eq_true, contains_iff_mem] at k
      have p : ∀ x ∈ h.calls o w.lv.length, x ∈ D := fun _ z => q (mem_append_right _ z)
      exact hu_el c m q k.1.2 (ih _ k.1.1) fun _ => ⟨fun x n e => .inr (.inl ⟨_, _, rfl, .inl (by simpa only [e, Bool.not_true, Bool.false_or] using all_eq_true.1 (Bool.and_eq_true_iff.1 k.1.2).2 x n)⟩),
        E_ite (.k (p _ (.tail _ (.tail _ (.head _)))) (by simp) (.inr (.inr (.inr ⟨true, _, rfl⟩)))) (.k (p _ (.tail _ (.head _))) (by simp [Hu.okC]) (.inr (.inr (.inr ⟨false, _, rfl⟩))))⟩
omit c hd nj in
theorem leaf_v {x w} : ∀ {l : List (StStep W)}, valid o P Hs sg d alg lk rr l → .v x w ∈ l.flatMap (·.base) → (R o P Hs box (.v x) (.v [] w)).isSome
  | s :: l, k, m => (mem_append.1 m).elim (fun m => by cases s <;> simp [StStep.base] at m; cases m; exact (Bool.and_eq_true_iff.1 k).1) (leaf_v (Bool.and_eq_true_iff.1 k).2)
omit c hd in
theorem ds_inj {x y : SPub W U} (g : dsC o x = dsC o y) : x = y := by
  simp only [dsC, Prod.mk.injEq, cons.injEq, and_true] at g; have := (nj.pk g.2.2.2.1).1; cases x; cases y; simp_all
omit hd in
theorem held {K} (hC : P.C ≤ 60) {y : Body W} (q : (unit2 o K (y.facts o P a)).2 ⊆ D) (h : El o P us D Sg (Xk o us D Sg sg d alg lk rr) a (unit2 o K (y.facts o P a)).1) :
    ∀ f ∈ y.facts o P a, HeldSig o P Hs Au us Sg lk K f := by
  intro f mf
  simp only [unit2, append_subset] at q h
  have h := (h.down c (full_op _ q.2 _ (mem_map_of_mem (mem_map_of_mem mf)))).read c (q.1.2 (mem_map_of_mem mf)) rfl
  have q := q.1.1 (mem_map_of_mem mf)
  simp only [Body.facts, c.on, mem_flatMap, Bool.false_eq_true, ite_false, mem_append, mem_singleton] at mf
  obtain ⟨j, -, rfl | rfl⟩ := mf
  · obtain ⟨x, w, ls, p, l, g, e⟩ | ⟨x, w, p, z, e⟩ | ⟨_ | _, _, _, -, -, e⟩ | ⟨e, -⟩ := h <;> first | cases (Prod.mk.inj e).1 | exact absurd e (by decide : DomainTagNumber.DV ∉ _)
    have := (words_inj nj (x := { y.vpub o P a j with anc := x.anc }) (x' := x) (k := 0) (by simp [Body.vpub]; omega) rfl (Prod.mk.inj e).2).1
    refine ⟨x.anc, w, ls, this ▸ p, l, g, ?_⟩
    have r := c.lv p; rw [← this] at r
    simpa only [R, unlift, show (y.vpub o P a j).anc = a from rfl, g] using r
  · generalize y.spub o P j = y at h q
    simp only [word2, HeldSig] at h ⊢
    cases u : K y <;> simp only [u] at h
    · obtain ⟨x, w, ls, p, l, g, e⟩ | ⟨x, w, p, z, e⟩ | ⟨_ | _, _, _, -, -, e⟩ | ⟨e, -⟩ := h <;> first | cases (Prod.mk.inj e).1 | exact absurd e (by decide : DomainTagNumber.DS ∉ _)
      cases ds_inj nj e; exact .inl ⟨w, p, z⟩
    · obtain ⟨x, w, ls, p, l, g, e⟩ | ⟨x, w, p, z, e⟩ | ⟨_ | _, _, _, -, -, e⟩ | ⟨-, ⟨_, _, _, _, e, -⟩ | ⟨_, _, e, z⟩ | ⟨_, _, e, -⟩ | ⟨_ | _, _, e, -⟩⟩ := h <;> cases (Prod.mk.inj e).1
      cases (Prod.mk.inj e).2
      obtain z | ⟨x, w, p, z, e⟩ := z
      · exact .inr ⟨_, rfl, z⟩
      · cases ds_inj nj (c.nc.inj _ q _ (c.sub _ p (.tail _ (.head _))) e); exact .inl ⟨w, p, z⟩
omit c in
/-- soundness. D holds the checker's calls and those of all steps; t is ANY tree under the root. Each bundle below t has its facts held: V held; S Signed, or linked to the kw shown. Each row word below t has verified rows. -/
theorem sound (hP : P.Ok) {r K} {l : List (StStep W)} (hr : 2 ^ d ≤ r ∧ r < 2 ^ 64) (nc : NC o.H (zero o) D) (k : valid o P Hs sg d alg lk rr l) (q : ∀ s ∈ l, s.calls o d alg ⊆ D)
    (f : ∀ y w, .baseStep (.s y w) ∈ l → Signed o P Hs sg d alg D r y w) (s : (DomainTagNumber.it, [t, a]) ∈ D) (e : o.H DomainTagNumber.it [t, a] ∈ l.map (·.root o)) :
    (∀ y : Body W, (unit2 o K (y.facts o P a)).2 ⊆ D → Below o D (unit2 o K (y.facts o P a)).1 t → ∀ z ∈ y.facts o P a, HeldSig o P Hs box (l.flatMap (·.base)) (Signed o P Hs sg d alg D r) lk K z) ∧
      ∀ g kw, (1051, [g, kw]) ∈ D → Below o D (o.H 1051 [g, kw]) t → rr g kw := by
  have c : RecursiveRows.Cx o P Hs box _ D := ⟨hP.on, nc, fun _ m _ z => let ⟨u, i, j⟩ := mem_flatMap.1 m; q u i (mem_append_right _ (mem_flatMap.2 ⟨_, j, z⟩)), leaf_v k⟩
  have t := Tru.read c s (truth c hd nj hr l (fun u i => ⟨fun _ j => mem_flatMap.2 ⟨u, i, j⟩, (append_subset.1 (q u i)).1⟩) f k _ e)
  refine ⟨fun y m b => held c nj hP.C.2 m (t.down c b), fun g kw m b => ?_⟩
  obtain ⟨_, _, _, -, -, -, e⟩ | ⟨_, _, -, -, e⟩ | ⟨_ | _, _, _, -, -, e⟩ | ⟨-, ⟨_, _, _, _, e, -⟩ | ⟨_, _, e, -⟩ | ⟨_, _, e, z⟩ | ⟨_ | _, _, e, -⟩⟩ := (t.down c b).read c m rfl <;> cases (Prod.mk.inj e).1
  cases (Prod.mk.inj e).2; exact z
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.sound
