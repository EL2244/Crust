import RecursiveNode.TruthSoundness
/-! The recursive design: truth and soundness with rl, and the gadget lemmas for El. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows.RecursiveSoundness.TruthClauses
open LedgerRules.ChainCircuits LedgerRules.Safe List
local macro "exacts" "[" a:term "," b:term "]" : tactic => `(tactic| ((· exact $a); (· exact $b)))
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth) (us : List (Step W)) (D : Cs W) (Sg : SPub W U → SWit W U Bool → Prop) (X : Call W → Prop)
/-- true elements under the anchor a: an S item needs Sg; so is a word of tag 1063 that has X -/
inductive El (a : W) : W → Prop
  | z : El a (zero o)
  | v {x w ls} : .v x w ∈ us → ls ⊆ lifts us → unlift o P a ls = some x.anc → El a (x.D (val o))
  | s {y w} : .s y w ∈ us → Sg y w → El a (itemS (val o) y)
  | sn (g) {l r} : El a l → El a r → (tg g, [l, r]) ∈ D → El a (o.H (tg g) [l, r])
  | k {c} : c ∈ D → c.1 = 1063 → X c → El a (hc o c)
  | cd {y q} : (1062, [y, q]) ∈ D → (X (0, [q]) → El a y) → El a (o.H 1062 [y, q])   -- X (0, [q]): q is met
  | sg {x l} : (1066, [x, (chain o x l).1]) ∈ D → (chain o x l).2 ⊆ D → (∀ y ∈ l, El a y.1) → El a (o.H 1066 [x, (chain o x l).1])   -- true words lead from x to the end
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
  | z => exact .z | s m q => exact .s m q | k m i q => exact .k m i q | sn g _ _ m p r => exact .sn g p r m | cd m _ i => exact .cd m i | sg m s _ i => exact .sg m s i
  | v n s e => exact .v n (cons_subset.2 ⟨m, s⟩) ((unlift_cons q).trans e)
include c
/-- no V leaf lies under the anchor 0 -/
theorem El.free (h : E (zero o) t) : E a t := by
  induction h with
  | z => exact .z | s m q => exact .s m q | k m i q => exact .k m i q | sn g _ _ m p r => exact .sn g p r m | cd m _ i => exact .cd m i | sg m s _ i => exact .sg m s i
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
    (∃ g l r, E a l ∧ E a r ∧ (k, ws) = (tg g, [l, r])) ∨ k ∈ [1062, 1063, 1066] ∧ (k = 1063 ∧ X (k, ws) ∨ (∃ y q, (k, ws) = (1062, [y, q]) ∧ (X (0, [q]) → E a y)) ∨
      ∃ x l, (k, ws) = (1066, [x, (chain o x l).1]) ∧ (chain o x l).2 ⊆ D ∧ ∀ y ∈ l, E a y.1) := by
  cases h with
  | z => exact (c.nc.ne m e.symm).elim
  | v n s q => exact .inl ⟨_, _, _, n, s, q, c.nc.inj _ m _ (c.sub _ n (.tail _ (.head _))) e.symm⟩
  | s n q => exact .inr (.inl ⟨_, _, n, q, c.nc.inj _ m _ (c.sub _ n (.tail _ (.head _))) e.symm⟩)
  | sn g p q n => exact .inr (.inr (.inl ⟨g, _, _, p, q, c.nc.inj _ m _ n e.symm⟩))
  | k n i q => cases c.nc.inj _ m _ n e.symm; cases i; exact .inr (.inr (.inr ⟨by decide, .inl ⟨rfl, q⟩⟩))
  | cd n q => cases c.nc.inj _ m _ n e.symm; exact .inr (.inr (.inr ⟨by decide, .inr (.inl ⟨_, _, rfl, q⟩)⟩))
  | sg n s q => cases c.nc.inj _ m _ n e.symm; exact .inr (.inr (.inr ⟨by decide, .inr (.inr ⟨_, _, rfl, s, q⟩)⟩))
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
def Tru (o : Ops W) (P : Par) (us : List (Step W)) (D : Cs W) (Sg : SPub W U → SWit W U Bool → Prop) (X : Call W → Prop) (r : W) : Prop := (r = zero o ∨ ∃ ws, (1033, ws) ∈ D ∧ r = o.H 1033 ws) ∨ ∃ t a, r = o.H DomainTagNumber.it [t, a] ∧ (DomainTagNumber.it, [t, a]) ∈ D ∧ El o P us D Sg X a t
theorem Tru.read (m : (DomainTagNumber.it, [t, a]) ∈ D) (h : Tru o P us D Sg X (o.H DomainTagNumber.it [t, a])) : E a t := by
  obtain (e | ⟨_, n, e⟩) | ⟨_, _, e, n, h⟩ := h
  · exact (c.nc.nz _ m e).elim
  · cases (c.nc.args m n e).1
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
/-- under a true unit2 root of the facts of a body, with its calls in D, every fact is held -/
theorem held (nj : ChainCircuits.NumInj o) (hC : P.C ≤ 60) {y : Body W} (q : (unit2 o (fun _ => none) (y.facts o P a)).2 ⊆ D) (h : E a (unit2 o (fun _ => none) (y.facts o P a)).1) :
    ∀ f ∈ y.facts o P a, HeldSig o P Hs Au us Sg (fun _ _ => false) (fun _ => none) f := by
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
  · obtain ⟨x, w, ls, p, l, g, e⟩ | ⟨x, w, p, z, e⟩ | ⟨_ | _, _, _, -, -, e⟩ | ⟨e, -⟩ := h <;> first | cases (Prod.mk.inj e).1 | exact absurd e (by decide : DomainTagNumber.DS ∉ _)
    cases ds_inj nj e; exact .inl ⟨w, p, z⟩
end LedgerRules.RecursiveRows.RecursiveSoundness.TruthClauses
