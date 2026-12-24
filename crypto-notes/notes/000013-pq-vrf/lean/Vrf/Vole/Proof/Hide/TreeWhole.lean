import Vrf.Vole.Proof.Hide.Spots
import Vrf.Vole.Proof.CompleteTrees
import Vrf.Nizk.Proof.Basic
/-! # One tree, explained

A seed v a at each address a fixes the answers, the opening and the leaves. -/
noncomputable section
namespace Vrf.Vole.Tr
open Classical Common Function
variable {P ι Seed Z : Type} {V : Z → Type} (hid : ι → Prop)
abbrev Kid (P ι : Type) := P × (P ⊕ ι) × (P ⊕ ι)
def under : Tr P ι → List (P ⊕ ι) | leaf _ => [] | node _ l r => l.addr :: l.under ++ r.addr :: r.under
def kids : Tr P ι → List (Kid P ι) | leaf _ => [] | node p l r => (p, l.addr, r.addr) :: l.kids ++ r.kids
def Shut (t : Tr P ι) : Prop := ∀ x ∈ t.leaves, ¬ hid x
/-- The roots of the opened subtrees, the hidden addresses, and the hidden inner nodes. -/
def cover : Tr P ι → List (P ⊕ ι)
  | leaf x => if hid x then [] else [.inr x]
  | node p l r => if ∀ x ∈ (node p l r).leaves, ¬ hid x then [.inl p] else l.cover ++ r.cover
def dark : Tr P ι → List (P ⊕ ι)
  | leaf x => if hid x then [.inr x] else []
  | node p l r => if ∀ x ∈ (node p l r).leaves, ¬ hid x then [] else .inl p :: l.dark ++ r.dark
def way : Tr P ι → List (Kid P ι)
  | leaf _ => []
  | node p l r => if ∀ x ∈ (node p l r).leaves, ¬ hid x then [] else (p, l.addr, r.addr) :: l.way ++ r.way
def lit : Tr P ι → List P
  | leaf _ => []
  | node p l r => if ∀ x ∈ (node p l r).leaves, ¬ hid x then (node p l r).nodes else l.lit ++ r.lit

local instance (priority := high) : BEq (P ⊕ ι) := instBEqOfDecidableEq
theorem all_perm (t : Tr P ι) : (t.addr :: t.under).Perm (t.nodes.map .inl ++ t.leaves.map .inr) := by
  induction t with
  | leaf x => rfl
  | node p l r hl hr =>
    refine List.perm_iff_count.2 fun a => ?_
    have := hl.count_eq a; have := hr.count_eq a
    simp only [under, addr, nodes, leaves, List.map_cons, List.map_append, List.count_append, List.count_cons, List.cons_append] at *
    omega
theorem nodes_lt (t : Tr P ι) : t.nodes.length < t.leaves.length := by induction t <;> simp [nodes, leaves]; omega
theorem kids_keys (t : Tr P ι) : t.kids.map Prod.fst = t.nodes := by induction t <;> simp [kids, nodes, *]
theorem way_sub (t : Tr P ι) : (t.way hid).Sublist t.kids := by
  induction t with
  | leaf x => exact .slnil
  | node p l r hl hr => rw [way]; split; exacts [List.nil_sublist _, (hl.append hr).cons₂ _]
theorem way_lit (t : Tr P ι) : ((t.way hid).map Prod.fst ++ t.lit hid).Perm t.nodes := by
  induction t with
  | leaf x => rfl
  | node p l r hl hr =>
    rw [way, lit]; split
    · rfl
    · refine List.perm_iff_count.2 fun a => ?_
      have := hl.count_eq a; have := hr.count_eq a
      simp only [nodes, List.map_cons, List.map_append, List.count_append, List.count_cons, List.cons_append] at *
      omega
theorem count_dark_cover (t : Tr P ι) (a) : (t.dark hid).count a + (t.cover hid).count a ≤ (t.addr :: t.under).count a := by
  induction t with
  | leaf x => rw [dark, cover]; split <;> simp [addr, under]
  | node p l r hl hr =>
    rw [dark, cover]; split <;> simp only [under, addr, List.count_append, List.count_cons, List.cons_append, List.count_nil] at * <;> omega
theorem dark_cover (t : Tr P ι) : (t.dark hid ++ t.cover hid).Subperm (t.addr :: t.under) :=
  List.subperm_ext_iff.2 fun a _ => by rw [List.count_append]; exact count_dark_cover hid t a
theorem length_cover (t : Tr P ι) : (t.cover hid).length = t.count hid := by
  induction t with
  | leaf x => rw [cover, count]; split <;> rfl
  | node p l r hl hr => rw [cover, count]; split <;> simp [*]
theorem way_dark (t : Tr P ι) : ∀ k ∈ t.way hid, .inl k.1 ∈ t.dark hid := by
  induction t with
  | leaf x => simp [way]
  | node p l r hl hr => rw [way, dark]; split <;> simp <;> grind
theorem leaf_dark (t : Tr P ι) {x} (m : x ∈ t.leaves) (h : hid x) : .inr x ∈ t.dark hid := by
  induction t with
  | leaf y => obtain rfl : x = y := by simpa [leaves] using m
              simp [dark, h]
  | node p l r hl hr => rw [dark, if_neg fun e => e x m h]; simp [leaves] at m; grind
theorem kids_under (t : Tr P ι) : ∀ k ∈ t.kids, k.2.1 ∈ t.under ∧ k.2.2 ∈ t.under := by
  induction t with
  | leaf x => simp [kids]
  | node p l r hl hr => simp only [kids, under, List.cons_append, List.mem_append, List.mem_cons]; grind
theorem kids_ne (t : Tr P ι) (n : t.under.Nodup) : ∀ k ∈ t.kids, k.2.1 ≠ k.2.2 := by
  induction t with
  | leaf x => simp [kids]
  | node p l r hl hr => simp only [kids, under, List.nodup_append, List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons] at n ⊢; grind

section Explain
variable [Inhabited Seed] {u v : P ⊕ ι → Seed}
def answers (v : P ⊕ ι → Seed) (k : Kid P ι) : P × Seed × Seed := (k.1, v k.2.1, v k.2.2)
theorem explain_eq (t : Tr P ι) (h : ∀ a ∈ t.dark hid, u a = v a) (rest : List Seed) :
    t.seedAt hid u ((t.cover hid).map v ++ rest) = v t.addr ∧
      t.explain hid u ((t.cover hid).map v ++ rest) = ((t.way hid).map (answers v), rest) := by
  induction t generalizing rest with
  | leaf x => by_cases e : hid x <;> simp_all [seedAt, explain, cover, dark, way, leaves, addr]
  | node p l r hl hr =>
    rw [seedAt, explain, cover, way]; rw [dark] at h
    split
    · simp [addr]
    · next e =>
      rw [if_neg e] at h
      obtain ⟨a, a'⟩ := hl (fun a m => h a (by simp [m])) ((r.cover hid).map v ++ rest)
      obtain ⟨b, b'⟩ := hr (fun a m => h a (by simp [m])) rest
      simp [h _ (List.mem_cons_self ..), addr, a, a', b, b', answers]
theorem explain_keys (u : P ⊕ ι → Seed) (t : Tr P ι) (o) : (t.explain hid u o).1.map Prod.fst = (t.way hid).map Prod.fst := by
  induction t generalizing o with
  | leaf x => rfl
  | node p l r hl hr => rw [explain, way]; split <;> simp [*]
omit [Inhabited Seed] in
theorem exists_fill {A : Type} {l : List A} (n : l.Nodup) (u : A → Seed) {o : List Seed} (e : o.length = l.length) :
    ∃ v, l.map v = o ∧ ∀ a ∉ l, v a = u a := by
  induction l generalizing o with
  | nil => exact ⟨u, (List.length_eq_zero_iff.1 e).symm, fun _ _ => rfl⟩
  | cons a l ih =>
    obtain _ | ⟨s, o⟩ := o
    · cases e
    obtain ⟨v, h, h'⟩ := ih n.of_cons (Nat.succ.inj e)
    refine ⟨update v a s, ?_, fun b hb => by rw [update_of_ne fun e => hb (by simp [e]), h' b fun m => hb (by simp [m])]⟩
    rw [List.map_cons, update_self, ← h]
    exact congrArg _ (List.map_congr_left fun b m => update_of_ne (fun e : b = a => (List.nodup_cons.1 n).1 (e ▸ m)) ..)
end Explain

variable (X : P → Seed → Prog Z V (Seed × Seed)) (g : (z : Z) → V z) {v : P ⊕ ι → Seed}
def Keeps (v : P ⊕ ι → Seed) (l : List (Kid P ι)) : Prop := ∀ k ∈ l, val g (X k.1 (v (.inl k.1))) = (v k.2.1, v k.2.2)
variable {X g}
theorem reveal_eq (t : Tr P ι) (h : Keeps X g v (t.way hid)) : val g (t.reveal X hid (v t.addr)) = (t.cover hid).map v ∧
    (∀ z, called g (t.reveal X hid (v t.addr)) z ↔ ∃ k ∈ t.way hid, called g (X k.1 (v (.inl k.1))) z) ∧
    ∀ x ∈ t.leaves, hid x → (x, v (.inr x)) ∈ val g (t.grow X (v t.addr)) := by
  induction t with
  | leaf x => by_cases e : hid x <;> simp [reveal, cover, way, addr, e, leaves, grow]
  | node p l r hl hr =>
    rw [reveal, cover, way, grow]; rw [way] at h
    split
    · next e => exact ⟨rfl, by simp, fun x m k => (e x m k).elim⟩
    · next e =>
      rw [if_neg e] at h
      have k : val g (X p (v (node p l r).addr)) = (v l.addr, v r.addr) := h _ (List.mem_cons_self ..)
      obtain ⟨a, a', a''⟩ := hl fun k m => h k (by simp [m])
      obtain ⟨b, b', b''⟩ := hr fun k m => h k (by simp [m])
      refine ⟨by simp [k, a, b], fun z => ?_, fun x m e => ?_⟩
      · simp only [called_bind, k, a', b', called_pure, or_false, List.cons_append, List.mem_cons, List.mem_append, or_and_right,
          exists_or, exists_eq_left]; rfl
      simp only [leaves, List.mem_append] at m
      simp only [val_bind, k, val_pure, List.mem_append]
      exact m.imp (a'' x · e) (b'' x · e)
theorem grow_eq (t : Tr P ι) (h : Keeps X g v t.kids) : val g (t.grow X (v t.addr)) = t.leaves.map (fun x => (x, v (.inr x))) ∧
    ∀ z, called g (t.grow X (v t.addr)) z → ∃ p, called g (X p (v (.inl p))) z := by
  induction t with
  | leaf x => simp [grow, leaves, addr]
  | node p l r hl hr =>
    have k : val g (X p (v (node p l r).addr)) = (v l.addr, v r.addr) := h _ (List.mem_cons_self ..)
    obtain ⟨a, a'⟩ := hl fun k m => h k (by simp [kids, m])
    obtain ⟨b, b'⟩ := hr fun k m => h k (by simp [kids, m])
    refine ⟨by simp [grow, k, a, b, leaves], fun z => ?_⟩
    simp only [grow, called_bind, k, called_pure, or_false]
    exact fun c => c.elim (⟨p, ·⟩) fun c => c.elim (a' z) (b' z)
theorem regrow_called (t : Tr P ι) (h : Keeps X g v t.kids) (rest) {z}
    (c : called g (t.regrow X hid ((t.cover hid).map v ++ rest)) z) : ∃ p, called g (X p (v (.inl p))) z := by
  induction t generalizing rest with
  | leaf x => exact c.elim
  | node p l r hl hr =>
    rw [regrow, cover] at c
    split at c
    · exact (grow_eq _ h).2 z (by simpa [addr] using c)
    · have kl : Keeps X g v l.kids := fun k m => h k (by simp [kids, m])
      have := val_regrow g X hid l (v l.addr) ((r.cover hid).map v ++ rest)
      rw [(reveal_eq hid l fun k m => kl k ((way_sub hid l).subset m)).1] at this
      simp only [List.map_append, List.append_assoc, called_bind, this] at c
      refine c.elim (hl kl _) fun c => c.elim (hr (fun k m => h k (by simp [kids, m])) _) fun c => ?_
      split at c <;> exact c.elim
theorem _root_.Vrf.Vole.leaves_bind' {α β : Type} {P : α → Prop} {P' : β → Prop} {p : Prog Z V α} {f : α → Prog Z V β}
    (hp : Leaves P p) (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw p k ih => exact fun b => ih b (hp b)
  | ask z k ih => exact fun b => ih b (hp b)
theorem regrows (t : Tr P ι) (o : List Seed) (h : t.count hid ≤ o.length) :
    Leaves (fun r => ∃ a, r = some (a, o.drop (t.count hid))) (t.regrow X hid o) := by
  induction t generalizing o with
  | leaf x => rw [count] at h; rw [regrow, count]; split; exact ⟨_, rfl⟩; cases o; simp_all; exact ⟨_, rfl⟩
  | node p l r hl hr =>
    rw [count] at h; rw [regrow, count]
    split
    · cases o; simp_all
      exact Nizk.leaves_map_iff.2 (Nizk.leaves_mono (Hop.leaves_true _) fun _ _ => ⟨_, rfl⟩)
    · next e =>
      rw [if_neg e] at h
      refine leaves_bind' (hl o (by omega)) ?_
      rintro _ ⟨a, rfl⟩
      refine leaves_bind' (hr _ (by simp; omega)) ?_
      rintro _ ⟨b, rfl⟩
      exact ⟨_, by rw [List.drop_drop]⟩
variable {A : Z → Prop}
theorem only_grow (t : Tr P ι) (h : ∀ p ∈ t.nodes, ∀ s, Only A (X p s)) (s) : Only A (t.grow X s) := by
  induction t generalizing s with
  | leaf x => trivial
  | node p l r hl hr => exact only_bind (h p (by simp [nodes]) _) fun _ => only_bind (hl (fun q m => h q (by simp [nodes, m])) _)
                          fun _ => only_bind (hr (fun q m => h q (by simp [nodes, m])) _) fun _ => trivial
theorem only_regrow (t : Tr P ι) (h : ∀ p ∈ t.lit hid, ∀ s, Only A (X p s)) (o) : Only A (t.regrow X hid o) := by
  induction t generalizing o with
  | leaf x => trivial
  | node p l r hl hr =>
    rw [lit] at h
    refine only_ite (fun e => ?_) fun e => ?_
    · rw [if_pos e] at h
      cases o.head?; exacts [trivial, only_map _ (only_grow _ h _)]
    · rw [if_neg e] at h
      refine only_bind (hl (fun q m => h q (by simp [m])) _) fun y => ?_
      split
      · refine only_bind (hr (fun q m => h q (by simp [m])) _) fun y => ?_
        split <;> trivial
      · trivial
variable {I : Type} {ok : Z → Prop} {uses : Z → Set I} (emb : I → P ⊕ ι)
def Reads (X : P → Seed → Prog Z V (Seed × Seed)) (ok : Z → Prop) (uses : Z → Set I) (t : Tr P ι) : Prop :=
  ∀ k ∈ t.kids, ∀ s, Spots ok uses (X k.1 s) {i | emb i = k.2.1 ∨ emb i = k.2.2}
theorem spots_node {α β γ : Type} {p l r} (h : Reads emb X ok uses (node p l r)) (n : (node p l r).under.Nodup) (s)
    {f : Seed × Seed → Prog Z V α} {f' : Seed × Seed → α → Prog Z V β} {f'' : α → β → γ}
    (hf : Reads emb X ok uses l → l.under.Nodup → ∀ y, Spots ok uses (f y) {i | emb i ∈ l.under})
    (hf' : Reads emb X ok uses r → r.under.Nodup → ∀ y a, Spots ok uses (f' y a) {i | emb i ∈ r.under}) :
    Spots ok uses (X p s >>= fun y => f y >>= fun a => f' y a >>= fun b => pure (f'' a b)) {i | emb i ∈ (node p l r).under} := by
  simp only [under, List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons] at n
  refine (spots_bind (h _ (List.mem_cons_self ..) s) (fun y => spots_bind (hf (fun k m => h k (by simp [kids, m])) n.2.1 y)
    (fun a => spots_map _ (hf' (fun k m => h k (by simp [kids, m])) n.2.2.1.2 y a)) ?_) ?_).mono ?_
  · exact Set.disjoint_left.2 fun i a b => n.2.2.2 _ a _ (.inr b) rfl
  · refine Set.disjoint_left.2 fun i a b => ?_
    simp only [Set.mem_setOf_eq, Set.mem_union] at a b
    grind
  · intro i; simp [under]; grind
theorem spots_grow (t : Tr P ι) (h : Reads emb X ok uses t) (n : t.under.Nodup) (s) :
    Spots ok uses (t.grow X s) {i | emb i ∈ t.under} := by
  induction t generalizing s with
  | leaf x => trivial
  | node p l r hl hr => exact spots_node emb h n s (fun a b _ => hl a b _) fun a b _ _ => hr a b _
theorem spots_reveal (t : Tr P ι) (h : Reads emb X ok uses t) (n : t.under.Nodup) (s) :
    Spots ok uses (t.reveal X hid s) {i | emb i ∈ t.under} := by
  induction t generalizing s with
  | leaf x => trivial
  | node p l r hl hr =>
    rw [reveal]; split
    · trivial
    · exact spots_node emb h n s (fun a b _ => hl a b _) fun a b _ _ => hr a b _
theorem spots_seq {α β : Type} {l l' : List (P ⊕ ι)} (d : ∀ a ∈ l, a ∉ l') {p : Prog Z V α} {f : α → Prog Z V β}
    (h : Spots ok uses p {i | emb i ∈ l}) (h' : ∀ y, Spots ok uses (f y) {i | emb i ∈ l'}) :
    Spots ok uses (p >>= f) {i | emb i ∈ l ++ l'} :=
  (spots_bind h h' (Set.disjoint_left.2 fun _ a b => d _ a b)).mono fun i => by simp
theorem spots_last {α β : Type} {A : Set I} {p : Prog Z V α} {f : α → Prog Z V β} (h : Spots ok uses p A)
    (h' : ∀ y, Spots ok uses (f y) ∅) : Spots ok uses (p >>= f) A := (spots_bind h h' (by simp)).mono (by simp)
theorem spots_regrow (t : Tr P ι) (h : Reads emb X ok uses t) (n : t.under.Nodup) (o) :
    Spots ok uses (t.regrow X hid o) {i | emb i ∈ t.under} := by
  induction t generalizing o with
  | leaf x => trivial
  | node p l r hl hr =>
    rw [regrow]; split
    · cases o.head?; exacts [trivial, spots_map _ (spots_grow emb _ h n _)]
    · simp only [under, List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons] at n
      refine Spots.mono (A := {i | emb i ∈ l.under ++ r.under}) (spots_seq emb (fun a m m' => n.2.2.2 _ m _ (.inr m') rfl)
        (hl (fun k m => h k (by simp [kids, m])) n.2.1 o) fun y => ?_) fun i m => ?_
      · split
        · refine spots_last (hr (fun k m => h k (by simp [kids, m])) n.2.2.1.2 _) fun y => ?_
          split <;> trivial
        · trivial
      · simp only [under, Set.mem_setOf_eq, List.cons_append, List.mem_cons, List.mem_append] at m ⊢; tauto
end Vrf.Vole.Tr
