import Vrf.Ring.Cipher.Proof.Step
import Vrf.Ring.Cipher.Statement.Hide
import Vrf.Ring.Quantum.Proof.Hide.Defs
/-! # The hidden blocks of a proof in the suite Aes -/
noncomputable section
namespace Vrf.Ring.HideAes
open Classical Common Function Vrf.Vole Gadget Fintype Setup
open scoped ENNReal
attribute [-instance] instDecidableEqSum instDecidableEqProd
variable {S : Setup} {X M : Type} (a : S.Aes X M)
theorem above_le {P ι : Type} (hid : ι → Prop) (t : Tr P ι) : t.above hid + 1 ≤ t.count hid + t.leaves.countP (hid ·) := by
  induction t with
  | leaf x => by_cases h : hid x <;> simp [Tr.above, Tr.count, Tr.leaves, h]
  | node p l r hl hr => rw [Tr.above, Tr.count]; split <;> simp only [Tr.leaves, List.countP_append] <;> omega
variable (S) in
abbrev Node := {p // p ∈ S.tree.1.nodes ++ S.tree.2.nodes}
instance : Fintype (Node S) := List.Subtype.fintype _
instance : Nonempty S.Leaf := by
  have := S.tree.1.nodes_succ
  rcases e : S.tree.1.leaves with _ | ⟨x, _⟩
  · rw [e] at this; cases this
  · exact ⟨x⟩
abbrev Spare := Fin S.G.τ × Fin (a.nb + 2)
abbrev Slot := Node S × Fin 2 ⊕ S.Leaf × Fin (a.nb + 2)
/-- The data in `Aes.Counts`. -/
structure Count (B : Type) where
  (Rest Ctr : Type) (part : S.z.Salt ≃ B × Rest) (blk : B × Ctr ↪ S.Seed) (ctr : Rest → Slot a ↪ Ctr)
  node : ∀ σ p b, a.node σ p.1 b = blk ((part σ).1, ctr (part σ).2 (.inl (p, b)))
  leaf : ∀ σ x n, a.leaf σ x n = blk ((part σ).1, ctr (part σ).2 (.inr (x, n)))
abbrev hid (X M : Type) (c : S.G.Chal) : S.Leaf → Prop := Whole.hid (F := S.whole X M) c
variable (S) in
abbrev Adr := S.P ⊕ S.Leaf
abbrev Raw := Adr S × (S.P × Bool ⊕ S.Leaf × Fin (a.nb + 2)) × (Adr S ⊕ Adr S ⊕ Spare a)
/-- The hidden nodes and leaves, each with a counter and the place of the output. -/
def raw (c : S.G.Chal) : List (Raw a) :=
  ((S.tree.1.arcs (hid X M c) ++ S.tree.2.arcs (hid X M c)).map fun x : S.P × Bool × (Adr S ⊕ Adr S ⊕ Spare a) => (.inl x.1, .inl (x.1, x.2.1), x.2.2)) ++
  (Finset.univ.toList.map fun x : Spare a => (.inr ⟨x.1, part c x.1⟩, .inr (⟨x.1, part c x.1⟩, x.2), .inr (.inr x)))
def pin : Adr S → Node S ⊕ S.Leaf
  | .inl p => if h : p ∈ S.tree.1.nodes ++ S.tree.2.nodes then .inl ⟨p, h⟩ else .inr (Classical.arbitrary _)
  | .inr x => .inr x
def pinS : S.P × Bool ⊕ S.Leaf × Fin (a.nb + 2) → Slot a
  | .inl p => if h : p.1 ∈ S.tree.1.nodes ++ S.tree.2.nodes then .inl (⟨p.1, h⟩, if p.2 then 1 else 0) else .inr (Classical.arbitrary _)
  | .inr x => .inr x
def pinC : Adr S ⊕ Adr S ⊕ Spare a → (Node S ⊕ S.Leaf) ⊕ (Node S ⊕ S.Leaf) ⊕ Spare a := Sum.map pin (Sum.map pin id)
variable {a}
theorem nodup_adrs : (S.tree.1.adrs ++ S.tree.2.adrs).Nodup := by
  have p : (S.tree.1.adrs ++ S.tree.2.adrs).Perm ((S.tree.1.nodes ++ S.tree.2.nodes).map .inl ++ (S.tree.1.leaves ++ S.tree.2.leaves).map .inr) := by
    refine ((Tr.adrs_perm _).append (Tr.adrs_perm _)).trans ?_
    simp only [List.map_append, List.append_assoc]
    exact .append_left _ (List.perm_append_comm_assoc ..)
  exact p.nodup_iff.2 (List.nodup_append.2 ⟨S.formed.2.2.map Sum.inl_injective, S.formed.1.map Sum.inr_injective, by simp⟩)
def Good (y : Adr S) : Prop := ∀ p, y = .inl p → p ∈ S.tree.1.nodes ++ S.tree.2.nodes
theorem good_of {y : Adr S} (h : y ∈ S.tree.1.adrs ++ S.tree.2.adrs) : Good y := by
  rintro p rfl
  rcases List.mem_append.1 h with h | h
  · exact List.mem_append_left _ (by simpa using (Tr.adrs_perm _).subset h)
  · exact List.mem_append_right _ (by simpa using (Tr.adrs_perm _).subset h)
theorem unpin {y : Adr S} (h : Good y) : (pin y).map Subtype.val id = y := by
  rcases y with p | x
  · rw [pin, dif_pos (h p rfl)]; rfl
  · rfl
theorem pin_inj {y y' : Adr S} (h : Good y) (h' : Good y') (e : pin y = pin y') : y = y' := by rw [← unpin h, e, unpin h']
def GoodC (y : Adr S ⊕ Adr S ⊕ Spare a) : Prop := ∀ b, Tr.spot y = some b → Good b
theorem pinC_inj {y y' : Adr S ⊕ Adr S ⊕ Spare a} (h : GoodC y) (h' : GoodC y') (e : pinC a y = pinC a y') : y = y' := by
  rcases y with y | y | y <;> rcases y' with y' | y' | y' <;> simp only [pinC, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, id] at e ⊢
  exacts [pin_inj (h _ rfl) (h' _ rfl) e, pin_inj (h _ rfl) (h' _ rfl) e, e]
theorem raw_pair (c : S.G.Chal) : (raw a c).Pairwise (fun x y => y.2.2 ≠ x.2.2 ∧ y.2.2 ≠ .inl x.1 ∧ x.2.1 ≠ y.2.1) ∧
    ∀ x ∈ raw a c, x.2.2 ≠ .inl x.1 ∧ Tr.spot x.2.2 ≠ some S.tree.1.addr ∧ Tr.spot x.2.2 ≠ some S.tree.2.addr := by
  have n := nodup_adrs (S := S)
  have a' := Tr.arcs_later (Y := Spare a) (hid X M c) _ n.of_append_left
  have b := Tr.arcs_later (Y := Spare a) (hid X M c) _ n.of_append_right
  have sp {x : S.P × Bool × (Adr S ⊕ Adr S ⊕ Spare a)} (h : x ∈ S.tree.1.arcs (hid X M c) ++ S.tree.2.arcs (hid X M c)) : ∃ a, Tr.spot x.2.2 = some a :=
    (List.mem_append.1 h).elim (fun h => (Tr.mem_arcs _ h).2.2.imp fun _ h => h.2) fun h => (Tr.mem_arcs _ h).2.2.imp fun _ h => h.2
  simp only [raw]
  refine ⟨List.pairwise_append.2 ⟨List.pairwise_map.2 ((List.pairwise_append.2 ⟨a'.1, b.1, fun x hx y hy => Tr.later_apart _ n hx hy⟩).imp
    fun h => ⟨fun e => h.1 (congrArg _ e), fun e => h.2.1 (congrArg Tr.spot e), fun e => h.2.2 (Sum.inl.inj e)⟩),
    List.pairwise_map.2 ((Finset.nodup_toList _).imp fun h => ⟨fun e => h (by cases e; rfl), nofun, fun e => h (by
      simp only [Sum.inr.injEq, Prod.mk.injEq, Sigma.mk.injEq] at e; exact Prod.ext e.1.1 e.2)⟩), fun x hx y hy => ?_⟩,
    fun x hx => ?_⟩
  · obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx; obtain ⟨y, -, rfl⟩ := List.mem_map.1 hy
    obtain ⟨_, e⟩ := sp hx'
    exact ⟨fun c => (by rw [← show _ = x.2.2 from c] at e; cases e), nofun, nofun⟩
  · rcases List.mem_append.1 hx with h' | h' <;> obtain ⟨x, h, rfl⟩ := List.mem_map.1 h'
    · exact ⟨fun e => (List.mem_append.1 h).elim (a'.2 x) (b.2 x) (congrArg Tr.spot e), Tr.root_new _ n h⟩
    · exact ⟨nofun, nofun, nofun⟩
theorem raw_good {c : S.G.Chal} {x} (h : x ∈ raw a c) : Good x.1 ∧ GoodC x.2.2 ∧ ∀ p, x.2.1 = .inl p → p.1 ∈ S.tree.1.nodes ++ S.tree.2.nodes := by
  rcases List.mem_append.1 h with h' | h' <;> clear h <;> obtain ⟨x, h, rfl⟩ := List.mem_map.1 h'
  · have : x.1 ∈ S.tree.1.nodes ++ S.tree.2.nodes ∧ ∃ b ∈ S.tree.1.adrs ++ S.tree.2.adrs, Tr.spot x.2.2 = some b := by
      rcases List.mem_append.1 h with h | h <;> obtain ⟨u, -, b, v, w⟩ := Tr.mem_arcs _ h
      exacts [⟨List.mem_append_left _ u, b, List.mem_append_left _ (List.mem_of_mem_tail v), w⟩,
        ⟨List.mem_append_right _ u, b, List.mem_append_right _ (List.mem_of_mem_tail v), w⟩]
    obtain ⟨u, b, v, w⟩ := this
    exact ⟨by rintro _ ⟨⟩; exact u, fun b' e => Option.some.inj (w.symm.trans e) ▸ good_of v, by rintro _ ⟨⟩; exact u⟩
  · exact ⟨nofun, nofun, nofun⟩
theorem pinS_inj {y y' : S.P × Bool ⊕ S.Leaf × Fin (a.nb + 2)} (h : ∀ p, y = .inl p → p.1 ∈ S.tree.1.nodes ++ S.tree.2.nodes)
    (h' : ∀ p, y' = .inl p → p.1 ∈ S.tree.1.nodes ++ S.tree.2.nodes) (e : pinS a y = pinS a y') : y = y' := by
  rcases y with ⟨p, b⟩ | y <;> rcases y' with ⟨p', b'⟩ | y'
  · rw [pinS, pinS, dif_pos (h _ rfl), dif_pos (h' _ rfl)] at e
    cases b <;> cases b' <;> simp_all
  · rw [pinS, pinS, dif_pos (h _ rfl)] at e; cases e
  · rw [pinS, pinS, dif_pos (h' _ rfl)] at e; cases e
  · exact congrArg _ (Sum.inr.inj e)
theorem found_ok {P : Hide.Plan S} {y} (h : Hide.found X M P = some y) : y.2 ≠ 0 ∧ Whole.size (F := S.whole X M) y.2 ≤ S.cap := by
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
  have := List.find?_some hj
  simp only [decide_eq_true_eq] at this
  exact this.2
theorem length_raw {c} (h : Whole.size (F := S.whole X M) c ≤ S.cap) : (raw a c).length ≤ a.hidden := by
  have u := above_le (hid X M c) S.tree.1
  have v := above_le (hid X M c) S.tree.2
  have n : (S.tree.1.leaves ++ S.tree.2.leaves).countP (hid X M c ·) ≤ S.G.τ := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (S.formed.1.filter _)]
    refine (Finset.card_le_card_of_injOn (t := Finset.univ) (·.1) (by simp) fun x hx y hy e => ?_).trans_eq (card_fin _)
    simp only [List.coe_toFinset, List.mem_filter, decide_eq_true_eq, Set.mem_setOf_eq, Whole.hid] at hx hy
    obtain ⟨i, a⟩ := x; obtain ⟨j, b⟩ := y
    obtain rfl : i = j := e
    rw [show a = b from hx.2.trans hy.2.symm]
  rw [List.countP_append] at n
  change S.tree.1.count (hid X M c) + S.tree.2.count (hid X M c) ≤ _ at h
  simp only [raw, List.length_append, List.length_map, Tr.length_arcs, Finset.length_toList, Finset.card_univ, card_prod, card_fin, Aes.hidden]
  rw [mul_comm S.G.τ]; omega
variable {B : Type} [Fintype B] (κ : Count a B)
instance : Nonempty κ.Rest := ⟨(κ.part (Classical.arbitrary _)).2⟩
theorem Count.ne (κ : Count a B) : Nonempty B := ⟨(κ.part (Classical.arbitrary _)).1⟩
instance : Fintype κ.Rest := have := κ.ne; have := Finite.of_equiv _ κ.part; have := Finite.prod_right B (β := κ.Rest); .ofFinite _
def pinned (ρ : κ.Rest) (x : Raw a) := (pin x.1, κ.ctr ρ (pinS a x.2.1), pinC a x.2.2)
/-- A plan is the simulator's plan with the rest of the salt. -/
@[reducible] def grid : Grid where
  M := S.Seed
  B := B
  neB := κ.ne
  C := κ.Ctr
  Pl := Hide.Plan S × κ.Rest
  Hid := Node S ⊕ S.Leaf
  Shw := (Node S ⊕ S.Leaf) ⊕ Spare a
  blk := κ.blk
  h := a.hidden
  arcs P := ((Hide.found X M P.1).elim [] fun y => raw a y.2).map (pinned κ P.2)
  pair P := by
    cases Hide.found X M P.1 with
    | none => exact .nil
    | some y => exact List.pairwise_map.2 ((raw_pair y.2).1.imp_of_mem fun u v h =>
        ⟨fun e => h.1 (pinC_inj (raw_good v).2.1 (raw_good u).2.1 e),
          fun e => h.2.1 (pinC_inj (raw_good v).2.1 (by rintro _ ⟨⟩; exact (raw_good u).1) e),
          fun e => h.2.2 (pinS_inj (raw_good u).2.2 (raw_good v).2.2 ((κ.ctr _).injective e))⟩)
  own P := by
    cases Hide.found X M P.1 with
    | none => nofun
    | some y =>
      refine List.forall_mem_map.2 fun x u e => ((raw_pair y.2).2 x u).1 (pinC_inj (raw_good u).2.1 (by rintro _ ⟨⟩; exact (raw_good u).1) e)
  few P := by
    rcases e : Hide.found X M P.1 with _ | y
    · simp
    · exact (List.length_map ..).trans_le (length_raw (found_ok e).2)
end Vrf.Ring.HideAes
