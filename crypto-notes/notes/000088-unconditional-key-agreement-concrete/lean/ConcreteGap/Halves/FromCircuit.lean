import ConcreteGap.Halves.Network
import ConcreteGap.Halves.WireList

/-!
# Every circuit is a network

We take the list of the wires of a circuit, with its forks, and drop all that does not lead to the output.
-/

noncomputable section
namespace ConcreteGap
open Complexity Finset Classical

/-- In an acyclic graph on `ℕ`, the vertices that lead to a given one. -/
theorem exists_ancestors (args : ℕ → Finset ℕ) (lt : ∀ v, ∀ u ∈ args v, u < v) (out : ℕ) :
    ∃ V : Finset ℕ, out ∈ V ∧ (∀ v ∈ V, args v ⊆ V) ∧ (∀ v ∈ V, v ≤ out) ∧ ∀ v ∈ V, v ≠ out → ∃ w ∈ V, v ∈ args w := by
  let Leads (v : ℕ) := Relation.ReflTransGen (· ∈ args ·) v out
  have le {v} (leads : Leads v) : v ≤ out := leads.head_induction_on le_rfl fun reads _ => (lt _ _ reads).le.trans
  obtain ⟨V, mem⟩ := ((Set.finite_Iic out).subset (t := {v | Leads v}) fun _ => le).exists_finset
  refine ⟨V, ?_⟩
  simp only [subset_iff, mem]
  exact ⟨.refl, fun v leads u reads => leads.head reads, fun _ => le,
    fun v leads ne => (leads.cases_head.resolve_left ne).imp fun _ => And.symm⟩

namespace IsWireList
variable {α P : Type} {q n : ℕ} {gates : Finset ℕ} {wire : ℕ → P → α → F2} (list : IsWireList q n gates wire)
include list

/-- The network that computes the wire `out`. The time of a vertex is its place in the list. -/
theorem exists_network {out : ℕ} (hout : out < n) :
    ∃ (X : Type) (_ : Fintype X) (N : Network X), #N.gates ≤ #gates ∧ (∀ v ∈ N.inputs, N.time v < q) ∧
      ∀ p, ∃ Q : N.Program, ∀ x y, (∀ v ∈ N.inputs, y v = wire (N.time v) p x) → Q.value y N.output = wire out p x := by
  obtain ⟨V, mem, closed, le, read⟩ := exists_ancestors _ list.args_lt out
  have card (v : V) : #((args q n gates wire v).subtype (· ∈ V)) = #(args q n gates wire v) := by
    rw [card_subtype, filter_true_of_mem (closed v v.2)]
  let N : Network V :=
    { args v := (args q n gates wire v).subtype (· ∈ V)
      output := ⟨out, mem⟩
      time := Subtype.val
      time_injective := Subtype.val_injective
      time_lt v u h := list.args_lt v u (mem_subtype.1 h)
      card_args v := by rw [card, args]; split_ifs <;> simp [card_le_two]
      degree_le v := by
        refine le_trans (Nat.add_le_add (card v).le ?_) (list.degree_le V v)
        exact card_le_card_of_injOn Subtype.val (fun w hw => by simpa using hw) Subtype.val_injective.injOn
      exists_reader v ne := by
        obtain ⟨w, hw, reads⟩ := read v v.2 fun h => ne (Subtype.ext h)
        exact ⟨⟨w, hw⟩, mem_subtype.2 reads⟩ }
  have mem_args {u v : V} : u ∈ N.args v ↔ u.1 ∈ args q n gates wire v := mem_subtype
  have input (v : V) : v ∈ N.inputs ↔ args q n gates wire v = ∅ := by
    rw [N.mem_inputs, ← card_eq_zero, ← card_eq_zero, ← card v]
  refine ⟨V, inferInstance, N, ?_, fun v hv => ?_, fun p => ?_⟩
  · refine card_le_card_of_injOn Subtype.val (fun v hv => ?_) Subtype.val_injective.injOn
    have two := (card v).symm.trans (N.mem_gates.1 hv)
    by_contra fork
    rw [args, ite_eq_right (by exact fork)] at two
    split_ifs at two <;> simp at two
  · have none := (input v).1 hv
    have := le v v.2
    show v.1 < q
    unfold args at none
    split_ifs at none <;> first | omega | simp at none
  choose! op hop using fun g hg => (list.gate g hg).2
  -- A vertex sees its arguments only.
  let seen (v : V) (y : V → F2) (u : ℕ) : F2 := if h : u ∈ args q n gates wire v then y ⟨u, closed v v.2 h⟩ else 0
  let Q : N.Program :=
    { rule v y := if v.1 ∈ gates then op v p (seen v y (v - 2)) (seen v y (v - 1)) else seen v y (original wire v)
      rule_congr v x y h := by
        have : seen v x = seen v y := funext fun u => dite_congr rfl (fun hu => h _ (mem_args.2 hu)) fun _ => rfl
        rw [this]
      rule_fork v u y h := by
        have one : #(args q n gates wire v) = 1 := (card v).symm.trans (congrArg Finset.card h)
        have hu := mem_args.1 (h ▸ mem_singleton_self u)
        have fork : v.1 ∉ gates := fun gate => by
          have := (list.gate v gate).1
          rw [args, ite_eq_left gate, card_pair (by omega)] at one
          omega
        have source : u.1 = original wire v := by
          rw [args, ite_eq_right fork] at hu
          split_ifs at hu
          exacts [mem_singleton.1 hu, absurd hu (notMem_empty _)]
        rw [ite_eq_right fork, ← source]
        exact dite_eq_left hu }
  refine ⟨Q, fun x y hy => N.induction (p := fun v => Q.value y v = wire v p x) (fun v ih => ?_) N.output⟩
  by_cases hv : v ∈ N.inputs
  · exact (Q.value_input hv).trans (hy v hv)
  have sees {u : ℕ} (h : u ∈ args q n gates wire v) : seen v (Q.value y) u = wire u p x :=
    (dite_eq_left h).trans (ih _ (list.args_lt v u h))
  refine (Q.value_eq_rule hv).trans ?_
  by_cases gate : v.1 ∈ gates
  · refine (ite_eq_left gate).trans ?_
    rw [sees (by simp [args, gate]), sees (by simp [args, gate]), hop v gate]
  · have fork : q ≤ v.1 ∧ v.1 < n := by_contra fun h => hv ((input v).2 (by rw [args, ite_eq_right gate, ite_eq_right h]))
    refine (ite_eq_right gate).trans ((sees (u := original wire v) (by simp [args, gate, fork])).trans ?_)
    rw [(list.original_spec fork gate).2]

end IsWireList

/-- **A circuit as a network.** The wiring does not depend on `p`, and each input of the network is a different bit of
`(σ, t)`. -/
theorem exists_network {B T P : Type} [Fintype B] [Fintype T] [Fintype P] [Nonempty T] {S : ℕ}
    {A : (B → F2) × (T → F2) × (P → F2) → F2} (circuit : HasCirc A S) :
    ∃ (X : Type) (_ : Fintype X) (N : Network X) (name : X → B ⊕ T), #N.gates ≤ S + 1 ∧ Set.InjOn name N.inputs ∧
      ∀ p, ∃ Q : N.Program, ∀ σ t, Q.value (Sum.elim σ t ∘ name) N.output = A (σ, t, p) := by
  obtain ⟨s, hs, wires, circuit, output⟩ := circuit
  let number := Fintype.equivFin (B ⊕ T)
  obtain ⟨name, named⟩ : ∃ name : ℕ → B ⊕ T, ∀ u : Fin _, name u = number.symm u :=
    ⟨fun u => if h : u < _ then number.symm ⟨u, h⟩ else .inr (Classical.arbitrary T), fun u => dite_eq_left u.2⟩
  have some := number (.inr (Classical.arbitrary T))
  obtain ⟨n, gates, wire, list, few, inputs, found⟩ :=
    exists_wireList (fun (p : P → F2) (x : (B → F2) × (T → F2)) => (x.1, x.2, p)) (q := Fintype.card (B ⊕ T))
      (fun u x => Sum.elim x.1 x.2 (name u)) (by
        rintro f (⟨⟨i, _⟩ | ⟨i, _⟩ | ⟨i, _⟩, rfl⟩ | ⟨b, rfl⟩)
        · exact ⟨_, (number (.inl i)).2, fun _ b => b, fun _ _ => by simp only [named, Equiv.symm_apply_apply]; rfl⟩
        · exact ⟨_, (number (.inr i)).2, fun _ b => b, fun _ _ => by simp only [named, Equiv.symm_apply_apply]; rfl⟩
        · exact ⟨_, some.2, fun p _ => p i, fun _ _ => rfl⟩
        · exact ⟨_, some.2, fun _ _ => b, fun _ _ => rfl⟩) circuit
  -- One more gate makes the output a wire of the list.
  obtain ⟨u, hu, φ, hφ⟩ := found A (output ())
  obtain ⟨wire', list', old, new⟩ := list.add_gate hu hu fun p b _ => φ p b
  obtain ⟨X, _, N, size, early, computes⟩ := list'.exists_network (out := n + 2) (by omega)
  have := card_insert_le (n + 2) gates
  refine ⟨X, inferInstance, N, name ∘ N.time, by omega, fun a ha b hb h => ?_, fun p => ?_⟩
  · exact N.time_injective <| congrArg Fin.val <| number.symm.injective <|
      (named ⟨_, early a ha⟩).symm.trans (h.trans (named ⟨_, early b hb⟩))
  · obtain ⟨Q, hQ⟩ := computes p
    refine ⟨Q, fun σ t => (hQ (σ, t) _ fun v hv => ?_).trans ((new _ _).trans (hφ p (σ, t)).symm)⟩
    rw [old _ ((early v hv).trans_le list.le), inputs _ (early v hv)]
    rfl

end ConcreteGap
