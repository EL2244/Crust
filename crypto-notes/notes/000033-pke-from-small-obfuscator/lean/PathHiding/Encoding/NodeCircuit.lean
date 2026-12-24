import PathHiding.CodeLengths
import PathHiding.Encoding.NodeProgram

/-!
# The program of a node is small

It runs in time polynomial in the plan, so it has a circuit of small size that is written in small time.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography Garbling

namespace Plan

@[small_rule] theorem few_layers (T : Plan) : 2 ^ T.layerBits ≤ 2 * (T.d + 1) := by
  rcases Nat.eq_zero_or_pos T.d with zero | pos
  · simp [layerBits, zero]
  · have := Nat.log2_self_le pos.ne'
    rw [layerBits, pow_succ]
    omega

@[small_rule] theorem layerBits_le (T : Plan) : T.layerBits ≤ T.d + 1 := Nat.succ_le_succ T.d.log2_le_self

theorem num_layer (T : Plan) {i : ℕ} (le : i ≤ T.d) : num (bin T.layerBits i) = i := num_bin (le.trans_lt Nat.lt_log2_self)

theorem layer_ne (T : Plan) {i j : ℕ} (lt : i < j) (le : j ≤ T.d) : bin T.layerBits i ≠ bin _ j := fun eq =>
  lt.ne (by rw [← T.num_layer (lt.le.trans le), eq, T.num_layer le])

section
variable {α : Type} {e : α → Tree} {T : α → Plan} (h : PTime e T)
include h

@[ptime] theorem pbound_layers : PBound e fun a => 2 ^ (T a).layerBits :=
  ((PBound.const 2).mul (ptime_d h).succ.pbound).of_le fun a => (T a).few_layers

@[ptime] theorem ptime_slotCircuit : PTime e fun a => (T a).slotCircuit := exists_slotCircuit.choose_spec.1.pull T h

attribute [local irreducible] expand prf share labels slotCircuit

@[ptime] theorem ptime_labels {key : ∀ a, Str (T a).N} {g : ∀ a, (T a).Address} (hk : PTime e key) (hg : PTime e g) :
    PTime e fun a => (T a).labels (key a) (g a) := by
  unfold labels
  ptime

@[ptime] theorem ptime_lock {labels : ∀ a, (T a).Labels} {M : ∀ a, (T a).Messages} (hl : PTime e labels)
    (hM : PTime e M) : PTime e fun a => (T a).lock (labels a) (M a) := by
  unfold lock
  ptime

theorem ptime_shares {child : ∀ a, (T a).Node} {key key' : ∀ a, Str (T a).N} {j : ∀ a, (T a).Gate} (hc : PTime e child)
    (hk : PTime e key) (hk' : PTime e key') (hj : PTime e j) :
    PTime e fun a => (T a).shares ((T a).garbling (child a) (key a)) (key' a) (j a) := by
  have recipe : PTime e fun a => bits ((T a).garbling (child a) (key a) (j a)) := by unfold garbling; ptime
  show PTime e fun a ξ v => share (T a).G (T a).slotCircuit (bits ((T a).garbling (child a) (key a) (j a)))
    (prf (T a).G (Str (T a).N) (key' a) (j a)) ξ v
  ptime

@[ptime] theorem ptime_realMessages {i : ∀ a, (T a).Layer} {x : ∀ a, Str (T a).P.stateLength}
    {keys : ∀ a, F2 → (T a).ChildKeys} {g : ∀ a, (T a).Address} (hi : PTime e i) (hx : PTime e x) (hk : PTime e keys)
    (hg : PTime e g) : PTime e fun a => (T a).realMessages (i a) (x a) (keys a) (g a) := by
  have join (L : ∀ a, F2 → (T a).Labels) (S : ∀ a, F2 → (T a).Shares) (hL : PTime e L) (hS : PTime e S) :
      PTime e fun a ξ v b => (L a b ξ v, if left (g a) = i a then S a b ξ v else 0) := by ptime
  refine join (fun a b => (T a).labels (keys a b).1.1 (g a)) (fun a b => (T a).shares ((T a).garbling
    (bin _ (num (i a) + 1), (T a).P.next.run (Sum.elim (x a) fun _ => b), (keys a b).1) (keys a b).2.1) (keys a b).2.2
      (right (g a))) ?_ ?_ <;> ptime [ptime_shares]

@[ptime] theorem ptime_nodeProgram {node : ∀ a, (T a).Node} {g : ∀ a, (T a).Address} (hn : PTime e node)
    (hg : PTime e g) : PTime e fun a => (T a).nodeProgram (node a) (g a) := by
  unfold nodeProgram ProgramCircuits.program
  ptime

end

theorem exists_nodeCircuit : ∃ C : ∀ T : Plan, Netlist (Idx T.Node ⊕ Fin T.l) (Idx T.Entry), PTime enc C ∧
    ∀ T node x, (C T).run (Sum.elim (bits node) x) = bits (T.nodeProgram node (resize _ _ x)) := by
  have : PTime (enc : Plan → Tree) fun T => T := .self
  obtain ⟨C, hC, run⟩ := exists_netlist (e := enc) (fun (T : Plan) (v : Idx T.Node ⊕ Fin T.l → F2) =>
    bits (T.nodeProgram ((bitsEquiv _).symm fun i => v (.inl i)) (resize _ _ fun i => v (.inr i))))
    (by ptime) (by ptime) (by ptime)
  exact ⟨C, hC, fun T node x => by simp only [run, Sum.elim_inl, Sum.elim_inr, ofBits_bits]⟩

def nodeCircuit (T : Plan) : Netlist (Idx T.Node ⊕ Fin T.l) (Idx T.Entry) := exists_nodeCircuit.choose T

@[ptime] theorem ptime_nodeCircuit {α : Type} {e : α → Tree} {T : α → Plan} (h : PTime e T) :
    PTime e fun a => (T a).nodeCircuit := exists_nodeCircuit.choose_spec.1.pull T h

/-- The code of a plan is polynomial in its size. -/
theorem psize : PSize (fun T : Plan => enc T.size) fun T => T := by
  show PSize _ fun T : Plan => (T.d, T.m, T.N, T.l, T.P, T.G)
  refine .pair (pbound_of_le ?_).size_enc_nat <| .pair (pbound_of_le ?_).size_enc_nat <|
    .pair (pbound_of_le ?_).size_enc_nat <| .pair (pbound_of_le ?_).size_enc_nat <|
      .pair (ProgramCircuits.psize (pbound_of_le ?_)) (psize_generator (pbound_of_le ?_) (pbound_of_le ?_)) <;>
    exact fun T => by simp only [size, ProgramCircuits.size]; omega

@[small_rule] theorem small_slotCircuit : ∃ k, ∀ T : Plan, AtMost T.size k T.slotCircuit.1 :=
  exists_atMost (PTime.pbound (PTree.fst (ptime_slotCircuit .self))) psize

attribute [small_rule] isProj_left isProj_right

@[small_rule] theorem short_slot : ∃ k, ∀ T : Plan, AtMost T.size k (len T.Slot) := by small
@[small_rule] theorem short_recipe : ∃ k, ∀ T : Plan, AtMost T.size k (len T.Recipe) := by small
@[small_rule] theorem few_names : ∃ k, ∀ T : Plan, AtMost T.size k (nameCount T.slotCircuit) := by small
@[small_rule] theorem short_payload : ∃ k, ∀ T : Plan, AtMost T.size k (len T.Payload) := by small

@[small_rule] theorem small_labels : ∃ k, ∀ T : Plan, Small T.size k fun p : Str T.N × T.Address => T.labels p.1 p.2 := by small

theorem small_nodeCircuit : ∃ k, ∀ T : Plan, AtMost T.size k (len T.Node + T.nodeCircuit.1 + len T.Entry) := by
  have gates : ∃ k, ∀ T : Plan, AtMost T.size k T.nodeCircuit.1 :=
    exists_atMost (PTime.pbound (PTree.fst (ptime_nodeCircuit .self))) psize
  small

end Plan
end PathHiding
