import HypercubeSlicing.Parity
import Shared.Complexity.Boolean.Basic

/-!
# From Corollary 4.1 to gates and wires

A circuit of depth two has the form that the corollary asks for. A gate that depends on an input bit has a wire from it,
so each of the `n` bits is wired to `Ω(n / log n)` gates.
-/

namespace HypercubeSlicing

open Finset Cube Complexity

variable {ι : Type} (C : Circuit ι Unit)

/-- The function that the gate `g` computes if it is in the first layer. Wires from other gates, if any, are read as 0. -/
def firstLayer (g : Fin C.size) (x : Vertex ι) : Bool := (C.gate g).fn fun a => (C.arg g a).value x fun _ => false

/-- The output, as a function of the input bits and of the values of the first layer. -/
def topLayer (y : Vertex (ι ⊕ Fin C.size)) : Bool :=
  (C.out ()).value (y ∘ .inl) fun j => (C.gate j).fn fun a => (C.arg j a).value (y ∘ .inl) (y ∘ .inr)

variable {C}

/-- The two layers compute the output, since in depth two a gate that is read by a gate reads no gate itself. -/
theorem topLayer_firstLayer (depth : C.DepthAtMost 2) (x : Vertex ι) :
    topLayer C (Sum.elim x fun g => firstLayer C g x) = C.eval x () := by
  obtain ⟨level, below⟩ := depth
  have read {v : Fin C.size → Bool} (w : Source ι C.size) (h : ∀ g, w = .gate g → v g = C.value x g) :
      w.value x v = C.wire x w := by
    cases w
    exacts [rfl, rfl, h _ rfl]
  rw [C.eval_eq]
  refine read _ fun j _ => ?_
  rw [C.value_eq]
  refine congrArg _ (funext fun a => read _ fun g j_reads_g => ?_)
  rw [C.value_eq]
  refine congrArg (C.gate g).fn (funext fun b => read _ fun h g_reads_h => ?_)
  have := below j a g j_reads_g
  have := below g b h g_reads_h
  omega

theorem exists_wire_of_dependsOnBit {g : Fin C.size} {i : ι} (h : DependsOnBit (firstLayer C g) i) :
    ∃ a, C.arg g a = .input i := by
  by_contra! unwired
  refine h fun x y agree => congrArg (C.gate g).fn (funext fun a => ?_)
  cases source : C.arg g a with
  | input k => exact agree k fun same => unwired a (by rw [source, same])
  | _ => rfl

variable [Fintype ι]

open Classical in
theorem card_dependsOnBit_le_arity (g : Fin C.size) : #{i | DependsOnBit (firstLayer C g) i} ≤ (C.gate g).arity := by
  choose wire source using fun i : {i // DependsOnBit (firstLayer C g) i} => exists_wire_of_dependsOnBit i.2
  rw [← Fintype.card_subtype]
  refine (Fintype.card_le_of_injective wire fun i j same => ?_).trans_eq (Fintype.card_fin _)
  exact Subtype.ext (Source.input.inj (s := C.size) (by rw [← source, same, source]))

variable [DecidableEq ι]

theorem isThreshold_firstLayer (threshold : C.Over fun gate => IsThreshold gate.fn) (g : Fin C.size) :
    IsThreshold (firstLayer C g) :=
  (threshold g).subst _ fun a =>
    match C.arg g a with
    | .input i => .inl ⟨i, fun _ => rfl⟩
    | .const b => .inr ⟨b, fun _ => rfl⟩
    | .gate _ => .inr ⟨false, fun _ => rfl⟩

theorem isThreshold_topLayer (threshold : C.Over fun gate => IsThreshold gate.fn) : IsThreshold (topLayer C) := by
  unfold topLayer
  cases C.out () with
  | input i => exact isThreshold_apply (Sum.inl i)
  | const b => exact isThreshold_const b
  | gate j =>
    exact (threshold j).subst _ fun a =>
      match C.arg j a with
      | .input i => .inl ⟨.inl i, fun _ => rfl⟩
      | .const b => .inr ⟨b, fun _ => rfl⟩
      | .gate g => .inl ⟨.inr g, fun _ => rfl⟩

open Classical in
/-- Every input bit is wired to many gates. -/
theorem every_bit_is_wired_to_many_gates {n : ℕ} {C : Circuit (Fin n) Unit} (hn : 4 ≤ n) (hC : IsDepthTwoParityCircuit C)
    (i : Fin n) : (n - 1 : ℝ) / (98 * ⌈Real.logb 2 n⌉₊) ≤ #{g | ∃ a, C.arg g a = .input i} :=
  (every_bit_feeds_many_gates n C.size (firstLayer C) (topLayer C) false hn (isThreshold_firstLayer hC.threshold)
    (isThreshold_topLayer hC.threshold) (fun x => by rw [topLayer_firstLayer hC.depth, hC.correct, Bool.false_xor]) i).trans
    (Nat.cast_le.2 (card_le_card (monotone_filter_right _ fun _ _ => exists_wire_of_dependsOnBit)))

/-- **The bounds on gates and wires.** For the wires, count the pairs of a bit and a gate that depends on it in two ways. -/
theorem parity_needs_many_gates_and_wires : ParityNeedsManyGatesAndWires := by
  classical
  intro n C hn ⟨threshold, depth, correct⟩
  have many := every_bit_feeds_many_gates n C.size (firstLayer C) (topLayer C) false hn
    (isThreshold_firstLayer threshold) (isThreshold_topLayer threshold)
    fun x => by rw [topLayer_firstLayer depth, correct, Bool.false_xor]
  refine ⟨(many ⟨0, by omega⟩).trans (Nat.cast_le.2 ((card_le_univ _).trans_eq (Fintype.card_fin _))), ?_⟩
  have wires : ∑ i, #{g | DependsOnBit (firstLayer C g) i} ≤ C.wires :=
    calc _ = ∑ g, #{i | DependsOnBit (firstLayer C g) i} := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
      _ ≤ ∑ g, (C.gate g).arity := sum_le_sum fun g _ => card_dependsOnBit_le_arity g
      _ = C.wires := C.wires_eq_sum.symm
  calc _ = ∑ _i : Fin n, (n - 1 : ℝ) / (98 * ⌈Real.logb 2 n⌉₊) := by simp [mul_div_assoc]
    _ ≤ ∑ i, (#{g | DependsOnBit (firstLayer C g) i} : ℝ) := sum_le_sum fun i _ => many i
    _ ≤ C.wires := mod_cast wires

end HypercubeSlicing
