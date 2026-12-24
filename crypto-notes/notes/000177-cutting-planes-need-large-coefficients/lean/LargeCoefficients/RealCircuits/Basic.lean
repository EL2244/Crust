import LargeCoefficients.Definitions
import LargeCoefficients.Circuit
import LargeCoefficients.Background.Derivations
import Shared.Complexity.Boolean.Basic
/-!
# Which circuits are monotone real circuits

Circuits of sums, minima and maxima on binary numbers are, and so are monotone Boolean circuits. A monotone real
circuit computes only monotone functions.
-/
noncomputable section
namespace LargeCoefficients
open ProofSystems Complexity
variable {ι : Type} {f : (ι → Bool) → Bool} {wires : List (Wire ι)}

theorem MonotoneRealCircuit.monotone (h : MonotoneRealCircuit f wires) : Monotone f := fun x x' le => by
  have := h.1.forall_mem (P := fun g => g x ≤ g x') (fun _ _ gate args => by
    cases gate with
    | input i => have := Bool.le_iff_imp.1 (le i); dsimp only; split_ifs <;> simp_all
    | apply f g mono => exact mono (Prod.mk_le_mk.2 ⟨args f (by simp), args g (by simp)⟩)) _ h.2
  revert this
  cases f x <;> cases f x' <;> simp

/-- The comparison with a constant is one more gate. -/
theorem MinMaxPlusCircuit.monotoneReal (h : MinMaxPlusCircuit f wires) :
    MonotoneRealCircuit f ((fun x => if f x then 1 else 0) :: wires) := by
  obtain ⟨valid, g, mem, T, computes⟩ := h
  refine ⟨.cons (premises := [g, g]) (valid.mono fun _ _ gate => ?_) ?_ (by simp [mem]), .head _⟩
  · obtain i | ⟨f, g, rfl | rfl | rfl⟩ := gate
    exacts [.input i, .apply f g (monotone_fst.add monotone_snd), .apply f g (monotone_fst.min monotone_snd),
      .apply f g (monotone_fst.max monotone_snd)]
  · simp only [computes]
    exact .apply (φ := fun a _ => if T ≤ a then 1 else 0) g g fun _ _ ⟨le, _⟩ => by grind [Function.uncurry]

/-- A number is assembled from its bits by doubling and adding. -/
theorem derivable_ofBits {K : ℕ} (bit : Fin (K + 1) → ι) (given) : DerivableAtCost (RealGate {(· + ·), min, max})
    (fun _ => 1) given (fun x => (Nat.ofBits fun i => x (bit i) : ℕ)) (3 * (K + 1)) := by
  have input {given} (i : ι) :
      DerivableAtCost (RealGate {(· + ·), min, max}) (fun _ => 1) given (fun x => (x i).toNat) 1 := by
    simp only [show ∀ b : Bool, (b.toNat : ℝ) = if b then 1 else 0 by simp]
    exact .infer₀ (.input i)
  have add (f g : Wire ι) := RealGate.apply (B := {(· + ·), min, max}) f g (.inl rfl)
  induction K with
  | zero => simpa [Nat.ofBits_succ] using (input (bit 0)).mono (by omega : 1 ≤ 3)
  | succ K ih =>
    simp only [Nat.ofBits_succ (n := K + 1), Function.comp_def, two_mul, Nat.cast_add]
    exact (DerivableAtCost.infer₂ (add _ _) ((ih fun i => bit i.succ).cut (.infer (add _ _) (by simp)))
      (input (bit 0))).mono (by omega)

/-- A circuit on numbers of `b + 1` bits, as a real circuit on the bits. -/
theorem NumberCircuit.exists_wires {Γ : Type} [Fintype ι] [Fintype Γ] (C : NumberCircuit ι Γ) (b : ℕ) :
    ∃ wires : List (Wire (ι × Fin (b + 1))), Derivation (RealGate {(· + ·), min, max}) wires ∧
      (fun x => (C.value (fun e => Nat.ofBits fun i => x (e, i)) C.out : ℝ)) ∈ wires ∧
      wires.length ≤ Fintype.card ι * (3 * (b + 1)) + Fintype.card Γ := by
  let wire (g) : Wire (ι × Fin (b + 1)) := fun x => C.value (fun e => Nat.ofBits fun i => x (e, i)) g
  refine (exists_derivation_of_rank C.rank (Sum.elim (fun _ => 3 * (b + 1)) fun _ => 1) wire ?_).imp
    fun wires ⟨valid, has, length⟩ => ⟨valid, has C.out, by simpa using length⟩
  rintro (e | g) given earlier
  · simpa only [wire, value_input, Sum.elim_inl] using derivable_ofBits (fun i => (e, i)) given
  · have gate : wire (.inr g) = fun x => (C.op g).apply (wire (C.arg g false) x) (wire (C.arg g true) x) := by
      simp only [wire, value_gate]
      cases C.op g <;> simp [Op.apply]
    rw [gate]
    exact .infer (.apply _ _ (by cases C.op g <;> simp [Op.apply])) (by simp [earlier _ (C.acyclic g _)])

/-- AND is a minimum, and OR is a maximum. -/
theorem realGate_of_monotone {gate : Gate} (h : GateSet.monotone gate) (arg : Fin gate.arity → (ι → Bool) → Bool) :
    ∃ a b, RealGate nondecreasing [fun x => if arg a x then 1 else 0, fun x => if arg b x then 1 else 0]
      fun x => if gate.fn (arg · x) then 1 else 0 := by
  have apply {f g h : Wire ι} (φ) (mono : φ ∈ nondecreasing) (eq : ∀ x, φ (f x) (g x) = h x) :
    RealGate nondecreasing [f, g] h := funext eq ▸ .apply f g mono
  obtain rfl | rfl := h
  · refine ⟨(0 : Fin 2), (1 : Fin 2), apply min (monotone_fst.min monotone_snd) fun x => ?_⟩
    simp only [Gate.and, Fin.forall_fin_two]
    split_ifs <;> simp_all
  · refine ⟨(0 : Fin 2), (1 : Fin 2), apply max (monotone_fst.max monotone_snd) fun x => ?_⟩
    simp only [Gate.or, Fin.exists_fin_two]
    split_ifs <;> simp_all

/-- A circuit of AND and OR gates is a monotone real circuit whose wires take two values. -/
theorem exists_wires_of_inSize [Fintype ι] [Nonempty ι] {s : ℕ} (h : InSize .monotone f s) : ∃ wires,
    MonotoneRealCircuit f wires ∧ (∀ g ∈ wires, (Set.range g).ncard ≤ 2) ∧ wires.length ≤ Fintype.card ι + 2 + s := by
  obtain ⟨C, basis, size, computes⟩ := h
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let source : ι ⊕ Bool ⊕ Fin C.size → Source ι C.size := Sum.elim .input (Sum.elim .const .gate)
  let wire (u : Source ι C.size) : Wire ι := fun x => if C.wire x u then 1 else 0
  have two (u) : (Set.range (wire u)).ncard ≤ 2 := (Set.ncard_le_ncard (t := {1, 0})
    (Set.range_subset_iff.2 fun x => by simp only [wire]; split <;> simp)).trans_eq (Set.ncard_pair one_ne_zero)
  -- First the inputs, then the two constants, then the gates in their order.
  obtain ⟨wires, valid, has, length⟩ := exists_derivation_of_rank
    (R := Restricted (RealGate nondecreasing) fun g => (Set.range g).ncard ≤ 2)
    (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun j => j.val + 2)) (fun _ => 1) (fun a => wire (source a)) <| by
      rintro (i | b | j) given earlier
      · exact .infer₀ ⟨.input i, two _⟩
      · have constant : (fun _ _ => if b then 1 else 0) ∈ nondecreasing := monotone_const
        exact .infer ⟨.apply (wire (.input i₀)) (wire (.input i₀)) constant, two _⟩
          (by simpa [source] using earlier (.inl i₀) one_pos)
      · have args (a) : wire (C.arg j a) ∈ given := match h : C.arg j a with
          | .input i => earlier (.inl i) (by simp)
          | .const b => earlier (.inr (.inl b)) (by simp)
          | .gate j' => earlier (.inr (.inr j')) (by simpa using C.acyclic j a j' h)
        obtain ⟨a, b, gate⟩ := realGate_of_monotone (basis j) fun a x => C.wire x (C.arg j a)
        simp only [← C.value_eq] at gate
        exact .infer ⟨gate, two _⟩ (by simpa using ⟨args a, args b⟩)
  obtain ⟨valid, values⟩ := of_restricted valid
  refine ⟨wires, ⟨valid, ?_⟩, values, length.trans (by simp; omega)⟩
  simp only [← fun x => congrFun₂ computes x (), C.eval_eq]
  obtain i | b | j := C.out ()
  exacts [has (.inl i), has (.inr (.inl b)), has (.inr (.inr j))]

end LargeCoefficients
