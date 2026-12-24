import TwoWeak.Programs.Loops
import Shared.Quantum.Circuits.Phases

/-!
# Functions that can be computed in superposition

A function `f` is *computed* if the unitary |x, y⟩ ↦ |x, y + f x⟩ runs in polynomial time. These unitaries multiply as the
functions add, so a function is computed as soon as each of its output bits is. The gates NOT, CNOT and Toffoli compute the
constant 1, an input bit, and the AND of two bits.
-/

noncomputable section
namespace TwoWeak.Programs
open Complexity Function Matrix Shared.Quantum

/-! ## Oracles on basis states -/

section Oracles
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- An operator that takes `v` to `v'` does so on any qubits, and leaves the others as they were. -/
theorem onWires_ket (w : κ ↪ ι) {V : Op (κ → Bool)} {v v' : κ → Bool} {y y' : ι → Bool} (moves : V *ᵥ ket v = ket v')
    (inside : ∀ k, y (w k) = v k ∧ y' (w k) = v' k) (outside : ∀ i, (∀ k, w k ≠ i) → y' i = y i) :
    onWires w V *ᵥ ket y = ket y' := by
  obtain rfl : y' = overwrite w v' y :=
    (eq_overwrite_iff ..).2 ⟨fun i hi => outside i fun k eq => hi ⟨k, eq⟩, funext fun k => (inside k).2⟩
  obtain rfl : y ∘ w = v := funext fun k => (inside k).1
  rw [mulVec_ket] at moves ⊢
  ext z
  by_cases agree : ∀ i, i ∉ Set.range w → z i = y i
  · rw [onWires_of_agree w V agree, congrFun moves (z ∘ w)]
    exact ket_apply_congr ((eq_overwrite_iff ..).trans (and_iff_right agree)).symm
  · rw [onWires_of_not_agree w V agree, ket_apply, ite_eq_right fun eq => agree ((eq_overwrite_iff ..).1 eq).1]

theorem ext_ket_sumElim {U V : Op (ι ⊕ κ → Bool)} (same : ∀ x v, U *ᵥ ket (Sum.elim x v) = V *ᵥ ket (Sum.elim x v)) : U = V :=
  ext_ket fun z => Sum.elim_comp_inl_inr z ▸ same _ _

theorem xorOracle_zero : xorOracle (0 : (ι → Bool) → κ → Bool) = 1 :=
  ext_ket_sumElim fun x v => by simp [-mulVec_ket, xorOracle_mulVec_ket, Bool.zero_eq_false]

theorem xorOracle_add (f g : (ι → Bool) → κ → Bool) : xorOracle (f + g) = xorOracle f * xorOracle g :=
  ext_ket_sumElim fun x v => by simp [-mulVec_ket, ← mulVec_mulVec, xorOracle_mulVec_ket, Bool.add_eq_xor, Bool.xor_comm (f x _)]

theorem conjTranspose_xorOracle (f : (ι → Bool) → κ → Bool) : (xorOracle f)ᴴ = xorOracle f :=
  conjTranspose_basisMap_of_involutive fun z => by ext (_ | _) <;> simp

/-- An oracle on some of the qubits changes only those of its output. -/
theorem onWires_xorOracle_ket (w : ι ⊕ κ ↪ μ) (f : (ι → Bool) → κ → Bool) {y y' : μ → Bool}
    (written : ∀ k, y' (w (.inr k)) = xor (y (w (.inr k))) (f (fun i => y (w (.inl i))) k))
    (kept : ∀ o, (∀ k, w (.inr k) ≠ o) → y' o = y o) : onWires w (xorOracle f) *ᵥ ket y = ket y' := by
  refine onWires_ket w (xorOracle_mulVec_ket f (fun i => y (w (.inl i))) fun k => y (w (.inr k))) ?_
    fun o h => kept o fun _ => h _
  rintro (i | k)
  exacts [⟨rfl, kept _ fun k eq => Sum.inr_ne_inl (w.injective eq)⟩, ⟨rfl, written k⟩]

end Oracles

/-! ## Sums of functions -/

variable {α Name : Type} [Coded Name] {e : α → Tree} {E : α → Env Name} {X : α → Type} [∀ a, Coded (X a)]
  {ι : α → Type} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] [∀ a, Coded (ι a)]
  {κ : α → Type} [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] [∀ a, Coded (κ a)]
  {μ : α → Type} [∀ a, Fintype (μ a)] [∀ a, DecidableEq (μ a)] [∀ a, Coded (μ a)]

/-- The unitary |x, y⟩ ↦ |x, y + f x⟩ runs in polynomial time. -/
def Computes (e : α → Tree) (E : α → Env Name) (f : ∀ a, (ι a → Bool) → κ a → Bool) : Prop := Runs e E fun a => xorOracle (f a)

namespace Computes
variable {f f' : ∀ a, (ι a → Bool) → κ a → Bool}

theorem inputs (h : Computes e E f) : Listed e ι := h.listed.of_sum_left

theorem outputs (h : Computes e E f) : Listed e κ := h.listed.of_sum_right

protected theorem congr (h : Computes e E f) (eq : ∀ a x, f' a x = f a x) : Computes e E f' :=
  Runs.congr h fun a => congrArg xorOracle (funext (eq a))

protected theorem pull {α' : Type} {e' : α' → Tree} (h : Computes e E f) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Computes e' (fun a => E (φ a)) fun a => f (φ a) := Runs.pull h φ hφ

protected theorem ite {c : α → Prop} [∀ a, Decidable (c a)] (hc : PDec e c) (h : Computes e E f) (h' : Computes e E f') :
    Computes e E fun a x k => if c a then f a x k else f' a x k := (Runs.ite hc h h').congr fun a => by split_ifs <;> simp [*]

protected theorem zero (hι : Listed e ι) (hκ : Listed e κ) : Computes e E fun a (_ : ι a → Bool) (_ : κ a) => false :=
  (Runs.one (hι.sum hκ)).congr fun _ => xorOracle_zero

protected theorem add (h : Computes e E f) (h' : Computes e E f') : Computes e E fun a x k => xor (f a x k) (f' a x k) :=
  (Runs.mul h h').congr fun a => xorOracle_add (f a) (f' a)

protected theorem listSum {f : ∀ a, X a → (ι a → Bool) → κ a → Bool} {l : ∀ a, List (X a)}
    (h : Computes (ext e X) (fun p => E p.1) fun p => f p.1 p.2) (hl : PTime e l) (hι : Listed e ι) (hκ : Listed e κ) :
    Computes e E fun a => ((l a).map (f a)).sum :=
  have product : Runs e E fun a => ((l a).map fun x => xorOracle (f a x)).prod := .listProd h hl (hι.sum hκ)
  product.congr fun a => by
    dsimp only
    induction l a <;> simp [xorOracle_zero, xorOracle_add, *]

/-! ## Assembling the output -/

/-- The output is written on some wires, with zeros on the others. -/
theorem pad (h : Computes e E f) (u : ∀ a, κ a ↪ μ a) (hu : PTime (ext e κ) fun p => u p.1 p.2) (hμ : Listed e μ) :
    Computes e E fun a x => overwrite (u a) (f a x) fun _ => false := by
  refine (Runs.onWires h (fun a => (Embedding.refl _).sumMap (u a)) (ptime_of_sum (fun a => (Embedding.refl _).sumMap (u a))
    PTime.var.inl hu.inr) (h.inputs.sum hμ)).congr fun a => ?_
  refine ext_ket_sumElim fun x v => (xorOracle_mulVec_ket ..).trans (onWires_xorOracle_ket _ _ (fun k => ?_) ?_).symm
  · exact congrArg (xor _) (overwrite_apply (u a) ..)
  · rintro (i | o) unused
    · rfl
    · simp [overwrite_of_notMem (u a) _ _ (i := o) fun ⟨k, eq⟩ => unused k (congrArg Sum.inr eq)]

theorem pair {g : ∀ a, (ι a → Bool) → μ a → Bool} (hf : Computes e E f) (hg : Computes e E g) :
    Computes e E fun a x => Sum.elim (f a x) (g a x) :=
  have both := hf.outputs.sum hg.outputs
  ((hf.pad (fun _ => .inl) PTime.var.inl both).add (hg.pad (fun _ => .inr) PTime.var.inr both)).congr fun a x => by
    ext (_ | _) <;> simp [overwrite_inl, overwrite_inr]

/-- A function is computed bit by bit. -/
theorem of_bits (h : Computes (ext e κ) (fun p => E p.1) fun p x (_ : Unit) => f p.1 x p.2) (hι : Listed e ι) (hκ : Listed e κ) :
    Computes e E f := by
  let wire a (k : κ a) : Unit ↪ κ a := ⟨fun _ => k, fun _ _ _ => rfl⟩
  have single a (k : κ a) (b : Bool) : overwrite (wire a k) (fun _ => b) (fun _ => false) = Pi.single k b :=
    overwrite_update (wire a k) (fun _ => false) () b
  refine (Computes.listSum (f := fun a k x => Pi.single k (f a x k))
    ((h.pad (fun p => wire p.1 p.2) PTime.var.weaken (by ptime)).congr fun p x => (single ..).symm) (.allOf hκ) hι hκ).congr
    fun a x => ?_
  rw [allOf_eq, sum_map_sorted, Finset.sum_apply, Finset.univ_sum_single]

/-! ## The three reversible gates -/

theorem notGate (hι : Listed e ι) : Computes e E fun a (_ : ι a → Bool) (_ : Unit) => true := by
  refine ((Runs.gate (.const 0)).onWires (κ := fun a => ι a ⊕ Unit) (fun _ => wire₁ (.inr ())) (PTime.const ()).inr
    (by ptime)).congr fun a => .trans (congrArg basisMap ?_) (onWires_not _).symm
  ext y (_ | _) <;> simp

theorem cnotGate {i : ∀ a, ι a} (hi : PTime e i) (hι : Listed e ι) : Computes e E fun a x (_ : Unit) => x (i a) := by
  refine ((Runs.gate (.const 1)).onWires (κ := fun a => ι a ⊕ Unit) (fun a => wire₂ (.inl (i a)) (.inr ()) Sum.inl_ne_inr)
    (PTime.vecCons hi.inl (.vecCons (PTime.const ()).inr .vecEmpty)).unlam (by ptime)).congr
    fun a => .trans (congrArg basisMap ?_) (onWires_cnot _).symm
  ext y (_ | _) <;> simp

theorem toffoliGate : Computes e E fun _ (x : Unit ⊕ Unit → Bool) (_ : Unit) => x (.inl ()) && x (.inr ()) := by
  let wires : Fin 3 ↪ (Unit ⊕ Unit) ⊕ Unit := wire₃ (.inl (.inl ())) (.inl (.inr ())) (.inr ()) (by simp) (by simp) (by simp)
  refine ((Runs.gate (.const (2 : ℕ))).onWires (κ := fun _ => (Unit ⊕ Unit) ⊕ Unit) (fun _ => wires) (.of_finite wires)
    (.const _)).congr fun a => .trans (congrArg basisMap ?_) (onWires_toffoli _).symm
  ext y (_ | _) <;> simp [wires]

/-- Copying input bits. -/
theorem select (w : ∀ a, κ a → ι a) (hw : PTime (ext e κ) fun p => w p.1 p.2) (hι : Listed e ι) (hκ : Listed e κ) :
    Computes e E fun a x k => x (w a k) := of_bits (cnotGate hw (by ptime)) hι hκ

protected theorem id (hι : Listed e ι) : Computes e E fun a (x : ι a → Bool) => x := select (fun _ i => i) .var hι hι

protected theorem const {v : ∀ a, κ a → Bool} (hv : PTime e v) (hι : Listed e ι) : Computes e E fun a (_ : ι a → Bool) => v a :=
  of_bits ((Computes.ite (.eq hv.unlam (.const true)) (notGate (by ptime)) (.zero (by ptime) (.const _))).congr (by simp))
    hι hv.listed

end Computes

end TwoWeak.Programs
