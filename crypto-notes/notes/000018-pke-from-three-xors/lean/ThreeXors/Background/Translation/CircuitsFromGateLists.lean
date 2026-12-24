import Foundations.Bridge.Written
import Foundations.PolyTime.Bits.Padding
import Foundations.PolyTime.Bridge.Regime
import Foundations.Machines
import Foundations.Extra

/-! # Circuits of polynomial size count as written

The library's notion of an obfuscator for short inputs asks that its circuits be written by an efficient algorithm
(`WrittenCircuits`). When efficient means of polynomial size, the writer can have the circuit built in, so a bound on
the size is enough (`writtenCircuits_polySize`). The only work is to pad the circuit and move its outputs to the last
gates (`circuitOf`). -/

open scoped Classical

noncomputable section

namespace Pke.Sanity

open Filter Fin Crypto Unif
open Notions hiding Bits Circuit Family
open scoped Crypto.PolyBd

/-! ## Codes of circuits -/

/-- The code of a gate has four bits for its truth table and W bits for each of its two wires. -/
theorem length_circuit_code {n s : ℕ} (W : ℕ) (C : Notions.Circuit (Fin n) s) :
    (C.code W).length = s * (4 + 2 * W) := by
  induction C with
  | nil => simp [Circuit.code]
  | gate C op a b ih => simp [Circuit.code, Wire.code, ih]; ring

/-! ## From lists of gates to circuits -/

section
variable {ι κ : Type} {n s b : ℕ}

/-- The wire, restricted to `k` gates; any gate outside these becomes zero. -/
def clipWire (k : ℕ) (v : Wire ι s) : Wire ι k :=
  v.elim .inl (Sum.elim (fun c => .inr (.inl c))
    fun g : Fin s => .inr (if h : g < k then .inr ⟨g, h⟩ else .inl 0))

/-- The circuit formed by the first `k` gates of a list. -/
def firstGates (C : Gates ι κ s) : (k : ℕ) → k ≤ s → Notions.Circuit ι k
  | 0, _ => .nil
  | k + 1, h => .gate (firstGates C k (Nat.le_of_succ_le h)) (C.op ⟨k, h⟩) (clipWire k (C.left ⟨k, h⟩))
      (clipWire k (C.right ⟨k, h⟩))

/-- Its gates have the same values as in the list. -/
theorem gates_firstGates (C : Gates ι κ s) (x : ι → F2) (k : ℕ) (h : k ≤ s) :
    (firstGates C k h).gates x = fun g => C.value x (g.castLE h) := by
  induction k with
  | zero => exact funext nofun
  | succ k ih =>
    have read (v) : (clipWire k v).val x (fun g => C.value x (g.castLE (Nat.le_of_succ_le h))) =
        Gates.read x (C.value x) ⟨k, h⟩ v := by
      obtain _ | _ | g := v
      exacts [rfl, rfl, by by_cases lt : g.val < k <;> simp [clipWire, Wire.val, Gates.read, Fin.lt_def, lt]]
    funext g
    rw [firstGates, Notions.Circuit.gates, ih, read, read, ← C.value_eq]
    induction g using Fin.lastCases with
    | last => exact snoc_last ..
    | cast g => exact snoc_castSucc ..

/-- The list padded to `g` gates, with copies of the outputs appended. -/
def outputsLast (C : Gates ι (Fin b) s) (g : ℕ) : Gates ι (Fin b) (g + b) where
  op k := if h : k < s then C.op ⟨k, h⟩ else fun u _ => u
  left k := clipWire _ (if h : k < s then C.left ⟨k, h⟩ else if h : g ≤ k then C.out ⟨k - g, by omega⟩
    else .inr (.inl 0))
  right k := clipWire _ (if h : k < s then C.right ⟨k, h⟩ else .inr (.inl 0))
  out j := .inr (.inr (natAdd g j))

/-- The appended gates carry the outputs. -/
theorem value_outputsLast (C : Gates ι (Fin b) s) {g : ℕ} (le : s ≤ g) (x : ι → F2) (j : Fin b) :
    (outputsLast C g).value x (natAdd g j) = C.run x j := by
  let w (k : Fin (g + b)) : F2 :=
    if h : k < s then C.value x ⟨k, h⟩ else if h : g ≤ k then C.run x ⟨k - g, by omega⟩ else 0
  have read (k : Fin (g + b)) (v : Wire ι s) : Gates.read x w k (clipWire _ v) =
      v.elim x (Sum.elim id fun i : Fin s => if i.val < k then C.value x i else 0) := by
    obtain _ | _ | i := v
    exacts [rfl, rfl, by simp [clipWire, Gates.read, w, Fin.lt_def, -val_fin_lt, show i.val < g + b by omega]]
  rw [Gates.value_unique (w := w) _ _ fun k => ?_]
  · simp [w, show ¬g + j < s by omega]
  simp only [outputsLast, read, w]
  split_ifs with h h'
  · exact C.value_eq x _
  · simp only [show ∀ i : Fin s, i.val < k by omega, Gates.run_apply, ite_true]
  · rfl

/-- The circuit whose last gates carry the outputs of the list. -/
def circuitOf (C : Gates ι (Fin b) s) (g : ℕ) : Notions.Circuit ι (g + b) := firstGates (outputsLast C g) _ le_rfl

/-- The last b gates of the circuit carry the b outputs of the list. -/
theorem gates_circuitOf (C : Gates ι (Fin b) s) {g : ℕ} (le : s ≤ g) (x : ι → F2) (j : Fin b) :
    (circuitOf C g).gates x (natAdd g j) = C.run x j :=
  (congrFun (gates_firstGates ..) _).trans (value_outputsLast C le x j)

end

/-! ## Written circuits -/

variable {a b S : ℕ → ℕ} {f : Algorithm a b}

/-- In the case of polynomial size, a bound on the size is all that written circuits require. -/
theorem writtenCircuits_polySize (ha : PolyBd a) (hb : PolyBd b) (g : LenExpr)
    (h : ∀ t, HasCircuit (f t) (g.eval t)) (small : ∀ᶠ t in atTop, a t + g.eval t + b t ≤ S t) :
    WrittenCircuits PolySize f S := by
  choose s le C out run using h
  have hg := g.polyBd
  refine ⟨g, fun t => circuitOf (.ofCircuit (C t) (out t)) _, fun t x j => ?_, small,
    polySize_iff.2 ⟨.const 0, ?_, _, .const 0, fun t => (IsProj.const _).hasCirc⟩⟩
  · rw [gates_circuitOf _ (le t), Gates.run_ofCircuit, run]
  · simp only [length_circuit_code]
    poly_bd

end Pke.Sanity
