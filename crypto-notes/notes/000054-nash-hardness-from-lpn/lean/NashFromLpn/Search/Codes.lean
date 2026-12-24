import NashFromLpn.Definitions
import Shared.Complexity.PolyTime.Circuit.Netlist

/-!
# Circuits that read and write codes

A solver exchanges codes with the rest of a reduction. These have no fixed length, and most strings are not codes at all. So we
use "polynomial time gives circuits of polynomial size" in a form that allows a promise. There is a set of cases `ω`, each with an
input and an output, and the circuit may do what it likes on an input that belongs to no case.
-/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography

/-! ## Padding -/

section
variable {X : Type} [Coded X] {x : X} {n : ℕ}

theorem ofFn_padded (fits : codeLength x ≤ n) : List.ofFn (padded n x) = encode x ++ List.replicate (n - codeLength x) false := by
  unfold codeLength at *
  refine List.ext_getElem (by simp; omega) fun i _ _ => ?_
  simp only [List.getElem_ofFn, padded]
  grind

theorem prefix_padded (fits : codeLength x ≤ n) : encode x <+: List.ofFn (padded n x) := ⟨_, (ofFn_padded fits).symm⟩

end

variable {α : Type} {e : α → Tree}

/-- A value can be read from any string that begins with its code. -/
theorem ptime_of_prefix {X : α → Type} [∀ a, Coded (X a)] {x : ∀ a, X a} {n : α → ℕ} {u : ∀ a, Fin (n a) → Bool} (hu : PTime e u)
    (begins : ∀ a, encode (x a) <+: List.ofFn (u a)) : PTime e x :=
  (PTree.parse (PTime.ofFn (f := u) (.of_listed_fin hu.listed) hu.unlam)).fst.congr fun a => by
    obtain ⟨rest, h⟩ := begins a
    rw [← h, encode, Tree.parse_word_append]
    rfl

/-! ## Circuits under a promise -/

variable {Ω V W : α → Type} [∀ a, Coded (V a)]

/-- What an algorithm is told about a case: the parameters and the input. -/
def told (e : α → Tree) (input : ∀ a, Ω a → V a) (p : Σ a, Ω a) : Tree := .node (e p.1) (enc (input p.1 p.2))

variable [∀ a, Bits (V a)] [∀ a, Coded (Idx (V a))] {input : ∀ a, Ω a → V a}

/-- If an algorithm finds the output of each case in polynomial time, then so does a circuit of polynomial size. -/
theorem exists_promise_circuit [∀ a, Bits (W a)] [∀ a, Coded (W a)] [∀ a, Coded (Idx (W a))] [∀ a, AddCommGroup (W a)]
    [∀ a, LinearBits (W a)] {output : ∀ a, Ω a → W a} (hV : PSpace e V) (hW : PSpace e W)
    (h : PTime (told e input) fun p => output p.1 p.2) :
    ∃ s, PBound e s ∧ ∀ a, ∃ C : V a → W a, HasCirc C (s a) ∧ ∀ ω, C (input a ω) = output a ω := by
  have base : PTree (told e fun a ω => bits (input a ω)) fun p => e p.1 := PTree.self.fst
  have read : PTime (told e fun a ω => bits (input a ω)) fun p => input p.1 p.2 :=
    PTime.pull hV.write (fun p : Σ a, Ω a => ⟨p.1, input p.1 p.2⟩) PTree.self
  obtain ⟨s, C, hC, run⟩ := PTime.exists_uGates_on (val := fun a ω => bits (input a ω)) (f := fun a ω => bits (output a ω))
    (.bits (hW.read.pull _ base) (hW.idx.pull _ base) (h.pull id (base.node read))) hV.idx hW.idx
  exact ⟨s, hC.size.pbound, fun a => ⟨fun v => (bitsEquiv (W a)).symm ((C a).run (bits v)),
    hasCirc_iff_gates.2 ⟨C a, fun _ => ((bitsEquiv (W a)).apply_symm_apply _).symm⟩,
    fun ω => (bitsEquiv (W a)).symm_apply_eq.2 (run a ω)⟩⟩

/-- The output may be of any type. Then it has a short code, and the circuit writes that code, padded to any length. -/
theorem exists_writing_circuit {Z : ∀ a, Ω a → Type} [∀ a ω, Coded (Z a ω)] {output : ∀ a ω, Z a ω} (hV : PSpace e V)
    (h : PTime (told e input) fun p => output p.1 p.2) :
    ∃ s, PBound e s ∧ (∀ a ω, codeLength (output a ω) ≤ s a) ∧
      ∀ a n, ∃ C : V a → Fin n → Bool, HasCirc C (s a) ∧ ∀ ω, C (input a ω) = padded n (output a ω) := by
  -- The inputs have short codes, and hence so have the outputs.
  obtain ⟨b, hb, short⟩ : ∃ b, PTime e b ∧ ∀ a ω, codeLength (output a ω) ≤ b a := by
    have parameters : PBound (fun p : Σ a, Ω a => e p.1) fun p => (e p.1).size := .size
    have tables : Bounded (fun p : Σ a, Ω a => e p.1) fun p => Idx (V p.1) → F2 := .pi (hV.idx.pull _ PTree.self) (.const F2)
    have inputs := (PTime.size hV.write).pull_of_size (fun p : Σ a, Ω a => ⟨p.1, input p.1 p.2⟩)
      ((parameters.add (tables.psize fun p => bits (input p.1 p.2))).add (.const 1))
    obtain ⟨c, le⟩ := h.size.pull_of_size id ((parameters.add inputs).add (.const 1))
    exact ⟨_, ptime_size.succ.powConst c, fun a ω => (codeLength_eq _).trans_le (le ⟨a, ω⟩)⟩
  have length : PTime (told e input) fun p => b p.1 := hb.pull _ PTree.self.fst
  obtain ⟨s, hs, circuits⟩ := exists_promise_circuit (input := input)
    (output := fun a ω i => F2.ofBool (padded (b a) (output a ω) i)) hV (.cube hb) (by unfold padded; ptime)
  refine ⟨_, hs.add hb.pbound, fun a ω => (short a ω).trans (Nat.le_add_left ..), fun a n => ?_⟩
  obtain ⟨C, small, writes⟩ := circuits a
  -- Further zeros cost no gates.
  let extend (u : Str (b a)) (i : Fin n) : Bool := if h : i < b a then F2.toBool (u ⟨i, h⟩) else false
  have free : IsProj extend := .pi fun i => by
    split_ifs
    exacts [(IsProj.apply _).toBool, .const _]
  refine ⟨_, (free.comp_circ small).mono (Nat.le_add_right ..), fun ω => funext fun i => ?_⟩
  have := short a ω
  simp only [extend, writes, F2.toBool_ofBool, padded, codeLength] at this ⊢
  grind

end NashFromLpn
