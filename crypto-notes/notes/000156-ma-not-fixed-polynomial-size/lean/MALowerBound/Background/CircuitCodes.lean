import MALowerBound.Background.Oracles
import Shared.Complexity.Boolean.Basic

/-!
# Circuits with oracle gates, written as strings (Section 6.2)

A circuit of `s` gates is written on `descriptionLength s` bits, and is evaluated from that string in polynomial time.
We write the numbers of the wires in unary, so the length is cubic in `s`, where the paper has `O(s log s)`. Any
polynomial serves, since the length of a description enters only into running times.
-/

noncomputable section

namespace MALowerBound

open Complexity

variable {A O : Lang} {ι κ : Type} {s t : ℕ}

/-! ## A larger size allows more circuits -/

theorem mapInSizeWith_mono {F : (ι → Bool) → κ → Bool} (h : MapInSize (gatesWith A s) F s) (le : s ≤ t) :
    MapInSize (gatesWith A t) F t :=
  let ⟨C, gates, size, eval⟩ := h
  ⟨C, fun j => (gates j).imp_right (.imp_left (·.trans le)), size.trans le, eval⟩

theorem inSizeWith_mono {f : (ι → Bool) → Bool} (h : InSize (gatesWith A s) f s) (le : s ≤ t) :
    InSize (gatesWith A t) f t := mapInSizeWith_mono h le

theorem SIZEWith_mono {s t : ℕ → ℕ} (le : ∀ᶠ n in Filter.atTop, s n ≤ t n) : SIZEWith A s ⊆ SIZEWith A t :=
  fun _ h => (Filter.Eventually.and h le).mono fun _ h => inSizeWith_mono h.1 h.2

/-! ## Evaluating a string -/

/-- A gate is written as the list of the arguments that it accepts, or `none` for an oracle gate, and the numbers of the
wires that it reads. -/
abbrev GateCode : Type := Option (List (List Bool)) × List ℕ

/-- A circuit is written as its gates and the numbers of its output wires. -/
abbrev CircuitCode : Type := List GateCode × List ℕ

/-- The bits on the wires with the numbers `l`. The wires carry the two constants, the input `x` and the values `v` of
the gates. -/
def readWires (x v : List Bool) (l : List ℕ) : List Bool := l.map fun i => (false :: true :: (x ++ v)).getD i false

open Classical in
/-- All gates compute a new value from the values `v`. -/
def updateGates (A : Lang) (gates : List GateCode) (x v : List Bool) : List Bool :=
  gates.map fun g => g.1.elim (decide (readWires x v g.2 ∈ A)) fun accepted => decide (readWires x v g.2 ∈ accepted)

/-- The outputs on the input `x`. After as many updates as there are gates, all values have settled. -/
def CircuitCode.eval (A : Lang) (C : CircuitCode) (x : List Bool) : List Bool :=
  readWires x ((updateGates A C.1 x)^[C.1.length] []) C.2

/-- The outputs of the circuit whose code begins the string `τ`. -/
def evalDescription (A : Lang) (τ x : List Bool) : List Bool :=
  CircuitCode.eval A ((ofPrefix CircuitCode τ).getD ([], [])) x

section
variable {α : Type} {e : α → Tree} {τ x v : α → List Bool} {gates : α → List GateCode}

open Classical in
theorem ptimeWith_updateGates (hA : A ∈ PWith {O}) (hg : PTime e gates) (hx : PTime e x) (hv : PTime e v) :
    PTimeWith O e fun a => updateGates A (gates a) (x a) (v a) := by
  have ask : PTimeWith O (ext e fun _ => GateCode) fun p => decide (readWires (x p.1) (v p.1) p.2.2 ∈ A) :=
    pIn_iff_ptimeWith.1 (.of_mem hA (by polytime))
  exact OTime.map hg <| OTime.apply ask
    (fun p answer => p.2.1.elim answer fun accepted => decide (readWires (x p.1) (v p.1) p.2.2 ∈ accepted))
    (by polytime)

theorem ptimeWith_eval {C : α → CircuitCode} (hA : A ∈ PWith {O}) (hC : PTime e C) (hx : PTime e x) :
    PTimeWith O e fun a => (C a).eval A (x a) := by
  have short (a) : ∀ i, ((updateGates A (C a).1 (x a))^[i] []).length ≤ (C a).1.length
    | 0 => Nat.zero_le _
    | i + 1 => by rw [Function.iterate_succ_apply', updateGates, List.length_map]
  have update := ptimeWith_updateGates (e := ext (ext e fun _ => ℕ) fun _ => List Bool) hA hC.fst.weaken.weaken
    hx.weaken.weaken .var
  have settle : PTimeWith O e fun a => (updateGates A (C a).1 (x a))^[(C a).1.length] [] :=
    OTime.recurrence_of_small (σ := fun a i => (updateGates A (C a).1 (x a))^[i] [])
      (b := fun a => 4 * (C a).1.length + 1) (fun a _ => updateGates A (C a).1 (x a))
      (fun _ _ _ => Function.iterate_succ_apply' ..) hC.fst.length (.const []) update (by ptime)
      fun a i _ => (Tree.size_ofBits_le _).trans (by have := short a i; omega)
  exact OTime.apply settle (fun a v => readWires (x a) v (C a).2) (by polytime)

/-- A string is evaluated in polynomial time, with any oracle from which `A` can be computed. -/
theorem ptimeWith_evalDescription (hA : A ∈ PWith {O}) (hτ : PTime e τ) (hx : PTime e x) :
    PTimeWith O e fun a => evalDescription A (τ a) (x a) :=
  ptimeWith_eval (C := fun a => (ofPrefix CircuitCode (τ a)).getD ([], [])) hA (by ptime) hx

end

/-! ## Writing a circuit down -/

/-- The number of bits that describe a circuit with at most `s` inputs, gates and outputs. -/
def descriptionLength (s : ℕ) : ℕ := 100 * (s + 2) ^ 3

@[ptime] theorem ptime_descriptionLength {α : Type} {e : α → Tree} {s : α → ℕ} (hs : PTime e s) :
    PTime e fun a => descriptionLength (s a) := by
  unfold descriptionLength
  polytime

open Classical in
/-- The number of a wire, if the inputs are given in the order of the list `l`. -/
def wireNumber (l : List ι) : Source ι s → ℕ
  | .const b => b.toNat
  | .input i => l.idxOf i + 2
  | .gate j => l.length + j + 2

theorem wireNumber_le (l : List ι) (w : Source ι s) : wireNumber l w ≤ l.length + s + 2 := by
  classical
  cases w with
  | const b => exact b.toNat_le.trans (by omega)
  | input i => exact Nat.add_le_add_right (List.idxOf_le_length.trans (Nat.le_add_right ..)) 2
  | gate j => exact Nat.add_le_add_right (Nat.add_le_add_left j.2.le _) 2

theorem readWires_wireNumber {l : List ι} (all : ∀ i, i ∈ l) (x : ι → Bool) (v : List Bool) {m : ℕ}
    (w : Fin m → Source ι s) : readWires (l.map x) v (List.ofFn fun a => wireNumber l (w a)) =
      List.ofFn fun a => (w a).value x fun j => v.getD j false := by
  classical
  rw [readWires, List.map_ofFn]
  refine congrArg _ (funext fun a => ?_)
  rw [Function.comp_apply]
  cases w a with
  | const b => cases b <;> rfl
  | input i => simp [wireNumber, List.getElem?_append, List.idxOf_lt_length_iff.2 (all i)]
  | gate j => simp [wireNumber, List.getElem?_append_right]

/-- The list of the arguments that a binary gate accepts, and `none` for any other gate. -/
def acceptedBy (g : Gate) : Option (List (List Bool)) :=
  if g.arity ≤ 2 then some ((Finset.univ.filter (g.fn · = true)).toList.map List.ofFn) else none

theorem size_acceptedBy_le (g : Gate) : (enc (acceptedBy g)).size ≤ 43 := by
  unfold acceptedBy
  split_ifs with binary
  · have few : (Finset.univ.filter (g.fn · = true)).card ≤ 2 ^ 2 :=
      (Finset.card_le_univ _).trans (le_trans (by simp) (Nat.pow_le_pow_right two_pos binary))
    refine Nat.add_le_add_right ((size_enc_list_le (k := 9) (List.forall_mem_map.2 fun z _ => ?_)).trans
      (show _ ≤ 41 by rw [List.length_map, Finset.length_toList]; omega)) 2
    exact (Tree.size_ofBits_le _).trans (by rw [List.length_ofFn]; omega)
  · exact (by decide : 1 ≤ 43)

section
variable {m : ℕ} {C : Circuit ι (Fin m)} {l : List ι}

/-- The code of a circuit. -/
def circuitCode (C : Circuit ι (Fin m)) (l : List ι) : CircuitCode :=
  (List.ofFn fun j => (acceptedBy (C.gate j), List.ofFn fun a => wireNumber l (C.arg j a)),
    List.ofFn fun k => wireNumber l (C.out k))

/-- After `t` updates, the first `t` gates have their values. -/
theorem iterate_updateGates (gates : C.Over (gatesWith A s)) (all : ∀ i, i ∈ l) (x : ι → Bool) (j : Fin C.size)
    (early : j < t) : ((updateGates A (circuitCode C l).1 (l.map x))^[t] []).getD j false = C.value x j := by
  induction t generalizing j with
  | zero => omega
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    generalize (updateGates A (circuitCode C l).1 (l.map x))^[t] [] = v at ih
    have args (a) : (C.arg j a).value x (fun i => v.getD i false) = C.wire x (C.arg j a) := by
      cases h : C.arg j a with
      | gate i => exact ih i (by have := C.acyclic j a i h; omega)
      | _ => rfl
    rw [C.value_eq, updateGates, circuitCode, List.map_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      dite_eq_left j.2]
    simp only [Function.comp_apply, Fin.eta, readWires_wireNumber all, args, acceptedBy]
    split_ifs with binary
    · simp
    · simp only [((gates j).resolve_left binary).2, Option.getD_some, Option.elim_none, decide_eq_decide,
        readWires_wireNumber all, args]

theorem eval_circuitCode (gates : C.Over (gatesWith A s)) (all : ∀ i, i ∈ l) (x : ι → Bool) :
    (circuitCode C l).eval A (l.map x) = List.ofFn (C.eval x) := by
  refine (readWires_wireNumber all ..).trans (congrArg _ (funext fun k => ?_))
  rw [C.eval_eq]
  exact congrArg (Source.value x · _) (funext fun j => iterate_updateGates gates all x j (by simp [circuitCode]))

theorem codeLength_circuitCode_le (gates : C.Over (gatesWith A s)) (size : C.size ≤ s) (inputs : l.length ≤ s)
    (outputs : m ≤ s) : codeLength (circuitCode C l) ≤ descriptionLength s := by
  have wires {k : ℕ} (few : k ≤ s + 2) (w : Fin k → Source ι C.size) :
      (enc (List.ofFn fun a => wireNumber l (w a))).size ≤ (s + 2) * (4 * s + 5 + 1) + 1 := by
    refine (size_enc_list_le (k := 4 * s + 5) fun _ mem => ?_).trans (by rw [List.length_ofFn]; gcongr)
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 mem
    have := wireNumber_le l (w a)
    rw [size_enc_nat]
    omega
  have table : (enc (circuitCode C l).1).size ≤ s * (43 + ((s + 2) * (4 * s + 5 + 1) + 1) + 1 + 1) + 1 := by
    refine (size_enc_list_le fun _ mem => ?_).trans
      (Nat.succ_le_succ (Nat.mul_le_mul_right _ (List.length_ofFn.trans_le size)))
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 mem
    have arity : (C.gate j).arity ≤ 2 ∨ (C.gate j).arity ≤ s := (gates j).imp_right (·.1)
    exact Nat.succ_le_succ (Nat.add_le_add (size_acceptedBy_le _) (wires (by omega) _))
  rw [codeLength_eq]
  refine (Nat.add_le_add_right (Nat.add_le_add table (wires (by omega) C.out)) 1).trans ?_
  unfold descriptionLength
  ring_nf
  omega

end

/-- **Every small circuit has a description.** Its inputs are given in the order of the list `l`. -/
theorem exists_description {m : ℕ} {F : (ι → Bool) → Fin m → Bool} (h : MapInSize (gatesWith A s) F s) (l : List ι)
    (all : ∀ i, i ∈ l) (inputs : l.length ≤ s) (outputs : m ≤ s) :
    ∃ τ : List Bool, τ.length = descriptionLength s ∧ ∀ x, evalDescription A τ (l.map x) = List.ofFn (F x) := by
  obtain ⟨C, gates, size, rfl⟩ := h
  refine ⟨encode (circuitCode C l) ++ List.replicate (descriptionLength s - codeLength (circuitCode C l)) false, ?_,
    fun x => by rw [evalDescription, ofPrefix_append, Option.getD_some, eval_circuitCode gates all]⟩
  rw [List.length_append, List.length_replicate]
  exact Nat.add_sub_cancel' (codeLength_circuitCode_le gates size inputs outputs)

end MALowerBound
