import StatisticalDifference.Definitions.Oracles
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Complexity.PolyTime.Tactic
import Shared.Cryptography.ZeroKnowledge.Circuits
import Shared.Probability.Coupling

/-!
# Ordinary circuits are circuits with oracle gates

After its inputs, the new circuit has two gates for the constants, and then seven for each gate of the old one: the negations of
the two arguments, a test for each of their four pairs of values, and the result.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography

namespace Plain
variable {n m s : ℕ}

/-- The number of the wire that carries `v` for a reader that comes after `k` gates. -/
def wire (k : ℕ) (v : Fin n ⊕ F2 ⊕ Fin s) : ℕ :=
  v.elim Fin.val (Sum.elim (fun c => n + c.val) fun g => if g.val < k then n + 2 + 7 * g.val + 6 else n)

/-- The seven gates, from wire number `p` on, that apply `op` to the wires `a` and `b`. -/
def block (n p a b : ℕ) (op : F2 → F2 → F2) : List OracleGate :=
  [⟨false, [a]⟩, ⟨false, [b]⟩, ⟨false, [p, p + 1, n + (op 0 0).val]⟩, ⟨false, [p, b, n + (op 0 1).val]⟩,
    ⟨false, [a, p + 1, n + (op 1 0).val]⟩, ⟨false, [a, b, n + (op 1 1).val]⟩, ⟨false, [p + 2, p + 3, p + 4, p + 5]⟩]

variable (C : Gates (Fin n) (Fin m) s)

/-- The blocks, one for each gate. -/
def blocks : List (List OracleGate) :=
  List.ofFn fun g : Fin s => block n (n + 2 + 7 * g.val) (wire g.val (C.left g)) (wire g.val (C.right g)) (C.op g)

/-- The two constants. -/
def constants (n : ℕ) : List OracleGate := [⟨false, []⟩, ⟨false, [n]⟩]

variable (O : Oracle)

private abbrev eval (W : List Bool) (gates : List OracleGate) : List Bool :=
  gates.foldl (fun earlier g => earlier ++ [g.value O earlier]) W

theorem eval_block {W : List Bool} {a b : ℕ} {x y : F2} (op : F2 → F2 → F2) (ha : a < W.length) (hb : b < W.length)
    (hn : n + 1 < W.length) (constant : ∀ c : F2, W.getD (n + c.val) false = F2.toBool c)
    (left : W.getD a false = F2.toBool x) (right : W.getD b false = F2.toBool y) :
    ∃ l : List Bool, l.length = 6 ∧ eval O W (block n W.length a b op) = W ++ (l ++ [F2.toBool (op x y)]) := by
  have old (i : ℕ) (lt : i < W.length) (l : List Bool) : (W ++ l).getD i false = W.getD i false := by
    simp [List.getElem?_append_left lt]
  have new (i : ℕ) (l : List Bool) : (W ++ l).getD (W.length + i) false = l.getD i false := by
    simp [List.getElem?_append_right]
  have new0 (l : List Bool) : (W ++ l).getD W.length false = l.getD 0 false := new 0 l
  have table (c : F2) (l : List Bool) : (W ++ l).getD (n + c.val) false = F2.toBool c :=
    (old _ (by have := ZMod.val_lt c; omega) l).trans (constant c)
  simp only [eval, block, List.foldl_cons, List.foldl_nil, OracleGate.value, List.append_assoc, List.map_cons, List.map_nil,
    old a ha, old b hb, new, new0, table, left, right, List.cons_append, List.nil_append, List.getD_cons_zero,
    List.getD_cons_succ, Bool.false_eq_true, ite_false]
  have result : ∀ (op : F2 → F2 → F2) (x y : F2), (! [! [! [F2.toBool x].all id, ! [F2.toBool y].all id, F2.toBool (op 0 0)].all id,
      ! [! [F2.toBool x].all id, F2.toBool y, F2.toBool (op 0 1)].all id,
      ! [F2.toBool x, ! [F2.toBool y].all id, F2.toBool (op 1 0)].all id,
      ! [F2.toBool x, F2.toBool y, F2.toBool (op 1 1)].all id].all id) = F2.toBool (op x y) := by
    intro op x y
    have bit : ∀ c : F2, c = 0 ∨ c = 1 := by decide
    rcases bit x with rfl | rfl <;> rcases bit y with rfl | rfl <;> simp [F2.toBool]
  rw [result]
  exact ⟨[_, _, _, _, _, _], rfl, rfl⟩

/-- What a reader that comes after `k` gates finds on a wire of the old circuit. -/
private def read (x : Fin n → F2) (k : ℕ) (v : Fin n ⊕ F2 ⊕ Fin s) : F2 :=
  v.elim x (Sum.elim id fun g => if g.val < k then C.value x g else 0)

theorem wire_lt {k : ℕ} (v : Fin n ⊕ F2 ⊕ Fin s) : wire k v < n + 2 + 7 * k := by
  rcases v with i | c | g
  · have := i.2; simp only [wire, Sum.elim_inl]; omega
  · have := ZMod.val_lt c; simp only [wire, Sum.elim_inl, Sum.elim_inr]; omega
  · simp only [wire, Sum.elim_inr]; split_ifs <;> omega

theorem eval_blocks (x : Fin n → F2) (k : ℕ) (le : k ≤ s) :
    let W := eval O (List.ofFn fun i => F2.toBool (x i)) (constants n ++ ((blocks C).take k).flatten)
    W.length = n + 2 + 7 * k ∧ ∀ v, W.getD (wire k v) false = F2.toBool (read C x k v) := by
  induction k with
  | zero =>
    have start : eval O (List.ofFn fun i => F2.toBool (x i)) (constants n) =
        (List.ofFn fun i => F2.toBool (x i)) ++ [false, true] := by
      simp [eval, constants, OracleGate.value, List.getElem?_append_right]
    have bit : ∀ c : F2, [false, true].getD c.val false = F2.toBool c := by decide
    simp only [List.take_zero, List.flatten_nil, List.append_nil, start]
    refine ⟨by simp, ?_⟩
    rintro (i | c | g)
    · simp [wire, read, List.getElem?_append_left]
    · simpa [wire, read, List.getElem?_append_right] using bit c
    · simp [wire, read, List.getElem?_append_right, F2.toBool]
  | succ k ih =>
    obtain ⟨length, values⟩ := ih (by omega)
    let g : Fin s := ⟨k, le⟩
    have next : (blocks C).take (k + 1) = (blocks C).take k ++
        [block n (n + 2 + 7 * k) (wire k (C.left g)) (wire k (C.right g)) (C.op g)] := by
      rw [List.take_succ_eq_append_getElem (by simpa [blocks] using le)]
      simp [blocks, g]
    simp only [next, List.flatten_append, List.flatten_singleton, ← List.append_assoc, eval, List.foldl_append] at length values ⊢
    generalize List.foldl _ (List.foldl _ (List.ofFn fun i => F2.toBool (x i)) (constants n)) _ = W at length values ⊢
    obtain ⟨l, six, eq⟩ := eval_block O (W := W) (C.op g) (length ▸ wire_lt (C.left g)) (length ▸ wire_lt (C.right g))
      (by omega) (fun c => values (.inr (.inl c))) (values _) (values _)
    have value : C.op g (read C x k (C.left g)) (read C x k (C.right g)) = C.value x g := by
      rw [Gates.value]
      rfl
    rw [length, value] at eq
    rw [eval] at eq
    rw [eq]
    refine ⟨by simp [length, six]; omega, fun v => ?_⟩
    by_cases last : v = .inr (.inr g)
    · subst last
      simp [wire, read, g, ← length, List.getElem?_append_right, six]
    · have same : wire (k + 1) v = wire k v ∧ read C x (k + 1) v = read C x k v := by
        rcases v with i | c | g'
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · have ne : g'.val ≠ k := fun h => last (congrArg _ (congrArg _ (Fin.ext h)))
          simp [wire, read, show g'.val ≤ k ↔ g'.val < k by omega]
      rw [same.1, same.2, ← values v]
      simp [List.getElem?_append_left (length ▸ wire_lt v)]

end Plain

/-- A pair of ordinary circuits, rewritten with NAND gates. -/
def OracleCircuitPair.ofPlain (C : CircuitPair) : OracleCircuitPair where
  inputs := C.inputs
  outputs := C.outputs
  gates b := Plain.constants C.inputs ++ (Plain.blocks (C.circuit b).2).flatten
  out b k := Plain.wire (C.circuit b).1 ((C.circuit b).2.out k)

theorem OracleCircuitPair.run_ofPlain (C : CircuitPair) (O : Oracle) (b : F2) (x : Str C.inputs) (k : Fin C.outputs) :
    (ofPlain C).run O b (fun i => F2.toBool (x i)) k = F2.toBool ((C.circuit b).run x k) := by
  have all := (Plain.eval_blocks (C.circuit b).2 O x _ le_rfl).2 ((C.circuit b).2.out k)
  rw [List.take_of_length_le (by simp [Plain.blocks])] at all
  refine all.trans (congrArg _ ?_)
  simp only [Plain.read, Fin.is_lt, ite_true]
  rfl

/-- Every pair of ordinary circuits is turned, in polynomial time, into a pair with oracle gates that has the same distance
whatever the oracle is. -/
theorem exists_oracleCircuitPair :
    ∃ f : CircuitPair → OracleCircuitPair, PolyTime f ∧ ∀ O C, (f C).distance O = C.distance := by
  refine ⟨OracleCircuitPair.ofPlain, ?_, fun O C => ?_⟩
  · unfold OracleCircuitPair.ofPlain Plain.blocks Plain.block Plain.constants Plain.wire
    polytime
  · let bit : F2 ≃ Bool := ⟨F2.toBool, F2.ofBool, F2.ofBool_toBool, F2.toBool_ofBool⟩
    let bits (n : ℕ) : Str n ≃ (Fin n → Bool) := .piCongrRight fun _ => bit
    have output (b : F2) : law ((OracleCircuitPair.ofPlain C).run O b) = (C.output b).map (bits _) := by
      refine (law_comp (law_bijective (bits _).bijective) _).symm.trans ?_
      exact congrArg law (funext fun x => funext fun k => OracleCircuitPair.run_ofPlain C O b x k)
    rw [OracleCircuitPair.distance, output, output]
    exact statDist_map_of_injective _ _ (bits _).injective

end StatisticalDifference
