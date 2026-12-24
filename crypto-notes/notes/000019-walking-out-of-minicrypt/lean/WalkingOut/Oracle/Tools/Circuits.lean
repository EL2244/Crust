import WalkingOut.Definitions.Oracle
import WalkingOut.Oracle.Tools.Queries
import Shared.Cryptography.ExtraGates.Rules

/-!
# Descriptions of oracle circuits

A union bound over all circuits needs descriptions that do not depend on the oracle. We describe a circuit of size `S`
by `S` instructions: one for each ordinary gate, and one for each input wire of an oracle gate. There are few
descriptions (`card_le`), every circuit has one (`exists_eval`), and each makes few and short queries (`byQueries`).
-/

noncomputable section
namespace WalkingOut.Oracle
open Complexity Cryptography Function
open scoped Classical

/-- A query to the oracle. -/
abbrev BitList : Type := List F2

/-- A function on lists of bits, as an oracle. -/
def onWords (G : BitList → F2) : Oracle := fun _ u => G (List.ofFn u)

variable {α W : Type} [Bits α] {G : BitList → F2} {m n S : ℕ}

/-- A query of `m` bits takes one gate, which costs `m`. -/
theorem hasCircWith_query (G : BitList → F2) (m : ℕ) :
    HasCircWith (onWords G).gates (fun u : Str m => G (List.ofFn u)) m :=
  hasCircWith_F2.2 ⟨_, by simp, _, .extra 0 m _ (fun i (u : Str m) => u i) 0 .start ⟨rfl, rfl⟩
    fun i => IsProj.apply (δ := fun _ => F2) i (), .inl (by simp [onWords])⟩

namespace Description

/-- An instruction applies an operation to two wires. Then it either adds the result to the next query (`none`), or
writes it on a wire (`false`), or completes the query with it and writes the answer on a wire (`true`). -/
abbrev Instruction (W : Type) : Type := (F2 → F2 → F2) × W × W × Option (W × Bool)

/-- Its effect on the values `v` of the wires and the unfinished query `u`. -/
def step [DecidableEq W] (G : BitList → F2) : Instruction W → (W → F2) × BitList → (W → F2) × BitList
  | (op, a, b, none), (v, u) => (v, op (v a) (v b) :: u)
  | (op, a, b, some (w, false)), (v, _) => (update v w (op (v a) (v b)), [])
  | (op, a, b, some (w, true)), (v, u) => (update v w (G (op (v a) (v b) :: u)), [])

/-- The wires are the bits of the input, the two constants, and one more wire for each instruction. -/
abbrev Wire (α : Type) [Bits α] (S : ℕ) : Type := (Idx α ⊕ F2) ⊕ Fin S

/-- The state on the input `x` after the instructions `p`, which are listed from last to first. -/
def run (G : BitList → F2) (p : List (Instruction (Wire α S))) (x : α) : (Wire α S → F2) × BitList :=
  p.foldr (step G) (Sum.elim (wire · x) 0, [])

variable {p p' : List (Instruction (Wire α S))} {wires : Set (α → F2)}

theorem run_cons (i : Instruction (Wire α S)) (x : α) : run G (i :: p) x = step G i (run G p x) := rfl

/-- The instructions that add some wires to the next query, each negated or not. -/
def send (l : List (W × F2)) : List (Instruction W) := l.map fun w => (fun b _ => b + w.2, w.1, w.1, none)

theorem run_send (l : List (Wire α S × F2)) (x : α) :
    run G (send l ++ p) x = ((run G p x).1, (l.map fun w => (run G p x).1 w.1 + w.2) ++ (run G p x).2) := by
  induction l with
  | nil => rfl
  | cons w l ih => exact congrArg (step G (fun b _ => b + w.2, w.1, w.1, none)) ih

/-! ## Few and short queries -/

theorem length_query_le (p : List (Instruction (Wire α S))) (x : α) : (run G p x).2.length ≤ p.length := by
  induction p with
  | nil => rfl
  | cons i p ih => obtain ⟨op, a, b, _ | ⟨w, _ | _⟩⟩ := i <;> simp [run_cons, step, ih]

theorem byQueries_run (short : p.length ≤ n) (x : α) :
    ByQueries (fun G : BitList → F2 => G) (·.length ≤ n) p.length fun G => run G p x := by
  induction p with
  | nil => exact .const _
  | cons i p ih =>
    refine (ih (Nat.le_of_succ_le short)).bind (g := fun state G => step G i state) fun G => ?_
    have fits := (Nat.succ_le_succ (length_query_le (G := G) p x)).trans short
    generalize run G p x = state at fits
    obtain ⟨v, u⟩ := state
    obtain ⟨op, a, b, _ | ⟨w, _ | _⟩⟩ := i
    · exact .const _
    · exact .const _
    · exact (ByQueries.query (q := op (v a) (v b) :: u) fits).map fun answer => (update v w answer, [])

/-! ## Every circuit has a description -/

/-- After the instructions `p` no query is unfinished, and each of the given functions is on a wire that later
instructions do not overwrite. -/
structure Realizes (G : BitList → F2) (p : List (Instruction (Wire α S))) (wires : Set (α → F2)) : Prop where
  finished : ∀ x, (run G p x).2 = []
  onWire : ∀ f ∈ wires, ∃ w, (∀ i : Fin S, p.length ≤ i → w ≠ .inr i) ∧ ∀ x, (run G p x).1 w = f x

theorem Realizes.insert (h : Realizes G p wires) {f : α → F2} (room : p.length < S) (longer : p.length < p'.length)
    (writes : ∀ x, run G p' x = (update (run G p x).1 (.inr ⟨p.length, room⟩) (f x), [])) :
    Realizes G p' (insert f wires) where
  finished x := by rw [writes]
  onWire := by
    rintro g (rfl | old)
    · exact ⟨.inr ⟨p.length, room⟩, fun i later e => by cases e; exact later.not_gt longer, by simp [writes]⟩
    · obtain ⟨w, early, value⟩ := h.onWire g old
      exact ⟨w, fun i later => early i (by omega), by simp [writes, early ⟨p.length, room⟩ le_rfl, value]⟩

theorem exists_realizes (h : AddGatesWith (onWords G).gates (inputs α) n wires) (le : n ≤ S) :
    ∃ p : List (Instruction (Wire α S)), p.length = n ∧ Realizes G p wires := by
  induction h with
  | start =>
    refine ⟨[], rfl, fun _ => rfl, fun f mem => ?_⟩
    obtain ⟨w, rfl⟩ := mem_inputs_iff.1 mem
    exact ⟨.inl w, nofun, fun _ => rfl⟩
  | gate op _ left right ih =>
    obtain ⟨p, rfl, old⟩ := ih (by omega)
    obtain ⟨a, -, value_a⟩ := old.onWire _ left
    obtain ⟨b, -, value_b⟩ := old.onWire _ right
    exact ⟨(op, a, b, some (.inr ⟨p.length, le⟩, false)) :: p, rfl,
      old.insert le (by simp) fun x => by simp [run_cons, step, value_a, value_b]⟩
  | @extra n wires surcharge k g reads neg earlier available mem ih =>
    obtain ⟨rfl, rfl⟩ := available
    obtain ⟨p, rfl, old⟩ := ih (by omega)
    obtain _ | k := k
    · -- The answer to the empty query is a constant.
      exact ⟨p, rfl, (Set.insert_eq_of_mem (earlier.subset (const_mem_inputs (G [])))).symm ▸ old⟩
    choose w _ value using fun i => old.onWire _ (mem i)
    have room : p.length < S := by omega
    refine ⟨(fun b _ => b + neg 0, w 0, w 0, some (.inr ⟨p.length, room⟩, true)) ::
      (send (List.ofFn fun i : Fin k => (w i.succ, neg i.succ)) ++ p), ?_, old.insert room (by simp) fun x => ?_⟩
    · simp +arith [send]
    · simp [run_cons, step, run_send, old.finished, value, onWords, comp_def]

end Description

open Description in
/-- The description of a circuit of size `S` with `m` outputs: its instructions and its output wires. -/
abbrev Description (α : Type) [Bits α] (m S : ℕ) : Type := List.Vector (Instruction (Wire α S)) S × (Fin m → Wire α S)

namespace Description

/-- The function that the circuit computes with the oracle `G`. -/
def eval (C : Description α m S) (G : BitList → F2) (x : α) : Str m := fun i => (run G C.1.toList x).1 (C.2 i)

/-- **A circuit of size `S` makes at most `S` queries, of at most `S` bits.** -/
theorem byQueries (C : Description α m S) (x : α) :
    ByQueries (fun G : BitList → F2 => G) (·.length ≤ S) S fun G => C.eval G x :=
  ((byQueries_run C.1.toList_length.le x).map fun state i => state.1 (C.2 i)).mono C.1.toList_length.le

/-- **Every circuit has a description.** -/
theorem exists_eval {f : α → Str m} (h : HasCircWith (onWords G).gates f S) :
    ∃ C : Description α m S, C.eval G = f := by
  obtain ⟨n, le, wires, gates, outputs⟩ := h
  obtain ⟨p, rfl, realizes⟩ := exists_realizes gates le
  choose out _ value using fun i => realizes.onWire _ (outputs ⟨i, ()⟩)
  -- Pad with instructions that write on no wire.
  exact ⟨(⟨send (List.replicate (S - p.length) (.inl (.inr 0), 0)) ++ p, by simp [send, le]⟩, out),
    funext₂ fun x i => (congrArg (·.1 (out i)) (run_send _ x)).trans (value i x)⟩

/-- **There are `2 ^ O(S log S)` descriptions,** if the input and the output are no longer than `S`. -/
theorem card_le (α : Type) [Bits α] (m S : ℕ) : Fintype.card (Description α m S) ≤ (len α + 2 + S) ^ (9 * S + m) := by
  have wires : Fintype.card (Wire α S) = len α + 2 + S := by simp [card_idx]
  have two : 2 ≤ len α + 2 + S := by omega
  generalize len α + 2 + S = k at wires two
  have instructions : Fintype.card (Instruction (Wire α S)) ≤ k ^ 9 :=
    calc _ = 16 * (k * (k * (k * 2 + 1))) := by simp [-Fintype.card_sum, wires]
      _ ≤ 16 * (k * (k * (k * 4))) := by gcongr 16 * (k * (k * ?_)); omega
      _ = 2 ^ 6 * k ^ 3 := by ring
      _ ≤ k ^ 6 * k ^ 3 := by gcongr
      _ = k ^ 9 := by ring
  rw [Fintype.card_prod, card_vector, Fintype.card_fun, wires, Fintype.card_fin, pow_add, pow_mul]
  gcongr

end Description
end WalkingOut.Oracle
