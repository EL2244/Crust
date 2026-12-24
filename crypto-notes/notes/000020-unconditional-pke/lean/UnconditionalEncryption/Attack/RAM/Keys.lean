import UnconditionalEncryption.Attack.RAM.Input
import UnconditionalEncryption.Attack.FromTables

/-!
# Trying all of Bob's puzzles

The tables are in array 0. The formulas here repeat the definitions of `Puzzles` and `Protocol.eveKey` word for word.
-/

noncomputable section
namespace UnconditionalEncryption.RAM
open Complexity Formula
open Function (update)
set_option synthInstance.maxSize 2048

/-- The place that the puzzle `a` of the system at `S` reads in block `j`. -/
def place (S a j : Formula Var) : Formula Var := j * Dim.H + input (S + 2 + a * Dim.blocks S + j)

/-- Bit `i` of its vector in that block. -/
def vector (S a j i : Formula Var) : Formula Var :=
  input (S + 2 + Dim.puzzles S * Dim.blocks S + a * (Dim.blocks S * (Dim.L + 1)) + j * (Dim.L + 1) + i)

/-- Bit `i` of its solution on a string. -/
def solution (S : Formula Var) (j : Var) (string : Formula Var → Formula Var) (a i : Formula Var) : Formula Var :=
  parity j (Dim.blocks S) (string (place S a (var j)) * vector S a (var j) i)

/-- The messages of the current execution. -/
def aliceMessageAt : Formula Var := aliceAt + var .current * (Dim.places outerAt * Dim.L + 1)
def bobMessageAt : Formula Var := bobAt + var .current * (Dim.L + 1)

/-- The solution of an inner puzzle on the row `row` of the current table. -/
def rowSolution : Formula Var → Formula Var → Formula Var :=
  solution innerAt .innerBlock fun p => entry 0 (var .current * Dim.N + (var .row * Dim.places innerAt + p))

/-- The puzzle `a` has the identifier that Alice sent for this row. -/
def identifies (a : Formula Var) : Formula Var :=
  forAll .innerBit Dim.L <| equal (rowSolution a (var .innerBit)) (input (aliceMessageAt + var .row * Dim.L + var .innerBit))

def decoded : Formula Var :=
  parity .alicePuzzle (Dim.puzzles innerAt) (asBit (identifies (var .alicePuzzle)) * rowSolution (var .alicePuzzle) Dim.L)

def ambiguous : Formula Var :=
  thereIs .alicePuzzle (Dim.puzzles innerAt) <| thereIs .otherPuzzle (Dim.puzzles innerAt) <|
    differ (var .alicePuzzle) (var .otherPuzzle) * (identifies (var .alicePuzzle) * identifies (var .otherPuzzle))

def bobSolution : Formula Var → Formula Var := solution outerAt .outerBlock (fun u => letIn .row u decoded) (var .bobPuzzle)

def bobFlag : Formula Var :=
  asBit <| thereIs .outerBlock (Dim.blocks outerAt) <| letIn .row (place outerAt (var .bobPuzzle) (var .outerBlock)) ambiguous

def bobKey : Formula Var :=
  asBit (equal (input (aliceMessageAt + Dim.places outerAt * Dim.L)) 0 * equal bobFlag 0) * bobSolution Dim.L

/-- The key of the current execution: is there a puzzle that leads to Bob's identifier, to his flag, and to the key 1? -/
def keyBit : Formula Var :=
  asBit <| thereIs .bobPuzzle (Dim.puzzles outerAt) <|
    forAll .outerBit Dim.L (equal (bobSolution (var .outerBit)) (input (bobMessageAt + var .outerBit))) *
      equal bobFlag (input (bobMessageAt + Dim.L)) * equal bobKey 1

namespace Given
variable {ℓ : ℕ} {M : Memory} {ρ : Var → ℕ} {D : Design ℓ} {pad : Netlist (Fin D.k) (Fin ℓ)} {pk : D.PublicKey} {c : D.Ciphertext}
  (h : Given M D pad pk c)
include h

section OneSystem
variable {S : PuzzleSystem D.protocol.H D.protocol.L} {p a : Formula Var} {puzzle : S.Puzzle}

theorem place_is {j : Formula Var} {block : Fin S.blocks} (system : p.Points M ρ S) (ha : a.Is M ρ puzzle) (hj : j.Is M ρ block) :
    (place p a j).Is M ρ (block, S.pos puzzle block) :=
  have tables : (p + 2).Points M ρ (S.pos, S.vec) := ⟨system.stands.2.2⟩
  have positions := tables.fst.apply (n := Dim.blocks p) ha (by simp [system.system])
  hj.pair h.H (positions.read hj)

theorem solution_is {j : Var} {string : Formula Var → Formula Var} {i : Formula Var} {b : S.Place → F2} {t : Fin (D.protocol.L + 1)}
    (system : ∀ {ρ}, p.Points M ρ S) (ha : ∀ n, a.Is M (update ρ j n) puzzle) (hi : ∀ n, i.Is M (update ρ j n) t)
    (hb : ∀ n F u, Is F M (update ρ j n) u → (string F).Is M (update ρ j n) (b u)) :
    (solution p j string a i).Is M ρ (S.solution b puzzle t) := by
  refine .parity (ι := Fin S.blocks) system.system.2 fun block => ?_
  have hj : (var j).Is M (update ρ j (number block)) block := ⟨Function.update_self ..⟩
  have tables : (p + 2).Points M (update ρ j (number block)) (S.pos, S.vec) := ⟨system.stands.2.2⟩
  have vectors := (tables.snd (n := Dim.puzzles p * Dim.blocks p) (by simp [system.system])).apply
    (n := Dim.blocks p * (Dim.L + 1)) (ha _) (by simp [system.system, h.L])
  have vector := vectors.apply (n := Dim.L + 1) hj (by simp [h.L])
  exact (hb _ _ _ (h.place_is system (ha _) hj)).mul (vector.read (hi _))

end OneSystem

variable {i : Fin D.k} {b : D.protocol.Table}

theorem aliceMessage (current : ρ .current = number i) : aliceMessageAt.Points M ρ (pk.2.2 i) :=
  h.alice.apply ⟨current⟩ (by simp [h.rows, h.L])

theorem bobMessage (current : ρ .current = number i) : bobMessageAt.Points M ρ (c.1 i) := h.bob.apply ⟨current⟩ (by simp [h.L])

section OneExecution
variable (table : ∀ p, M.array 0 (number (i, p)) = number (b p)) (current : ρ .current = number i)
include table current

section OneRow
variable {u : D.protocol.Row} {a : Formula Var} {puzzle : D.protocol.inner.Puzzle} (row : ρ .row = number u)
include row

theorem rowSolution_is {F : Formula Var} {t : Fin (D.protocol.L + 1)} (ha : ∀ n, a.Is M (update ρ .innerBlock n) puzzle)
    (ht : ∀ n, F.Is M (update ρ .innerBlock n) t) :
    (rowSolution a F).Is M ρ (D.protocol.inner.solution (Protocol.row b u) puzzle t) :=
  h.solution_is h.inner ha ht fun n F p hp =>
    have address : (var Var.current * Dim.N + (var Var.row * Dim.places innerAt + F)).Is M (update ρ .innerBlock n) (i, u, p) :=
      .pair ⟨current⟩ h.N (.pair ⟨row⟩ h.columns hp)
    ⟨(congrArg (M.array 0) address.eq).trans (table (u, p))⟩

theorem identifies_tests (ha : ∀ m n, a.Is M (update (update ρ .innerBit m) .innerBlock n) puzzle) :
    (identifies a).Tests M ρ (identifier (D.protocol.inner.solution (Protocol.row b u) puzzle) = (pk.2.2 i).1 u) := by
  refine (Tests.forAll (ι := Fin D.protocol.L) h.L fun t => ?_).congr funext_iff
  have sent := (h.aliceMessage (ρ := update ρ .innerBit (number t)) current).fst.apply (a := var .row) (n := Dim.L) ⟨row⟩
    (by simp [h.L])
  exact .equal (h.rowSolution_is (ρ := update ρ .innerBit (number t)) table current row (ha _) fun _ => ⟨rfl⟩) (sent.read ⟨rfl⟩)

theorem decoded_is : decoded.Is M ρ (D.protocol.inner.decode (Protocol.row b u) ((pk.2.2 i).1 u)) :=
  .parity (ι := D.protocol.inner.Puzzle) h.inner.system.1 fun a =>
    .mul (h.identifies_tests (ρ := update ρ .alicePuzzle (number a)) table current row fun _ _ => ⟨rfl⟩).asBit
      (h.rowSolution_is (ρ := update ρ .alicePuzzle (number a)) table current row (fun _ => ⟨rfl⟩) fun _ => ⟨h.L⟩)

theorem ambiguous_tests : ambiguous.Tests M ρ (D.protocol.inner.Ambiguous (Protocol.row b u) ((pk.2.2 i).1 u)) :=
  .thereIs h.inner.system.1 fun a => .thereIs h.inner.system.1 fun a' =>
    have both {F puzzle} := h.identifies_tests (ρ := update (update ρ .alicePuzzle (number a)) .otherPuzzle (number a')) (a := F)
      (puzzle := puzzle) table current row
    .and (.differ ⟨rfl⟩ ⟨rfl⟩) (.and (both fun _ _ => ⟨rfl⟩) (both fun _ _ => ⟨rfl⟩))

end OneRow

section OnePuzzle
variable {γ : D.protocol.BobCoins} (puzzle : ρ .bobPuzzle = number γ)
include puzzle

theorem bobSolution_is {F : Formula Var} {t : Fin (D.protocol.L + 1)} (ht : ∀ n, F.Is M (update ρ .outerBlock n) t) :
    (bobSolution F).Is M ρ (D.protocol.bobSolution b (pk.2.2 i) γ t) :=
  h.solution_is h.outer (fun _ => ⟨puzzle⟩) ht fun n _ u hu =>
    .letIn hu.eq (h.decoded_is (ρ := update (update ρ .outerBlock n) .row (number u)) table current rfl)

theorem bobFlag_is : bobFlag.Is M ρ (D.protocol.bobMessage b (pk.2.2 i) γ).2 :=
  Tests.asBit <| .thereIs (ι := Fin D.protocol.outer.blocks) h.outer.system.2 fun j =>
    .letIn (h.place_is (ρ := update ρ .outerBlock (number j)) (a := var .bobPuzzle) (j := var .outerBlock)
        h.outer ⟨puzzle⟩ ⟨rfl⟩).eq
      (h.ambiguous_tests (ρ := update (update ρ .outerBlock _) .row _) table current rfl)

theorem bobKey_is : bobKey.Is M ρ (D.protocol.bobKey b (pk.2.2 i) γ) := by
  have aliceFlag := (h.aliceMessage current).last (n := Dim.places outerAt * Dim.L) (by simp [h.rows, h.L])
  have zero : (0 : Formula Var).Is M ρ (0 : F2) := ⟨rfl⟩
  have key := ((Tests.equal aliceFlag zero).and (.equal (h.bobFlag_is table current puzzle) zero)).asBit.mul
    (h.bobSolution_is (F := Dim.L) (t := Fin.last _) table current puzzle fun _ => ⟨h.L⟩)
  rwa [flag, ite_mul, one_mul, zero_mul] at key

end OnePuzzle

theorem keyBit_is : keyBit.Is M ρ (D.protocol.eveKey b (pk.2.2 i) (c.1 i)) := by
  refine Tests.asBit <| .thereIs (ι := D.protocol.BobCoins) h.outer.system.1 fun γ => ?_
  let ρ' := update ρ .bobPuzzle (number γ)
  refine .and ((Tests.and ?identifier ?flag).congr Prod.ext_iff) (.equal (h.bobKey_is (ρ := ρ') table current rfl) ⟨rfl⟩)
  case identifier =>
    refine (Tests.forAll (ι := Fin D.protocol.L) h.L fun t => ?_).congr funext_iff
    exact .equal (h.bobSolution_is (ρ := update ρ' .outerBit (number t)) table current rfl fun _ => ⟨rfl⟩)
      ((h.bobMessage (ρ := update ρ' .outerBit (number t)) current).fst.read ⟨rfl⟩)
  case flag => exact .equal (h.bobFlag_is (ρ := ρ') table current rfl) ((h.bobMessage (ρ := ρ') current).last (by simp [h.L]))

end OneExecution

/-- The formula has six nested sums, over puzzles, blocks, bits of an identifier and word lengths. -/
theorem cost_keyBit {X : ℕ} (pos : 0 < X) (small : D.DimensionsAtMost X) : keyBit.cost M ρ ≤ keyBit.limits.length * X ^ 6 := by
  have limits : ∀ n ∈ keyBit.limits,
      n ∈ [Dim.lengths, Dim.H, Dim.L, Dim.puzzles outerAt, Dim.blocks outerAt, Dim.puzzles innerAt, Dim.blocks innerAt] := by
    decide +kernel
  refine cost_le pos (fun n mem => ?_) (by decide +kernel)
  replace mem := limits n mem
  revert n
  simpa [Design.DimensionsAtMost, h.header, h.outer.system, h.inner.system] using small

end Given
end UnconditionalEncryption.RAM
