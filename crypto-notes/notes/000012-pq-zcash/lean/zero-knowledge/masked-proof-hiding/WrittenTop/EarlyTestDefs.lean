import WrittenTop.FrontForm
import WrittenTop.TopPassingCoins
/-! The early tests on the coins of the written-out top.  DEFINITIONS ONLY. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open PT AV WeightExact Fmt IndexMaps SlotProgramsModel
attribute [local irreducible] instFintypeQ
noncomputable instance algQ : Algebra (ZMod 2) Q := ZMod.algebra Q 2
/-- The coins that the tests read.  W i j = word j of the answer after message i; the slot rounds start after message s; no = number of place rounds. -/
def kc (nv s no : ℕ) (W : ℕ → ℕ → Q) : MaskedHiding.Coins Q (nv - 10) :=
  let b := fun j => W (s + 2 * 20 + 2 + 2 * j + 2) 0; let q := fun j => W (s + 2 * 20 + 2 * no + 3 + 2 * j + 2) 0
  (fun a => (fun i => W 1 (7 + i + (8 + nv) * a), fun i => W 1 (17 + i + (8 + nv) * a), W 1 (7 + nv + (8 + nv) * a)),
   (fun j => W (s + 2 * j + 2) 0, W (s + 2 * 20 + 2 * no + 46 + 1) 0),
   ((![q 7, q 6, q 5, q 2, q 1, q 0, b 5], ![b 8, b 7, b 6, b 4, b 3, b 2], ![b 0, b 1, W (s + 2 * 20 + 2 * no + 27) 0]), fun j => W (s + 2 * 20 + 2 * no + 29 + 2 * j + 2) 0),
   fun j => W (s + 2 * 20 + 2 * no + 29) j)
/-- the two constant coordinates of pin j -/
noncomputable def conQ (j : Fin 14) : Fin 2 → fix Q 32 := have o : om cbQ j ∈ fix Q 32 := om_fix cantorQ (by omega); ![⟨_, o⟩, ⟨_, add_mem (mul_mem o o) o⟩]
/-- code values at the distinct points of w on low places -/
noncomputable def valQ {n} (k nv : ℕ) (w : List (Fin n)) (i : Fin w.toFinset.card) (l : MaskedHiding.Low) : fix Q 32 := ⟨(rs cbQ n k nv).gen (w.toFinset.equivFin.symm i).1 (lowIx l), rs_fix cantorQ _ _ _ _ _⟩
/-- the early tests before message number n, in closed form; w = the points -/
def EarlyT {m n'} (k nv p0 n0 n1 no n : ℕ) (w : List (Fin n')) (a : MaskedHiding.Coins Q m) : Prop :=
  MaskedHiding.T4 (valQ (n := n') k nv []) conQ a.1 ∧ (n0 ≤ n + (46 + 2 * no) → MaskedHiding.eqv a.2.1.1 (p0.testBit ·) ≠ 0) ∧
  (n0 ≤ n + 19 → Submodule.span (ZMod 2) (Set.range fun q : (Fin 7 → Bool) × (Fin 6 → Bool) => MaskedHiding.ringX a.2.2.1.1 q.1 q.2) = ⊤) ∧
  (n0 ≤ n + 2 → MaskedHiding.T2 a.2.2.1.1 a.2.2.2 a.2.2.1.2 ∧ MaskedHiding.T3 (fix Q 32) a.2.2.1.2) ∧ (n0 < n → a.2.1.2 ≠ 0 ∧ a.2.1.2 ≠ 1) ∧ (n1 ≤ n → MaskedHiding.T4 (valQ k nv w) conQ a.1)
end TowerProofs.ReferenceVerifier
