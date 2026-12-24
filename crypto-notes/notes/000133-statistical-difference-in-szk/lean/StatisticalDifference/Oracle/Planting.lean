import StatisticalDifference.Definitions
import StatisticalDifference.Definitions.Oracles
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Cryptography.Efficient
import Shared.Cryptography.Ideal.Simulation
import Shared.Probability.Coupling

/-!
# Planting a pair of functions in an oracle

A pair `C` of functions on `m` bits is written into the part of the oracle that has not yet been fixed. Two circuits of size
`poly(m)`, which do not depend on `C`, read it back. They form an instance of Statistical Difference with the distance of `C`.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography Filter Shared Topology

/-- The two oracles agree on the strings that are shorter than `L`. -/
def AgreeBelow (L : ℕ) (O O' : Oracle) : Prop := ∀ w, w.length < L → O w = O' w

variable {m : ℕ} (O : Oracle) (L : ℕ)

/-- In the product topology, a neighbourhood of an oracle is given by fixing its answers to the short questions. -/
theorem hasBasis_nhds_oracle : (𝓝 O).HasBasis (fun _ => True) fun L => {O' | AgreeBelow L O' O} := by
  simp only [nhds_pi, nhds_discrete]
  refine (hasBasis_pi_pure O).to_hasBasis (fun asked finite => ?_) fun L _ => ⟨_, List.finite_length_lt Bool L, fun _ h => h⟩
  obtain ⟨L, longest⟩ := (finite.image List.length).bddAbove
  exact ⟨L + 1, trivial, fun _ agree w mem => agree w (Nat.lt_succ_of_le (longest ⟨w, mem, rfl⟩))⟩

/-- Bit number `i` of `C_b(r)`, with truth values for bits. -/
def FunctionPair.bit (C : FunctionPair m) (b : F2) (r : Fin m → Bool) (i : ℕ) : Bool :=
  (List.ofFn (C (b, fun j => if r j then 1 else 0))).getD i 0 = 1

/-- The oracle `O` with `C` written over its long strings. A string of length `L + m + 2 i + b` that begins with `r` asks for bit
number `i` of `C_b(r)`. -/
def planted (C : FunctionPair m) : Oracle := fun w =>
  let k : ℕ := w.length - (L + m)
  if w.length < L + m then O w else C.bit k (fun j => w.getD j false) (k / 2)

theorem agreeBelow_planted (C : FunctionPair m) : AgreeBelow L (planted O L C) O := fun _ short => ite_eq_left (by omega)

/-- Each answer depends on one value of the pair. -/
theorem hasQueries_planted (w : List Bool) : HasQueries (fun C : FunctionPair m => planted O L C w) 1 :=
  (HasQueries.query _).map fun y : Str m =>
    if w.length < L + m then O w else (List.ofFn y).getD ((w.length - (L + m)) / 2) 0 = 1

/-- The gate that asks for bit number `i` of `C_b(r)`. The wires after the inputs only give the question its length. -/
def lookupGate (L m : ℕ) (b : F2) (i : ℕ) : OracleGate := ⟨true, List.range (L + m + (2 * i + b.val))⟩

/-- The two circuits that evaluate a planted pair. -/
abbrev lookup (L m : ℕ) : OracleCircuitPair where
  inputs := m
  outputs := m
  gates b := (List.range m).map (lookupGate L m b)
  out _ i := m + i

theorem polyBounded_codeLength_lookup : PolyBounded fun m => codeLength (lookup L m) :=
  have written : PTime enc (lookup L) := by polytime
  polyBounded_of_pbound written.codeLength.pbound

/-! The circuits read only the planted part of the oracle, so they behave alike with all oracles near it. -/

variable {O L} {O' : Oracle} {C : FunctionPair m} (agree : AgreeBelow (L + 3 * m) O' (planted O L C))
include agree

theorem value_lookupGate (b : F2) {i : ℕ} (lt : i < m) (x : Fin m → Bool) (rest : List Bool) :
    (lookupGate L m b i).value O' (List.ofFn x ++ rest) = C.bit b x i := by
  have input (j : Fin m) :
      ((List.range (L + m + (2 * i + b.val))).map fun i => (List.ofFn x ++ rest).getD i false).getD j false = x j := by
    simp [List.getElem?_range (show j < L + m + (2 * i + b.val) by omega), List.getElem?_append_left]
  have parity : ((2 * i + b.val : ℕ) : F2) = b := by simp [show (2 : F2) = 0 from rfl]
  have := ZMod.val_lt b
  refine (agree _ (by simp only [lookupGate, List.length_map, List.length_range]; omega)).trans ?_
  simp only [lookupGate, planted, List.length_map, List.length_range, Nat.add_sub_cancel_left, input, parity]
  rw [ite_eq_right (by omega), show (2 * i + b.val) / 2 = i by omega]

theorem run_lookup (b : F2) (x : Fin m → Bool) (i : Fin m) : (lookup L m).run O' b x i = C.bit b x i := by
  have values (k : ℕ) (le : k ≤ m) :
      ((List.range k).map (lookupGate L m b)).foldl (fun earlier g => earlier ++ [g.value O' earlier]) (List.ofFn x) =
        List.ofFn x ++ (List.range k).map (C.bit b x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.range_succ, List.map_append, List.foldl_append, ih (by omega), List.map_cons, List.map_nil,
        List.foldl_cons, List.foldl_nil, value_lookupGate agree b le, List.append_assoc]
  simp [OracleCircuitPair.run, values, List.getElem?_append_right]

theorem distance_lookup : (lookup L m).distance O' = C.distance := by
  let bit : Bool ≃ F2 := ⟨fun x => if x then 1 else 0, fun y => y = 1, by decide, by decide⟩
  let bits : (Fin m → Bool) ≃ Str m := .piCongrRight fun _ => bit
  have output (b : F2) : law ((lookup L m).run O' b) = (C.output b).map bits.symm := by
    refine (congrArg law ?_).trans (law_comp (law_bijective bits.bijective) fun r => bits.symm (C (b, r)))
    funext x i
    rw [run_lookup agree]
    exact show _ = decide (C (b, fun j => if x j then 1 else 0) i = 1) by simp [FunctionPair.bit]
  rw [OracleCircuitPair.distance, output, output]
  exact statDist_map_of_injective _ _ bits.symm.injective

end StatisticalDifference
