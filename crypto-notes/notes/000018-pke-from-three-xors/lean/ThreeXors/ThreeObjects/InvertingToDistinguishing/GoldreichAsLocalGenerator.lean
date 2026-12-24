import ThreeXors.Background.Translation.IndexingBitStrings
import ThreeXors.Background.Translation.PositionsFromStrings
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys
import ThreeXors.ThreeObjects.InvertingToDistinguishing.RandomLocalFunctions

/-! # Goldreich's function as a local generator

A form of Lemma 15.4(d). With the hypergraph as public index, Goldreich's function is a collection of local maps
(Definition 12.30) whose index map has size 2^(6u). So if its outputs are pseudorandom given the hypergraph, it is a
local generator (`goldreich_is_local_generator`). -/

namespace AnyPredicate
open Pke
open CellTable (positionAt chunkAt)
open Pke.LocalGenerators (isProj_position_in_block binaryValue_lt_two_pow)
variable {u k M : ℕ}

/-! ## The positions -/

/-- The number, below 2^u, of the position whose binary digits are b. -/
def positionNumber (u : ℕ) (b : V (2 ^ u).log2) : Fin (2 ^ u) :=
  ⟨ThreeXors.binaryValue b, (binaryValue_lt_two_pow b).trans_eq (by rw [Nat.log2_two_pow])⟩

/-- The position that argument a of output i reads, when the hypergraph is written as the string w. -/
def positionRead (w : V (M * (k * (2 ^ u).log2))) (i : Fin M) (a : Fin k) : Fin (2 ^ u) :=
  positionNumber u (positionAt (2 ^ u).log2 (chunkAt w i) a)

/-- The local map with these positions, and with the predicate P at every output, is Goldreich's function. -/
theorem local_map_eq_listOutputs (P : ThreeXors.Bits (Fin k) → Fin 2)
    (w : ThreeXors.Bits (Fin (M * (k * (2 ^ u).log2)))) (x : ThreeXors.Bits (Fin (2 ^ u))) :
    (fun i => P fun a => x (positionRead w i a)) = ThreeXors.listOutputs (ThreeXors.outputBit P u) M (Sum.elim w x) :=
  funext fun i => congrArg P (funext fun a => (LocalSamples.working_nth_of_lt x (positionRead w i a).2).symm)

/-! ## The index map -/

/-- For each output i, the index map gives an indicator vector for each of its k positions, and the truth table of P. -/
def goldreichIndexMap (u M : ℕ) (P : V k → F2) (w : V (M * (k * (2 ^ u).log2))) :
    Fin M × (Fin k × Fin (2 ^ u) ⊕ Fin (ThreeXors.bits k).length) → F2 :=
  fun (i, q) => q.elim (fun (a, v) => if positionRead w i a = v then 1 else 0) fun z => P (ThreeXors.bits k)[z]

/-- Each indicator bit is a function of the u digits of one position, and the truth table is a constant. -/
theorem hasCirc_goldreichIndexMap (u M : ℕ) (P : V k → F2) :
    HasCirc (goldreichIndexMap u M P) (M * (k * 2 ^ u * (2 ^ u * (u + 2)))) := by
  have indicator (v : Fin (2 ^ u)) :
      HasCirc (fun b => if positionNumber u b = v then (1 : F2) else 0) (2 ^ u * (u + 2)) :=
    (HasCirc.table _).mono (by simp)
  have oneBit : ∀ q, HasCirc (goldreichIndexMap u M P · q) (q.2.elim (fun _ => 2 ^ u * (u + 2)) fun _ => 0)
    | (i, .inl (a, v)) => (indicator v).comp_proj (isProj_position_in_block i a)
    | (_, .inr z) => (IsProj.const (P (ThreeXors.bits k)[z])).hasCirc
  exact (HasCirc.pi oneBit).mono (by simp [Fintype.sum_prod_type])

/-- With n = 2^u and at most n² outputs, that size is at most n⁶. -/
theorem goldreich_index_map_small (d : ℕ) (large : k < u) :
    2 ^ (u + u / d) * (k * 2 ^ u * (2 ^ u * (u + 2))) ≤ 2 ^ (6 * u) := by
  have : u < 2 ^ u := Nat.lt_two_pow_self
  have arguments : k * (u + 2) ≤ (2 ^ u) ^ 2 := by nlinarith
  have outputs : 2 ^ (u / d) ≤ 2 ^ u := Nat.pow_le_pow_right two_pos (Nat.div_le_self u d)
  calc 2 ^ (u + u / d) * (k * 2 ^ u * (2 ^ u * (u + 2)))
      = (2 ^ u) ^ 3 * (2 ^ (u / d) * (k * (u + 2))) := by ring
    _ ≤ (2 ^ u) ^ 3 * (2 ^ u * (2 ^ u) ^ 2) := by gcongr _ * (?_ * ?_)
    _ = 2 ^ (6 * u) := by ring

/-! ## The generator -/

/-- The hypergraph is the public index and every output has the predicate P. The generator's distinguisher then sees
exactly what the distinguisher for Goldreich's function sees. -/
theorem goldreich_is_local_generator : GoldreichIsLocalGenerator := by
  intro k d e P L ⟨N, pseudorandom⟩
  refine ⟨N + k + 3, fun u large => ⟨_, positionRead, fun _ _ => P, ?indexMap, fun j allowed => ?secure⟩⟩
  case indexMap =>
    exact ThreeXors.Split.circ_iff.2 ((hasCirc_goldreichIndexMap u _ P).mono (goldreich_index_map_small d (by omega)))
  case secure =>
    convert pseudorandom u (by omega) j allowed using 2 with ⟨w, x⟩
    exact congrArg (Sum.elim w) (local_map_eq_listOutputs P w x)

end AnyPredicate
