import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.Circuits.UniversalTopology
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.Background.Translation.PositionsFromStrings
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.IndependentFactors.RunningTime.RelabeledSetSystems
import ThreeXors.PublicKeys.KeyEncapsulation.RunningTimeOfChain
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import ThreeXors.ThinTables.RunningTime.ListingTreePaths
import ThreeXors.ThreeObjects.InvertingToDistinguishing.RandomLocalFunctions
import ThreeXors.ThreeObjects.InvertingToDistinguishing.ReadingKeysAndSamples

/-! # Hypergraphs as strings

The working definitions give the adversary a hypergraph as one string of bits. In Definition 15.1 it is a tuple of M
hyperedges, each a tuple of k positions. The two differ only in how the same bits are indexed, so passing between them
costs no gates, and preserves the uniform distribution and the outputs.

Hence one-wayness passes from strings to tuples (`one_way_from_strings`), and pseudorandomness passes in both directions
(`pseudorandom_from_strings`, `pseudorandom_to_strings`). -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace AnyPredicate
open Pke KeySearch
open ThreeXors (listOutputs outputBit pairs full_bits)
open CellTable (positionAt chunkAt bitAtBinary)
open LocalSamples (index_in_block_lt working_nth_of_lt)
open Pke.LocalGenerators (fools_iff)
variable {u k M : ℕ}

/-! ## The two notations -/

/-- A hypergraph as one string, hyperedge by hyperedge and position by position. -/
abbrev HypergraphString (u k M : ℕ) : Type := V (M * (k * (2 ^ u).log2))

/-- Sends (c, a, t) to the index, in that string, of bit t of position a of hyperedge c. -/
def hypergraphBitEquiv : Fin M × Fin k × Fin u ≃ Fin (M * (k * (2 ^ u).log2)) :=
  let inHyperedge : Fin k × Fin u ≃ Fin (k * (2 ^ u).log2) :=
    ((Equiv.refl _).prodCongr (finCongr Nat.log2_two_pow.symm)).trans finProdFinEquiv
  ((Equiv.refl _).prodCongr inHyperedge).trans finProdFinEquiv

/-- Cuts a string into M hyperedges, each with k positions of u bits. -/
def hypergraphOfString : HypergraphString u k M ≃ (Fin M → Hyperedge u k) where
  toFun z c a t := z (hypergraphBitEquiv (c, a, t))
  invFun A i := letI x := hypergraphBitEquiv.symm i; A x.1 x.2.1 x.2.2
  left_inv z := by simp
  right_inv A := by simp

/-- Cutting the string costs no gates. -/
theorem isProj_hypergraphOfString : IsProj (hypergraphOfString : HypergraphString u k M → _) :=
  .pi fun _ => .pi fun _ => .pi fun _ => .apply _

/-- Nor does writing a hypergraph as a string. -/
theorem isProj_hypergraphOfString_symm : IsProj (hypergraphOfString.symm : _ → HypergraphString u k M) := by
  have oneBit (c a t) : IsProj fun A : Fin M → Hyperedge u k => A c a t := by fun_prop
  exact .pi fun _ => oneBit _ _ _

/-- `keyOfString` as a bijection. -/
def keyOfStringEquiv : V (2 ^ u) ≃ Key u := (positionEquiv u).arrowCongr (.refl F2)

/-- Goldreich's function as the working definitions have it, for the hypergraph z and the key K. -/
def goldreichOnStrings (P : V k → F2) (z : HypergraphString u k M) (K : V (2 ^ u)) : V M :=
  listOutputs (outputBit P u) M (Sum.elim z K)

/-- The working definitions find position a of hyperedge c where `hypergraphOfString` does. -/
theorem positionAt_chunkAt (z : HypergraphString u k M) (c : Fin M) (a : Fin k) :
    positionAt (2 ^ u).log2 (chunkAt z c) a = hypergraphOfString z c a ∘ Fin.cast Nat.log2_two_pow := by
  funext t
  have inHyperedge := index_in_block_lt a t.2
  calc positionAt _ (chunkAt z c) a t
      = chunkAt z c ⟨_, inHyperedge⟩ := working_nth_of_lt (chunkAt z c) inHyperedge
    _ = z ⟨_, index_in_block_lt c inHyperedge⟩ := working_nth_of_lt z _
    _ = z (hypergraphBitEquiv (c, a, t.cast Nat.log2_two_pow)) :=
        congrArg z (Fin.ext (by simp [hypergraphBitEquiv, mul_comm, add_comm]))

/-- So they give the same outputs as Definition 15.1 does, for the hypergraph and the key that the strings stand for. -/
theorem goldreichOnStrings_eq (P : V k → F2) (z : HypergraphString u k M) (K : V (2 ^ u)) :
    goldreichOnStrings P z K = labs P (keyOfStringEquiv K) (hypergraphOfString z) := by
  have lookup {μ : ℕ} (length : μ = u) (v : V u) : bitAtBinary K (v ∘ Fin.cast length) = keyOfStringEquiv K v := by
    subst length
    exact bitAtBinary_eq K v
  funext c
  show (P fun a => bitAtBinary K (positionAt (2 ^ u).log2 (chunkAt z c) a)) = _
  simp only [positionAt_chunkAt, lookup, labs, edgeOutput]

/-! ## One-wayness -/

/-- One-wayness passes from strings to tuples, at one key length and with the same size. -/
theorem one_way_from_strings_at {P : V k → F2} {S : ℕ}
    (oneWay : ∀ A : _ → ThreeXors.Bits (Fin (2 ^ u)), ThreeXors.HasCircuit A S →
      ThreeXors.prob (pairs (ThreeXors.bits _) (ThreeXors.bits (2 ^ u))) (fun (z, K) =>
        let G := fun K => listOutputs (outputBit P u) M (Sum.elim z K)
        G (A (Sum.elim z (G K))) = G K) ≤ 1 / ((2 : ℕ) : Rat)) :
    Inv P u M S := fun A small => by
  -- An inverter for tuples becomes one for strings by renumbering its inputs and outputs.
  let onStrings (w : Fin (M * (k * (2 ^ u).log2)) ⊕ Fin M → F2) : V (2 ^ u) :=
    keyOfStringEquiv.symm (A (hypergraphOfString fun i => w (.inl i), fun c => w (.inr c)))
  have writeKey : IsProj (keyOfStringEquiv (u := u)).symm := .pi fun _ => .apply _
  have sameSize : HasCirc onStrings S :=
    writeKey.comp_circ (small.comp_proj ((isProj_hypergraphOfString.comp (by fun_prop)).prodMk (by fun_prop)))
  have rarely : ((unif (HypergraphString u k M × V (2 ^ u))).pr fun (z, K) =>
      goldreichOnStrings P z (onStrings (Sum.elim z (goldreichOnStrings P z K))) = goldreichOnStrings P z K) ≤
      1 / (2 : ℕ) :=
    prob_le_iff.1 ((ThreeXors.Bridge.prob_eq ((full_bits _).pairs (full_bits _)) _).trans_le
      (oneWay onStrings (ThreeXors.Split.circ_iff.2 sameSize)))
  -- The two inverters succeed together.
  rw [← law_bijective (hypergraphOfString.prodCongr keyOfStringEquiv).bijective, pr_law]
  simpa [onStrings, goldreichOnStrings_eq] using rarely

/-- Apply `one_way_from_strings_at` at every large key length and every allowed size. -/
theorem one_way_from_strings : OneWayOnTuples := fun _ _ _ _ ⟨N, oneWay⟩ =>
  ⟨N, fun u large j allowed => one_way_from_strings_at (oneWay u large j allowed)⟩

/-! ## Pseudorandomness -/

/-- At one key length, the two notations give the same notion of pseudorandomness. -/
theorem pseudorandom_on_strings_iff {P : V k → F2} {s : ℕ} {ε : ℝ} :
    (Pseudorandom s ε fun ω : HypergraphString u k M × V (2 ^ u) => (ω.1, goldreichOnStrings P ω.1 ω.2)) ↔
      PseudorandomOutputs P u M s ε := by
  refine ⟨fun onStrings => ?_, fun onTuples => ?_⟩
  · simpa [goldreichOnStrings_eq, PseudorandomOutputs] using
      pseudorandom_in_other_notation onStrings hypergraphOfString.symm keyOfStringEquiv.symm isProj_hypergraphOfString
  · simpa only [goldreichOnStrings_eq] using pseudorandom_in_other_notation (G := fun A x => labs P x A)
      onTuples hypergraphOfString keyOfStringEquiv isProj_hypergraphOfString_symm

/-- Apply `pseudorandom_on_strings_iff` at every large key length and every allowed size. -/
theorem pseudorandom_from_strings : PseudorandomOnTuples := fun _ _ _ P _ ⟨N, onStrings⟩ =>
  ⟨N, fun u large j allowed =>
    pseudorandom_on_strings_iff.1 ((fools_iff (X := goldreichOnStrings P)).1 (onStrings u large j allowed))⟩

/-- The same in the other direction. -/
theorem pseudorandom_to_strings : PseudorandomOnStrings := fun _ _ _ P _ ⟨N, onTuples⟩ =>
  ⟨N, fun u large j allowed =>
    (fools_iff (X := goldreichOnStrings P)).2 (pseudorandom_on_strings_iff.2 (onTuples u large j allowed))⟩

end AnyPredicate
