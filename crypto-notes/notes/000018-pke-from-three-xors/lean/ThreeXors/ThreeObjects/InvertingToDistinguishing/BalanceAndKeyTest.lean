import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.Circuits.UniversalTopology
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.Background.Translation.CircuitsSchemesAndMachines
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.IndependentFactors.RunningTime.RelabeledSetSystems
import ThreeXors.PublicKeys.KeyEncapsulation.RunningTimeOfChain
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import ThreeXors.ThinTables.RunningTime.ListingTreePaths
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys
import ThreeXors.ThreeObjects.InvertingToDistinguishing.RandomLocalFunctions
import ThreeXors.ThreeObjects.InvertingToDistinguishing.ReadingKeysAndSamples

/-! # Balance, sums of outputs, and testing a key

Three simple facts from Section 15.1.

* The signs of a balanced predicate have mean zero (`balanced_from_counting`).
* A sum of c outputs is one output of a larger predicate, as in Definition 15.2 (`sum_is_one_predicate`).
* If Goldreich's function is pseudorandom and stretches by two bits or more, then it is one-way, because a key can be
  tested against the outputs. This is Lemma 15.4(c) (`pseudorandom_gives_one_way`). -/

set_option synthInstance.maxSize 4096
namespace AnyPredicate
open Pke KeySearch
open Prediction (sg)
variable {u k M c : ℕ}

/-! ## Balance -/

/-- The sign of a bit b is 1 - 2b, so its mean is zero if the bit is 1 half of the time. -/
theorem balanced_from_counting : MeanSignZeroOfBalanced := fun k P balanced => by
  -- The working definition counts the strings in a list.
  have counted : (Notions.prob fun w : V k => P w = 1) = 1 / 2 :=
    (ThreeXors.Bridge.prob_eq (Ω := V k) (ThreeXors.full_bits k) _).trans balanced
  have sign (b : F2) : sg b = 1 - 2 * if b = 1 then (1 : ℝ) else 0 := by
    obtain rfl | rfl := F2.eq_zero_or_one b <;> norm_num [sg]
  calc ((unif (V k)).ex fun w => sg (P w))
      = 1 - 2 * (unif (V k)).pr fun w => P w = 1 := by
        simp only [sign, Law.ex_sub, Law.ex_const, Law.ex_const_mul, Law.pr_eq]
    _ = 0 := by rw [← Pke.prob_eq, counted]; norm_num

/-! ## Sums of outputs -/

/-- The predicate of Definition 15.2: the sum of P over c consecutive groups of k bits. -/
def sumOfPredicateCopies (c : ℕ) (P : V k → F2) (w : V (c * k)) : F2 :=
  ∑ a : Fin c, P fun l => w (finProdFinEquiv (a, l))

/-- A hyperedge for that predicate is a c-tuple of hyperedges for P. -/
def splitLongHyperedges : (Fin M → Hyperedge u (c * k)) ≃ (Fin M → Fin c → Hyperedge u k) where
  toFun A i a l := A i (finProdFinEquiv (a, l))
  invFun W i p := W i (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  left_inv A := by simp only [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv W := by simp only [Equiv.symm_apply_apply]

/-- The two generators differ only in how the positions are grouped, and regrouping them costs no gates. -/
theorem sum_is_one_predicate : SumsAreOutputs := fun k c P =>
  ⟨sumOfPredicateCopies c P, fun u m _ _ sums =>
    pseudorandom_in_other_notation (G := fun (W : Fin m → Fin c → Hyperedge u k) x i => ∑ a, edgeOutput P x (W i a))
      sums splitLongHyperedges (.refl _) (by dsimp only [splitLongHyperedges, Equiv.coe_fn_symm_mk]; fun_prop)⟩

/-! ## Testing a key -/

/-- Lemma 15.4(a), the size of Goldreich's function: each of the M outputs takes k lookups in the key and one in the
truth table of P. The hypergraph z and the key x are both parts of the circuit's input. -/
theorem hasCirc_goldreich {α : Type} [Bits α] (P : V k → F2) {z : α → Fin M → Hyperedge u k} {x : α → Key u}
    (hz : IsProj z) (hx : IsProj x) :
    HasCirc (fun a => labs P (x a) (z a)) (M * (2 ^ k * (k + 2) + k * (2 ^ u * (u + 2)))) :=
  (HasCirc.pi_const fun i : Fin M => hasCirc_edgeOutput P (a := fun a => z a i) (by fun_prop) hx).mono (by simp)

/-- If there are two more outputs than key bits, then at most a quarter of all strings are the outputs of some key. -/
theorem pr_some_key_fits_le (P : V k → F2) (stretches : 2 ^ u + 2 ≤ M) :
    ((unif (EdgesWithOutputs u k M)).pr fun w => ∃ x, w.2 = labs P x w.1) ≤ 1 / 4 := by
  have fewKeys : (2 : ℝ) ^ len (Key u) ≤ 1 / 4 * 2 ^ len (V M) :=
    calc (2 : ℝ) ^ len (Key u) = 1 / 4 * 2 ^ (len (Key u) + 2) := by ring
      _ ≤ 1 / 4 * 2 ^ len (V M) := by gcongr <;> simp [stretches]
  rw [pr_unif_prod]
  exact Law.ex_le_const _ fun A => pr_mem_range_le fewKeys fun x => labs P x A

/-- Lemma 15.4(c). The distinguisher runs the inverter and accepts if its key gives the outputs. It accepts at most a
quarter of all strings, so the inverter succeeds with probability at most 1/4 + 1/4. -/
theorem pseudorandom_gives_one_way : OneWayOfPseudorandom := by
  refine ⟨10, fun u k M s τ P hu hk hM stretches pseudorandom inverter small => ?_⟩
  have distinguisher :
      HasCirc (fun w => if KeyFitsSamples P w (inverter w) then (1 : F2) else 0) (s + 2 ^ (10 * τ + 10)) :=
    small.share ((hasCirc_keyFitsSamples P hu hk hM).mono (raise_exponent _ le_rfl))
  have onUniform : ((unif (EdgesWithOutputs u k M)).pr fun w => KeyFitsSamples P w (inverter w)) ≤ 1 / 4 :=
    (Law.pr_mono _ fun w fits => ⟨inverter w, Eq.symm fits⟩).trans (pr_some_key_fits_le P stretches)
  have close := le_of_abs_le (pseudorandom _ distinguisher)
  simp only [pr_law, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at close
  exact (sub_le_iff_le_add.1 close).trans (by linarith)

end AnyPredicate
