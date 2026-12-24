import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.Circuits.UniversalTopology
import ThreeXors.Background.Probability.XorLemmaForGenerators
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.IndependentFactors.RunningTime.RelabeledSetSystems
import ThreeXors.PublicKeys.KeyEncapsulation.RunningTimeOfChain
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import ThreeXors.ThinTables.RunningTime.ListingTreePaths
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys
import ThreeXors.ThreeObjects.InvertingToDistinguishing.RandomLocalFunctions

/-! # A generator with small advantage

Lemma 15.6, with parts (a) and (b) of Lemma 15.4. Suppose that Goldreich's function is pseudorandom with advantage 1/4.
Add up its outputs for ν independent hypergraphs and keys. By the XOR lemma the advantage falls to 2^-E, and if there
are enough outputs then the sum is still twice as long as all the keys together. The proof of Theorem 16.1 lengthens the
labels with this generator. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace AnyPredicate
open Pke KeySearch Finset
variable {u k ν l M : ℕ}

/-! ## Two facts about Goldreich's function -/

/-- **Lemma 15.4(a).** The size of Goldreich's function when both the hypergraph z and the key x are read from the
input. Each of the M outputs takes k lookups in the key and one in the truth table of P. -/
theorem hasCirc_goldreich_function {α : Type} [Bits α] (P : V k → F2) {z : α → Fin M → Hyperedge u k} {x : α → Key u}
    (hz : IsProj z) (hx : IsProj x) :
    HasCirc (fun a => AnyPredicate.labs P (x a) (z a)) (M * (2 ^ k * (k + 2) + k * (2 ^ u * (u + 2)))) := by
  have lookup (i : Fin M) (j : Fin k) : HasCirc (fun a => x a (z a i j)) (2 ^ u * (u + 2)) :=
    (HasCirc.lookup (s := 0) (t := 0) hx.hasCirc (IsProj.hasCirc (by fun_prop))).mono (by simp)
  exact (HasCirc.pi_const fun i => (HasCirc.table P).comp (.pi_const (lookup i))).mono (by simp)

/-- The first half of **Lemma 15.4(b).** Dropping the last hyperedges with their outputs needs no gates, and leaves a
uniform hypergraph. -/
theorem pseudorandom_outputs_monotone : PseudorandomOutputsMonotone := by
  intro u k M M' s s' ε ε' P hM hs hε pseudorandom
  have uniform (α : Type) [Finite α] [Nonempty α] :
      (law fun (z : Fin M → α) (i : Fin M') => z (i.castLE hM)) = unif _ := law_restrict (Fin.castLE_injective hM)
  have shorter := Pseudorandom.map_proj pseudorandom (by fun_prop)
    (hu := law_pair_unif (uniform (Hyperedge u k)) fun _ => uniform F2)
  rw [PseudorandomOutputs, Pseudorandom, ← law_comp (law_pair_unif (uniform (Hyperedge u k)) fun _ => law_id)]
  exact shorter.mono hs hε

/-! ## The sum of ν copies -/

/-- The generator of Lemma 15.6: the sum of ν copies of Goldreich's function. Its public index is a list of ν
hypergraphs, and e cuts its seed of l bits into ν keys. -/
def summedGenerator (P : V k → F2) (e : Fin ν × V u ≃ Fin l) (ω : (Fin ν → Fin M → Hyperedge u k) × V l) : V M :=
  ∑ i, AnyPredicate.labs P (fun a => ω.2 (e (i, a))) (ω.1 i)

/-- A public index and a seed of `summedGenerator` are the same as a hypergraph and a key for each of the ν copies. -/
def splitIntoCopies (e : Fin ν × V u ≃ Fin l) :
    (Fin ν → Fin M → Hyperedge u k) × V l ≃ (Fin ν → (Fin M → Hyperedge u k) × Key u) where
  toFun ω i := (ω.1 i, fun a => ω.2 (e (i, a)))
  invFun z := (fun i => (z i).1, fun j => (z (e.symm j).1).2 (e.symm j).2)
  left_inv ω := by simp
  right_inv z := by simp

/-- Adding up the copies lowers the advantage from 1/4 to 2^-E, by the XOR lemma for generators (Lemma 12.29). -/
theorem summedGenerator_pseudorandom {τ E K K' : ℕ} (P : V k → F2) (e : Fin ν × V u ≃ Fin l)
    (hM : M ≤ 2 ^ τ) (hν : ν ≤ 2 ^ τ) (hE : E + τ + 3 ≤ ν) (hK : K' + 6 * E + 14 * τ + 30 ≤ K)
    (h : PseudorandomOutputs P u M (2 ^ K) (1 / 4)) :
    Pseudorandom (2 ^ K') (1 / 2 ^ E) fun ω : (Fin ν → Fin M → Hyperedge u k) × V l =>
      (ω.1, summedGenerator P e ω) := by
  unfold PseudorandomOutputs at h
  have uniform : (law fun ω : (Fin M → Hyperedge u k) × Key u => ω.1) = unif _ :=
    (law_fst fun z : Fin M → Hyperedge u k => z).trans law_id
  have summed := LocalGenerators.xor_lemma_for_generators _ _ M ν τ E K K' _ _ hM hν hE hK uniform h
  convert summed.comp_key (law_bijective (splitIntoCopies e).bijective) using 1
  rfl

/-- The size of the generator. Each copy costs one evaluation of Goldreich's function and M additions. -/
theorem hasCirc_summedGenerator (P : V k → F2) (e : Fin ν × V u ≃ Fin l) :
    HasCirc (summedGenerator (M := M) P e) (ν * (M * (2 ^ k * (k + 2) + k * (2 ^ u * (u + 2))) + M)) :=
  (HasCirc.sum univ fun i _ => hasCirc_goldreich_function P (by fun_prop) (by fun_prop)).mono (by simp)

/-- **Lemma 15.6.** Take `summedGenerator` with twice as many outputs as its seed has bits. Its size and the length of
its public index are at most 2^(5τ + 5). -/
theorem outputs_give_strong_generator : OutputsGiveStrongGenerator := by
  intro u k ν τ E K K' P hu hk hM hE hK pseudorandom
  obtain ⟨e⟩ : Nonempty (Fin ν × V u ≃ Fin (ν * 2 ^ u)) := ⟨Fintype.equivFinOfCardEq (by simp)⟩
  have hν : ν ≤ 2 ^ τ := (Nat.le_mul_of_pos_right ν u.two_pow_pos).trans (by omega)
  have secure := summedGenerator_pseudorandom P e hM hν hE hK pseudorandom
  generalize 2 * (ν * 2 ^ u) = M at hM secure ⊢
  -- Every number in the two sizes is at most N = 2^τ, and the bound is 32 N⁵.
  have key_le : 2 ^ u ≤ 2 ^ τ := Nat.pow_le_pow_right two_pos hu
  have table_le : 2 ^ k ≤ 2 ^ τ := Nat.pow_le_pow_right two_pos (by omega)
  rw [show 2 ^ (5 * τ + 5) = 32 * (2 ^ τ) ^ 5 by ring]
  generalize 2 ^ τ = N at hM hν key_le table_le ⊢
  have u_lt : u < N := Nat.lt_two_pow_self.trans_le key_le
  have k_lt : k < N := Nat.lt_two_pow_self.trans_le table_le
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt u_lt)
  refine ⟨_, _, inferInstance, inferInstance, summedGenerator P e, ?_, (hasCirc_summedGenerator P e).mono ?_, secure⟩
  · simp only [len_fun, len_F2, Fintype.card_fin]
    grw [hν, hM, k_lt.le, u_lt.le]
    ring_nf
    omega
  · grw [hν, hM, table_le, key_le, k_lt.le, u_lt.le]
    ring_nf
    omega

end AnyPredicate
