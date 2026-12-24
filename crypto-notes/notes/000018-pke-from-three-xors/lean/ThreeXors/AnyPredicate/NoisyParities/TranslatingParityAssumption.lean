import ThreeXors.AnyPredicate.NoisyParities.NoisySamplesAndSteps
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.Background.Translation.SumsAndAffineForms
import ThreeXors.ThreeObjects.InvertingToDistinguishing.ReadingKeysAndSamples

/-! # The assumption on noisy parities, translated

The assumption `ParitiesPseudorandom` gives the distinguisher one string of bits, and takes probabilities over lists.
Here it becomes a statement about distributions of hypergraphs and samples (`inSt`).

This belongs to step 1 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke ThreeXors.Bridge ThreeXors.Split

/-- Let each of two lists contain every value of the coins once. Then fooling circuits over the lists is
indistinguishability of the distributions. -/
theorem bi_law {Ω Ω' κ : Type} [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω'] [Finite κ] {l : List Ω}
    {l' : List Ω'} (hl : ThreeXors.Full l) (hl' : ThreeXors.Full l') (X : Ω → κ → F2) (Y : Ω' → κ → F2) {S e : ℕ}
    (lk : Local.Fools (κ := κ) l X l' Y S e) : law X ≈[S, 1 / e] law Y := fun D hD => by
  have o := lk (fun z _ => D z) (circ_iff.2 ((HasCirc.pi_const (δ := fun _ : Unit => F2) fun _ => hD).mono (by simp)))
  rw [close_iff, ← ThreeXors.Bridge.prob_eq hl, ← ThreeXors.Bridge.prob_eq hl'] at o
  have o2 := (abs_prob_sub_le_iff (X := fun (ω : Ω) _ => D (X ω)) (Y := fun (ω : Ω') _ => D (Y ω)) (S := e)).1 (by
    simp only [unit_iff]
    exact o)
  rw [pr_law, pr_law]
  exact o2

/-- The list 0, …, n - 1 contains each value of a noise coin once. -/
theorem full_list_finRange (n : ℕ) : ThreeXors.Full (List.finRange n) := ⟨List.nodup_finRange _, List.mem_finRange⟩

/-- Noisy parities that are pseudorandom when written as one string, with a key indexed by numbers, are pseudorandom in
the sense of `Uni`. -/
theorem uni_of_bit_strings {u k M S a b : ℕ} {ε : ℝ}
    (sec : (law fun ω : (Fin M → Fin k → V u) × V (2 ^ u) × (Fin M → Fin (b + 1)) =>
        (Sum.elim (fun q : Fin M × Fin k × Fin u => ω.1 q.1 q.2.1 q.2.2) fun i =>
          (ThreeXors.sum k fun l => ThreeXors.nth ω.2.1 (ThreeXors.binaryValue (ω.1 i l))) + flip a (ω.2.2 i) :
          Fin M × Fin k × Fin u ⊕ Fin M → F2)) ≈[S, ε]
      law fun ω : (Fin M → Fin k → V u) × V M =>
        (Sum.elim (fun q : Fin M × Fin k × Fin u => ω.1 q.1 q.2.1 q.2.2) ω.2 : Fin M × Fin k × Fin u ⊕ Fin M → F2)) :
    Uni (xr k) a b u (Fin M) S ε := by
  -- The distinguisher reads the hypergraph and the samples off the string.
  have s1 := sec.map_proj (f := fun z : Fin M × Fin k × Fin u ⊕ Fin M → F2 =>
    ((fun i j t => z (.inl (i, j, t)), fun i => z (.inr i)) : (Fin M → Fin k → V u) × V M)) (by fun_prop)
  rw [law_map, law_map] at s1
  -- Index the key by strings of bits in place of numbers.
  have l2 : (law fun ω : (Fin M → Fin k → V u) × V (2 ^ u) × (Fin M → Fin (b + 1)) =>
      ((ω.1, KeySearch.keyOfString ω.2.1, ω.2.2) :
        (Fin M → Fin k → V u) × (V u → F2) × (Fin M → Fin (b + 1)))) = unif _ :=
    law_pair_unif (X := fun w : Fin M → Fin k → V u => w) law_id fun _ =>
      law_pair_unif (X := KeySearch.keyOfString)
        (Y := fun _ (y : Fin M → Fin (b + 1)) => y) KeySearch.keyOfString_uniform fun _ => law_id
  have l3 := law_comp l2 fun ω => ((ω.1, lab (xr k) a ω.1 ω.2.1 ω.2.2) : (Fin M → Fin k → V u) × V M)
  unfold Uni NoisySamplesPseudorandom Pseudorandom
  rw [← law_id (Ω := (Fin M → Fin k → V u) × V M)]
  refine (congrArg (fun μ => μ ≈[S, ε] _) ((law_congr fun ω => ?_).trans l3)).mp s1
  -- The parities are then the same.
  refine Prod.ext rfl (funext fun i => ?_)
  refine congrArg₂ (fun x y : F2 => x + y) ((sum_eq k _).trans ?_) rfl
  exact Finset.sum_congr rfl fun j _ => KeySearch.bitAtBinary_eq _ _

/-- Only the layout of the bits and the numbering of the key change. -/
theorem inSt : ParityAssumptionTranslates := fun k d a b L ⟨N, H⟩ => ⟨N, fun u hu j hj => by
  have f := ((ThreeXors.full_bits u).tuples k).tuples (2 ^ (u + u / d))
  have o := uni_of_bit_strings (a := a)
    (bi_law (f.pairs ((ThreeXors.full_bits (2 ^ u)).pairs ((full_list_finRange (b + 1)).tuples _)))
      (f.pairs (ThreeXors.full_bits _)) _ _ (H u hu j hj))
  exact o.mono le_rfl (by norm_num)⟩

end NoisyParity
