import ThreeXors.AnyPredicate.NoisyParities.TranslatingParityAssumption

/-! # The assumption on noisy local generators, translated

The assumption `NoisyGenerator` has a circuit that computes each position as an indicator vector. Here the positions are
converted to binary, which gives a generator in the sense of `Src` (`wireSt`).

This belongs to step 1 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke ThreeXors.Bridge ThreeXors.Split

/-- Converting all positions to binary raises the exponent of the circuit for the hypergraph by at most 6. -/
theorem position_decoding_size_le {k u m c : ℕ} (hk : k ≤ u) (hm : m ≤ 2 * u) (pos : 0 < u) :
    2 ^ m * (k * (u * 2 ^ u)) + 2 ^ (c * u) ≤ 2 ^ ((c + 6) * u) := by
  have pw {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have lt : u < 2 ^ u := Nat.lt_two_pow_self
  have a : 2 ^ m * (k * (u * 2 ^ u)) ≤ 2 ^ (2 * u) * (2 ^ u * (2 ^ u * 2 ^ u)) :=
    Nat.mul_le_mul (pw hm) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ lt.le))
  rw [← pow_add, ← pow_add, ← pow_add] at a
  have b := pw (show 2 * u + (u + (u + u)) ≤ c * u + 5 * u by omega)
  have d := pw (show c * u ≤ c * u + 5 * u by omega)
  have e := pw (show c * u + 5 * u + 1 ≤ (c + 6) * u by rw [add_mul]; omega)
  rw [pow_succ] at e
  omega

/-- At one key length, a noisy generator whose positions are computed as indicator vectors is one in the sense of `Src`.
Each bit of a position is a sum of indicator bits. -/
theorem src_of_indicator_positions {k u m p c S a b : ℕ} {ε : ℝ} (P : V k → F2) (hk : k ≤ u) (hm : m ≤ 2 * u)
    (pos : 0 < u) (place : V p → Fin (2 ^ m) → Fin k → Fin (2 ^ u))
    (circ : HasCirc (fun (w : V p) (q : Fin (2 ^ m) × Fin k × Fin (2 ^ u)) =>
      (if place w q.1 q.2.1 = q.2.2 then 1 else 0 : F2)) (2 ^ (c * u)))
    (sec : (law fun ω : V p × V (2 ^ u) × (Fin (2 ^ m) → Fin (b + 1)) =>
        (Sum.elim ω.1 fun i => (P fun l => ω.2.1 (place ω.1 i l)) + nz a (ω.2.2 i) : Fin p ⊕ Fin (2 ^ m) → F2)) ≈[S, ε]
      law fun ω : V p × V (2 ^ m) => (Sum.elim ω.1 ω.2 : Fin p ⊕ Fin (2 ^ m) → F2)) :
    Src P a b u m S (2 ^ ((c + 6) * u)) ε := by
  classical
  -- Name the positions and the samples by strings of bits.
  obtain ⟨eu⟩ : Nonempty (V u ≃ Fin (2 ^ u)) := ⟨Fintype.equivFinOfCardEq (by simp)⟩
  obtain ⟨em⟩ : Nonempty (V m ≃ Fin (2 ^ m)) := ⟨Fintype.equivFinOfCardEq (by simp)⟩
  refine ⟨V p, inferInstance, inferInstance, inferInstance, fun w i a => eu.symm (place w (em i) a), ?_, ?_⟩
  -- Bit t of a position is the sum of the indicators of all positions whose name has a 1 there.
  · have one (i : V m) (a : Fin k) (t : Fin u) : HasCirc (fun y : Fin (2 ^ m) × Fin k × Fin (2 ^ u) → F2 =>
        ∑ x : Fin (2 ^ u), (if eu.symm x t = 1 then y (em i, a, x) else 0 : F2)) (2 ^ u) := by
      refine (HasCirc.sum (s := 0) Finset.univ fun x _ => IsProj.hasCirc ?_).mono (by simp)
      by_cases h : eu.symm x t = 1
      · simp only [ite_eq_left h]; exact IsProj.apply _
      · simp only [ite_eq_right h]; exact IsProj.const _
    have all : HasCirc (fun (y : Fin (2 ^ m) × Fin k × Fin (2 ^ u) → F2) (i : V m) (a : Fin k) (t : Fin u) =>
        ∑ x : Fin (2 ^ u), (if eu.symm x t = 1 then y (em i, a, x) else 0 : F2)) (2 ^ m * (k * (u * 2 ^ u))) :=
      (HasCirc.pi_const fun i => HasCirc.pi_const fun a => HasCirc.pi_const fun t => one i a t).mono (by simp)
    refine ((all.comp circ).congr fun w => funext fun i => funext fun a => funext fun t => ?_).mono
      (position_decoding_size_le hk hm pos)
    rw [Finset.sum_eq_single_of_mem (place w (em i) a) (Finset.mem_univ _) fun x _ ne => by
      have z : (if place w (em i) a = x then 1 else 0 : F2) = 0 := ite_eq_right (Ne.symm ne)
      exact (if_congr Iff.rfl z rfl).trans (ite_self _)]
    have o : (if place w (em i) a = place w (em i) a then 1 else 0 : F2) = 1 := ite_eq_left rfl
    refine Eq.trans ?_ (if_congr Iff.rfl o rfl).symm
    generalize eu.symm (place w (em i) a) t = v
    revert v
    decide
  -- The samples are the same up to these names, for the distinguisher and for the coins.
  · have s1 := sec.map_proj
      (f := fun z : Fin p ⊕ Fin (2 ^ m) → F2 => ((fun t => z (.inl t), fun i => z (.inr (em i))) : V p × (V m → F2)))
      (by fun_prop)
    rw [law_map, law_map] at s1
    have l1 : (law fun q : V p × V (2 ^ m) => ((q.1, fun i => q.2 (em i)) : V p × (V m → F2))) = unif _ :=
      law_bijective ((Equiv.refl _).prodCongr (Equiv.arrowCongr em.symm (.refl F2))).bijective
    have l2 : (law fun q : V p × (V u → F2) × (V m → Fin (b + 1)) =>
        ((q.1, fun x => q.2.1 (eu.symm x), fun i => q.2.2 (em.symm i)) :
          V p × V (2 ^ u) × (Fin (2 ^ m) → Fin (b + 1)))) = unif _ :=
      law_bijective ((Equiv.refl _).prodCongr
        ((Equiv.arrowCongr eu (.refl F2)).prodCongr (Equiv.arrowCongr em (.refl _)))).bijective
    have s2 : Pseudorandom S ε fun ω : V p × V (2 ^ u) × (Fin (2 ^ m) → Fin (b + 1)) =>
        ((ω.1, fun i => (P fun l => ω.2.1 (place ω.1 (em i) l)) + nz a (ω.2.2 (em i))) : V p × (V m → F2)) := by
      unfold Pseudorandom
      rw [← l1]
      exact s1
    have s3 := s2.comp_key l2
    refine (congrArg (Pseudorandom S ε) (funext fun ω => ?_)).mp s3
    exact Prod.ext rfl (funext fun i => congrArg (fun j => _ + nz a (ω.2.2 j)) (em.symm_apply_apply i))

/-- Convert the positions to binary at every large key length. -/
theorem wireSt : GeneratorAssumptionTranslates := fun k d a b c e P L _ ⟨N, hN⟩ => ⟨N + k + 1, fun u hu j hj => by
  obtain ⟨p, place, circ, sec⟩ := hN u (by omega)
  have hm : u + u / d ≤ 2 * u := by have := Nat.div_le_self u d; omega
  exact src_of_indicator_positions P (by omega) hm (by omega) place (circ_iff.1 circ)
    (bi_law ((ThreeXors.full_bits p).pairs ((ThreeXors.full_bits _).pairs ((full_list_finRange (b + 1)).tuples _)))
      ((ThreeXors.full_bits p).pairs (ThreeXors.full_bits _)) _ _ (sec j hj))⟩

end NoisyParity
