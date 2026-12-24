import ThreeXors.AnyPredicate.ToParities.MinimalCharacter
import ThreeXors.AnyPredicate.ToParities.SearchAndDecisionProblems

/-! # The parity inside a predicate

Every randomized predicate with non-constant mean projects to a parity of some of its inputs, with noise of rate below
1/2 (`fourSt`). The other inputs are drawn uniformly, and the output passes through a random map that removes its
overall bias.

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyPredicate
open Pke KeySearch Finset Classical
open AnyPredicate (Hyperedge)

/-- Adding 1 to a random bit reverses its bias. -/
theorem pr_const_add_eq_one {Ω : Type} (μ : Law Ω) (X : Ω → F2) (c : F2) :
    (μ.pr fun a => c + X a = 1) = 1 / 2 + F2.sign c * ((μ.pr fun a => X a = 1) - 1 / 2) := by
  rcases F2.eq_zero_or_one c with rfl | rfl
  · simp only [zero_add]
    rw [F2.sign_zero]; ring
  · have e : ∀ a : F2, (1 + a = 1) = ¬a = 1 := fun a => propext (by revert a; decide)
    simp only [e]
    rw [Law.pr_not, F2.sign_one]; ring

/-- The inputs of the parity are the set S of `fo_min`. With probability 1/2 the map g keeps the output, and otherwise
it takes the complement of a fresh output on a uniform input, which cancels the overall bias. Then it adds the constant
that makes the noise rate less than 1/2. -/
theorem fourSt : PredicateContainsParity := fun k T _ _ P hP => by
  -- Take a smallest set S of inputs that matters, and list it as e.
  obtain ⟨S, β, pos, ne, h⟩ := fo_min (mean P) hP
  obtain ⟨r, hr⟩ : ∃ r, S.card = r + 1 := ⟨S.card - 1, by omega⟩
  obtain ⟨e, he⟩ : ∃ e : Fin (r + 1) ↪ Fin k, ∀ i, (∃ j, e j = i) ↔ i ∈ S := by
    have q : {i // i ∈ S} ≃ Fin (r + 1) := Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hr)
    exact ⟨⟨fun j => (q.symm j).1, fun a b x => q.symm.injective (Subtype.ext x)⟩, fun i =>
      ⟨fun ⟨j, x⟩ => x ▸ (q.symm j).2, fun x => ⟨q ⟨i, x⟩, congrArg Subtype.val (q.symm_apply_apply ⟨i, x⟩)⟩⟩⟩
  have sm (z : V k) : ∑ i ∈ S, z i = ∑ j, z (e j) := by
    have : S = univ.map e := Finset.ext fun i => by
      rw [← he, mem_map]
      exact ⟨fun ⟨j, x⟩ => ⟨j, mem_univ j, x⟩, fun ⟨j, _, x⟩ => ⟨j, x⟩⟩
    rw [this, sum_map]
  -- The constant σ gives the correlation the right sign.
  obtain ⟨σ, hσ⟩ : ∃ σ : F2, F2.sign σ * β < 0 := by
    rcases lt_or_gt_of_ne ne with x | x
    · exact ⟨0, by rw [F2.sign_zero]; linarith⟩
    · exact ⟨1, by rw [F2.sign_one]; linarith⟩
  -- The map g turns a mean m into 1/2 + (m - the overall mean)/2.
  let g : F2 → F2 × V k × T → F2 := fun y t => if t.1 = 0 then y else 1 + P t.2.1 t.2.2
  have g1 (y : F2) : ((unif (F2 × V k × T)).pr fun t => g y t = 1) =
      (1 / 2 - (unif (V k)).ex (mean P) / 2) + 1 / 2 * if y = 1 then 1 else 0 := by
    have a0 : ((unif (V k × T)).pr fun ω => g y (0, ω) = 1) = if y = 1 then 1 else 0 := by
      have e (ω : V k × T) : g y (0, ω) = y := ite_eq_left rfl
      simp only [e]
      rw [Law.pr_eq, Law.ex_const]
    have a1 : ((unif (V k × T)).pr fun ω => g y (1, ω) = 1) = 1 - (unif (V k)).ex (mean P) := by
      have e (ω : V k × T) : g y (1, ω) = 1 + P ω.1 ω.2 := ite_eq_right (show ¬(1 : F2) = 0 by decide)
      have m : ((unif (V k × T)).pr fun ω => P ω.1 ω.2 = 1) = (unif (V k)).ex (mean P) := pr_unif_prod _
      simp only [e]
      rw [pr_const_add_eq_one, m, F2.sign_one]; ring
    rw [pr_unif_prod, ex_unif_F2, a0, a1]; ring
  have g2 (z : V k) : ((unif (T × F2 × V k × T)).pr fun w => g (P z w.1) w.2 = 1) =
      (1 / 2 - (unif (V k)).ex (mean P) / 2) + 1 / 2 * mean P z := by
    rw [pr_unif_prod]
    refine (congrArg _ (funext fun t => g1 (P z t))).trans ?_
    rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
    rfl
  -- So with uniform bits outside S, the processed output has mean 1/2 ± β/2, according to the parity on S.
  have A (z : V k) : ((unif (V k × T × F2 × V k × T)).pr fun w =>
        σ + g (P (fun i => if ∃ j, e j = i then z i else w.1 i) w.2.1) w.2.2 = 1) =
      1 / 2 + F2.sign (∑ j, z (e j)) * (F2.sign σ * β / 2) := by
    have a : ((unif (V k × T × F2 × V k × T)).pr fun w =>
          g (P (fun i => if ∃ j, e j = i then z i else w.1 i) w.2.1) w.2.2 = 1) =
        (1 / 2 - (unif (V k)).ex (mean P) / 2) + 1 / 2 * meanOutside (mean P) S z := by
      rw [pr_unif_prod]
      refine (congrArg _ (funext fun w : V k => g2 fun i => if ∃ j, e j = i then z i else w i)).trans ?_
      rw [Law.ex_add, Law.ex_const, Law.ex_const_mul]
      unfold meanOutside
      refine congrArg _ (congrArg _ (congrArg _ (funext fun w => congrArg _ (funext fun i => ?_))))
      by_cases c : i ∈ S
      · rw [ite_eq_left c, ite_eq_left ((he i).2 c)]
      · rw [ite_eq_right c, ite_eq_right fun x => c ((he i).1 x)]
    have b : meanOutside (mean P) S z = (unif (V k)).ex (mean P) + F2.sign (∑ j, z (e j)) * β := by rw [← sm, ← h]; ring
    rw [pr_const_add_eq_one, a, b]; ring
  -- The noise is the processed output on the input 0.
  have A0 := A 0
  have z0 : ∑ j, (0 : V k) (e j) = 0 := sum_eq_zero fun _ _ => rfl
  rw [z0, F2.sign_zero] at A0
  refine ⟨r, e, F2 × V k × T, V k × T × F2 × V k × T, inferInstance, inferInstance, inferInstance, inferInstance,
    fun y t => σ + g y t,
    fun w => σ + g (P (fun i => if ∃ j, e j = i then (0 : V k) i else w.1 i) w.2.1) w.2.2,
    fun z => (A z).trans ?_, A0.trans_lt (by linarith)⟩
  refine Eq.trans ?_ (pr_const_add_eq_one (unif (V k × T × F2 × V k × T))
    (fun w => σ + g (P (fun i => if ∃ j, e j = i then (0 : V k) i else w.1 i) w.2.1) w.2.2) (∑ j, z (e j))).symm
  rw [A0]; ring

end NoisyPredicate
