import ConstantNoise.Compression.Uniform

/-! # The solution at a coded leaf is uniform among all solutions

A coded leaf solves one equation for each of its f forced positions, and takes the entries outside the pivots from the coins.
If the forced rows are independent, there are f pivots, and the other entries parametrize the solutions. -/

noncomputable section
namespace ConstantNoise.Compression
open Finset Classical
variable {l g : ℕ} {G : Fin l → Str g} {forced : Finset (Fin l)}

/-- The entries outside the pivots determine a solution, from the last column backwards. -/
theorem eq_of_same_free {z z' : Str g} (rows : ∀ i ∈ forced, G i ⬝ᵥ z = G i ⬝ᵥ z')
    (free : ∀ c, ¬ IsPivot G forced c → z c = z' c) : z = z' := by
  funext p
  induction p using WellFoundedGT.induction with | _ p later =>
  by_cases pivot : IsPivot G forced p
  swap
  · exact free p pivot
  obtain ⟨S, sub, one, earlier⟩ := pivot
  have zero : ∑ c, syndrome S G c * (z c - z' c) = 0 := by
    simp only [syndrome, Finset.sum_apply, sum_mul]
    rw [sum_comm]
    exact sum_eq_zero fun i hi => by simpa only [mul_sub, sum_sub_distrib, sub_eq_zero, dotProduct] using rows i (sub hi)
  have others (c) (ne : c ≠ p) : syndrome S G c * (z c - z' c) = 0 := by
    rcases ne.lt_or_gt with lt | gt
    · rw [earlier c lt, zero_mul]
    · rw [later c gt, sub_self, mul_zero]
  rwa [Fintype.sum_eq_single p others, one, one_mul, sub_eq_zero] at zero

/-- A sum of forced rows that is zero at the pivots is zero. -/
theorem syndrome_eq_zero {S : Finset (Fin l)} (sub : S ⊆ forced) (h : ∀ c, IsPivot G forced c → syndrome S G c = 0) :
    syndrome S G = 0 := by
  funext c
  induction c using WellFoundedLT.induction with | _ c earlier =>
  exact (syndrome S G c).eq_zero_or_one.elim id fun one => h c ⟨S, sub, one, earlier⟩

variable (independent : ¬ Dependent G forced)
include independent

/-- The forced rows are still independent in the columns of the pivots, so there are at least f pivots. -/
theorem card_le_pivots : forced.card ≤ Fintype.card {c // IsPivot G forced c} := by
  have still : LinearIndepOn F2 (fun i (c : {c // IsPivot G forced c}) => G i c) forced := by
    refine linearIndepOn_finset_iff.2 fun a zero => linearIndepOn_finset_iff.1 (not_not.1 independent) a ?_
    rw [Complexity.F2.sum_smul_eq] at zero ⊢
    exact syndrome_eq_zero (filter_subset _ _) fun c pivot => by simpa [syndrome] using congrFun zero ⟨c, pivot⟩
  simpa using still.fintype_card_le_finrank

/-- By counting, there is a solution for all right-hand sides and all free entries. -/
theorem solveForced_spec (side : Str l) (free : Str g) :
    (∀ i ∈ forced, G i ⬝ᵥ solveForced G forced side free = side i) ∧
      ∀ c, ¬ IsPivot G forced c → solveForced G forced side free c = free c := by
  let data (z : Str g) : (forced → F2) × ({c // ¬ IsPivot G forced c} → F2) := (fun i => G i ⬝ᵥ z, fun c => z c)
  have injective : Function.Injective data := fun z z' e =>
    eq_of_same_free (fun i hi => congrArg (·.1 ⟨i, hi⟩) e) fun c hc => congrArg (·.2 ⟨c, hc⟩) e
  have bijective : Function.Bijective data := by
    refine (Fintype.bijective_iff_injective_and_card data).2 ⟨injective, (Fintype.card_le_of_injective _ injective).antisymm ?_⟩
    have many := card_le_pivots independent
    have few := Fintype.card_subtype_le (IsPivot G forced)
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_coe, Fintype.card_subtype_compl,
      Fintype.card_fin, ← pow_add] at few ⊢
    exact Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨z, e⟩ := bijective.2 (fun i => side i, fun c => free c)
  exact epsilon_spec (p := fun z => (∀ i ∈ forced, G i ⬝ᵥ z = side i) ∧ ∀ c, ¬ IsPivot G forced c → z c = free c)
    ⟨z, fun i hi => congrArg (·.1 ⟨i, hi⟩) e, fun c hc => congrArg (·.2 ⟨c, hc⟩) e⟩

theorem solveForced_eq {side : Str l} {free z : Str g} (rows : ∀ i ∈ forced, G i ⬝ᵥ z = side i)
    (rest : ∀ c, ¬ IsPivot G forced c → z c = free c) : solveForced G forced side free = z :=
  have spec := solveForced_spec independent side free
  eq_of_same_free (fun i hi => (spec.1 i hi).trans (rows i hi).symm) fun c hc => (spec.2 c hc).trans (rest c hc).symm

/-- If the right-hand sides are uniform too, then the solution is uniform. -/
theorem law_solveForced : (law fun p : Str l × Str g => solveForced G forced p.1 p.2) = unif _ := by
  have spec := solveForced_spec independent
  refine law_of_surjective (.mk' (fun p : Str l × Str g => solveForced G forced p.1 p.2) fun p q => ?_) fun z => ?_
  · exact solveForced_eq independent (fun i hi => by simp [dotProduct_add, (spec _ _).1 i hi])
      fun c hc => by simp [(spec _ _).2 c hc]
  · exact ⟨(fun i => G i ⬝ᵥ z, z), solveForced_eq independent (fun _ _ => rfl) fun _ _ => rfl⟩

/-- With uniform free entries, each solution is 2^f times as likely as under the uniform law. -/
theorem ex_solveForced (side : Str l) (φ : Str g → ℝ) :
    ((unif (Str g)).ex fun free => φ (solveForced G forced side free)) =
      (unif (Str g)).ex fun z => (∏ i ∈ forced, if G i ⬝ᵥ z = side i then 2 else 0) * φ z := by
  have term (side' : Str l) (free : Str g) :
      (∏ i ∈ forced, if G i ⬝ᵥ solveForced G forced side' free = side i then 2 else 0) * φ (solveForced G forced side' free) =
        (∏ i ∈ forced, if side' i = side i then (2 : ℝ) else 0) * φ (solveForced G forced side free) := by
    obtain ⟨rows, rest⟩ := solveForced_spec independent side' free
    rw [prod_congr rfl fun i hi => by rw [rows i hi]]
    by_cases same : ∀ i ∈ forced, side' i = side i
    · rw [solveForced_eq independent (side := side) (fun i hi => (rows i hi).trans (same i hi)) rest]
    · obtain ⟨i, hi, ne⟩ := not_forall₂.1 same
      rw [prod_eq_zero hi (ite_eq_right ne), zero_mul, zero_mul]
  have mean : ((unif (Str l)).ex fun side' => ∏ i ∈ forced, if side' i = side i then (2 : ℝ) else 0) = 1 := by
    rw [unif_fun (Fin l), Law.ex_pi_prod_finset _ _ fun i x => if x = side i then 2 else 0]
    exact prod_eq_one fun i _ => by simp [ex_unif]
  symm
  rw [← ex_unif_comp (law_solveForced independent), ex_unif_pair]
  simp only [term]
  rw [Law.ex_congr _ fun side' => Law.ex_const_mul _ _ _, Law.ex_mul_const, mean, one_mul]

end ConstantNoise.Compression
