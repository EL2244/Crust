import MerklePuzzles.Merkle.Family
import MerklePuzzles.Method.Tables
import MerklePuzzles.Method.Modulo

/-!
# The function Φ is nearly injective (Lemma 10.2)

Where the value of `Φ` is defined, it is uniform. The sums of a random index at two hyperedges are independent, so the
two values rarely agree.
-/

noncomputable section
namespace MerklePuzzles

variable {F : Type} [Field F] {D κ : ℕ} {J C P : Type} [AddCommGroup J] [AddCommGroup P] [Fintype C]
  (H : Hypergraph J C P)

/-- The coordinates of `U` that remain when the masks have cleared the first `D`. -/
def residue (σ : Entry F D κ) : Fin κ → F := fun k => reduce (Fin.castAdd κ) σ.2 σ.1 (Fin.natAdd D k)

open Classical in
/-- The value of `Φ` at a hyperedge whose sums are `σ`. -/
def valueOfSums (σ : Entry F D κ) : Option (Fin κ → F) :=
  if IsUnit (pivots (Fin.castAdd κ) σ.2) then some (residue σ) else none

theorem Hypergraph.Φ_eq (s : Table C P (Entry F D κ)) (j : J) : H.Φ F D κ s j = valueOfSums (H.sum s j) := by
  classical
  refine ite_congr rfl (fun _ => congrArg some (funext fun k => ?_)) fun _ => rfl
  rw [residue, reduce, Pi.sub_apply (H.sum s j).1, Finset.sum_apply]
  rfl

/-! ## A vector is a combination of the masks plus its residue -/

/-- The vector `(0, y)`. -/
def padded (D : ℕ) (y : Fin κ → F) : Fin (D + κ) → F := Fin.append 0 y

/-- The residue of `z R + (0, y)` is `y`. -/
theorem residue_combination {R : Fin D → Fin (D + κ) → F} (h : IsUnit (pivots (Fin.castAdd κ) R)) (z : Fin D → F)
    (y : Fin κ → F) : residue (∑ i, z i • R i + padded D y, R) = y := by
  funext k
  exact (congrFun (reduce_combination_add h z (v := padded D y) (Fin.append_left 0 y)) _).trans (Fin.append_right 0 y k)

/-- Every vector has this form, in exactly one way. -/
theorem bijective_combination {R : Fin D → Fin (D + κ) → F} (h : IsUnit (pivots (Fin.castAdd κ) R)) :
    Function.Bijective fun p : (Fin D → F) × (Fin κ → F) => ∑ i, p.1 i • R i + padded D p.2 := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun u => (Matrix.vecMul (fun k => u (Fin.castAdd κ k)) (pivots (Fin.castAdd κ) R)⁻¹, residue (u, R)),
      fun p => Prod.ext ?_ (residue_combination h ..), fun u => ?_⟩
  · simp only [Pi.add_apply, padded, Fin.append_left, Pi.zero_apply, add_zero, coefficients_combination h]
  · have : padded D (residue (u, R)) = reduce (Fin.castAdd κ) R u := funext fun c => by
      induction c using Fin.addCases with
      | left k => exact (Fin.append_left ..).trans (reduce_pivot h u k).symm
      | right k => exact Fin.append_right ..
    simp only [this, reduce, add_sub_cancel]

variable [Fintype F]

open Classical in
/-- Where the value is defined, it is uniform, and independent of the masks and of the combination `z`. -/
theorem ex_valueOfSums (φ : Entry F D κ → (Fin κ → F) → ℝ) :
    ((unif (Entry F D κ)).ex fun σ => (valueOfSums σ).elim 0 (φ σ)) =
      (unif (Fin D → Fin (D + κ) → F)).ex fun R => if IsUnit (pivots (Fin.castAdd κ) R) then
        (unif (Fin D → F)).ex fun z => (unif (Fin κ → F)).ex fun y => φ (∑ i, z i • R i + padded D y, R) y else 0 := by
  rw [ex_unif_pair, Law.ex_comm]
  refine Law.ex_congr _ fun R => ?_
  by_cases h : IsUnit (pivots (Fin.castAdd κ) R)
  · rw [← ex_unif_comp (law_bijective (bijective_combination h)), ex_unif_pair]
    simp only [valueOfSums, ite_eq_left h, Option.elim, residue_combination h]
  · simp only [valueOfSums, ite_eq_right h, Option.elim, Law.ex_const]

/-- No value is more likely than a uniform one. -/
theorem pr_valueOfSums_le (y : Fin κ → F) :
    (unif (Entry F D κ)).pr (valueOfSums · = some y) ≤ 1 / (Fintype.card F : ℝ) ^ κ := by
  classical
  calc _ = (unif (Entry F D κ)).ex fun σ => (valueOfSums σ).elim 0 fun y' => if y' = y then 1 else 0 := by
        rw [Law.pr_eq]
        exact Law.ex_congr _ fun σ => by cases valueOfSums σ <;> simp
    _ ≤ _ := by
      rw [ex_valueOfSums]
      refine Law.ex_le_const _ fun R => ?_
      split_ifs
      · rw [Law.ex_const, ← Law.pr_eq, pr_unif_eq]; simp
      · positivity

/-! ## Near injectivity -/

namespace Hypergraph
variable [Finite P] {V : Type} [AddCommGroup V] [Finite V]

/-- The sum of a uniform table at a hyperedge is uniform. -/
theorem law_sum [Nonempty C] (j : J) : (law fun W : Table C P V => H.sum W j) = unif V := by
  classical
  obtain ⟨t⟩ := ‹Nonempty C›
  exact law_of_surjective (AddMonoidHom.mk' (fun W : Table C P V => H.sum W j) fun _ _ => Finset.sum_add_distrib)
    fun v => ⟨fun e => if e.1 = t then v else 0, by simp [sum]⟩

/-- The sums of a uniform table at two hyperedges are independent. -/
theorem law_sum_pair {j j' : J} (ne : j ≠ j') :
    (law fun W : Table C P V => (H.sum W j', H.sum W j)) = unif (V × V) := by
  classical
  obtain ⟨t, ht⟩ := not_forall.1 (mt (H.eq_of_place j j') ne)
  exact law_of_surjective (AddMonoidHom.mk' (fun W : Table C P V => (H.sum W j', H.sum W j))
      fun _ _ => Prod.ext Finset.sum_add_distrib Finset.sum_add_distrib)
    fun v => ⟨fun e => if e.1 = t then if e.2 = H.place t j' then v.1 else v.2 else 0, by simp [sum, ht]⟩

/-- **Lemma 10.2.** If there are `1 / β` times as many values as hyperedges, then Φ is `β`-almost injective. -/
theorem almostInjective [Nonempty C] [Finite J] {β : ℝ} (long : Nat.card J ≤ β * (Fintype.card F : ℝ) ^ κ) :
    AlmostInjective (H.Φ F D κ) β where
  defined j := by
    refine (quarter_le_pr_pivots (F := F) (Fin.castAdd_injective D κ)).trans_eq ?_
    rw [← pr_unif_snd (Ξ := Fin (D + κ) → F), ← pr_unif_comp (H.law_sum j)]
    exact Law.pr_congr _ fun s => by simp [Φ_eq, valueOfSums]
  collisions j j' ne := by
    have edges : (0 : ℝ) < Nat.card J := Nat.cast_pos.2 Nat.card_pos
    have field : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
    refine le_trans ?_ (show 1 / (Fintype.card F : ℝ) ^ κ ≤ _ by rwa [div_le_div_iff₀ (by positivity) edges, one_mul])
    -- Given the value at `j'`, the sums at `j` are still uniform.
    simp only [Φ_eq]
    refine (pr_unif_comp (H.law_sum_pair ne) fun σ : Entry F D κ × Entry F D κ =>
      valueOfSums σ.2 ≠ none ∧ valueOfSums σ.2 = valueOfSums σ.1).trans_le ?_
    rw [pr_unif_prod]
    refine Law.ex_le_const _ fun σ' => ?_
    dsimp only
    cases valueOfSums σ' with
    | none => rw [Law.pr_eq_zero _ fun _ h => h.1 h.2]; positivity
    | some y => exact (Law.pr_mono _ fun _ h => h.2).trans (pr_valueOfSums_le y)

end Hypergraph
end MerklePuzzles
