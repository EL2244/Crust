import Froberg.CharacteristicTwo.SquareZeroTuples
/-!
# Adding a variable (Proposition 7.2, Step 1)

A tuple over Rₙ can be renamed into a tuple over Rₙ₊₁ that does not involve xⱼ, and modulo xⱼ this has the old
cokernel. Mixing the n + 1 tuples so obtained gives one that is as good modulo every variable.
-/
noncomputable section
namespace Froberg
open Module Submodule Matrix Filter ModSquares
open PowerSeries (coeff)

variable {F α ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] {n m d : ℕ}

/-! ## The cokernel modulo a variable -/

/-- The matrices `A i` together with xⱼ Id. If the `A i` have the cokernel C, then this family has C / xⱼ C. -/
def withVar (A : α → Matrix ι ι (ModSquares F n)) (j : Fin n) : Option α → Matrix ι ι (ModSquares F n)
  | none => var F j • 1
  | some i => A i

theorem withVar_none_mulVec (A : α → Matrix ι ι (ModSquares F n)) (j : Fin n) (v : ι → ModSquares F n) :
    withVar A j none *ᵥ v = var F j • v := by rw [withVar, smul_mulVec, one_mulVec]

theorem hasDegree_withVar {A : α → Matrix ι ι (ModSquares F n)} (hA : ∀ i, HasDegree (forms F n) (A i) d) (j : Fin n) :
    ∀ o, HasDegree (forms F n) (withVar A j o) (o.elim 1 fun _ => d)
  | none => hasDegree_scalar (var_mem j)
  | some i => hA i

/-- As xⱼ² = 0, the submodule xⱼ C is a quotient of C / xⱼ C. So HS(C) ≤ (1 + z) HS(C / xⱼ C). -/
theorem coeff_le_withVar {A : α → Matrix ι ι (ModSquares F n)} (hA : ∀ i, HasDegree (forms F n) (A i) d) (j : Fin n)
    (e : ℕ) : coeff (e + 1) (normalizedSeries (forms F n) A) ≤
      coeff (e + 1) (normalizedSeries (forms F n) (withVar A j)) +
        coeff e (normalizedSeries (forms F n) (withVar A j)) := by
  have degree := hasDegree_withVar hA j
  let I := images (free (forms F n) ι) (fun o => act F (withVar A j o)) fun o => o.elim 1 fun _ => d
  have : FiniteDimensional F (I (e + 1)) := finiteDimensional_of_le (images_le_component fun o => (degree o).raises)
  rw [coeff_normalizedSeries hA, coeff_normalizedSeries degree, coeff_normalizedSeries degree, ← add_div,
    ← Nat.cast_add]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
  refine (dimModulo_le_add _ (I (e + 1)) _).trans (Nat.add_le_add_left ?_ _)
  refine dimModulo_le_of_map (act F (withVar A j none)) (fun v _ hv => map_mem_of_mem_images _ hv ?_)
    fun E hE reached => images_le ?_
  · rintro (_ | i) c he b hb
    · simp [withVar_none_mulVec, smul_smul]
    · have := mem_images (G := free (forms F n) ι) (A := fun i => act F (A i)) (d := fun _ => d) (e := e + 1) i
        ((degree none).raises c b hb) (show c + 1 + d = e + 1 by have : c + d = e := he; omega)
      simp only [act_apply, withVar_none_mulVec, mulVec_smul] at this ⊢
      exact this
  · rintro (_ | i) c he b hb
    · obtain rfl : c = e := Nat.add_right_cancel (m := 1) he
      exact reached b hb
    · exact hE (mem_images (G := free (forms F n) ι) (A := fun i => act F (A i)) i hb he)

/-! ## Renaming the variables -/

variable (F) in
/-- Rename the variables so as to leave out xⱼ. -/
def skipVar (j : Fin (n + 1)) : ModSquares F n →ₐ[F] ModSquares F (n + 1) :=
  subst F (fun l => var F (j.succAboveEmb l)) fun _ => var_mul_self _

theorem skipVar_mono (j : Fin (n + 1)) (T : Finset (Fin n)) :
    skipVar F j (mono F T) = mono F (T.map j.succAboveEmb) := by rw [skipVar, subst_mono, mono, Finset.prod_map]

theorem skipVar_mem (j : Fin (n + 1)) {a : ModSquares F n} (ha : a ∈ forms F n d) :
    skipVar F j a ∈ forms F (n + 1) d :=
  forms_le (E := (forms F (n + 1) d).comap (skipVar F j).toLinearMap)
    (fun T hT => by simpa [skipVar_mono, hT] using mono_mem (F := F) (T.map j.succAboveEmb)) ha

/-- Modulo the variable that was left out, the renamed matrices have no more than the old cokernel. -/
theorem normalizedSeries_skipVar_le (A : α → Matrix ι ι (ModSquares F n)) (j : Fin (n + 1)) :
    normalizedSeries (forms F (n + 1)) (withVar (fun i => (A i).map (skipVar F j)) j) ≼
      normalizedSeries (forms F n) A := fun e => by
  let θ : (ι → ModSquares F n) →ₗ[F] ι → ModSquares F (n + 1) := (skipVar F j).toLinearMap.compLeft ι
  simp only [normalizedSeries, PowerSeries.coeff_mk]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
  refine dimModulo_le_of_map (V := free (forms F n) ι e) θ (fun _ _ hv => mem_comap.1 (span_le.2 ?_ hv))
    fun E hE reached => vectors_le fun k =>
      forms_le (E := E.comap (.single F (fun _ => ModSquares F (n + 1)) k)) fun T hT => ?_
  · rintro _ ⟨i, v, rfl⟩
    exact mem_comap.2 (subset_span ⟨some i, θ v, by ext; simp [θ, withVar, mulVec, dotProduct]⟩)
  change Pi.single k (mono F T) ∈ E
  by_cases hj : j ∈ T
  · refine hE (subset_span ⟨none, Pi.single k (mono F (T.erase j)), ?_⟩)
    rw [withVar_none_mulVec, ← Pi.single_smul, smul_eq_mul, mono, Finset.mul_prod_erase _ _ hj, mono]
  · obtain ⟨U, -, rfl⟩ := (Finset.subset_map_iff (s := T) (f := j.succAboveEmb) (t := .univ)).1 fun l hl =>
      (Fin.exists_succAbove_eq (ne_of_mem_of_not_mem hl hj)).elim fun l' h =>
        Finset.mem_map.2 ⟨l', Finset.mem_univ _, h⟩
    have : θ (Pi.single k (mono F U)) = Pi.single k (mono F (U.map j.succAboveEmb)) := by
      ext l
      by_cases h : l = k <;> simp [θ, h, skipVar_mono]
    rw [Finset.card_map] at hT
    exact this ▸ reached _ (single_mem_vectors k (hT ▸ mono_mem U))

/-! ## All variables at once -/

namespace SquareZeroTuple

/-- The normalized Hilbert series of C / xⱼ C, where C is the cokernel of the tuple. -/
def seriesModulo (A : SquareZeroTuple F n m d) (j : Fin n) : PowerSeries ℝ :=
  normalizedSeries (forms F n) (withVar A.matrix j)

/-- The same tuple in the variables other than xⱼ. -/
def skip (A : SquareZeroTuple F n m d) (j : Fin (n + 1)) : SquareZeroTuple F (n + 1) m d where
  size := A.size
  size_pos := A.size_pos
  matrix i := (skipVar F j).mapMatrix (A.matrix i)
  degree i a b := skipVar_mem j (A.degree i a b)
  commute i l := (A.commute i l).map _
  mul_self i := by rw [← map_mul, A.mul_self, map_zero]

variable [CharP F 2]

/-- Mixing commutes with reduction modulo a variable, because mixing xⱼ Id with xⱼ Id gives xⱼ Id. -/
theorem eventually_seriesModulo_mix_le (A B : SquareZeroTuple F n m d) (j : Fin n) : ∀ᶠ s in cofinite,
    (A.mix B s).seriesModulo j ≼ A.seriesModulo j ∧ (A.mix B s).seriesModulo j ≼ B.seriesModulo j := by
  filter_upwards [eventually_pencil_le finProdFinEquiv.symm (hasDegree_withVar (A := A.matrix) (d := d) A.degree j)
    (hasDegree_withVar (A := B.matrix) (d := d) B.degree j)] with s hs
  have : (fun o => pencil finProdFinEquiv.symm s (withVar A.matrix j o) (withVar B.matrix j o)) =
      withVar (fun i => pencil finProdFinEquiv.symm s (A.matrix i) (B.matrix i)) j := by
    funext o
    cases o with
    | none => simp only [withVar, pencil, map_smul, map_one, ← add_smul, sub_add_cancel, one_smul]
    | some i => rfl
  rw [this] at hs
  exact hs

/-- **Inequality (7.3).** Some tuple over Rₙ₊₁ is, modulo any one variable, as good as a given tuple over Rₙ. -/
theorem exists_add_variable [Infinite F] (A : SquareZeroTuple F n m d) :
    ∃ B : SquareZeroTuple F (n + 1) m d, ∀ j, B.seriesModulo j ≼ A.series := by
  suffices ∀ T : Finset (Fin (n + 1)), ∃ B : SquareZeroTuple F (n + 1) m d, ∀ j ∈ T, B.seriesModulo j ≼ A.series from
    (this .univ).imp fun _ h j => h j (Finset.mem_univ j)
  intro T
  induction T using Finset.cons_induction with
  | empty => exact ⟨A.skip 0, by simp⟩
  | cons l T _ ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨s, hs⟩ := (eventually_all.2 (eventually_seriesModulo_mix_le B (A.skip l))).exists
    refine ⟨B.mix (A.skip l) s, fun j hj => ?_⟩
    obtain rfl | hj := Finset.mem_cons.1 hj
    exacts [(hs j).2.trans (normalizedSeries_skipVar_le A.matrix j), (hs j).1.trans (hB j hj)]

end SquareZeroTuple
end Froberg
