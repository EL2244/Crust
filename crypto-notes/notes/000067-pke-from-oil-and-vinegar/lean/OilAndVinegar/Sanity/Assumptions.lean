import OilAndVinegar.Corollary.Inversion
import OilAndVinegar.Corollary.Planted
import Shared.Algebra.Counting.Subspaces
import Shared.Complexity.Circuit.Boolean
import Shared.Cryptography.Spaces

/-!
# Tests of the assumptions

Nothing here is used by the proofs. These theorems check that the definitions of the keys mean what they say, and that
none of the assumptions is true or false for a silly reason: a circuit that is large enough to hold a table of
answers breaks it, and an attacker that ignores its input does not.
-/

noncomputable section
namespace OilAndVinegar.Sanity
open Complexity Corollary Cryptography Matrix Module Quadratic Submodule
open Fintype (card)

variable {F : Type} [Field F] {o n K : ℕ}

/-! ## The objects are the intended ones -/

/-- Lists of coefficients correspond one to one to Mathlib's quadratic forms, so a uniform list is a uniform form. -/
theorem coefficients_are_quadratic_forms : Function.Bijective (form : Quadratic F n → QuadraticForm F (Fin n → F)) :=
  ⟨form_injective, form_surjective⟩

/-- The matrix `p.polar` gives the polar form at all pairs of vectors. -/
theorem polar_is_polar_form (p : Quadratic F n) (x y : Fin n → F) :
    x ⬝ᵥ p.polar *ᵥ y = p.form (x + y) - p.form x - p.form y :=
  p.dotProduct_polar_mulVec x y

/-- The elements of every finite field can be written in the way that the statements ask for. -/
theorem field_can_be_written (F : Type) [Fintype F] : Nonempty (Coded F) ∧ ∃ _ : Bits F, Faithful F :=
  letI : Bits F := .comap (Fintype.equivFin F)
  ⟨⟨.ofFinite F⟩, inferInstance, ⟨(Faithful.inj (α := Fin (card F))).comp (Fintype.equivFin F).injective⟩⟩

variable [Fintype F]

/-- `randomSubspace` is uniform on the subspaces of dimension `o`. -/
theorem randomSubspace_is_uniform (le : o ≤ n) (O : Submodule F (Fin n → F)) :
    (randomSubspace F o n).mass O =
      if finrank F O = o then 1 / (Nat.card {W : Submodule F (Fin n → F) // finrank F W = o} : ℝ) else 0 := by
  have total : (Nat.card (Submodule F (Fin n → F)) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [randomSubspace, Law.mass_cond (pr_finrank_eq_pos le), mass_unif', pr_unif', div_div_div_cancel_right₀ total]

/-! ## The assumptions are about size -/

/-- Every instance has a solution, so a circuit that is large enough never fails. -/
theorem large_solver_never_fails [Bits F] [Faithful F] (type : FormType) (le : o ≤ n) :
    ∃ (solver : (Fin K → Matrix (Fin n) (Fin n) F) → Fin o → Fin n → F) (size : ℕ),
      HasCirc solver size ∧ failureRate F type solver = 0 := by
  have solvable (M) : ∃ B : Fin o → Fin n → F, M ∈ (randomForms F type o n K).support → IsSolution M B := by
    by_cases possible : M ∈ (randomForms F type o n K).support
    · obtain ⟨O, hO, hM⟩ := Law.mem_support_bind.1 (randomForms_eq (F := F) ▸ possible)
      obtain ⟨B, independent, rfl⟩ := O.exists_linearIndependent_span_eq ((mem_support_randomSubspace le).1 hO)
      exact ⟨B, fun _ => ⟨independent, fun u => (mem_support_unifIn.1 hM u).2⟩⟩
    · exact ⟨0, fun h => (possible h).elim⟩
  choose solver solves using solvable
  exact ⟨solver, _, HasCirc.table solver, Law.pr_eq_zero_iff.2 fun M possible => not_not.2 (solves M possible)⟩

/-- A circuit that is large enough almost always finds the planted oil space, and not just some solution. Large
signature keys meet the condition on `o`. -/
theorem large_finder_succeeds [Bits F] [Faithful F] (le : o ≤ n) (enough : 12 * n ≤ o * (o - 1)) :
    ∃ (finder : PublicKey F o n → Fin o → Fin n → F) (size : ℕ), HasCirc finder size ∧
      1 - o / (card F : ℝ) ^ n ≤ (randomKey F o n).pr fun key => span F (Set.range (finder key.2)) = key.1 := by
  obtain ⟨solver, -, -, never_fails⟩ := large_solver_never_fails (F := F) (K := o) (polarType F) le
  have finds := solver_finds_oilSpace le enough solver
  rw [never_fails, sub_zero, findRate] at finds
  exact ⟨fun P => solver (polarForms P), _, HasCirc.table _, sub_le_iff_le_add.2 finds⟩

/-- The same for a subspace that is planted in `K` bilinear forms. -/
theorem large_planted_finder_succeeds [Bits F] [Faithful F] (type : FormType) (le : o ≤ n)
    (enough : 12 * n ≤ K * (o - 1)) :
    ∃ (finder : (Fin K → Matrix (Fin n) (Fin n) F) → Fin o → Fin n → F) (size : ℕ), HasCirc finder size ∧
      1 - o / (card F : ℝ) ^ n ≤
        (plantedForms F type o n K).pr fun planted => span F (Set.range (finder planted.2)) = planted.1 := by
  obtain ⟨solver, size, circuit, never_fails⟩ := large_solver_never_fails (F := F) (K := K) type le
  have finds := solver_finds_plantedSpace (type := type) le enough solver
  rw [never_fails, sub_zero] at finds
  exact ⟨solver, size, circuit, sub_le_iff_le_add.2 finds⟩

/-- A circuit that is large enough always inverts the public map. -/
theorem large_inverter_succeeds [Bits F] [Faithful F] :
    ∃ size : ℕ, ∀ ε < 1, ¬OneWayFamily (randomPublicKey F o n) publicMap size ε := by
  let table (input : PublicKey F o n × (Fin o → F)) : Fin n → F := Function.invFun (publicMap input.1) input.2
  obtain ⟨size, circuit⟩ : ∃ size, HasCirc table size := ⟨_, HasCirc.table table⟩
  refine ⟨size, fun ε below_one one_way => below_one.not_ge (le_trans ?_ (one_way table circuit))⟩
  exact Law.const_le_ex _ fun P => (Law.pr_eq_one _ fun x => Function.invFun_eq ⟨x, rfl⟩).ge

/-- A circuit that is large enough often forges a signature, however the hash value is drawn. -/
theorem large_forger_succeeds [Bits F] [Faithful F] (room : o + 2 ≤ n) (hash : PublicKey F o n → Law (Fin o → F)) :
    ∃ (forger : PublicKey F o n × (Fin o → F) → Fin n → F) (size : ℕ), HasCirc forger size ∧
      3 / 16 ≤ (randomPublicKey F o n).ex fun P => (hash P).pr fun y => publicMap P (forger (P, y)) = y := by
  classical
  obtain ⟨x, often_good⟩ := exists_goodCoset (F := F) room
  refine ⟨fun input => Function.invFun (publicMap input.1) input.2, _, HasCirc.table _, often_good.trans ?_⟩
  rw [Law.pr_eq, randomPublicKey, Law.ex_map]
  refine Law.ex_mono_support _ fun ⟨O, P⟩ possible => ?_
  split_ifs with good
  · refine (Law.pr_eq_one _ fun y => ?_).ge
    obtain ⟨v, oil, solves⟩ := good (y - publicMap P x)
    refine Function.invFun_eq ⟨x + v, ?_⟩
    rw [publicMap_add ((of_mem_support_randomKey (by omega) possible).2 v oil), solves, add_sub_cancel]
  · exact Law.pr_nonneg ..

/-! ## Guessing does not break them -/

/-- There are at least `q ^ (o (n - o))` possible oil spaces. -/
theorem mass_randomSubspace_le (le : o ≤ n) (O : Submodule F (Fin n → F)) :
    (randomSubspace F o n).mass O ≤ 1 / (card F : ℝ) ^ (o * (n - o)) := by
  rw [randomSubspace_is_uniform le]
  split_ifs
  · rw [card_submodule_finrank_eq, finrank_fin_fun]
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast pow_le_gaussBinom (Fintype.one_lt_card (α := F)) le)
  · positivity

/-- **A fixed list of vectors hardly ever spans the oil space.** -/
theorem blind_finder_fails (le : o ≤ n) (B : Fin o → Fin n → F) :
    ((randomKey F o n).pr fun key => span F (Set.range B) = key.1) ≤ 1 / (card F : ℝ) ^ (o * (n - o)) := by
  have oil : (randomKey F o n).map Prod.fst = randomSubspace F o n := by simp [randomKey_eq]
  refine le_of_eq_of_le ?_ (mass_randomSubspace_le le (span F (Set.range B)))
  rw [← oil, Law.mass_map]
  exact Law.pr_congr _ fun _ => eq_comm

/-- The same for a subspace that is planted in bilinear forms. -/
theorem blind_planted_finder_fails (type : FormType) (le : o ≤ n) (B : Fin o → Fin n → F) :
    ((plantedForms F type o n K).pr fun planted => span F (Set.range B) = planted.1) ≤
      1 / (card F : ℝ) ^ (o * (n - o)) := by
  have planted : (plantedForms F type o n K).map Prod.fst = randomSubspace F o n := by simp [plantedForms_eq]
  refine le_of_eq_of_le ?_ (mass_randomSubspace_le le (span F (Set.range B)))
  rw [← planted, Law.mass_map]
  exact Law.pr_congr _ fun _ => eq_comm

/-- The forms of `plantedForms` have the distribution 𝒵(o; n, K). -/
theorem plantedForms_snd (type : FormType) : (plantedForms F type o n K).map Prod.snd = randomForms F type o n K := rfl

/-- If `B` does not span the oil space, then each form has `o - 1` uniform values on its span. -/
theorem pr_isSolution_le (type : FormType) {O : Submodule F (Fin n → F)} {B : Fin o → Fin n → F}
    (dimension : finrank F O = o) (ne : span F (Set.range B) ≠ O) :
    (unifIn (vanishingForms type K O)).pr (IsSolution · B) ≤ 1 / (card F : ℝ) ^ (K * (o - 1)) := by
  by_cases independent : LinearIndependent F B
  · have dimension' := (finrank_span_eq_card independent).trans (Fintype.card_fin o)
    obtain ⟨j, range, in_O, -⟩ := exists_atDistance ne (dimension'.trans dimension.symm)
    rw [Finset.mem_Icc] at range
    refine (Law.pr_mono _ fun M solution => solution.2).trans ?_
    simpa only [one_mul] using
      pr_vanishesOn_le (O := O) (O' := span F (Set.range B)) (a := 1) (b := o - 1) (by omega) (by omega)
  · exact (Law.pr_eq_zero _ fun M solution => independent solution.1).trans_le (by positivity)

/-- **A fixed list of vectors is hardly ever a solution.** -/
theorem blind_solver_fails (type : FormType) (le : o ≤ n) (B : Fin o → Fin n → F) :
    1 - failureRate F type (fun _ : Fin K → Matrix (Fin n) (Fin n) F => B) ≤
      1 / (card F : ℝ) ^ (K * (o - 1)) + 1 / (card F : ℝ) ^ (o * (n - o)) := by
  have rarely_lucky : ((randomSubspace F o n).pr fun O => ¬(finrank F O = o ∧ span F (Set.range B) ≠ O)) ≤
      (randomSubspace F o n).mass (span F (Set.range B)) :=
    Law.pr_mono_support _ fun O possible lucky =>
      by_contra fun ne => lucky ⟨(mem_support_randomSubspace le).1 possible, Ne.symm ne⟩
  rw [failureRate, Law.pr_not, sub_sub_cancel, randomForms_eq, Law.pr_bind]
  refine le_trans ?_ (add_le_add le_rfl (rarely_lucky.trans (mass_randomSubspace_le le _)))
  exact Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one ..) fun O wrong =>
    pr_isSolution_le type (not_not.1 wrong).1 (not_not.1 wrong).2

/-- For `x` outside the span of `O` and `guess`, the images of `x` and `guess` differ by a uniform vector, since a
multiple of the square of a linear function gives the difference any value. -/
theorem pr_same_image {O : Submodule F (Fin n → F)} {x guess : Fin n → F} (outside : x ∉ O ⊔ span F {guess}) :
    ((unifIn (vanishingKeys o O)).pr fun P => publicMap P guess = publicMap P x) = 1 / (card F : ℝ) ^ o := by
  obtain ⟨α, orthogonal, on_x⟩ := exists_mem_perp_dotProduct_eq_one outside
  rw [mem_perp] at orthogonal
  have uniform : ((unifIn (vanishingKeys o O)).map fun P => publicMap P x - publicMap P guess) = unif (Fin o → F) := by
    refine map_unifIn_eq_unif (fun P P' => by simp only [add_publicMap, add_sub_add_comm]) fun c => ?_
    obtain ⟨square, h_square⟩ :=
      form_surjective.comp_left fun u => c u • QuadraticMap.sq.comp (dotProductEquiv F (Fin n) α)
    have value (v) : publicMap square v = (v ⬝ᵥ α) ^ 2 • c := by
      funext u
      simp [publicMap, show (square u).form = _ from congrFun h_square u, dotProduct_comm α, sq, mul_comm]
    refine ⟨_, fun v oil => (value v).trans ?_, ?_⟩
    · simp [orthogonal v (mem_sup_left oil)]
    · simp [value, on_x, orthogonal guess (mem_sup_right (mem_span_singleton_self guess))]
  have zero := congrArg (Law.mass · 0) uniform
  simp only [Law.mass_map, mass_unif, sub_eq_zero, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at zero
  exact (Law.pr_congr _ fun _ => eq_comm).trans zero

/-- **A fixed point is hardly ever a preimage.** -/
theorem blind_inverter_fails (le : o ≤ n) (guess : Fin n → F) :
    ((randomPublicKey F o n).ex fun P => (unif (Fin n → F)).pr fun x => publicMap P guess = publicMap P x) ≤
      1 / (card F : ℝ) ^ o + 1 / (card F : ℝ) ^ (n - (o + 1)) := by
  simp only [randomPublicKey, randomKey_eq, Law.ex_map, Law.ex_bind]
  refine Law.ex_le_const_support _ fun O possible => ?_
  have small : finrank F ↥(O ⊔ span F {guess}) ≤ o + 1 := by
    rw [← (mem_support_randomSubspace le).1 possible]
    by_cases inside : guess ∈ O
    · rw [sup_eq_left.2 ((span_singleton_le_iff_mem ..).2 inside)]
      exact Nat.le_succ _
    · exact (finrank_sup_span_singleton inside).le
  have rarely_inside := (pr_mem_subspace (O ⊔ span F {guess})).trans_le
    (one_div_pow_le_one_div_pow_of_le one_lt_card.le (Nat.sub_le_sub_left small n))
  -- Draw `x` before the key.
  rw [← Law.pr_prod (unifIn _) _ fun p => publicMap p.1 guess = publicMap p.1 p.2, Law.pr_prod']
  refine le_trans ?_ (add_le_add le_rfl rarely_inside)
  exact Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one ..) fun x outside =>
    (pr_same_image outside).le

/-- **A point that is chosen before a uniform hash value is hardly ever a signature.** -/
theorem blind_forger_fails (guess : PublicKey F o n → Fin n → F) :
    ((randomPublicKey F o n).ex fun P => (unif (Fin o → F)).pr fun y => publicMap P (guess P) = y) ≤
      1 / (card F : ℝ) ^ o :=
  Law.ex_le_const_support _ fun P _ =>
    ((Law.pr_congr _ fun _ => eq_comm).trans (mass_unif (publicMap P (guess P)))).trans_le (by simp)

end OilAndVinegar.Sanity
