import SearchToDecision.Codes.RandomCodes

/-!
# A solver has to look at the second code

A solver that does not is only guessing, and a random monomial map almost never takes a random code to itself. Already the
image of one codeword falls outside the code.
-/

noncomputable section
namespace SearchToDecision
open Matrix LinearCode
open Fintype (card)

variable {F : Type} [Field F] [Fintype F] {n k : ℕ}

/-- A random monomial map rarely multiplies a random word by `c`, since each nonzero entry determines one of the scalars. -/
theorem pr_eigenvector_le (c : F) : 𝔼 v : Fin n → F, ℙ[g : MonomialMap F (Fin n), v ᵥ* g.matrix = c • v] ≤ (2 / card F) ^ n := by
  classical
  let chance (a : F) : ℝ := if a = 0 then 1 else 1 / card Fˣ
  have scalar (a b : F) : ℙ[γ : Fˣ, a * γ = b] ≤ chance a := by
    by_cases zero : a = 0
    · exact (Law.pr_le_one ..).trans (ite_eq_left zero).ge
    · rw [pr_unif, show chance a = _ from ite_eq_right zero]
      gcongr
      exact Nat.cast_le_one.2 (Finset.card_le_one.2 fun γ h γ' h' =>
        Units.ext (mul_left_cancel₀ zero ((Finset.mem_filter.1 h).2.trans (Finset.mem_filter.1 h').2.symm)))
  have word (v : Fin n → F) : ℙ[g : MonomialMap F (Fin n), v ᵥ* g.matrix = c • v] ≤ ∏ j, chance (v j) := by
    let parts : Equiv.Perm (Fin n) × (Fin n → Fˣ) ≃ MonomialMap F (Fin n) :=
      ⟨fun p => ⟨p.1, p.2⟩, fun g => (g.perm, g.scalar), fun _ => rfl, fun _ => rfl⟩
    rw [← pr_unif_equiv parts, pr_unif_prod]
    refine Law.ex_le_const _ fun π => ?_
    calc _ = ℙ[γ : Fin n → Fˣ, ∀ j, v (π j) * γ j = c * v j] := Law.pr_congr _ fun γ => by simp [funext_iff, parts]
      _ = ∏ j, ℙ[γ : Fˣ, v (π j) * γ = c * v j] := by rw [unif_pi, Law.pr_pi_forall _ fun j (γ : Fˣ) => v (π j) * γ = c * v j]
      _ ≤ ∏ j, chance (v (π j)) := Finset.prod_le_prod₀ (fun _ _ => Law.pr_nonneg ..) fun _ _ => scalar _ _
      _ = _ := Equiv.prod_comp π fun j => chance (v j)
  have average : 𝔼 a, chance a = 2 / card F := by
    have field : (0 : ℝ) < card F - 1 := sub_pos.2 (Nat.one_lt_cast.2 Fintype.one_lt_card)
    rw [Law.ex_ite, pr_unif_eq, Fintype.card_units, Nat.cast_pred Fintype.card_pos]
    field_simp
    norm_num
  refine (Law.ex_mono _ word).trans_eq ?_
  rw [ex_unif_prod fun _ : Fin n => chance, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← average]

theorem pr_automorphism_le (row : Fin k) :
    𝔼 Y : Matrix (Fin k) (Fin n) F, ℙ[g : MonomialMap F (Fin n), g.image (ofGenerator Y) = ofGenerator Y] ≤
      (card F : ℝ) ^ k / (card F : ℝ) ^ n + card F * (2 / card F) ^ n := by
  -- The image of the chosen row is a combination that uses another row, or else a multiple of the row itself.
  have split (Y : Matrix (Fin k) (Fin n) F) (g : MonomialMap F (Fin n)) (same : g.image (ofGenerator Y) = ofGenerator Y) :
      (∃ x : Fin k → F, (∃ i ≠ row, x i ≠ 0) ∧ x ᵥ* Y = Y row ᵥ* g.matrix) ∨ ∃ c : F, Y row ᵥ* g.matrix = c • Y row := by
    obtain ⟨x, combination⟩ := mem_ofGenerator.1 (same.le (MonomialMap.mem_image.2 ⟨_, row_mem_ofGenerator Y row, rfl⟩))
    refine (em (∃ i ≠ row, x i ≠ 0)).imp (fun other => ⟨x, other, combination⟩) fun none => ⟨x row, ?_⟩
    rw [← combination, Matrix.vecMul_eq_sum]
    exact Fintype.sum_eq_single row fun i ne => by rw [of_not_not fun h => none ⟨i, ne, h⟩, zero_smul]
  refine (Law.ex_mono _ fun Y => Law.pr_le_add _ (split Y)).trans ((Law.ex_add ..).trans_le (add_le_add ?_ ?_))
  · refine (Law.ex_comm ..).trans_le (Law.ex_le_const _ fun g : MonomialMap F (Fin n) => ?_)
    refine (Law.pr_exists_le_card_mul_const (unif (Matrix (Fin k) (Fin n) F)) (p := 1 / card (Fin n → F))
      (E := fun (x : Fin k → F) Y => (∃ i ≠ row, x i ≠ 0) ∧ x ᵥ* Y = Y row ᵥ* g.matrix) fun x => ?_).trans
      (by simp [div_eq_mul_inv])
    by_cases other : ∃ i ≠ row, x i ≠ 0
    · obtain ⟨i, ne, nonzero⟩ := other
      let difference : Matrix (Fin k) (Fin n) F →+ (Fin n → F) := .mk' (fun Y => x ᵥ* Y - Y row ᵥ* g.matrix) fun Y Y' => by
        rw [vecMul_add, show (Y + Y') row = Y row + Y' row from rfl, add_vecMul, add_sub_add_comm]
      have onto : Function.Surjective difference := fun w =>
        ⟨of fun r j => if r = i then w j / x i else 0,
          by ext j; simp [difference, ne.symm, vecMul, dotProduct, mul_div_cancel₀ _ nonzero]⟩
      rw [← pr_unif_eq (0 : Fin n → F), ← pr_unif_comp (law_of_surjective difference onto)]
      exact Law.pr_mono _ fun Y h => sub_eq_zero.2 h.2
    · exact (Law.pr_eq_zero _ fun _ h => other h.1).trans_le (by positivity)
  · refine (Law.ex_mono _ fun Y => Law.pr_exists_le ..).trans ?_
    rw [Law.ex_sum, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun c _ => le_of_eq_of_le ?_ (pr_eigenvector_le c)
    exact mean_surjective (fun Y : Matrix (Fin k) (Fin n) F => Y row) (fun _ _ => rfl) (fun v => ⟨of fun _ => v, rfl⟩)
      fun v => ℙ[g : MonomialMap F (Fin n), v ᵥ* g.matrix = c • v]

/-- A solver that reads only the first code, such as a constant one, succeeds with exponentially small probability. -/
theorem success_of_first_code_le (pos : 0 < k) (lt : k < n) (A : Matrix (Fin k) (Fin n) F → MonomialMap F (Fin n)) :
    success (fun x : Input F n k => A x.1) ≤ 2 * ((card F : ℝ) ^ k / (card F : ℝ) ^ n + card F * (2 / card F) ^ n) := by
  let fixed (C : LinearCode F (Fin n)) : ℝ := ℙ[g : MonomialMap F (Fin n), g.image C = C]
  have guessing : success (fun x : Input F n k => A x.1) = (randomCode F n k).ex fixed := by
    refine (randomCode F n k).ex_congr fun C => ?_
    refine (pr_unif_comp (law_mul_right (A (echelon k C))) fun g => (A (echelon k C)).image C = g.image C).symm.trans ?_
    exact Law.pr_congr _ fun g => by rw [← MonomialMap.image_image, (MonomialMap.image_injective _).eq_iff, eq_comm]
  have matrices : ℙ[Y : Matrix (Fin k) (Fin n) F, Y.rank = k] * (randomCode F n k).ex fixed ≤
      𝔼 Y : Matrix (Fin k) (Fin n) F, fixed (ofGenerator Y) := by
    rw [← mean_if_full_rank lt.le]
    exact Law.ex_mono _ fun Y => by split; exacts [le_rfl, Law.pr_nonneg ..]
  have half := mul_le_mul_of_nonneg_right (half_le_pr_full_rank F lt)
    ((randomCode F n k).ex_nonneg fixed fun _ => Law.pr_nonneg ..)
  linarith [(half.trans matrices).trans (pr_automorphism_le ⟨0, pos⟩)]

end SearchToDecision
