import PlainMinRank.Sanity.Noise

/-!
# The noise of support learning may have exactly one support

Debris-Alazard, Gaborit, Neveu and Ruatta draw a uniform subspace of dimension `r`, and then each noise matrix uniformly among
those whose column space is that subspace (their Definition 5). Uniform factors of full rank give exactly this law.
-/

noncomputable section
namespace PlainMinRank.Sanity
open Complexity Cryptography Filter Matrix Module Shared

variable {m b r : ℕ}

/-- The column space. -/
abbrev columnSpace (E : Mat m b) : Submodule F2 (Str m) := LinearMap.range E.mulVecLin

/-- Support learning with noise whose column space is exactly a uniform subspace of dimension `r`. -/
def supportLearningOnSubspace (m b K r v : ℕ) : Law ((Fin K → Mat m b) × (Fin v → Mat m b)) := do
  let A ← unif (Fin K → Mat m b)
  let s ← unif (Fin v → Str K)
  let V ← (unif (Submodule F2 (Str m))).cond (finrank F2 · = r)
  let E ← ((unif (Mat m b)).cond (columnSpace · = V)).iid (Fin v)
  return (A, fun i => codeword A (s i) + E i)

theorem exists_tall (fits : r ≤ m) : Nonempty {L : Mat m r // L.rank = r} :=
  (exists_cols_rank_eq (A := (1 : Mat m m)) (by simpa using fits)).elim fun _ h => ⟨⟨_, h⟩⟩

theorem exists_wide (fits : r ≤ b) : Nonempty {R : Mat r b // R.rank = r} :=
  (exists_tall fits).map fun L => ⟨L.1ᵀ, L.1.rank_transpose.trans L.2⟩

/-- The column space of a uniform left factor of full rank is a uniform subspace. -/
theorem law_columnSpace (fits : r ≤ m) :
    ((unif (Mat m r)).cond (·.rank = r)).map columnSpace = (unif (Submodule F2 (Str m))).cond (finrank F2 · = r) := by
  have := exists_tall fits
  let X (L : {L : Mat m r // L.rank = r}) : {V : Submodule F2 (Str m) // finrank F2 V = r} := ⟨columnSpace L.1, L.2⟩
  have : Nonempty {V : Submodule F2 (Str m) // finrank F2 V = r} := this.map X
  rw [unif_cond_eq_law, unif_cond_eq_law]
  refine law_comp (e := X) (law_eq_unif_of_symm fun V W => ?_) Subtype.val
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (LinearEquiv.ofFinrankEq W.1 V.1 (W.2.trans V.2.symm))
  have onto : W.1.map g.toLinearMap = V.1 := Submodule.eq_of_le_of_finrank_eq
    (Submodule.map_le_iff_le_comap.2 fun x hx => by simpa [← hg ⟨x, hx⟩] using (LinearEquiv.ofFinrankEq W.1 V.1 _ ⟨x, hx⟩).2)
    ((g.finrank_map_eq _).trans (W.2.trans V.2.symm))
  let G : (Mat m m)ˣ := ⟨LinearMap.toMatrix' g.toLinearMap, LinearMap.toMatrix' g.symm.toLinearMap,
    by simp [← LinearMap.toMatrix'_comp], by simp [← LinearMap.toMatrix'_comp]⟩
  refine ⟨⟨fun L => ⟨G.val * L.1, (rank_unit_mul G _).trans L.2⟩,
    fun L => ⟨G⁻¹.val * L.1, (rank_unit_mul G⁻¹ _).trans L.2⟩, fun L => Subtype.ext ?_, fun L => Subtype.ext ?_⟩, fun L => ?_⟩
  · simp only [← Matrix.mul_assoc, G.inv_mul, Matrix.one_mul]
  · simp only [← Matrix.mul_assoc, G.mul_inv, Matrix.one_mul]
  have moved : columnSpace (G.val * L.1) = (columnSpace L.1).map g.toLinearMap := by
    rw [columnSpace, mulVecLin_mul, LinearMap.range_comp, ← toLin'_apply' G.val, toLin'_toMatrix']
  simp only [Subtype.ext_iff, X, Equiv.coe_fn_mk, moved, ← onto]
  exact (Submodule.map_injective_of_injective g.injective).eq_iff

/-- Given a left factor of full rank, a uniform right factor of full rank makes a uniform matrix with the same column space. -/
theorem law_mul {L : Mat m r} (full : L.rank = r) (fits : r ≤ b) :
    ((unif (Mat r b)).cond (·.rank = r)).map (L * ·) = (unif (Mat m b)).cond (columnSpace · = columnSpace L) := by
  have := exists_wide fits
  have rank (R : Mat r b) : (L * R).rank = R.rank := rank_mul_eq_right_of_rank_eq (full.trans (Fintype.card_fin r).symm) R
  let X (R : {R : Mat r b // R.rank = r}) : {E : Mat m b // columnSpace E = columnSpace L} :=
    ⟨L * R.1, Submodule.eq_of_le_of_finrank_eq (range_mulVecLin_mul_le L R.1) ((rank R.1).trans (R.2.trans full.symm))⟩
  have : Nonempty {E : Mat m b // columnSpace E = columnSpace L} := this.map X
  obtain ⟨L', inverse⟩ := rank_eq_card_width_iff_exists_left_inverse.1 (full.trans (Fintype.card_fin r).symm)
  rw [unif_cond_eq_law, unif_cond_eq_law]
  refine law_comp (e := X) (law_bijective ⟨fun R R' same => Subtype.ext ?_, fun E => ?_⟩) Subtype.val
  · simpa only [X, ← Matrix.mul_assoc, inverse, Matrix.one_mul] using congrArg (L' * ·.1) same
  · obtain ⟨R, eq⟩ := range_mulVecLin_le_iff.1 E.2.le
    have same : (L * R).rank = L.rank := congrArg (fun V : Submodule F2 (Str m) => finrank F2 V) (eq ▸ E.2)
    exact ⟨⟨R, (rank R).symm.trans (same.trans full)⟩, Subtype.ext eq.symm⟩

theorem supportLearning_close_to_subspace (K v : ℕ) (rows : r ≤ m) (cols : r ≤ b) :
    Close (2 ^ r / 2 ^ m + v * (2 ^ r / 2 ^ b)) (supportLearning m b K r v) (supportLearningOnSubspace m b K r v) := by
  have left : Close (2 ^ r / 2 ^ m) (unif (Mat m r)) ((unif (Mat m r)).cond (·.rank = r)) :=
    (close_cond _ _).mono (by simpa using pr_rank_ne_card_width_le (K := F2) (m := Fin m) (n := Fin r))
  have right : Close (2 ^ r / 2 ^ b) (unif (Mat r b)) ((unif (Mat r b)).cond (·.rank = r)) :=
    (close_cond _ _).mono (by simpa using pr_rank_ne_card_height_le (K := F2) (m := Fin r) (n := Fin b))
  have noise := (left.bind_left fun L => (law fun R : Mat r b => L * R).iid (Fin v)).trans <| Close.bind_support _
    (g := fun L => ((unif (Mat m b)).cond (columnSpace · = columnSpace L)).iid (Fin v)) fun L drawn => by
      have full := ((Law.mem_support_cond (pr_unif_pos (nonempty_subtype.1 (exists_tall rows)))).1 drawn).2
      exact law_mul full cols ▸ (right.map (L * ·)).iid (Fin v)
  have h := Close.bind (unif (Fin K → Mat m b)) fun A => Close.bind (unif (Fin v → Str K)) fun s =>
    noise.map fun E => (A, fun i => codeword A (s i) + E i)
  rw [Fintype.card_fin] at h
  convert h using 1
  · simp only [supportLearning, Law.iid, ← law_pi_eq_pi]
    rfl
  · rw [supportLearningOnSubspace, ← law_columnSpace rows]
    rfl

/-- The public key of the scheme is an instance of support learning. -/
theorem key_is_an_instance (n r K v : ℕ) : (schemeWith n r K v).gen.map Prod.fst = supportLearning n n K r v := rfl

/-- **The two laws of the noise give the same problem,** for any number of matrices and polynomially many noisy codewords. -/
theorem hard_iff_hard_on_subspace (𝒞 : Circuits) (level : Growth) (K : ℕ → ℕ) {v : ℕ → ℕ} (hv : PolyBounded v) {y : ℝ}
    (pos : 0 < y) (lt : y < 1) :
    (Hard 𝒞 level fun n => supportLearning n n (K n) (power n y) (v n)) ↔
      Hard 𝒞 level fun n => supportLearningOnSubspace n n (K n) (power n y) (v n) := by
  obtain ⟨c, few⟩ := polyBounded_iff_eventually.1 hv
  have sizes : ∀ᶠ n : ℕ in atTop, 4 * power n y + 4 ≤ n := by
    unfold power
    growth
  have small : ∀ᶠ q : ℕ in atTop, (4 * q + 4) ^ c + 1 ≤ 2 ^ q := by growth
  refine hard_iff_of_close ?_
  filter_upwards [few, sizes, (Nat.tendsto_div_const_atTop four_ne_zero).eventually small] with n few sizes small
  refine (supportLearning_close_to_subspace _ _ (by omega) (by omega)).mono ?_
  have words : v n + 1 ≤ 2 ^ (n / 4) := (Nat.succ_le_succ (few.trans (Nat.pow_le_pow_left (by omega) c))).trans small
  rw [← one_add_mul, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_assoc, ← pow_add]
  calc _ ≤ (2 : ℝ) ^ (n / 4) * 2 ^ (power n y + n / 2) := by gcongr; exact_mod_cast (Nat.add_comm _ _).trans_le words
    _ ≤ _ := (pow_add _ _ _).ge.trans (pow_le_pow_right₀ one_le_two (by omega))

end PlainMinRank.Sanity
