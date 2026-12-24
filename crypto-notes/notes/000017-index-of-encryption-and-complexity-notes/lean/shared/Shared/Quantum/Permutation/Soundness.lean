import Shared.Quantum.Permutation.Degree
import Shared.Quantum.Permutation.Oracles

/-! # What an embedding gives

Entries that the oracle is known to contain appear in the database, and the compressed oracle answers queries nearly as the
true one does. Both follow from `Embedding.Close`. -/

noncomputable section
namespace Shared.Quantum.IdealOracle
open Matrix Finset
open scoped Kronecker
variable {Φ Z A E : Type} [Fintype Φ] [DecidableEq Φ] [Fintype E] [DecidableEq E] {O : IdealOracle Φ Z A E}

theorem exists_ne_zero_of_mulVec_ne_zero {ι κ : Type} [Fintype κ] {B : Matrix ι κ ℂ} {ψ : Ket κ} {i : ι} (h : (B *ᵥ ψ) i ≠ 0) :
    ∃ k, B i k ≠ 0 ∧ ψ k ≠ 0 := by
  obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ k, B i k * ψ k ≠ 0 from h)
  exact ⟨k, mul_ne_zero_iff.1 hk⟩

namespace Embedding
variable (e : O.Embedding) {ψ : Ket Φ} {I : Finset E} {z : Z} {a : A} {t : ℕ} {ε n : ℝ}

theorem isDatabase_of_ne_zero (h : (e.W *ᵥ ψ) I ≠ 0) : O.IsDatabase I :=
  (exists_ne_zero_of_mulVec_ne_zero h).elim fun φ h => e.isDatabase I φ h.1

theorem isDatabase_of_at_ne_zero (h : (e.Wz z *ᵥ ψ) I ≠ 0) : O.IsDatabase I :=
  (exists_ne_zero_of_mulVec_ne_zero h).elim fun φ h => e.isDatabase_at z I φ h.1

theorem lookup_eq {φ : Φ} (h : e.Wz z I φ ≠ 0) : O.lookup z I = some (O.answer φ z) :=
  (e.isDatabase_at z I φ h).lookup_eq_some.2 (e.read z I φ h)

variable {e}

theorem Close.mono {s : ℕ} {ε' : ℝ} (h : e.Close t ε) (hs : s ≤ t) (hε : ε ≤ ε') : e.Close s ε' := fun z ψ hψ =>
  (h z ψ (degreeLE_mono hs hψ)).trans (mul_le_mul_of_nonneg_right hε (norm₂_nonneg ψ))

/-! ## Known entries are in the database -/

section Known
variable [Fintype A]

/-- If the answer at `z` is known, it hardly matters whether the database is compressed there. -/
theorem Close.sub_at_le (h : e.Close t ε) (many : O.ManyAnswers t n) (hn : 0 < n) (hψ : ψ ∈ O.degreeLE t)
    (known : ∀ φ, ψ φ ≠ 0 → O.answer φ z = a) : ‖e.W *ᵥ ψ - e.Wz z *ᵥ ψ‖₂ ≤ (ε + √(2 / n)) * ‖ψ‖₂ := by
  set v := e.Wz z *ᵥ ψ with hv
  have entry {J I} (hI : I ∈ extensions (O.forget z) J) (h : v I ≠ 0) : insert (O.entry z a) J = I := by
    obtain ⟨φ, hW, hφ⟩ := exists_ne_zero_of_mulVec_ne_zero h
    rw [← (mem_extensions.1 hI).1, ← known φ hφ, (e.isDatabase_at z I φ hW).insert_forget (e.read z I φ hW)]
  have fibre (J) (hJ : (extensions (O.forget z) J).Nonempty) :
      ‖v J - extensionAmp (O.forget z) J * ∑ I ∈ extensions (O.forget z) J, v I‖ ^ 2 ≤
        n⁻¹ * ∑ I ∈ extensions (O.forget z) J, ‖v I‖ ^ 2 := by
    obtain ⟨hJ, hz⟩ := extensions_forget_nonempty.1 hJ
    have : v J = 0 := by_contra fun h => (exists_ne_zero_of_mulVec_ne_zero h).elim fun φ h => hz ⟨_, e.read z J φ h.1⟩
    rw [this, zero_sub, norm_neg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, extensionAmp_sq,
      card_extensions_forget hz]
    by_cases zero : ∀ I ∈ extensions (O.forget z) J, v I = 0
    · rw [sum_eq_zero zero]
      simpa using mul_nonneg (inv_nonneg.2 hn.le) (sum_nonneg (s := extensions (O.forget z) J) fun I _ => sq_nonneg ‖v I‖)
    obtain ⟨I, hI, hvI⟩ : ∃ I ∈ extensions (O.forget z) J, v I ≠ 0 := by grind
    have size : #I ≤ t + 1 := e.size_at z t ψ hψ I hvI
    rw [← entry hI hvI, card_insert_entry hz] at size
    rw [sum_eq_single_of_mem (f := v) I hI fun I' hI' ne => by_contra fun h => ne ((entry hI' h).symm.trans (entry hI hvI))]
    exact mul_le_mul (inv_anti₀ hn (many z J hJ hz (by omega)))
      (single_le_sum (f := fun I => ‖v I‖ ^ 2) (fun _ _ => sq_nonneg _) hI) (sq_nonneg _) (inv_nonneg.2 hn.le)
  have moved : ‖O.compress z *ᵥ v - v‖₂ ≤ √(2 / n) * ‖ψ‖₂ := by
    refine norm₂_le_sqrt_mul ?_
    rw [compress, normSq_compressAlong_sub (O.forget_forget z), ← (e.isIsometry_at z).normSq_mulVec ψ, div_eq_mul_inv, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((sum_le_sum fun J hJ => fibre J (mem_filter.1 hJ).2).trans ?_) zero_le_two
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hn.le)
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans ?_
    rw [sum_extensions]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have close : ‖e.W *ᵥ ψ - O.compress z *ᵥ v‖₂ ≤ ε * ‖ψ‖₂ := by
    rw [← (O.isUnitary_compress z).norm₂_mulVec, mulVec_sub, compress_compress]
    exact h z ψ hψ
  linarith [norm₂_triangle (e.W *ᵥ ψ) (O.compress z *ᵥ v) v]

/-- If the oracle is known to contain `K`, then so does the database, up to a small error. -/
theorem Close.missing_le (h : e.Close t ε) (hε : 0 ≤ ε) (many : O.ManyAnswers t n) (hn : 0 < n) (hψ : ψ ∈ O.degreeLE t)
    {K : Finset E} (hK : ∀ k ∈ K, ∃ z a, k = O.entry z a) (known : ∀ φ, ψ φ ≠ 0 → O.Contains φ K) :
    ‖proj (fun I => ¬K ⊆ I) *ᵥ e.W *ᵥ ψ‖₂ ≤ (ε + √(2 / n)) * √(#K : ℝ) * ‖ψ‖₂ := by
  have one (k) (hk : k ∈ K) : ∑ I, (if k ∈ I then 0 else ‖(e.W *ᵥ ψ) I‖ ^ 2) ≤ (ε + √(2 / n)) ^ 2 * normSq ψ := by
    obtain ⟨z, a, rfl⟩ := hK k hk
    have answer (φ) (hφ : ψ φ ≠ 0) := (known φ hφ).answer_eq hk
    have := pow_le_pow_left₀ (norm₂_nonneg _) (h.sub_at_le many hn hψ answer) 2
    rw [mul_pow, norm₂_sq, norm₂_sq] at this
    refine le_trans (sum_le_sum fun I _ => ?_) this
    split_ifs with hI
    · exact sq_nonneg _
    · have : (e.Wz z *ᵥ ψ) I = 0 := by_contra fun h => (exists_ne_zero_of_mulVec_ne_zero h).elim fun φ h =>
        hI (answer φ h.2 ▸ e.read z I φ h.1)
      rw [Pi.sub_apply, this, sub_zero]
  rw [← Real.sqrt_sq (add_nonneg hε (Real.sqrt_nonneg (2 / n))), ← Real.sqrt_mul (sq_nonneg _)]
  refine norm₂_le_sqrt_mul (le_trans ?_ ((sum_le_sum one).trans (by rw [sum_const, nsmul_eq_mul]; exact le_of_eq (by ring))))
  rw [sum_comm]
  refine sum_le_sum fun I _ => ?_
  have nonneg (k) (_ : k ∈ K) : 0 ≤ if k ∈ I then 0 else ‖(e.W *ᵥ ψ) I‖ ^ 2 := by split_ifs; exacts [le_rfl, sq_nonneg _]
  rw [proj_mulVec]
  by_cases hI : K ⊆ I
  · rw [ite_eq_right (not_not.2 hI), norm_zero, zero_pow two_ne_zero]; exact sum_nonneg nonneg
  · obtain ⟨k, hk, hkI⟩ := not_subset.1 hI
    rw [ite_eq_left hI]
    exact (ite_eq_right hkI).symm.trans_le (single_le_sum nonneg hk)

/-- The same with the constants of a permutation, or a family of permutations, of `N` points. -/
theorem Close.missing_le_of_permutation {N : ℕ} (h : e.Close t (2 / √(N : ℝ))) (many : O.ManyAnswers t (N - t)) (hN : 0 < N)
    (ht : 9 * t ≤ N) (hψ : ψ ∈ O.degreeLE t) {K : Finset E} (hK : ∀ k ∈ K, ∃ z a, k = O.entry z a)
    (known : ∀ φ, ψ φ ≠ 0 → O.Contains φ K) : ‖proj (fun I => ¬K ⊆ I) *ᵥ e.W *ᵥ ψ‖₂ ≤ 7 / 2 * √(#K / N : ℝ) * ‖ψ‖₂ := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have ht' : 9 * (t : ℝ) ≤ N := by exact_mod_cast ht
  refine (h.missing_le (n := 8 / 9 * N) (by positivity) (fun z J hJ hz hs => le_trans (by linarith) (many z J hJ hz hs))
    (by positivity) hψ hK known).trans (le_of_eq ?_)
  rw [show 2 / (8 / 9 * (N : ℝ)) = (3 / 2) ^ 2 / N by field_simp; norm_num, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (by norm_num), Real.sqrt_div (Nat.cast_nonneg _)]
  ring

end Known

/-! ## Soundness of the compressed oracle -/

variable {R : Type} [Fintype R] [DecidableEq R]

/-- Further registers do not change the error. -/
theorem Close.kronecker (h : e.Close t ε) (hε : 0 ≤ ε) (z : Z) {ψ : Ket (R × Φ)} (hψ : ∀ r, (fun φ => ψ (r, φ)) ∈ O.degreeLE t) :
    ‖(1 : Op R) ⊗ₖ O.compress z *ᵥ (1 : Op R) ⊗ₖ e.W *ᵥ ψ - (1 : Op R) ⊗ₖ e.Wz z *ᵥ ψ‖₂ ≤ ε * ‖ψ‖₂ := by
  rw [← Real.sqrt_sq hε]
  refine norm₂_le_sqrt_mul ?_
  rw [normSq_eq_sum_fst, normSq_eq_sum_fst ψ, mul_sum]
  refine sum_le_sum fun r _ => ?_
  have := pow_le_pow_left₀ (norm₂_nonneg _) (h z _ (hψ r)) 2
  rw [mul_pow, norm₂_sq, norm₂_sq] at this
  simp only [Pi.sub_apply, one_kronecker_mulVec]
  exact this

/-- After `Wz z`, reading the database is the true query. -/
theorem at_purifiedQuery (e : O.Embedding) (U : A → Op R) (z : Z) (ψ : Ket (R × Φ)) :
    (1 : Op R) ⊗ₖ e.Wz z *ᵥ O.purifiedQuery U z *ᵥ ψ =
      blockDiagonal (fun I => (O.lookup z I).elim 1 U) *ᵥ (1 : Op R) ⊗ₖ e.Wz z *ᵥ ψ := by
  ext ⟨r, I⟩
  simp only [one_kronecker_mulVec, purifiedQuery, blockDiagonal_mulVec_eq_sum]
  simp only [mulVec, dotProduct, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r' _ => sum_congr rfl fun φ _ => ?_
  by_cases h : e.Wz z I φ = 0
  · simp [h]
  · rw [e.lookup_eq h, Option.elim_some, mul_left_comm]

theorem isUnitary_read {U : A → Op R} (hU : ∀ a, IsUnitary (U a)) (z : Z) :
    IsUnitary (blockDiagonal fun I => (O.lookup z I).elim 1 U) := by
  rw [IsUnitary, IsIsometry, blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_one]
  congr 1
  funext I
  cases O.lookup z I
  exacts [isUnitary_one, hU _]

/-- A query to the compressed oracle follows the true query up to the error 2ε, which is 4/√N for a permutation. -/
theorem Close.soundness [Fintype A] (h : e.Close (t + 1) ε) (hε : 0 ≤ ε) {U : A → Op R} (hU : ∀ a, IsUnitary (U a)) (z : Z)
    {ψ : Ket (R × Φ)} (hψ : ∀ r, (fun φ => ψ (r, φ)) ∈ O.degreeLE t) :
    ‖O.compressedQuery U z *ᵥ (1 : Op R) ⊗ₖ e.W *ᵥ ψ - (1 : Op R) ⊗ₖ e.W *ᵥ O.purifiedQuery U z *ᵥ ψ‖₂ ≤ 2 * ε * ‖ψ‖₂ := by
  have hC : IsUnitary ((1 : Op R) ⊗ₖ O.compress z) := IsIsometry.kronecker isUnitary_one (O.isUnitary_compress z)
  have hW : IsIsometry ((1 : Op R) ⊗ₖ e.Wz z) := IsIsometry.kronecker isUnitary_one (e.isIsometry_at z)
  have hP := isUnitary_read (O := O) hU z
  have twice (χ : Ket (R × Finset E)) : (1 : Op R) ⊗ₖ O.compress z *ᵥ (1 : Op R) ⊗ₖ O.compress z *ᵥ χ = χ := by
    rw [mulVec_mulVec, ← mul_kronecker_mul, compress_mul_self, Matrix.one_mul, one_kronecker_one, one_mulVec]
  have before := h.kronecker hε z fun r => degreeLE_mono t.le_succ (hψ r)
  have after := h.kronecker hε z (purifiedQuery_mem_degreeLE U z hψ)
  rw [← hP.norm₂_mulVec, ← hC.norm₂_mulVec, mulVec_sub, mulVec_sub] at before
  rw [← hW.norm₂_mulVec (O.purifiedQuery U z *ᵥ ψ), at_purifiedQuery, hP.norm₂_mulVec, hW.norm₂_mulVec, ← hC.norm₂_mulVec,
    mulVec_sub, twice, norm₂_sub_comm] at after
  rw [compressedQuery, ← mulVec_mulVec, ← mulVec_mulVec]
  exact (norm₂_triangle _ _ _).trans ((add_le_add before after).trans (le_of_eq (by ring)))

end Embedding

end Shared.Quantum.IdealOracle
