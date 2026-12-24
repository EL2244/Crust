import MinRankToLPN.Statements.Subspace
import MinRankToLPN.Main
import Shared.Algebra.Fields.Defs

/-!
# Learning subspace with noise (Corollary 8.3)

Written in bits, an equation over a field of degree `f` is a binary coefficient vector with `f` right-hand sides. Extending the vectors
by uniform bits and adding a uniform matrix to the secret gives learning subspace with noise. We take the degree of the field to be the
number of right-hand sides, so that none has to be dropped.
-/

noncomputable section
namespace MinRankToLPN
open Complexity Cryptography PlainMinRank Filter Shared Matrix Conditioning

variable {K : BinaryField} {k k' n D : ℕ}

/-- Write each coefficient vector in bits, extended by the bits `R`, and add `M` to the secret. -/
def inBits (φ : ((Fin k' → K) × Str n) ≃ₗ[F2] Str k) (p : (Fin D → Fin k' → K) × (Fin D → K))
    (c : Mat k K.degree × (Fin D → Str n)) : (Fin D → Str k) × (Fin D → Str K.degree) :=
  (fun i => φ (p.1 i, c.2 i), fun i => K.bits (p.2 i) + φ (p.1 i, c.2 i) ᵥ* c.1)

variable (φ : ((Fin k' → K) × Str n) ≃ₗ[F2] Str k)

theorem ex_rows (ψ : (Fin D → Str k) → ℝ) :
    ((unif (Fin D → Fin k' → K)).ex fun A => (unif (Fin D → Str n)).ex fun R => ψ fun i => φ (A i, R i)) = (unif _).ex ψ :=
  (ex_unif_pair fun p : (Fin D → Fin k' → K) × (Fin D → Str n) => ψ fun i => φ (p.1 i, p.2 i)).symm.trans <|
    ex_unif_comp (law_bijective ((Equiv.arrowProdEquivProdArrow (Fin D) (fun _ => Fin k' → K) fun _ => Str n).symm.trans
      (.piCongrRight fun _ => φ.toEquiv)).bijective) ψ

theorem ex_sides (c : Fin D → Str K.degree) (ψ : (Fin D → Str K.degree) → ℝ) :
    ((unif (Fin D → K)).ex fun y => ψ fun i => K.bits (y i) + c i) = (unif _).ex ψ :=
  ex_unif_comp (law_bijective ((Equiv.piCongrRight fun _ : Fin D => K.bits.toEquiv).trans (.addRight c)).bijective) ψ

theorem inBits_isReduction : IsReduction fun p : (Fin D → Fin k' → K) × (Fin D → K) => law (inBits φ p) where
  affine := .of_coins (unif _) (inBits φ) fun c => by
    have row (i : Fin D) : Affine fun p : (Fin D → Fin k' → K) × (Fin D → K) => φ (p.1 i, c.2 i) :=
      (((AffineIn.refl _).additive (fun p : (Fin D → Fin k' → K) × (Fin D → K) => p.1 i) fun _ _ => rfl).pair
        (.const (c.2 i))).additive φ φ.map_add
    exact .pair (.pi row) (.pi fun i => .add ((AffineIn.refl _).additive (fun p : (Fin D → Fin k' → K) × (Fin D → K) => K.bits (p.2 i))
      fun _ _ => K.bits.map_add _ _) ((row i).additive (· ᵥ* c.1) fun _ _ => add_vecMul _ _ _))
  uniform := Law.ext' fun ψ => by
    simp only [Law.ex_bind, ex_law, ex_unif_pair, inBits, Law.ex_comm (unif (Fin D → K))]
    have sides (α c) := ex_sides (K := K) c fun y => ψ (α, y)
    simp only [sides, Law.ex_const]
    exact ex_rows φ fun α => (unif _).ex fun y => ψ (α, y)

/-- The reduction sends an instance of LPN over the field to an instance of learning subspace with noise. -/
theorem fieldLPN_inBits (π : ℝ) :
    ((fieldLPN K k' D π).bind fun p => law (inBits φ p)) = subspaceWithNoise k K.degree D π := Law.ext' fun ψ => by
  have secret (s : Fin k' → K) : ∃ M : Mat k K.degree, ∀ a r, φ (a, r) ᵥ* M = K.bits (a ⬝ᵥ s) := by
    let dot : (Fin k' → K) →ₗ[F2] K := F2.linearMap (.mk' (· ⬝ᵥ s) fun a b => add_dotProduct a b s)
    refine ⟨LinearMap.toMatrixRight' (K.bits.toLinearMap ∘ₗ dot ∘ₗ .fst F2 _ _ ∘ₗ φ.symm.toLinearMap), fun a r => ?_⟩
    rw [← Matrix.toLinearMapRight'_apply, Matrix.toLinearMapRight', LinearEquiv.symm_apply_apply]
    simp [dot]
  let target (α : Fin D → Str k) (M : Mat k K.degree) := ((coin π).iid (Fin D)).ex fun replaced =>
    (unif (Fin D → Str K.degree)).ex fun u => ψ (α, fun i => if replaced i then u i else α i ᵥ* M)
  have inner (A : Fin D → Fin k' → K) (s : Fin k' → K) : (((coin π).iid (Fin D)).ex fun replaced => (unif (Fin D → K)).ex fun u =>
      (unif (Mat k K.degree × (Fin D → Str n))).ex fun c => ψ (inBits φ (A, fun i => if replaced i then u i else A i ⬝ᵥ s) c)) =
      (unif (Fin D → Str n)).ex fun R => (unif _).ex (target fun i => φ (A i, R i)) := by
    obtain ⟨M₀, hM⟩ := secret s
    simp only [Law.ex_comm (unif (Fin D → K)), Law.ex_comm ((coin π).iid (Fin D)) (unif (Mat k K.degree × (Fin D → Str n)))]
    rw [ex_unif_pair, Law.ex_comm]
    refine Law.ex_congr _ fun R => ?_
    rw [← ex_unif_comp (law_add_left M₀) (target _)]
    refine Law.ex_congr _ fun M => Law.ex_congr _ fun replaced => ?_
    rw [← ex_sides (fun i => φ (A i, R i) ᵥ* M)]
    refine Law.ex_congr _ fun u => congrArg ψ (Prod.ext rfl (funext fun i => ?_))
    by_cases h : replaced i <;> simp [inBits, h, vecMul_add, hM]
  simp only [fieldLPN, subspaceWithNoise, Law.bind_eq, Law.ex_bind, ex_law]
  refine Eq.trans (Law.ex_congr _ fun A => (Law.ex_congr _ fun s => inner A s).trans (Law.ex_const _ _)) ?_
  exact ex_rows φ fun α => (unif _).ex (target α)

/-- From one field to learning subspace with noise, at one size. -/
theorem BinaryField.subspace {𝒞 : Circuits} {S : ℕ} {π : ℝ} (h : 𝒞.LooksUniform (K.lpn k' D π) (S ^ 2) (1 / (S : ℝ) ^ 2))
    (some : 0 < k') (fits : k' * K.degree ≤ k) (large : 14 * (2 * (D * k) + 1) ≤ S) :
    𝒞.LooksUniform (subspaceWithNoise k K.degree D π) S (1 / S) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le fits
  have : Module.Finite F2 K := .of_finite
  let φ : ((Fin k' → K) × Str n) ≃ₗ[F2] Str k := .ofFinrankEq _ _ (by
    simp [Module.finrank_pi_fintype, K.bits.finrank_eq, hn])
  let write : (Fin D → Fin k' → K) × (Fin D → K) ≃+ (Fin D → Fin k' → Str K.degree) × (Fin D → Str K.degree) :=
    .prodCongr (.piCongrRight fun _ => .piCongrRight fun _ => K.bits.toAddEquiv) (.piCongrRight fun _ => K.bits.toAddEquiv)
  have few : D * K.degree ≤ D * k := Nat.mul_le_mul_left D ((Nat.le_mul_of_pos_left _ some).trans fits)
  have near := (Circuits.Indist.near (S := S) (μ := (fieldLPN K k' D π).map write) h (by positivity) (by
    rw [pow_two]
    refine Nat.mul_le_mul_right S (le_trans ?_ large)
    simp only [len_prod, len_fun, len_F2, Fintype.card_fin, mul_one]
    linarith [Nat.mul_le_mul_left D fits])).map write.symm ((AffineIn.refl _).additive _ (map_add write.symm))
  have field : (𝒞.tests S).Near (1 / (S : ℝ) ^ 2) (fieldLPN K k' D π) (unif _) :=
    near.congr (Law.ext' fun ψ => by simp) (law_bijective write.symm.bijective)
  have one : (1 : ℝ) ≤ S := Nat.one_le_cast.2 (by omega)
  refine (((inBits_isReduction φ).near field).congr (fieldLPN_inBits φ π) rfl).indist le_rfl ?_ |>.mono le_rfl ?_
  · simp only [len_prod, len_fun, len_F2, Fintype.card_fin, mul_one]
    omega
  · exact one_div_le_one_div_of_le (by linarith) (by nlinarith)

/-- The reduction at one size. -/
theorem AllFieldsAreHard.subspace {𝒞 : Circuits} {b f S : ℕ} {π : ℝ} (h : AllFieldsAreHard 𝒞 b π k' (S ^ 2) (1 / (S : ℝ) ^ 2))
    (pos : 0 < f) (hf : f ≤ k' ^ b) (hD : D ≤ k' ^ b) (some : 0 < k') (fits : k' * f ≤ k) (large : 14 * (2 * (D * k) + 1) ≤ S) :
    𝒞.LooksUniform (subspaceWithNoise k f D π) S (1 / S) := by
  obtain ⟨K, rfl⟩ : ∃ K : BinaryField, K.degree = f :=
    ⟨⟨GaloisField 2 f, _, (Module.finBasis F2 _).equivFun⟩, GaloisField.finrank 2 pos.ne'⟩
  exact K.subspace (h.field K hf hD) some fits large

/-- **Corollary 8.3.** The field has degree `f k`, and the number of unknowns over it is a root of `k` that is at most `k ^ δ`. -/
theorem minRankImpliesSubspaceWithNoise : MinRankImpliesSubspaceWithNoise := fun 𝒞 level hard δ hδ f hf π pos lt D poly => by
  obtain ⟨a, ha⟩ := exists_nat_one_div_lt hδ
  obtain ⟨c, hc⟩ := polyBounded_iff_eventually.1 poly
  have roots := root_bounds a.succ_pos
  have fields := Level.comp (hard.allFields (2 * (a + 1) * (c + 1)) pos lt) (monotonic_allFields _ _ _) (roots.mono fun _ h => h.2)
  refine Level.of_reduces (L := level.holds) fields (.intro_poly ((monotonic_allFields _ _ _).comp _)
    (fun _ _ _ _ _ h hS hε => Circuits.Indist.mono h hS hε) (t := fun k => 14 * (2 * (D k * k) + 1)) (by fun_prop) 2 ?_)
  filter_upwards [roots, hc, hf, eventually_gt_atTop 0] with k ⟨below, above⟩ hD ⟨one_le, few⟩ hk S _ large h
  have one : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have small : (root (a + 1) k : ℝ) ≤ (k : ℝ) ^ δ := calc
    _ = ((root (a + 1) k : ℝ) ^ (a + 1)) ^ ((a + 1 : ℕ) : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) a.succ_ne_zero).symm
    _ ≤ (k : ℝ) ^ ((a + 1 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast below) (by positivity)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one (by simpa using ha.le)
  have fits : root (a + 1) k * f k ≤ k := (Nat.cast_le (α := ℝ)).1 <| by
    rw [Nat.cast_mul]
    refine (mul_le_mul small few (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add (by linarith), add_sub_cancel, Real.rpow_one]
  have range : k ^ (c + 1) ≤ root (a + 1) k ^ (2 * (a + 1) * (c + 1)) := (Nat.pow_le_pow_left above _).trans (pow_mul ..).ge
  have root_pos : 0 < root (a + 1) k := Nat.two_pow_pos _
  exact h.subspace one_le (((Nat.le_mul_of_pos_left _ root_pos).trans fits).trans ((Nat.le_self_pow c.succ_ne_zero k).trans range))
    (hD.trans ((Nat.pow_le_pow_right hk c.le_succ).trans range)) root_pos fits large

end MinRankToLPN
