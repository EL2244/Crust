import PartitionRank.Taylor.Derivatives
import Shared.Algebra.MvPolynomial.Derivative
import Shared.LinearAlgebra.Rank

/-!
# A change of coordinates (Step 1 of Proposition 4.2)

The paper inverts a map of formal power series. Only its values on `R` matter, where the maximal ideal is nilpotent, so
we stop Newton's iteration after finitely many steps and stay among polynomials.
-/

noncomputable section

namespace PartitionRank

open Finset MvPolynomial Matrix

variable {ι σ τ μ K : Type} [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Field K] {p : σ → K}

local notation "𝔪" => Jet.maximalIdeal ι K

/-- Near `p`, a polynomial agrees with its linear part up to terms of higher order. -/
theorem aeval_sub_linear_mem {z z' : σ → Jet ι K} (hz : ∀ a, Jet.const (z a) = p a)
    (hz' : ∀ a, Jet.const (z' a) = p a) {N : ℕ} (close : ∀ a, z a - z' a ∈ 𝔪 ^ N) (h : MvPolynomial σ K) :
    aeval z h - aeval z' h - ∑ a, eval p (pderiv a h) • (z a - z' a) ∈ 𝔪 ^ (N + 1) := by
  induction h using MvPolynomial.induction_on with
  | C c => simp
  | add g h hg hh =>
    convert add_mem hg hh using 1
    simp only [map_add, add_smul, sum_add_distrib]
    ring
  | mul_X h b ih =>
    have rule : ∑ a, eval p (pderiv a (h * X b)) • (z a - z' a) =
        p b • ∑ a, eval p (pderiv a h) • (z a - z' a) + eval p h • (z b - z' b) := by
      simp only [pderiv_mul, pderiv_X_eq_ite]
      simp [add_smul, sum_add_distrib, smul_sum, smul_smul, apply_ite (eval p), mul_comm (p b)]
    have linear : ∑ a, eval p (pderiv a h) • (z a - z' a) ∈ 𝔪 ^ N :=
      sum_mem fun a _ => Submodule.smul_of_tower_mem _ _ (close a)
    rw [rule]
    generalize ∑ a, eval p (pderiv a h) • (z a - z' a) = L at *
    have small₁ : z b - algebraMap K _ (p b) ∈ 𝔪 := by simp [hz]
    have small₂ : aeval z' h - algebraMap K _ (eval p h) ∈ 𝔪 := by simp [const_aeval hz']
    rw [pow_succ] at ih ⊢
    convert add_mem (add_mem (Ideal.mul_mem_left _ (z b) ih) (Ideal.mul_mem_mul linear small₁))
      (Ideal.mul_mem_mul (close b) small₂) using 1
    simp only [map_mul, aeval_X, Algebra.smul_def]
    ring

variable [Fintype ι]

variable (ι) in
/-- **The inverse function theorem.** A polynomial map whose Jacobian at `p` is injective has a polynomial left inverse
on the points of `R^n` above `p`. -/
theorem exists_inverse [Fintype τ] (Φ : τ → MvPolynomial σ K) (injective : ∀ v, jacobian Φ p *ᵥ v = 0 → v = 0) :
    ∃ Ψ : σ → MvPolynomial τ K, ∀ z : σ → Jet ι K, (∀ a, Jet.const (z a) = p a) →
      ∀ a, aeval (fun t => aeval z (Φ t)) (Ψ a) = z a := by
  obtain ⟨B, hB⟩ := rank_eq_card_width_iff_exists_left_inverse.1 (rank_eq_card_width_iff.2 injective)
  have cancel (δ : σ → Jet ι K) (a : σ) : ∑ t, B a t • ∑ b, eval p (pderiv b (Φ t)) • δ b = δ a := by
    have entry (b) : ∑ t, B a t * eval p (pderiv b (Φ t)) = if a = b then 1 else 0 := congrFun₂ hB a b
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    simp [← sum_smul, entry]
  suffices ∀ N, ∃ Ψ : σ → MvPolynomial τ K, ∀ z : σ → Jet ι K, (∀ a, Jet.const (z a) = p a) →
      ∀ a, z a - aeval (fun t => aeval z (Φ t)) (Ψ a) ∈ 𝔪 ^ (N + 1) from
    (this _).imp fun Ψ h z hz a => (sub_eq_zero.1 ((Jet.maximalIdeal_pow ι K).le (h z hz a))).symm
  intro N
  induction N with
  | zero => exact ⟨fun a => C (p a), fun z hz a => by simp [hz]⟩
  | succ N ih =>
    obtain ⟨Ψ, hΨ⟩ := ih
    refine ⟨fun a => Ψ a + ∑ t, B a t • (X t - bind₁ Ψ (Φ t)), fun z hz a => ?_⟩
    let z' (a) := aeval (fun t => aeval z (Φ t)) (Ψ a)
    have hz' (a) : Jet.const (z' a) = p a := by
      have : Jet.const (z a - z' a) = 0 := Ideal.pow_le_self (I := 𝔪) N.succ_ne_zero (hΨ z hz a)
      rw [map_sub, hz, sub_eq_zero] at this
      exact this.symm
    convert neg_mem (sum_mem fun t (_ : t ∈ univ) =>
      Submodule.smul_of_tower_mem _ (B a t) (aeval_sub_linear_mem hz hz' (hΨ z hz) (Φ t))) using 1
    conv_rhs => rw [sum_congr rfl fun t _ => smul_sub _ _ _, sum_sub_distrib, cancel]
    simp only [map_add, map_sum, map_smul, map_sub, aeval_X, aeval_bind₁, z']
    ring

/-- Some `s` rows of a matrix of rank `s` can be completed by `n - s` linear forms to a system of coordinates. -/
theorem exists_coordinates [Fintype μ] (J : Matrix μ σ K) :
    ∃ (m : ℕ) (g : Fin J.rank → μ) (w : Matrix (Fin m) σ K), J.rank + m = Fintype.card σ ∧
      ∀ v, J.submatrix g id *ᵥ v = 0 → w *ᵥ v = 0 → v = 0 := by
  obtain ⟨g, hg⟩ := exists_rows_rank_eq (A := J) le_rfl
  let N := LinearMap.ker (J.submatrix g id).mulVecLin
  obtain ⟨π, hπ⟩ := N.subtype.exists_leftInverse_of_injective N.ker_subtype
  refine ⟨_, g, LinearMap.toMatrix' ((Module.finBasis K N).equivFun.toLinearMap ∘ₗ π), ?_, fun v hv hw => ?_⟩
  · rw [← rank_add_finrank_ker (J.submatrix g id), hg]
  · have fixed : π v = ⟨v, hv⟩ := LinearMap.congr_fun hπ ⟨v, hv⟩
    rw [← toLin'_apply, toLin'_toMatrix', LinearMap.comp_apply, fixed] at hw
    exact congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff _).1 hw)

/-- Every term of a polynomial either avoids the first group of variables or is divisible by one of them. -/
theorem exists_eq_sum_X_mul_add_rename {s : ℕ} (h : MvPolynomial (Fin s ⊕ τ) K) :
    ∃ (M : Fin s → MvPolynomial (Fin s ⊕ τ) K) (κ : MvPolynomial τ K), h = ∑ i, X (.inl i) * M i + rename .inr κ := by
  induction h using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, by simp⟩
  | add g h hg hh =>
    obtain ⟨M, κ, rfl⟩ := hg
    obtain ⟨M', κ', rfl⟩ := hh
    exact ⟨M + M', κ + κ', by simp only [Pi.add_apply, mul_add, sum_add_distrib, map_add]; ring⟩
  | mul_X h a ih =>
    obtain i | t := a
    · exact ⟨Pi.single i h, 0, by simp [Pi.single_apply, mul_comm]⟩
    · obtain ⟨M, κ, rfl⟩ := ih
      exact ⟨fun i => M i * X (.inr t), κ * X t, by simp [add_mul, sum_mul, mul_assoc]⟩

variable (ι) in
/-- **The expansion** (4.2): near `p`, `G(x) = ∑ g_i(x) M_i(x) + κ(w(x - p))`, where the `g_i` are `s` of the components
of `G`, and `w` consists of `m` linear forms whose values tell the deformations of `p` apart. -/
structure Expansion (G : μ → MvPolynomial σ K) (p : σ → K) (s m : ℕ) where
  g : Fin s → μ
  w : Matrix (Fin m) σ K
  M : Fin s → μ → MvPolynomial σ K
  κ : μ → MvPolynomial (Fin m) K
  eq (z : σ → Jet ι K) (hz : ∀ a, Jet.const (z a) = p a) (c : μ) :
    aeval z (G c) = ∑ i, aeval z (G (g i) * M i c) + aeval (fun t => ∑ a, w t a • (z a - algebraMap K _ (p a))) (κ c)
  injOn : Set.InjOn (fun z t => ∑ a, w t a • (z a - algebraMap K _ (p a))) (deformations ι G p)

variable (ι) in
/-- There is an expansion with `s` the rank of the Jacobian and `m = n - s`. -/
theorem exists_expansion [Fintype μ] (G : μ → MvPolynomial σ K) (p : σ → K) :
    ∃ m, (jacobian G p).rank + m = Fintype.card σ ∧ Nonempty (Expansion ι G p (jacobian G p).rank m) := by
  obtain ⟨m, g, w, count, coordinates⟩ := exists_coordinates (jacobian G p)
  let Φ := Sum.elim (fun i => G (g i)) fun t => ∑ a, w t a • (X a - C (p a))
  have lower (t a) : jacobian Φ p (.inr t) a = w t a := by
    show eval p (pderiv a (∑ b, w t b • (X b - C (p b)))) = _
    simp [Pi.single_apply, apply_ite (eval p)]
  obtain ⟨Ψ, hΨ⟩ := exists_inverse ι (p := p) Φ fun v hv =>
    coordinates v (_root_.funext fun i => congrFun hv (.inl i))
      (_root_.funext fun t => by simpa [mulVec, dotProduct, lower] using congrFun hv (.inr t))
  choose M κ split using fun c => exists_eq_sum_X_mul_add_rename (bind₁ Ψ (G c))
  refine ⟨m, count, ⟨g, w, fun i c => bind₁ Φ (M c i), κ, fun z hz c => ?_, fun z hz z' hz' same => ?_⟩⟩
  · have := congrArg (aeval fun t => aeval z (Φ t)) (split c)
    simp only [aeval_bind₁, hΨ z hz, map_add, map_sum, map_mul, aeval_X, aeval_rename] at this ⊢
    simpa [Φ, Function.comp_def, map_sum] using this
  · have : ∀ t, aeval z (Φ t) = aeval z' (Φ t)
      | .inl i => (hz.2 _).trans (hz'.2 _).symm
      | .inr t => by simpa [Φ, map_sum] using congrFun same t
    exact _root_.funext fun a => by rw [← hΨ z hz.1, ← hΨ z' hz'.1, _root_.funext this]

end PartitionRank
