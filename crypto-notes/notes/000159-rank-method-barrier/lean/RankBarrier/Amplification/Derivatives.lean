import RankBarrier.Amplification.Extension
import RankBarrier.Amplification.MixedDerivatives

/-!
# From directions in the cone to all derivatives (Lemma A.2)

Let `G` be a subspace of `K^ν`, that is, a subspace of `F^ν` that depends rationally on a point `z`. Suppose that it varies
little when `z` moves in a direction from a cone `X` of small rank ratio. Then it is nearly invariant under derivatives in
every direction.

A derivative of first order is linear in the direction, so the rank ratio applies to it at once. In characteristic `p`, the
derivative of order `θ = pⁱ` in the direction `x` is linear in `x₁^θ, …, x_h^θ` modulo the mixed derivatives, and those are
controlled by the derivatives of order `θ/p`.
-/

namespace RankBarrier

open Module Finset
open MvPolynomial (monomialsOfDegree mem_monomialsOfDegree monomialsUpToDegree mem_monomialsUpToDegree)

variable {F ν : Type} [Field F] [Fintype ν] {h : ℕ}

local notation "K" => RationalFn F h
local notation "Λ" => monomialsUpToDegree (Fin h)

/-- The hypothesis `dim Gˣ ≤ dim G + γ`: as `z` moves in a direction from `X`, the subspace `G` stays inside a fixed space
with at most `γ` more dimensions. -/
def VariesSlowly (X : Set (Fin h → F)) (G : Submodule K (ν → K)) (γ : ℝ) : Prop :=
  ∀ x ∈ X, ∃ T : Submodule K (ν → K), finrank K T ≤ finrank K G + γ ∧
    ∀ u ∈ G, ∀ k, lineDeriv (fun i => algebraMap F K (x i)) k u ∈ T

/-- Up to `c` dimensions, the operator `D` maps `G` into itself. -/
def NearlyInvariant (G : Submodule K (ν → K)) (D : (ν → K) → ν → K) (c : ℝ) : Prop :=
  ∃ S T : Submodule K (ν → K), S ≤ G ∧ G ≤ T ∧ finrank K T ≤ finrank K S + c ∧ ∀ u ∈ S, D u ∈ T

variable {X : Set (Fin h → F)} {G S T : Submodule (RationalFn F h) (ν → RationalFn F h)} {v γ : ℝ} {θ : ℕ}

/-! ## Step 1: the pure derivatives -/

private theorem mixed_or_pure {α : Fin h →₀ ℕ} (order : ∑ j, α j ≤ θ) : (∀ j, α j < θ) ∨ ∃ l, α = .single l θ := by
  refine or_iff_not_imp_left.2 fun pure => ?_
  obtain ⟨l, hl⟩ := not_forall.1 pure
  have := add_sum_erase univ α (mem_univ l)
  have rest := sum_eq_zero_iff.1 (by omega : ∑ j ∈ univ.erase l, α j = 0)
  refine ⟨l, Finsupp.ext fun j => ?_⟩
  obtain rfl | other := eq_or_ne l j
  · rw [Finsupp.single_eq_same]; omega
  · simp [other, rest j (by simpa using other.symm)]

omit [Fintype ν] in
/-- Modulo the mixed derivatives, the pure derivatives `A l` are linear over `K`, and the derivative of order `θ` in the
direction `y` is `∑ (y l)^θ A l`. -/
private theorem ContainsMixed.exists_pure (mixed : ContainsMixed θ S T) (hθ : 0 < θ) :
    ∃ A : Fin h → S →ₗ[K] (ν → K) ⧸ T, (∀ l u, A l u = T.mkQ (hasseVec (.single l θ) u.1)) ∧
      ∀ (y : Fin h → K) (u : S), (∑ l, y l ^ θ • A l) u = T.mkQ (lineDeriv y θ u.1) := by
  have lower (l : Fin h) : ∀ β < Finsupp.single l θ, ∀ u ∈ S, hasseVec β u ∈ T := fun β lt => by
    have order : ∑ j, β j ≤ θ := (sum_le_sum fun j _ => lt.le j).trans (by simp [Finsupp.single_apply])
    refine mixed β order ((mixed_or_pure order).resolve_right ?_)
    rintro ⟨j, rfl⟩
    obtain rfl : l = j := by_contra fun other => by simpa [other, hθ.ne'] using lt.le j
    exact lt.ne rfl
  choose A hA using fun l => exists_inducedDeriv (lower l)
  refine ⟨A, hA, fun y u => ?_⟩
  rw [lineDeriv_eq_sum, map_sum,
    ← sum_subset (s₁ := univ.image (Finsupp.single · θ)) (by simp [subset_iff, Finsupp.single_apply]),
    sum_image (Finsupp.single_left_injective hθ.ne').injOn, LinearMap.sum_apply]
  · refine sum_congr rfl fun l _ => ?_
    rw [LinearMap.smul_apply, hA, T.mkQ.map_smul]
    exact congrArg (· • _) (by simp [Finsupp.single_apply])
  · refine fun α hα other => (Submodule.Quotient.mk_eq_zero T).2 (T.smul_mem _ ?_)
    have order := (mem_monomialsOfDegree.1 hα).le
    exact mixed α order ((mixed_or_pure order).resolve_right (by simpa [eq_comm] using other)) _ u.2

variable [Infinite F]

/-- Every combination of the pure derivatives has rank at most `vγ`. This is Lemma 5.3 for the embedding `φ x = x^θ`. -/
private theorem VariesSlowly.rank_pure_le (slow : VariesSlowly X G γ) (ratio : RankRatioLE F X .univ v) (hv : 0 ≤ v)
    (hS : S ≤ G) (hT : G ≤ T) (φ : F →+* K) (hφ : ∀ a, φ a = algebraMap F K a ^ θ) {A : Fin h → S →ₗ[K] (ν → K) ⧸ T}
    (hA : ∀ (y : Fin h → K) (u : S), (∑ l, y l ^ θ • A l) u = T.mkQ (lineDeriv y θ u.1)) (y : Fin h → K) :
    linearRank (∑ l, y l • A l) ≤ v * γ := by
  refine ratio.extension hv φ A (fun x hx => ?_) y
  obtain ⟨Gx, dim, contains⟩ := slow x hx
  have range : LinearMap.range (∑ l, φ (x l) • A l) ≤ Gx.map T.mkQ := by
    rintro _ ⟨u, rfl⟩
    exact ⟨_, contains u (hS u.2) θ, by simp only [hφ, hA]⟩
  have kernel : G ≤ Gx ⊓ LinearMap.ker T.mkQ :=
    le_inf (fun u hu => lineDeriv_zero _ u ▸ contains u hu 0) (by rwa [Submodule.ker_mkQ])
  have count := (Nat.cast_le (α := ℝ)).2 <| (add_le_add (Submodule.finrank_mono range)
    (Submodule.finrank_mono kernel)).trans_eq (Submodule.finrank_map_add_finrank_inf_ker T.mkQ Gx)
  rw [Nat.cast_add, ← linearRank] at count
  linarith

/-- **Step 1 of Lemma A.2.** If `T` contains the mixed derivatives of order at most `θ = pⁱ`, then a compression of cost
`2vγ` takes care of the pure ones. -/
private theorem VariesSlowly.exists_contains_pure (slow : VariesSlowly X G γ) (ratio : RankRatioLE F X .univ v) (hv : 0 ≤ v)
    (p : ℕ) [prime : Fact p.Prime] [CharP F p] (i : ℕ) (hS : S ≤ G) (hT : G ≤ T) (mixed : ContainsMixed (p ^ i) S T)
    {c : ℝ} (cost : finrank K T ≤ finrank K S + c) : ∃ S' T' : Submodule K (ν → K),
      S' ≤ G ∧ G ≤ T' ∧ finrank K T' ≤ finrank K S' + (c + 2 * (v * γ)) ∧ derivSpan (Λ (p ^ i)) S' ≤ T' := by
  obtain ⟨A, pure, line⟩ := mixed.exists_pure (Nat.pow_pos prime.out.pos)
  have low := slow.rank_pure_le ratio hv hS hT ((algebraMap F K).comp (iterateFrobenius F p i))
    (fun a => map_pow (algebraMap F K) a _) line
  obtain ⟨A₀, low, compress⟩ := exists_flanders_compression A low
  refine ⟨(LinearMap.ker A₀).map S.subtype, (LinearMap.range A₀).comap T.mkQ, (Submodule.map_subtype_le _ _).trans hS,
    hT.trans (Submodule.le_comap_mkQ _ _), ?_, derivSpan_le.2 ?_⟩
  · have nullity := congrArg (Nat.cast (R := ℝ)) (linearRank_add_finrank_ker A₀)
    rw [Submodule.finrank_map_subtype_eq, Submodule.finrank_comap, Submodule.range_mkQ, top_inf_eq, Submodule.ker_mkQ,
      ← linearRank]
    rw [Nat.cast_add] at nullity ⊢
    linarith
  · rintro α hα _ ⟨u, hu, rfl⟩
    obtain small | ⟨l, rfl⟩ := mixed_or_pure (mem_monomialsUpToDegree.1 hα)
    · exact Submodule.le_comap_mkQ _ _ (mixed α (mem_monomialsUpToDegree.1 hα) small _ u.2)
    · exact Submodule.mem_comap.2 (pure l u ▸ compress l u hu :)

/-! ## The induction -/

/-- **Lemma A.2.** Up to `(8θ² - 2)/3 · vγ` dimensions, `G` contains all its derivatives of order at most `θ = pⁱ`. -/
theorem VariesSlowly.exists_contains_derivatives (slow : VariesSlowly X G γ) (ratio : RankRatioLE F X .univ v) (hv : 0 ≤ v)
    (hγ : 0 ≤ γ) (p : ℕ) [prime : Fact p.Prime] [CharP F p] (i : ℕ) : ∃ S T : Submodule K (ν → K), S ≤ G ∧ G ≤ T ∧
      finrank K T ≤ finrank K S + (8 * (p ^ i) ^ 2 - 2) / 3 * (v * γ) ∧ derivSpan (Λ (p ^ i)) S ≤ T := by
  induction i with
  | zero =>
    obtain ⟨S, T, hS, hT, cost, contains⟩ :=
      slow.exists_contains_pure ratio hv p 0 le_rfl le_rfl (containsMixed_one G) (add_zero _).ge
    exact ⟨S, T, hS, hT, cost.trans_eq (by ring), contains⟩
  | succ i ih =>
    obtain ⟨S, T, hS, hT, cost, contains⟩ := ih
    obtain ⟨S', T', hS', hT', cost, mixed⟩ := exists_containsMixed p contains cost
    obtain ⟨S, T, hS, hT, cost, contains⟩ :=
      slow.exists_contains_pure ratio hv p (i + 1) (hS'.trans hS) (hT.trans hT') (pow_succ' p i ▸ mixed) cost
    refine ⟨S, T, hS, hT, ?_, contains⟩
    have hp : (0 : ℝ) ≤ p - 2 := sub_nonneg.2 (mod_cast prime.out.two_le)
    linear_combination cost + mul_nonneg hp (by positivity : 0 ≤ (8 * p * (p ^ i) ^ 2 + 4) / 3 * (v * γ))

/-! ## Derivatives in one direction -/

/-- In any characteristic, `G` is invariant up to `vγ` dimensions under the first derivative in any direction. -/
theorem VariesSlowly.nearlyInvariant_one (slow : VariesSlowly X G γ) (ratio : RankRatioLE F X .univ v) (hv : 0 ≤ v)
    (y : Fin h → K) : NearlyInvariant G (lineDeriv y 1) (v * γ) := by
  obtain ⟨A, -, line⟩ := (containsMixed_one G).exists_pure Nat.one_pos
  have low := slow.rank_pure_le ratio hv le_rfl le_rfl (algebraMap F K) (fun _ => (pow_one _).symm) line (y · ^ 1)
  refine ⟨(LinearMap.ker (∑ l, y l ^ 1 • A l)).map G.subtype, G, Submodule.map_subtype_le _ _, le_rfl, ?_, ?_⟩
  · rw [Submodule.finrank_map_subtype_eq, ← linearRank_add_finrank_ker (∑ l, y l ^ 1 • A l), Nat.cast_add]
    linarith
  · rintro _ ⟨u, hu, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero G).1 ((line y u).symm.trans hu)

/-- In characteristic `p`, it is invariant up to `(8/3) θ² vγ` dimensions under the derivative of order `θ = pⁱ`. -/
theorem VariesSlowly.nearlyInvariant_pow (slow : VariesSlowly X G γ) (ratio : RankRatioLE F X .univ v) (hv : 0 ≤ v)
    (p : ℕ) [Fact p.Prime] [CharP F p] (i : ℕ) (y : Fin h → K) :
    NearlyInvariant G (lineDeriv y (p ^ i)) (8 / 3 * (p ^ i) ^ 2 * (v * γ)) := by
  have hγ : 0 ≤ γ := by
    obtain ⟨x, hx, -⟩ := ratio 0 0 0 0 trivial
    obtain ⟨Gx, dim, contains⟩ := slow x hx
    have le : G ≤ Gx := fun u hu => lineDeriv_zero _ u ▸ contains u hu 0
    linarith [(Nat.cast_le (α := ℝ)).2 (Submodule.finrank_mono le)]
  obtain ⟨S, T, hS, hT, cost, contains⟩ := slow.exists_contains_derivatives ratio hv hγ p i
  refine ⟨S, T, hS, hT, by linarith [mul_nonneg hv hγ], fun u hu => ?_⟩
  rw [lineDeriv_eq_sum]
  exact sum_mem fun α hα => T.smul_mem _ <| contains <|
    hasseVec_mem_derivSpan (mem_monomialsUpToDegree.2 (mem_monomialsOfDegree.1 hα).le) hu

end RankBarrier
