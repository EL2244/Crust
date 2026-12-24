import RankBarrier.Definitions
import RankBarrier.Tools.Compression
import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.Numerical

/-!
# The rank ratio (Section 3.3)

The rules of Lemma 3.6. Rank ratios multiply along a chain, pass through linear and bilinear maps, and fall below 3 when
enough elements are added up.
-/

namespace RankBarrier

open Matrix
open scoped Pointwise

variable {F U V V' : Type} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [AddCommGroup V'] [Module F V'] {X Y W W' : Set V} {u v k l : ℝ} {f g : V}

/-! ## Cones and their sums -/

variable (F) in
/-- A *cone* is closed under multiplication by scalars. -/
def IsCone (X : Set V) : Prop := ∀ c : F, ∀ x ∈ X, c • x ∈ X

theorem isCone_submodule (S : Submodule F V) : IsCone F (S : Set V) := fun c _ => S.smul_mem c

theorem IsCone.image (h : IsCone F X) (π : V →ₗ[F] V') : IsCone F (π '' X) := by
  rintro c _ ⟨x, hx, rfl⟩
  exact ⟨c • x, h c x hx, map_smul π c x⟩

theorem IsCone.image2 (h : IsCone F X) (β : V →ₗ[F] U →ₗ[F] V') (Y : Set U) : IsCone F (Set.image2 (β · ·) X Y) := by
  rintro c _ ⟨x, hx, y, hy, rfl⟩
  exact ⟨c • x, h c x hx, y, hy, by simp⟩

theorem zero_mem_sums : 0 ∈ sums k X := Set.zero_mem_nsmul (Set.mem_insert 0 X)

theorem sums_mono (hk : k ≤ l) (h : X ⊆ Y) : sums k X ⊆ sums l Y :=
  Set.nsmul_subset_nsmul (Set.insert_subset_insert h) (Set.mem_insert 0 Y) (Nat.floor_mono hk)

theorem add_mem_sums (hk : 0 ≤ k) (hf : f ∈ sums k X) (hg : g ∈ X) : f + g ∈ sums (k + 1) X := by
  rw [sums, Nat.floor_add_one hk, succ_nsmul]
  exact Set.add_mem_add hf (.inr hg)

theorem image_sums (π : V →ₗ[F] V') : π '' sums k X = sums k (π '' X) := by
  rw [sums, Set.image_nsmul, Set.image_insert_eq, map_zero, sums]

theorem map_mem_sums (π : V →ₗ[F] V') (hf : f ∈ sums k X) : π f ∈ sums k (π '' X) :=
  (image_sums π).subset ⟨f, hf, rfl⟩

theorem sums_subset {S : Submodule F V} (h : X ⊆ S) : sums k X ⊆ S := fun _ hf => by
  obtain ⟨x, hx, rfl⟩ := Set.mem_nsmul_iff_sum.1 hf
  exact sum_mem fun i _ => Set.insert_subset S.zero_mem h (hx i)

theorem IsCone.sums (h : IsCone F X) : IsCone F (sums k X) := fun c _ hf =>
  sums_mono le_rfl (Set.image_subset_iff.2 (h c)) (map_mem_sums (c • LinearMap.id : V →ₗ[F] V) hf)

/-- Induction on a sum, keeping count of its terms. -/
theorem sums_induction {P : ℕ → V → Prop} (hk : 0 ≤ k) (zero : P 0 0) (step : ∀ j f, ∀ x ∈ X, P j f → P (j + 1) (x + f))
    (hf : f ∈ sums k X) : ∃ j : ℕ, j ≤ k ∧ P j f := by
  suffices ∀ m : ℕ, ∀ f ∈ m • insert 0 X, ∃ j ≤ m, P j f by simpa only [Nat.le_floor_iff hk] using this _ f hf
  intro m
  induction m with
  | zero => simpa using zero
  | succ m ih =>
    rw [succ_nsmul']
    rintro _ ⟨x, hx, g, hg, rfl⟩
    obtain ⟨j, le, h⟩ := ih g hg
    rcases hx with rfl | hx
    exacts [⟨j, by omega, by simpa using h⟩, ⟨j + 1, by omega, step j g x hx h⟩]

/-- If `0 ∈ X`, a sum of at most `k` terms is a sum of exactly `k`. -/
theorem exists_fin_of_mem_sums {k : ℕ} (zero : 0 ∈ X) (hf : f ∈ sums k X) :
    ∃ x : Fin k → V, (∀ i, x i ∈ X) ∧ ∑ i, x i = f := by
  rwa [sums, Nat.floor_natCast, Set.insert_eq_of_mem zero, Set.mem_nsmul_iff_sum] at hf

/-! ## The rules -/

namespace RankRatioLE

/-- The rows and columns may be indexed by any finite sets. -/
theorem exists_le (h : RankRatioLE F X W v) {m n : Type} [Fintype m] [Fintype n] (Ψ : V →ₗ[F] Matrix m n F) (hf : f ∈ W) :
    ∃ x ∈ X, (Ψ f).rank ≤ v * (Ψ x).rank := by
  let Ψ' : V →ₗ[F] Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) F :=
    { toFun := fun f => reindex (Fintype.equivFin m) (Fintype.equivFin n) (Ψ f)
      map_add' := fun _ _ => by rw [map_add]; rfl
      map_smul' := fun _ _ => by rw [map_smul]; rfl }
  have e (f : V) : (Ψ' f).rank = (Ψ f).rank := rank_reindex _ _ _
  simpa only [e] using h _ _ Ψ' f hf

theorem of_subset (h : W ⊆ X) : RankRatioLE F X W 1 := fun _ _ _ f hf => ⟨f, h hf, by simp⟩

theorem mono (h : RankRatioLE F X W v) (hX : X ⊆ Y) (hW : W' ⊆ W) (hv : v ≤ u) : RankRatioLE F Y W' u := fun _ _ Ψ f hf =>
  let ⟨x, hx, le⟩ := h _ _ Ψ f (hW hf)
  ⟨x, hX hx, le.trans (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _))⟩

theorem trans (h : RankRatioLE F X Y u) (h' : RankRatioLE F Y W v) (hv : 0 ≤ v) : RankRatioLE F X W (u * v) := by
  intro _ _ Ψ f hf
  obtain ⟨y, hy, le'⟩ := h' _ _ Ψ f hf
  obtain ⟨x, hx, le⟩ := h _ _ Ψ y hy
  exact ⟨x, hx, le'.trans ((mul_le_mul_of_nonneg_left le hv).trans_eq (by ring))⟩

theorem union (h : RankRatioLE F X W v) (h' : RankRatioLE F Y W' v) : RankRatioLE F (X ∪ Y) (W ∪ W') v := fun _ _ Ψ f =>
  Or.rec (h.mono Set.subset_union_left subset_rfl le_rfl _ _ Ψ f) (h'.mono Set.subset_union_right subset_rfl le_rfl _ _ Ψ f)

/-- To bound a rank ratio, assume that `Ψ` has rank at most `r` on `X` and bound its rank on `W`. -/
theorem of_bound (hX : X.Nonempty) (h : ∀ (p q r : ℕ) (Ψ : V →ₗ[F] Matrix (Fin p) (Fin q) F),
    (∀ x ∈ X, (Ψ x).rank ≤ r) → ∀ f ∈ W, (Ψ f).rank ≤ v * r) : RankRatioLE F X W v := fun p q Ψ f hf =>
  let ⟨x, hx, max⟩ := exists_max_of_bounded hX (fun x => (Ψ x).rank) fun _ _ => rank_le_width _
  ⟨x, hx, h p q _ Ψ max f hf⟩

/-- The rank ratio is at most `c` if every `Ψ` of rank at most `r` on `X` vanishes after a compression of cost `cr`. -/
theorem of_compression {c : ℕ} (hX : X.Nonempty) (h : ∀ (p q r : ℕ) (Ψ : V →ₗ[F] Matrix (Fin p) (Fin q) F),
    (∀ x ∈ X, (Ψ x).rank ≤ r) → ∃ Z, IsCompression (c * r) Z ∧ ∀ f ∈ W, Z (Ψ f) = 0) : RankRatioLE F X W c :=
  of_bound hX fun p q r Ψ low f hf => by
    obtain ⟨Z, hZ, zero⟩ := h p q r Ψ low
    have := hZ.rank_le (Ψ f)
    rw [zero f hf, Matrix.rank_zero, zero_add] at this
    exact_mod_cast this

/-- **Lemma 3.6(a).** -/
theorem image (h : RankRatioLE F X W v) (π : V →ₗ[F] V') : RankRatioLE F (π '' X) (π '' W) v := by
  rintro _ _ Ψ _ ⟨f, hf, rfl⟩
  obtain ⟨x, hx, le⟩ := h _ _ (Ψ ∘ₗ π) f hf
  exact ⟨π x, ⟨x, hx, rfl⟩, le⟩

/-- **Lemma 3.6(b).** The two arguments of a bilinear map can be replaced, one after the other. -/
theorem image2 {X' W' : Set U} (h : RankRatioLE F X W v) (h' : RankRatioLE F X' W' u) (hv : 0 ≤ v)
    (β : V →ₗ[F] U →ₗ[F] V') : RankRatioLE F (Set.image2 (β · ·) X X') (Set.image2 (β · ·) W W') (v * u) := by
  rintro _ _ Ψ _ ⟨P, hP, Q, hQ, rfl⟩
  obtain ⟨x, hx, le⟩ := h _ _ (Ψ ∘ₗ β.flip Q) P hP
  obtain ⟨y, hy, le'⟩ := h' _ _ (Ψ ∘ₗ β x) Q hQ
  exact ⟨β x y, ⟨x, hx, y, hy, rfl⟩, le.trans ((mul_le_mul_of_nonneg_left le' hv).trans_eq (mul_assoc _ _ _).symm)⟩

variable [Infinite F]

/-- One greedy step. Delete the rows and columns that `Ψ g` occupies, find an element of `X` that has large rank on the
rest, and add a generic multiple of it to `g`. -/
private theorem exists_greedy_step (h : RankRatioLE F X W v) (cone : IsCone F X) (hv : 0 < v) {p q : ℕ}
    (Ψ : V →ₗ[F] Matrix (Fin p) (Fin q) F) (hf : f ∈ W) (g : V) :
    ∃ x ∈ X, ((Ψ f).rank - 2 * (Ψ (g + x)).rank : ℝ) ≤ (1 - 2 / v) * ((Ψ f).rank - 2 * (Ψ g).rank) := by
  obtain ⟨L, R, hL, hR, hZ⟩ := exists_compression (Ψ g) (Ψ g)
  obtain ⟨x, hx, large⟩ := h _ _ (sandwich L R ∘ₗ Ψ) f hf
  obtain ⟨τ, gain⟩ := exists_rank_add_rank_le hL hR (Ψ x)
  refine ⟨τ • x, cone τ x hx, ?_⟩
  have rest : ((Ψ f).rank : ℝ) ≤ (L * Ψ f * R).rank + ((Ψ g).rank + (Ψ g).rank) := by exact_mod_cast hZ.rank_le (Ψ f)
  have gain : ((Ψ g).rank : ℝ) + (L * Ψ x * R).rank ≤ (Ψ g + τ • Ψ x).rank := by exact_mod_cast gain
  have large : ((L * Ψ f * R).rank : ℝ) ≤ v * (L * Ψ x * R).rank := large
  have : ((Ψ f).rank - 2 * (Ψ g).rank) / v ≤ (L * Ψ x * R).rank := (div_le_iff₀ hv).2 (by linarith)
  rw [map_add, map_smul]
  linear_combination 2 * this + 2 * gain

/-- **Lemma 3.6(c).** The sums of `k` elements have rank ratio at most `2 / (1 - exp (-2k/v))`. -/
theorem sums (h : RankRatioLE F X W v) (cone : IsCone F X) (hv : 2 ≤ v) {k : ℕ} (hk : 0 < k) :
    RankRatioLE F (sums k X) W (2 / (1 - Real.exp (-(2 * k / v)))) := by
  intro _ _ Ψ f hf
  have pos : 0 < v := by linarith
  have rate : 0 ≤ 1 - 2 / v := sub_nonneg.2 ((div_le_one pos).2 hv)
  have greedy (k : ℕ) : ∃ g ∈ RankBarrier.sums k X, ((Ψ f).rank - 2 * (Ψ g).rank : ℝ) ≤ (1 - 2 / v) ^ k * (Ψ f).rank := by
    induction k with
    | zero => exact ⟨0, zero_mem_sums, by simp⟩
    | succ k ih =>
      obtain ⟨g, hg, le⟩ := ih
      obtain ⟨x, hx, step⟩ := exists_greedy_step h cone pos Ψ hf g
      exact ⟨g + x, by simpa using add_mem_sums k.cast_nonneg hg hx,
        step.trans ((mul_le_mul_of_nonneg_left le rate).trans_eq (by ring))⟩
  obtain ⟨g, hg, le⟩ := greedy k
  have decay : (1 - 2 / v) ^ k ≤ Real.exp (-(2 * k / v)) :=
    calc _ ≤ Real.exp (-(2 / v)) ^ k := pow_le_pow_left₀ rate (by linarith [Real.add_one_le_exp (-(2 / v))]) k
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have lt : Real.exp (-(2 * k / v)) < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (by positivity))
  refine ⟨g, hg, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 lt)]
  linarith [mul_le_mul_of_nonneg_right decay (Nat.cast_nonneg (Ψ f).rank)]

/-- Sums of `5v/9` elements attain a third of the rank. -/
theorem sums_three (h : RankRatioLE F X W v) (cone : IsCone F X) (hv : 2 ≤ v) {k : ℕ} (hk : 5 * v ≤ 9 * k) :
    RankRatioLE F (RankBarrier.sums k X) W 3 := by
  refine (h.sums cone hv (k := k) (by exact_mod_cast (by linarith : (0 : ℝ) < k))).mono subset_rfl subset_rfl ?_
  have : Real.exp (-(2 * k / v)) ≤ Real.exp (-(10 / 9)) :=
    Real.exp_le_exp.2 (neg_le_neg ((le_div_iff₀ (by linarith)).2 (by linarith)))
  have : Real.exp (-(10 / 9)) ≤ 1 / 3 := by numerical
  rw [div_le_iff₀] <;> linarith

end RankRatioLE

end RankBarrier
