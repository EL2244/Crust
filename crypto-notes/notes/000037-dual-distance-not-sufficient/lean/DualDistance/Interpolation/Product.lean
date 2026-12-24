import DualDistance.Interpolation.Steps

/-!
# The product `W` along a curve

Step 2 in the proof of Proposition 4.2. The paper solves `V = V^(q) B(x)` by an infinite product in a ring of power
series. We keep the first `k` factors, `W = B(x ^ q ^ (k - 1)) ⋯ B(x)`, which make sense in any commutative algebra. If
`(t, w)` is on the curve, `x = t d + ζ` and `P = q ^ k`, then the product telescopes:

  `σ_d(t ^ P, w ^ P) W(x) = C_k ⋯ C₁ σ_d(t, w)`.

Each `Cᵢ` is what is left when a `σ` is moved past one factor `B`. In it, each power of `ζ` comes with a weight of at
most `b = 2r² + r`. We say this by giving `ζ` the weight `-b`, so that `Cᵢ` has weight at most 0. Then the weight of the
whole product is at most `q`, however large `k` is.
-/

noncomputable section
namespace DualDistance
open Finset SquareField

variable {F ι n R R' : Type} {r : ℕ} [Field F] [Fintype F] [SquareField F r] [Fintype n]
  [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R']

/-! ## Points of the curve whose coordinates have bounded weight -/

/-- `(t, w)` is on the curve, and its coordinates have at most `e` times their usual weights. -/
structure Filtration.HasPoint (𝓕 : Filtration F R) (r e : ℕ) (t w : R) : Prop where
  onCurve : OnCurve r t w
  t_mem : t ∈ 𝓕 (e * r)
  w_mem : w ∈ 𝓕 (e * (r + 1))

namespace Filtration.HasPoint
variable {𝓕 : Filtration F R} {e : ℕ} {t w : R} (h : 𝓕.HasPoint r e t w)
include h

theorem pow_sq : 𝓕.HasPoint r (r ^ 2 * e) (t ^ r ^ 2) (w ^ r ^ 2) where
  onCurve := by rw [OnCurve, pow_right_comm w, ← add_pow_pow F, h.onCurve, pow_right_comm]
  t_mem := 𝓕.mono (𝓕.pow_mem h.t_mem _) (by push_cast; linarith)
  w_mem := 𝓕.mono (𝓕.pow_mem h.w_mem _) (by push_cast; linarith)

variable [DecidableEq n] {V : Type} [AddCommGroup V] [Module R V] (S : Steps R r V (Matrix n n R)) {d u : V}
  (hd : S.J d * S.J' d = 0)
include hd

/-- The inverse of `σ` is the same expression with `w ^ r` for `w`. -/
theorem σ_inv_mul_σ : S.σ d t (w ^ r) * S.σ d t w = 1 := by
  rw [S.σ_mul_σ hd (SquareField.add_pow F _ _), h.onCurve, ← pow_succ, add_self F, add_self F]
  simp [Steps.σ, SquareField.zero_pow F]

/-- `σ = σ^(q) B(t d)`, where `B(t d)` is written as a value of `σ`. -/
theorem σ_pow_mul :
    S.σ d (t ^ r ^ 2) (w ^ r ^ 2) * S.σ d (t + t ^ r ^ 2) ((t + t ^ r ^ 2) ^ (r + 1)) = S.σ d t w := by
  have two := two_eq_zero F (R := R)
  have first : w ^ r + w = t ^ r * t := by rw [h.onCurve, pow_succ]
  have second : w ^ r ^ 2 + w ^ r = t ^ r ^ 2 * t ^ r := by
    simpa only [SquareField.add_pow F, mul_pow, ← pow_mul, ← sq] using congrArg (· ^ r) first
  rw [S.σ_mul_σ hd (SquareField.add_pow F _ _), pow_succ (t + _), SquareField.add_pow F]
  congr 1
  · linear_combination t ^ r ^ 2 * two
  · linear_combination second - first + ((t ^ r ^ 2) ^ r * (t + t ^ r ^ 2) + t ^ r ^ 2 * t ^ r) * two

variable (hJ : S.J d ∈ 𝓕.matrix n 0) (hJ' : S.J' d ∈ 𝓕.matrix n 0)
include hJ hJ'

/-- Conjugating `J(u)` by `σ` adds a weight of at most `2r² + r`. -/
theorem exists_conj_J (hu : S.J u ∈ 𝓕.matrix n (-(e * (2 * r ^ 2 + r)))) :
    ∃ C ∈ 𝓕.matrix n 0, S.σ d t w * (1 + S.J u) = C * S.σ d t w := by
  refine ⟨1 + S.σ d t w * S.J u * S.σ d t (w ^ r), add_mem (one_mem _ le_rfl) ?_, ?_⟩
  · have left : S.σ d t w * S.J u = (1 + t ^ r • S.J' d) * S.J u := by simp [Steps.σ, add_mul, mul_assoc, S.J_mul_J]
    have right : S.J u * S.σ d t (w ^ r) = S.J u * (1 + t ^ r • S.J' d + w ^ r • (S.J' d * S.J d)) := by
      simp [Steps.σ, mul_add, S.J_mul_J]
    have short : 1 + t ^ r • S.J' d ∈ 𝓕.matrix n (r * (e * r)) :=
      add_mem (one_mem _ (by positivity)) (𝓕.smul_mem_matrix (𝓕.pow_mem h.t_mem r) hJ')
    rw [left, mul_assoc, right]
    exact mul_mem_of_le _ short (mul_mem _ hu (add_mem (mono _ short (by gcongr; simp))
      (𝓕.smul_mem_matrix (𝓕.pow_mem h.w_mem r) (mul_mem_of_le _ hJ' hJ le_rfl)))) (by linarith)
  · rw [add_mul, mul_assoc, h.σ_inv_mul_σ S hd, mul_add, mul_one, mul_one, one_mul]

/-- Conjugating `J'(u)` by `σ` adds a weight of at most `2r + 1`. -/
theorem exists_conj_J' (hu : S.J' u ∈ 𝓕.matrix n (-(e * (2 * r + 1)))) :
    ∃ C ∈ 𝓕.matrix n 0, S.σ d t w * (1 + S.J' u) = C * S.σ d t w := by
  refine ⟨1 + S.σ d t w * S.J' u * S.σ d t (w ^ r), add_mem (one_mem _ le_rfl) ?_, ?_⟩
  · have left : S.σ d t w * S.J' u = (1 + t • S.J d + w • (S.J' d * S.J d)) * S.J' u := by
      simp [Steps.σ, add_mul, S.J'_mul_J']
    have right : S.J' u * S.σ d t (w ^ r) = S.J' u * (1 + t • S.J d) := by
      simp [Steps.σ, mul_add, S.J'_mul_J', S.J'_mul_J'_mul]
    have short : 1 + t • S.J d ∈ 𝓕.matrix n (e * r) :=
      add_mem (one_mem _ (by positivity)) (𝓕.smul_mem_matrix h.t_mem hJ)
    rw [left, mul_assoc, right]
    exact mul_mem_of_le _ (add_mem (mono _ short (by gcongr; simp))
      (𝓕.smul_mem_matrix h.w_mem (mul_mem_of_le _ hJ' hJ le_rfl))) (mul_mem _ hu short) (by linarith)
  · rw [add_mul, mul_assoc, h.σ_inv_mul_σ S hd, mul_add, mul_one, mul_one, one_mul]

omit hd in
theorem σ_mem : S.σ d t w ∈ 𝓕.matrix n (e * r ^ 2) := by
  have hr : (2 : ℤ) ≤ r := by exact_mod_cast two_le F
  refine add_mem (add_mem (add_mem (one_mem _ (by positivity)) ?_) ?_) ?_
  · exact 𝓕.smul_mem_matrix (𝓕.mono h.t_mem (by gcongr; nlinarith)) hJ
  · exact 𝓕.smul_mem_matrix (𝓕.mono (𝓕.pow_mem h.t_mem r) (by linarith)) hJ'
  · exact 𝓕.smul_mem_matrix (𝓕.mono h.w_mem (by gcongr; nlinarith)) (mul_mem_of_le _ hJ' hJ le_rfl)

end Filtration.HasPoint

/-! ## The product -/

variable (F ι n) in
/-- The matrices `J₁, …, J_ℓ` and `J'₁, …, J'_ℓ`. -/
structure Generators where
  J : ι → Matrix n n F
  J' : ι → Matrix n n F
  J_mul_J : ∀ i j, J i * J j = 0
  J'_mul_J' : ∀ i j, J' i * J' j = 0

namespace Generators
variable [Fintype ι] [DecidableEq n] (G : Generators F ι n)

variable (R) in
/-- The sums `J(x)` and `J'(x)`, for `x` with coordinates in any commutative algebra. -/
def steps : Steps R r (ι → R) (Matrix n n R) where
  J := .mk' (fun x => ∑ i, x i • (G.J i).map (algebraMap F R)) (by simp [add_smul, sum_add_distrib])
  J' := .mk' (fun x => ∑ i, x i ^ r • (G.J' i).map (algebraMap F R))
    (by simp [SquareField.add_pow F, add_smul, sum_add_distrib])
  J_smul := by simp [smul_sum, mul_smul]
  J'_smul := by simp [smul_sum, mul_pow, mul_smul]
  J_mul_J := by simp [sum_mul_sum, ← Matrix.map_mul, G.J_mul_J]
  J'_mul_J' := by simp [sum_mul_sum, ← Matrix.map_mul, G.J'_mul_J']

theorem steps_J (x : ι → R) : (G.steps R).J x = ∑ i, x i • (G.J i).map (algebraMap F R) := rfl

theorem steps_J' (x : ι → R) : (G.steps R).J' x = ∑ i, x i ^ r • (G.J' i).map (algebraMap F R) := rfl

/-- The matrix `B(x)` of equation (4.1). -/
def B (x : ι → R) : Matrix n n R := (1 + (G.steps R).J' (x + x ^ r ^ 2)) * (1 + (G.steps R).J (x + x ^ r ^ 2))

/-- The product `B(x ^ q ^ (k - 1)) ⋯ B(x ^ q) B(x)`. -/
def W : ℕ → (ι → R) → Matrix n n R
  | 0, _ => 1
  | k + 1, x => W k (x ^ r ^ 2) * G.B x

section Map
variable (f : R →ₐ[F] R') (x : ι → R)

theorem map_J : f.mapMatrix ((G.steps R).J x) = (G.steps R').J (f ∘ x) := by
  ext; simp [steps_J, Matrix.sum_apply]

theorem map_J' : f.mapMatrix ((G.steps R).J' x) = (G.steps R').J' (f ∘ x) := by
  ext; simp [steps_J', Matrix.sum_apply]

theorem map_σ (t w : R) : f.mapMatrix ((G.steps R).σ x t w) = (G.steps R').σ (f ∘ x) (f t) (f w) := by
  have smul (c : R) (A : Matrix n n R) : f.mapMatrix (c • A) = f c • f.mapMatrix A := by ext; simp
  simp only [Steps.σ, map_add, map_one, smul, map_mul, map_pow, map_J, map_J']

theorem map_W (k : ℕ) : f.mapMatrix (G.W k x) = G.W k (f ∘ x) := by
  induction k generalizing x with
  | zero => exact map_one _
  | succ k ih =>
    have pow : f ∘ (x ^ r ^ 2) = (f ∘ x) ^ r ^ 2 := by ext; simp
    have add : f ∘ (x + x ^ r ^ 2) = f ∘ x + (f ∘ x) ^ r ^ 2 := by ext; simp
    simp only [W, B, map_mul, map_add, map_one, ih, map_J, map_J', pow, add]

end Map

theorem W_zero (k : ℕ) : G.W k (0 : ι → R) = 1 := by
  have : (0 : ι → R) ^ r ^ 2 = 0 := by rw [sq, pow_mul, SquareField.zero_pow F, SquareField.zero_pow F]
  induction k with
  | zero => rfl
  | succ k ih => simp [W, B, this, ih]

/-- The product is unchanged when `x` is translated by a position. -/
theorem W_add (k : ℕ) (a : ι → F) (x : ι → R) : G.W k (algebraMap F R ∘ a + x) = G.W k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have pow : (algebraMap F R ∘ a + x) ^ r ^ 2 = algebraMap F R ∘ a + x ^ r ^ 2 := by
      ext; simp [add_pow_pow F, algebraMap_pow_sq]
    rw [W, W, B, B, pow, ih, add_add_add_comm, add_self F, zero_add]

/-! ## Its weight -/

variable {𝓕 : Filtration F R} {e : ℕ} {t w : R} {d : ι → F} {ζ : ι → R}

theorem J_mem {c : ℤ} (h : ∀ i, ζ i ∈ 𝓕 c) : (G.steps R).J ζ ∈ 𝓕.matrix n c :=
  Submodule.sum_mem _ fun i _ => 𝓕.smul_mem_matrix (h i) (𝓕.map_mem_matrix _)

theorem J'_mem {c c' : ℤ} (h : ∀ i, ζ i ∈ 𝓕 c) (le : r * c ≤ c') : (G.steps R).J' ζ ∈ 𝓕.matrix n c' :=
  Submodule.sum_mem _ fun i _ => 𝓕.smul_mem_matrix (𝓕.mono (𝓕.pow_mem (h i) r) le) (𝓕.map_mem_matrix _)

variable (d) in
/-- The matrix `σ_d(t, w)`, for `t` and `w` in any commutative algebra. -/
abbrev σ (t w : R) : Matrix n n R := (G.steps R).σ (algebraMap F R ∘ d) t w

/-- One step of the telescope: `σ^(q) B(t d + ζ) = C σ`, where `C` has weight at most 0. -/
theorem exists_σ_mul_B (hd : (G.steps F).IsDirection d) (h : 𝓕.HasPoint r e t w)
    (hζ : ∀ i, ζ i ∈ 𝓕 (-(e * (2 * r ^ 2 + r)))) :
    ∃ C ∈ 𝓕.matrix n 0, G.σ d (t ^ r ^ 2) (w ^ r ^ 2) * G.B (t • (algebraMap F R ∘ d) + ζ) = C * G.σ d t w := by
  set S := G.steps R
  set d' := algebraMap F R ∘ d
  set u := ζ + ζ ^ r ^ 2
  have hd' : S.J d' * S.J' d' = 0 := by
    have := congrArg (Algebra.ofId F R).mapMatrix hd.J_mul_J'
    rwa [map_mul, map_J, map_J', map_zero] at this
  have hJ : S.J d' ∈ 𝓕.matrix n 0 := G.J_mem fun i => 𝓕.algebraMap_mem (d i) le_rfl
  have hJ' : S.J' d' ∈ 𝓕.matrix n 0 := G.J'_mem (fun i => 𝓕.algebraMap_mem (d i) le_rfl) (by simp)
  have hu (i) : u i ∈ 𝓕 (-(e * (2 * r ^ 2 + r))) := add_mem (hζ i) <| 𝓕.mono (𝓕.pow_mem (hζ i) _) <| by
    rw [mul_neg, neg_le_neg_iff]
    exact le_mul_of_one_le_left (by positivity) (by have := two_le F; exact_mod_cast Nat.one_le_pow _ _ (by omega))
  have factors : G.B (t • d' + ζ) =
      (1 + S.J' u) * S.σ d' (t + t ^ r ^ 2) ((t + t ^ r ^ 2) ^ (r + 1)) * (1 + S.J u) := by
    rw [B, line_pow_sq, add_add_add_comm, ← add_smul]
    generalize t + t ^ r ^ 2 = s
    change (1 + S.J' (s • d' + u)) * (1 + S.J (s • d' + u)) = _
    simp only [Steps.σ, map_add, S.J_smul, S.J'_smul, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      mul_assoc, S.J_mul_J, S.J'_mul_J', S.J'_mul_J'_mul, mul_zero, zero_mul, smul_zero]
    module
  obtain ⟨C', hC', conj'⟩ := h.pow_sq.exists_conj_J' S hd' hJ hJ' (G.J'_mem hu (by push_cast; linarith))
  obtain ⟨C, hC, conj⟩ := h.exists_conj_J S hd' hJ hJ' (G.J_mem hu)
  refine ⟨C' * C, Filtration.mul_mem_of_le _ hC' hC le_rfl, ?_⟩
  rw [factors, ← mul_assoc, ← mul_assoc, conj', mul_assoc C', h.σ_pow_mul S hd', mul_assoc, conj, mul_assoc]

/-- The matrix `V = σ^(P) W` has weight at most `q`, if `ζ` is given the weight `-(2r² + r)`. For the induction, all
weights are scaled by a factor `e`. -/
theorem σ_mul_W_mem (hd : (G.steps F).IsDirection d) (h : 𝓕.HasPoint r e t w)
    (hζ : ∀ i, ζ i ∈ 𝓕 (-(e * (2 * r ^ 2 + r)))) (k : ℕ) :
    G.σ d (t ^ (r ^ 2) ^ k) (w ^ (r ^ 2) ^ k) * G.W k (t • (algebraMap F R ∘ d) + ζ) ∈ 𝓕.matrix n (e * r ^ 2) := by
  suffices ∃ C ∈ 𝓕.matrix n 0,
      G.σ d (t ^ (r ^ 2) ^ k) (w ^ (r ^ 2) ^ k) * G.W k (t • (algebraMap F R ∘ d) + ζ) = C * G.σ d t w by
    obtain ⟨C, hC, eq⟩ := this
    exact eq ▸ Filtration.mul_mem_of_le _ hC (h.σ_mem _ (G.J_mem fun i => 𝓕.algebraMap_mem (d i) le_rfl)
      (G.J'_mem (fun i => 𝓕.algebraMap_mem (d i) le_rfl) (by simp))) (by simp)
  induction k generalizing e t w ζ with
  | zero => exact ⟨1, Filtration.one_mem _ le_rfl, by simp [W]⟩
  | succ k ih =>
    obtain ⟨C', hC', rest⟩ := ih (ζ := ζ ^ r ^ 2) h.pow_sq fun i => 𝓕.mono (𝓕.pow_mem (hζ i) _) (by push_cast; linarith)
    obtain ⟨C, hC, last⟩ := G.exists_σ_mul_B hd h hζ
    refine ⟨C' * C, Filtration.mul_mem_of_le _ hC' hC le_rfl, ?_⟩
    rw [W, line_pow_sq, pow_succ' (r ^ 2) k, pow_mul t, pow_mul w, ← mul_assoc, rest, mul_assoc, last, mul_assoc]

end Generators
end DualDistance
