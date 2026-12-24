import PlantedClique.Gaussians.RareEvents
import PlantedClique.TensorPca.Precision.Draws
import PlantedClique.TensorPca.Precision.Messages
import PlantedClique.TensorPca.Turns.Backward
import Shared.LinearAlgebra.GrowthTactic

/-!
# The exact run is nearly always stable

Rounding errors stay small if every matrix whose polar factor is taken is well conditioned, and if the two vectors with
which the parties start their turns are not almost orthogonal. The structure `Stable`, at the end of this file, says
that these conditions rarely fail.

The paper checks such conditions in a null run and applies Lemma 14.12. We stay in the real run, and use crude bounds on
the effect of the two signals. For the inner product they give only the lower bound `1 / 512 ^ M`, where `M` is the
dimension of Alice's direction, and that is why we keep so many digits.
-/

noncomputable section

namespace PlantedClique.Pca

open Filter Matrix MeasureTheory Real

variable {I C : Type} [Fintype I] [Fintype C] {n t M : ℕ} {φ : C → ℝ}

/-! ## Alice's first message does not give her direction away -/

/-- Shifting Gaussian noise by `m` multiplies a probability by at most `K`, unless the likelihood ratio exceeds `K`. The
last term pays for this case, since the ratio has the mean square exp |m|². -/
private theorem ex_shift_le {q : (I → ℝ) → ℝ} (measurable : Measurable q) (nonneg : ∀ g, 0 ≤ q g)
    (bounded : ∀ g, |q g| ≤ 1) (m : I → ℝ) {K : ℝ} (pos : 0 < K) :
    ((gaussian I).ex fun g => q (m + g)) ≤ K * (gaussian I).ex q + exp (m ⬝ᵥ m) / K := by
  -- We bound the likelihood ratio `W` by `K` if it is small, and by `W² / K` if it is not.
  have split (g : I → ℝ) {W : ℝ} (hW : 0 < W) : W * q g ≤ K * q g + W ^ 2 / K := by
    obtain small | big := le_total W K
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right small (nonneg g)) (by positivity)
    · refine le_add_of_nonneg_of_le (mul_nonneg pos.le (nonneg g)) ?_
      grw [le_of_abs_le (bounded g), (one_le_div pos).2 big, sq, mul_div_assoc]
  have square (g : I → ℝ) : exp (m ⬝ᵥ g - m ⬝ᵥ m / 2) ^ 2 = exp (((2 : ℝ) • m) ⬝ᵥ g) * exp (-(m ⬝ᵥ m)) := by
    simp only [sq, ← exp_add, smul_dotProduct, smul_eq_mul]
    ring_nf
  have first : Integrable (fun g => K * q g) (stdGaussian I) := (Integrable.of_bounded measurable bounded).const_mul K
  have second : Integrable (fun g => exp (((2 : ℝ) • m) ⬝ᵥ g) * exp (-(m ⬝ᵥ m)) / K) (stdGaussian I) := by
    integrable_by_growth
  calc _ = ∫ g, exp (m ⬝ᵥ g - m ⬝ᵥ m / 2) * q g ∂stdGaussian I := integral_add_stdGaussian m measurable
    _ ≤ ∫ g, K * q g + exp (((2 : ℝ) • m) ⬝ᵥ g) * exp (-(m ⬝ᵥ m)) / K ∂stdGaussian I :=
        integral_mono_of_nonneg (.of_forall fun g => mul_nonneg (exp_pos _).le (nonneg g)) (first.add second)
          (.of_forall fun g => (split g (exp_pos _)).trans_eq (by rw [square]))
    _ = _ := by
        rw [integral_add first second, integral_const_mul, integral_div, integral_mul_const,
          integral_exp_dotProduct_stdGaussian, ← exp_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        exact congrArg (K * _ + exp · / K) (by ring)

/-- A unit vector that is independent of Alice's direction is rarely almost orthogonal to it. -/
private theorem pr_orthogonal_of_independent {B : ℝ} (large : 24 ≤ B) (few : Fintype.card I ≤ B) {ν : Random (I → ℝ)}
    (length : ∀ᵐ v ∂ν.toMeasure, l2Norm v = 1) :
    ((sphere I).ex fun c => ν.pr fun v => |v ⬝ᵥ c| < (B ^ 3)⁻¹) ≤ B⁻¹ + B⁻¹ :=
  calc _ = ((sphere I).bind fun c => ν.map (· ⬝ᵥ c)).pr (|·| < (B ^ 3)⁻¹) := by
        simp (disch := fun_prop) only [Random.pr_bind, Random.pr_map]
    _ = (ν.bind fun v => (sphere I).map (v ⬝ᵥ ·)).pr (|·| < (B ^ 3)⁻¹) :=
        congrArg (Random.pr · _) (Random.bind_comm _ _)
    _ ≤ _ := Random.pr_bind_le (length.mono fun v hv => (Random.pr_map _).trans_le (pr_sphere_tiny large few hv))

/-- Her signal has a squared length of at most `M`. So it multiplies a probability by at most `4 ^ M`, apart from an
exponentially small term. -/
private theorem ex_signal_le {c : I → ℝ} (hc : l2Norm c = 1) (short : l2Norm φ ≤ 1) {q : (I × C → ℝ) → ℝ}
    (nonneg : ∀ Y, 0 ≤ q Y) (bounded : ∀ Y, |q Y| ≤ 1) (measurable : Measurable q := by fun_prop) :
    ((gaussian (I × C)).ex fun G => q (√M • outer c φ + G)) ≤ 4 ^ M * (gaussian (I × C)).ex q + 3 ^ M / 4 ^ M := by
  have energy : (√M • outer c φ) ⬝ᵥ (√M • outer c φ) ≤ M := by
    rw [dotProduct_self_eq_l2Norm_sq, l2Norm_smul_of_nonneg (sqrt_nonneg _), mul_pow, sq_sqrt M.cast_nonneg,
      show l2Norm (outer c φ) = _ from l2Norm_tensor c φ, hc, one_mul]
    exact mul_le_of_le_one_right M.cast_nonneg (pow_le_one₀ (l2Norm_nonneg φ) short)
  refine (ex_shift_le (K := 4 ^ M) measurable nonneg bounded _ (by positivity)).trans ?_
  grw [energy, ← exp_one_pow, exp_one_lt_three]

/-- So a unit vector that is chosen after seeing her message is rarely almost orthogonal to her direction either. -/
private theorem pr_orthogonal_le (large : 2 ≤ M) (size : Fintype.card I = M) (short : l2Norm φ ≤ 1)
    (choose : (I × C → ℝ) → Random (I → ℝ)) (measurable : Measurable choose)
    (length : ∀ Y, ∀ᵐ v ∂(choose Y).toMeasure, l2Norm v = 1) :
    ((sphere I).ex fun c => (gaussian (I × C)).ex fun G =>
      (choose (√M • outer c φ + G)).pr fun v => |v ⬝ᵥ c| < (512 ^ M)⁻¹) ≤ 2 / 2 ^ M + (3 / 4) ^ M := by
  have : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  -- Without her signal, the chosen vector would be independent of her direction.
  let null (c : I → ℝ) := ((gaussian (I × C)).bind choose).pr fun v => |v ⬝ᵥ c| < (512 ^ M)⁻¹
  have integrable : Integrable null (sphere I).toMeasure := .of_bounded (by fun_prop) fun _ => Random.abs_pr_le_one _ _
  have rare : (sphere I).ex null ≤ (8 ^ M)⁻¹ + (8 ^ M)⁻¹ := by
    have cube : ((8 : ℝ) ^ M) ^ 3 = 512 ^ M := by rw [← pow_mul, pow_mul']; norm_num
    have few : Fintype.card I ≤ (8 : ℝ) ^ M := by exact_mod_cast size.trans_le (Nat.lt_pow_self (a := 8) (by omega)).le
    have constants : 24 ≤ (8 : ℝ) ^ M := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) large)
    have independent := pr_orthogonal_of_independent (ν := (gaussian (I × C)).bind choose) constants few
      (Random.ae_bind (ae_of_all _ length))
    rwa [cube] at independent
  calc _ ≤ (sphere I).ex fun c => 4 ^ M * null c + 3 ^ M / 4 ^ M := by
        refine integral_mono_ae
          (.of_bounded (by unfold outer; fun_prop) fun _ => Random.abs_ex_le_const _ fun _ => Random.abs_pr_le_one _ _)
          ((integrable.const_mul _).add (integrable_const _)) (ae_sphere.mono fun c hc => ?_)
        simp (disch := fun_prop) only [null, Random.pr_bind]
        exact ex_signal_le (q := fun Y => (choose Y).pr _) hc short (fun _ => Random.pr_nonneg _ _)
          fun _ => Random.abs_pr_le_one _ _
    _ = 4 ^ M * (sphere I).ex null + 3 ^ M / 4 ^ M := by
        rw [Random.ex, integral_add (integrable.const_mul _) (integrable_const _)]
        simp [Random.ex, integral_const_mul]
    _ ≤ 4 ^ M * ((8 ^ M)⁻¹ + (8 ^ M)⁻¹) + 3 ^ M / 4 ^ M := by gcongr
    _ = _ := by
        rw [show (8 : ℝ) = 4 * 2 by norm_num, mul_pow, div_pow]
        field_simp
        ring

/-! ## The coins of the first two messages -/

/-- Alice's direction and noise, and then Bob's. -/
abbrev OpeningCoins (n t : ℕ) (C : Type) : Type :=
  (Vec n (t + 1) × Matrix (Fin (n ^ (t + 1))) C ℝ) × Vec n t × Matrix (Fin (n ^ t)) (Fin (n ^ (t + 1))) ℝ

/-- The distribution of these coins. -/
def openingCoins (n t : ℕ) (C : Type) [Fintype C] : Random (OpeningCoins n t C) :=
  ((sphere _).prod (gaussianMatrix _ _)).prod ((sphere _).prod (gaussianMatrix _ _))

namespace OpeningCoins

variable (s : ℝ) (φ ψ : C → ℝ)

/-- Alice's direction. -/
protected abbrev c (ω : OpeningCoins n t C) : Vec n (t + 1) := ω.1.1

/-- Alice's noise. -/
protected abbrev G (ω : OpeningCoins n t C) : Matrix (Fin (n ^ (t + 1))) C ℝ := ω.1.2

/-- Bob's direction. -/
protected abbrev d (ω : OpeningCoins n t C) : Vec n t := ω.2.1

/-- Bob's noise. -/
protected abbrev G' (ω : OpeningCoins n t C) : Matrix (Fin (n ^ t)) (Fin (n ^ (t + 1))) ℝ := ω.2.2

/-- Alice's first message. -/
def Y (ω : OpeningCoins n t C) : Matrix (Fin (n ^ (t + 1))) C ℝ := √((n : ℝ) ^ (t + 1)) • vecMulVec ω.c φ + ω.G

/-- Bob's reply. -/
def X (ω : OpeningCoins n t C) : Matrix (Fin (n ^ t)) (Fin (n ^ (t + 1))) ℝ := s • vecMulVec ω.d (ω.Y φ *ᵥ ψ) + ω.G'

@[fun_prop] theorem measurable_X : Measurable (X s φ ψ : OpeningCoins n t C → _) := by unfold X Y; fun_prop

/-- Bob's reply is well conditioned. -/
def Conditioned (ω : OpeningCoins n t C) : Prop := NearlyOrthonormal (1 / 8) ((√((n : ℝ) ^ (t + 1)))⁻¹ • (ω.X s φ ψ)ᵀ)

/-- The inner product ⟨Fc, d⟩, which the turns preserve. -/
def innerProduct (ω : OpeningCoins n t C) : ℝ := (polar (ω.X s φ ψ) *ᵥ ω.c) ⬝ᵥ ω.d

variable {s φ ψ}

/-- Bob's signal is too faint to move the singular values of his noise. -/
private theorem conditioned {c : Vec n (t + 1)} {d : Vec n t} {G G'} (pos : 0 < n) (faint : |s| ≤ 1 / n)
    (hφ : l2Norm φ ≤ 1) (hψ : l2Norm ψ = 1) (hc : l2Norm c = 1) (hd : l2Norm d = 1)
    (short : l2Norm (G *ᵥ ψ) ≤ (n / 48 - 1) * √((n : ℝ) ^ (t + 1)))
    (noise : NearlyOrthonormal (1 / 16) ((√((n : ℝ) ^ (t + 1)))⁻¹ • G'ᵀ)) : Conditioned s φ ψ ((c, G), d, G') := by
  have inner : |φ ⬝ᵥ ψ| ≤ 1 := (abs_dotProduct_le φ ψ).trans (by rwa [hψ, mul_one])
  -- What Bob reads of Alice's message is her signal, of length at most √M, plus her noise.
  have heard : l2Norm (Y φ ((c, G), d, G') *ᵥ ψ) ≤ n / 48 * √((n : ℝ) ^ (t + 1)) := by
    rw [Y, add_mulVec, smul_mulVec, rankOne_mulVec]
    refine (l2Norm_add_le _ _).trans ?_
    rw [l2Norm_smul_of_nonneg (sqrt_nonneg _), l2Norm_real_smul, hc]
    linarith [mul_le_mul_of_nonneg_left inner (sqrt_nonneg ((n : ℝ) ^ (t + 1)))]
  -- He multiplies it by at most `1 / n`, so his signal has norm at most √M / 48.
  refine (noise.perturb (δ := 1 / 48) ?_ (by norm_num)).mono (by norm_num)
  rw [X, ← smul_sub, ← transpose_sub, add_sub_cancel_right, opNorm_real_smul, opNorm_transpose, opNorm_real_smul,
    opNorm_vecMulVec, hd, one_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ (√((n : ℝ) ^ (t + 1)))⁻¹ * (1 / n * (n / 48 * √((n : ℝ) ^ (t + 1)))) := by gcongr
    _ = _ := by field_simp

/-- So his reply is well conditioned, unless the part of Alice's noise that he reads is long, or his own noise is badly
conditioned. -/
private theorem pr_not_conditioned_le {δ δ' : ℝ} (pos : 0 < n) (large : √n + 1 ≤ n / 48) (faint : |s| ≤ 1 / n)
    (hφ : l2Norm φ ≤ 1) (hψ : l2Norm ψ = 1)
    (alice : ((gaussianMatrix (Fin (n ^ (t + 1))) C).pr fun G => √n * √((n : ℝ) ^ (t + 1)) < l2Norm (G *ᵥ ψ)) ≤ δ)
    (bob : ((gaussianMatrix (Fin (n ^ t)) (Fin (n ^ (t + 1)))).pr fun G' =>
      ¬NearlyOrthonormal (1 / 16) ((√((n : ℝ) ^ (t + 1)))⁻¹ • G'ᵀ)) ≤ δ') :
    (openingCoins n t C).pr (¬·.Conditioned s φ ψ) ≤ δ + δ' := by
  have : NeZero n := ⟨pos.ne'⟩
  have length (i : ℕ) (J : Type) [Fintype J] :
      ∀ᵐ p ∂((sphere (Fin (n ^ i))).prod (gaussianMatrix (Fin (n ^ i)) J)).toMeasure, l2Norm p.1 = 1 :=
    Measure.quasiMeasurePreserving_fst.ae ae_sphere
  calc _ ≤ (openingCoins n t C).pr fun ω => √n * √((n : ℝ) ^ (t + 1)) < l2Norm (ω.G *ᵥ ψ) ∨
        ¬NearlyOrthonormal (1 / 16) ((√((n : ℝ) ^ (t + 1)))⁻¹ • ω.G'ᵀ) := by
        refine Random.pr_mono_ae ?_
        filter_upwards [Random.ae_prod (length (t + 1) C) (length t _)] with ω ⟨hc, hd⟩ bad
        refine or_iff_not_imp_left.2 fun short noise => bad (conditioned pos faint hφ hψ hc hd ?_ noise)
        exact (not_lt.1 short).trans (by gcongr ?_ * _; linarith)
    _ ≤ δ + δ' := (Random.pr_or_le _ _ _).trans <| add_le_add
        (Random.pr_prod_le_symm fun _ => Random.pr_prod_le fun _ => alice)
        (Random.pr_prod_le fun _ => Random.pr_prod_le fun _ => bob)

/-- Both happen with negligible probability. -/
theorem eventually_conditioned (t A : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ (C : Type) [Fintype C] (s : ℝ) (φ ψ : C → ℝ),
    |s| ≤ 1 / n → l2Norm φ ≤ 1 → l2Norm ψ = 1 → (openingCoins n t C).pr (¬·.Conditioned s φ ψ) ≤ 2 / (n : ℝ) ^ A := by
  have large : ∀ᶠ n : ℕ in atTop, 0 < n ∧ √n + 1 ≤ n / 48 := by growth
  filter_upwards [eventually_gaussian_short one_pos A, eventually_nearlyOrthonormal (ε := 1 / 16) (by norm_num) A,
    large] with n short tall ⟨pos, large⟩ C _ s φ ψ faint hφ hψ
  have : NeZero n := ⟨pos.ne'⟩
  -- What he reads of her noise is a Gaussian vector, and the transpose of his own is a tall Gaussian matrix.
  have alice := short (Fin (n ^ (t + 1)))
  rw [← gaussianMatrix_map_mulVec hψ, Random.pr_map _, Fintype.card_fin, Nat.cast_pow, one_mul,
    sqrt_mul n.cast_nonneg] at alice
  have bob := tall (Fin (n ^ (t + 1))) (Fin (n ^ t)) (by simp only [Fintype.card_fin, ← pow_succ']; omega)
  rw [← gaussianMatrix_map_transpose, Random.pr_map _, Fintype.card_fin, Nat.cast_pow] at bob
  exact (pr_not_conditioned_le pos large faint hφ hψ alice bob).trans_eq (by ring)

/-- The inner product ⟨Fc, d⟩ is that of `c` with the unit vector Fᵀd, so it is rarely tiny. -/
theorem pr_innerProduct_tiny (large : 2 ≤ n) (s : ℝ) (short : l2Norm φ ≤ 1) (ψ : C → ℝ) :
    ((openingCoins n t C).pr fun ω => |ω.innerProduct s φ ψ| < (512 ^ n ^ (t + 1))⁻¹)
      ≤ 2 / 2 ^ n ^ (t + 1) + (3 / 4) ^ n ^ (t + 1) := by
  have : NeZero n := ⟨by omega⟩
  -- The vector Fᵀd depends on `c` only through Alice's message.
  let choose (Y : Fin (n ^ (t + 1)) × C → ℝ) := (sphere (Fin (n ^ t))).bind fun d =>
    (gaussianMatrix _ _).map fun G' => (polar (s • vecMulVec d (mat Y *ᵥ ψ) + G'))ᵀ *ᵥ d
  have length (Y) : ∀ᵐ v ∂(choose Y).toMeasure, l2Norm v = 1 :=
    Random.ae_bind <| ae_sphere.mono fun d hd => (Random.ae_map).2 <|
      (ae_polar_add_orthonormal_rows (card_le_card_succ n t) _).mono fun G' rows =>
        (l2Norm_isometry_mulVec rows d).trans hd
  refine le_of_eq_of_le ?_ <| pr_orthogonal_le (large.trans (Nat.le_self_pow t.succ_ne_zero n)) (Fintype.card_fin _)
    short choose (by unfold choose mat; fun_prop) length
  rw [openingCoins, gaussianMatrix.eq_1 _ C]
  simp (disch := fun_prop) only [innerProduct, X, Y, choose, Random.prod_eq, Random.bind_bind, Random.map_bind,
    Random.bind_map]
  simp (disch := fun_prop) only [Random.pr_bind, Random.pr_map, adjoint_dotProduct, dotProduct_comm _ (polar _ *ᵥ _),
    Nat.cast_pow]
  rfl

end OpeningCoins

/-! ## All conditions together -/

/-- A conversation of `t` turns is stable at the scale `Λ`. Each kind of failure has probability at most `δ`. -/
structure Stable (n t : ℕ) (Λ δ : ℝ) : Prop where
  pos : 0 < n
  /-- The scale covers all dimensions. -/
  rows : Fintype.card (Fin (n ^ (t + 1))) ≤ Λ
  /-- The rounding of a coin or of a message fails with probability about `1 / Λ`. -/
  small : Λ⁻¹ ≤ δ
  /-- In a turn, the matrix whose polar factor is sent is well conditioned. -/
  turn : ∀ (i : ℕ) (v : Vec n (i + 1)) (o : Vec n i), l2Norm v = 1 → l2Norm o = 1 →
    ((gaussianMatrix _ _).pr fun G => ¬NearlyOrthonormal (1 / 8) ((√((n : ℝ) ^ (i + 1)))⁻¹ • spanning v o G)) ≤ δ
  /-- So is Bob's reply. -/
  reply : ∀ (C : Type) [Fintype C] (s : ℝ) (φ ψ : C → ℝ), |s| ≤ 1 / n → l2Norm φ ≤ 1 → l2Norm ψ = 1 →
    (openingCoins n t C).pr (¬·.Conditioned s φ ψ) ≤ δ
  /-- The inner product of the parties' vectors is not tiny. -/
  innerProduct : ∀ (C : Type) [Fintype C] (s : ℝ) (φ ψ : C → ℝ), l2Norm φ ≤ 1 →
    ((openingCoins n t C).pr fun ω => ¬Λ⁻¹ ≤ |ω.innerProduct s φ ψ|) ≤ δ

theorem Stable.nonneg {Λ δ : ℝ} {w : ℕ} (stable : Stable n t Λ δ) (ample : Ample Λ w) : 0 ≤ δ :=
  (inv_nonneg.2 (by linarith [ample.large])).trans stable.small

theorem Stable.columns {Λ δ : ℝ} (stable : Stable n t Λ δ) : Fintype.card (Fin (n ^ t)) ≤ Λ :=
  have : NeZero n := ⟨stable.pos.ne'⟩
  (Nat.cast_le.2 (card_le_card_succ n t)).trans stable.rows

/-- With `M = n ^ (t + 1)`, the scale `Λ = 512 ^ M` will do, and `900 M` places make up for its hundredth power. -/
theorem eventually_stable (t A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ Λ, Ample Λ (900 * n ^ (t + 1)) ∧ Stable n t Λ (2 / (n : ℝ) ^ A) := by
  have scale : ∀ᶠ M : ℕ in atTop, (24 : ℝ) ≤ 512 ^ M ∧ (M : ℝ) ≤ 512 ^ M ∧ (512 ^ M : ℝ)⁻¹ ≤ 2 / (M : ℝ) ^ A ∧
      (2 / 2 ^ M + (3 / 4) ^ M : ℝ) ≤ 2 / (M : ℝ) ^ A := by growth
  obtain ⟨least, scale⟩ := eventually_atTop.1 scale
  filter_upwards [eventually_spanning_nearlyOrthonormal (ε := 1 / 8) (by norm_num) A,
    OpeningCoins.eventually_conditioned t A, eventually_ge_atTop (least + 2)] with n turn reply large
  have pos : 0 < n := by omega
  have grows := Nat.le_self_pow t.succ_ne_zero n
  have fewer : 2 / ((n ^ (t + 1) : ℕ) : ℝ) ^ A ≤ 2 / (n : ℝ) ^ A := by gcongr
  have hundredth (M : ℕ) : ((512 : ℝ) ^ M) ^ 100 ≤ 2 ^ (900 * M) := by
    rw [show (512 : ℝ) = 2 ^ 9 by norm_num, ← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ one_le_two (by omega)
  obtain ⟨constants, rows, small, rare⟩ := scale _ (le_trans (by omega) grows)
  refine ⟨512 ^ n ^ (t + 1), ⟨constants, hundredth _⟩, ?_⟩
  exact {
    pos := pos
    rows := by rwa [Fintype.card_fin]
    small := small.trans fewer
    turn := fun i v o hv ho => (turn i v o hv ho).trans (by gcongr; norm_num)
    reply := reply
    innerProduct := fun C _ s φ ψ short => by
      simpa only [not_le] using ((OpeningCoins.pr_innerProduct_tiny (by omega) s short ψ).trans rare).trans fewer }

end PlantedClique.Pca
