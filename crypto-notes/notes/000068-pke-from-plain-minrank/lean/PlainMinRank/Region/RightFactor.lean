import PlainMinRank.Region.Nest
import PlainMinRank.Garbling

/-!
# Making the right factor of the noise uniform (Lemmas 15.4 and 15.5)

This is a garbling whose gates are samples of the given pad. Each input sample is such a sample too, with its right factor flooded
by a short pad. The garbling adds a few uniform public matrices. When many samples are stacked, these become part of the noise.
-/

noncomputable section
namespace PlainMinRank
open Complexity Matrix Noise

variable {Ω Ω' ι κ c N V R C : Type} [Fintype ι] [Fintype κ] [Fintype c] [Fintype N] [Fintype V] [Fintype C] {𝒟 : Tests} {ε : ℝ}
  {π : PublicPart} {w w' k r u M g G : ℕ}

/-! ## Noise with a uniform right factor -/

/-- The noise is a public left factor with `w` columns, times a uniform right factor. -/
def PublicPart.UniformRight (π : PublicPart) (w : ℕ) (ν : π.Ω → Law (Matrix R C F2)) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (Ω : Type) (μ : Law Ω) (L : π.Ω → Ω → Matrix R κ F2), Fintype.card κ ≤ w ∧
    (∀ ω, AffineIn π.view fun x => L x ω) ∧ ∀ x, ν x = μ.bind fun ω => law fun Q : Matrix κ C F2 => L x ω * Q

theorem PublicPart.UniformRight.plus {ν ν' : π.Ω → Law (Matrix R C F2)} (h : π.UniformRight w ν) (h' : π.UniformRight w' ν') :
    π.UniformRight (w + w') fun x => plus (ν x) (ν' x) := by
  obtain ⟨κ, _, Ω, μ, L, card, hL, eq⟩ := h
  obtain ⟨κ', _, Ω', μ', L', card', hL', eq'⟩ := h'
  refine ⟨κ ⊕ κ', inferInstance, _, μ.prod μ', fun x ω => (L x ω.1).fromCols (L' x ω.2), by simp; omega,
    fun ω => (hL _).fromCols (hL' _), fun x => ?_⟩
  simp only [PlainMinRank.plus, eq, eq', ← law_comp (law_fromRows (R₁ := κ) (R := κ') (C := C)), fromCols_mul_fromRows]
  same_law

theorem PublicPart.UniformRight.sumOf {ν : π.Ω → Law (Matrix R C F2)} (h : π.UniformRight w ν) (n : ℕ) :
    π.UniformRight (n * w) fun x => sumOf n (ν x) := by
  induction n with
  | zero => exact ⟨Empty, inferInstance, Unit, .pure (), fun _ _ => 0, by simp, fun _ => .const _, by simp [sumOf_zero]⟩
  | succ n ih => simpa only [sumOf_succ, Nat.succ_mul] using ih.plus h

/-! ## Flooding a right factor -/

/-- The rows of `Υ` are independent modulo the rows of `X`. -/
def Separated [DecidableEq κ] (Υ : Matrix κ c F2) (X : Matrix R c F2) : Prop := ∃ S : Matrix c κ F2, Υ * S = 1 ∧ X * S = 0

/-- Then one uniform matrix `B` gives independent uniform right factors to `L` and `X`, whatever right factor `L` had before. -/
theorem Separated.law_flooded [DecidableEq κ] {X : Matrix R c F2} {Υ : Matrix κ c F2} (h : Separated Υ X) (L : Matrix R κ F2)
    (Q : Matrix κ C F2) :
    (law fun B : Matrix c C F2 => L * Q + (L * Υ + X) * B) = law fun D : Matrix (κ ⊕ c) C F2 => L.fromCols X * D := by
  obtain ⟨S, one, zero⟩ := h
  rw [← law_comp (law_fromRows (R₁ := κ) (R := c) (C := C)),
    ← law_comp (law_of_onto (fun D : Matrix κ C F2 × Matrix c C F2 => D.2 + S * (Q + Υ * D.2 + D.1))
      fun B => ⟨(Q + Υ * B, B), by simp [ZModModule.add_self]⟩)]
  refine law_congr fun D => ?_
  rw [fromCols_mul_fromRows, Matrix.mul_add, ← Matrix.mul_assoc _ S, Matrix.add_mul _ _ S, Matrix.mul_assoc L, one, zero]
  simp only [Matrix.mul_one, add_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  cancel_pairs

variable [Fintype R]

/-- A uniform matrix with `u` columns to spare is almost always separated from `X`. -/
theorem pr_not_separated [DecidableEq κ] (X : Matrix R c F2) (wide : Fintype.card κ + u + X.rank ≤ Fintype.card c) :
    ((unif (Matrix κ c F2)).pr fun Υ => ¬Separated Υ X) ≤ 1 / 2 ^ u := by
  classical
  -- The columns of `Q` are independent vectors in the kernel of `X`.
  obtain ⟨A, Q, inverse, kernel⟩ : ∃ (A : Matrix (κ ⊕ Fin u) c F2) (Q : Matrix c (κ ⊕ Fin u) F2), A * Q = 1 ∧ X * Q = 0 := by
    obtain ⟨G, hG⟩ := exists_mul_mul_eq_self X
    obtain ⟨A, Q, inverse⟩ := (card_le_rank_iff_exists_mul_mul_eq_one (ι := κ ⊕ Fin u) (A := 1 + G * X)).1 <| by
      have sum := rank_add_le (1 + G * X) (G * X)
      rw [add_add_cancel_right, rank_one] at sum
      have := rank_mul_le_right G X
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    refine ⟨A, (1 + G * X) * Q, by rw [← Matrix.mul_assoc, inverse], ?_⟩
    simp only [← Matrix.mul_assoc, Matrix.mul_add, hG, Matrix.mul_one, ZModModule.add_self, Matrix.zero_mul]
  have uniform := law_of_onto (fun Υ : Matrix κ c F2 => Υ * Q) fun Υ => ⟨Υ * A, by simp [Matrix.mul_assoc, inverse]⟩
  refine le_trans ?_ ((pr_unif_comp uniform _).trans_le (pr_dependent_rows (u := u) (by simp)))
  refine Law.pr_mono _ fun Υ bad full => bad ?_
  obtain ⟨S, hS⟩ := rank_eq_card_height_iff_exists_right_inverse.1 full
  exact ⟨Q * S, by rw [← Matrix.mul_assoc, hS], by rw [← Matrix.mul_assoc, kernel, Matrix.zero_mul]⟩

/-- In the rare case that it is not, another matrix can be used in its place. -/
theorem exists_separating_correction [DecidableEq κ] (X : Matrix R c F2) (wide : Fintype.card κ + u + X.rank ≤ Fintype.card c)
    (hu : 0 < u) : ∃ correct : Matrix κ c F2 → Matrix κ c F2,
      (∀ Υ, Separated (correct Υ) X) ∧ ((unif _).pr fun Υ => correct Υ ≠ Υ) ≤ 1 / 2 ^ u := by
  classical
  have rare := pr_not_separated X wide
  obtain ⟨Υ₀, -, good⟩ := Law.exists_not_of_pr_lt_one _
    (rare.trans_lt ((div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two hu.ne')))
  refine ⟨fun Υ => if Separated Υ X then Υ else Υ₀, fun Υ => ?_, le_trans (Law.pr_mono _ fun Υ ne h => ne (ite_eq_left h)) rare⟩
  dsimp only
  split_ifs with h
  exacts [h, not_not.1 good]

/-- A pad `T` stays pseudorandom when `(Δ + F) B` is added to it, where `F` is a short pad, even if `Δ` reveals the coins of
`T`. The short pad hides `Δ`. -/
theorem Tests.Fools.flood {μ : Law Ω} {μ' : Law Ω'} {T : π.Ω → Ω → Matrix R C F2} {Ξ : Ω' → Fin k → Matrix R c F2}
    {F : Ω' → Matrix R c F2} (pad : 𝒟.Fools ε π μ T) (short : 𝒟.Pseudorandom ε μ' Ξ F) (Δ : π.Ω → Ω → Matrix R c F2)
    (B : Matrix c C F2) :
    𝒟.Pseudorandom (ε + ε) (π.dist.prod (μ.prod μ')) (fun p => (π.view p.1, fun e => Ξ p.2.2 e * B))
      fun p => T p.1 p.2.1 + (Δ p.1 p.2.1 + F p.2.2) * B := by
  have uniform : 𝒟.Pseudorandom ε ((π.dist.prod μ).prod (unif (Matrix R c F2))) (fun p => π.view p.1.1)
      fun p => T p.1.1 p.1.2 + (Δ p.1.1 p.1.2 + p.2) * B := by
    refine Pseudorandom.of_eq (pad.add_known (unif (Matrix R c F2)) fun _ F => F * B) ?_
    to_expectations
    match_sample x
    match_sample ω
    draw F from (unif (Matrix R c F2)) adding Δ x ω
    rw [add_comm F, add_add_cancel_left]
  exact (uniform.subst (μ := π.dist.prod μ) (σ := fun p : π.Ω × Ω => π.view p.1) (fun p F => T p.1 p.2 + (Δ p.1 p.2 + F) * B)
    (fun p ξ => (π.view p.1, fun e => Ξ ξ e * B)) short).of_eq (by same_law)

/-! ## The garbling -/

namespace Tests.PublicPad
variable {P : π.Ω → ι → Matrix R C F2} (pad : 𝒟.PublicPad ε π (codes P) w) (hP : AffineIn π.view P)
include pad hP

/-- With a fresh secret, the whole pad is affine in the public part, and not only its noise. -/
theorem exists_known : ∃ (κ : Type) (_ : Fintype κ) (Ω : Type) (μ : Law Ω) (T : π.Ω → Ω → Matrix R C F2)
    (L : π.Ω → Ω → Matrix R κ F2) (Q : π.Ω → Ω → Matrix κ C F2), Fintype.card κ ≤ w ∧ π.Factors L Q ∧
    (∀ ω, AffineIn π.view fun x => T x ω) ∧ 𝒟.Fools ε π μ T ∧ ∀ x ω, T x ω + L x ω * Q x ω ∈ code (P x) := by
  obtain ⟨Ω, μ, T, E, fools, ⟨κ, _, L, Q, card, factors, eq⟩, mem⟩ := pad
  exact ⟨κ, inferInstance, _, (unif (ι → F2)).prod μ, fun x ω => codeword (P x) ω.1 + L x ω.2 * Q x ω.2, fun x ω => L x ω.2,
    fun x ω => Q x ω.2, card, ⟨fun ω => factors.left ω.2, fun ω => factors.right ω.2, fun ω ω' => factors.cross ω.2 ω'.2⟩,
    fun ω => .add (by affine) (factors.product ω.2 ω.2),
    fools.fresh_secret (E := fun x ω => L x ω * Q x ω) hP fun x ω => eq x ω ▸ mem x ω,
    fun x ω => ⟨ω.1, (add_add_cancel_right _ _).symm⟩⟩

/-- **Step 1, the gates.** They are samples of the pad, and have no public matrices of their own. -/
theorem hasGate : ∃ (κ : Type) (_ : Fintype κ), Fintype.card κ ≤ w ∧
    𝒟.HasGate ε π.dist π.view P (matrixProduct κ) (.pure (0 : Empty → Matrix R C F2)) := by
  obtain ⟨κ, _, Ω, μ, T, L, Q, card, factors, hT, fools, mem⟩ := pad.exists_known hP
  exact ⟨κ, inferInstance, card, Ω, μ, fun _ => 0, T, L, Q,
    fun ω => (hT ω).pair ((factors.left ω).pair ((factors.right ω).pair (factors.product ω ω))),
    fun x ω => ⟨0, by rw [codeword_zero, add_zero]; exact mem x ω⟩, Law.map_const _ _,
    Pseudorandom.given (σ' := fun p => (π.view p.1, (0 : Empty → Matrix R C F2))) fools⟩

variable (short : 𝒟.Pad ε k {X : Matrix R c F2 | X.rank ≤ r}) (wide : w + u + r ≤ Fintype.card c) (hu : 0 < u)
  (rare : 1 / 2 ^ u ≤ ε)
include short wide hu rare

/-- **Step 1, the inputs.** An input sample is `T + (L Υ + Ξ(ψ) + X) B`, where `T` is a sample of the pad, `L` is the left
factor of its noise, `Ξ(ψ) + X` is a sample of the short pad, and `Υ` and `B` are uniform. Its own public matrices are the
`Ξ e B`. -/
theorem hasInput : ∃ ν, π.UniformRight (w + Fintype.card c) ν ∧ 𝒟.HasInput (4 * ε) π.dist π.view P k ν := by
  classical
  obtain ⟨κ, _, Ω, μ, T, L, Q, card, factors, hT, fools, mem⟩ := pad.exists_known hP
  obtain ⟨Ω', μ', Ξ, ψ, X, rank, short⟩ := short
  have hL (ω : Ω) : AffineIn π.view fun x => L x ω := factors.left ω
  have hE (ω : Ω) : AffineIn π.view fun x => L x ω * Q x ω := factors.product ω ω
  choose correct separated seldom using fun ξ =>
    exists_separating_correction (κ := κ) (X ξ) (by have : (X ξ).rank ≤ r := rank ξ; omega) hu
  refine ⟨fun x => (μ.prod μ').bind fun ω => law fun D : Matrix (κ ⊕ c) C F2 => (L x ω.1).fromCols (X ω.2) * D,
    ⟨κ ⊕ c, inferInstance, _, _, fun x (ω : Ω × Ω') => (L x ω.1).fromCols (X ω.2), by simpa using card, by affine, fun _ => rfl⟩,
    _, (unif (Matrix κ c F2 × Matrix c C F2)).prod (μ.prod μ'), fun _ ((_, B), _, ξ) e => Ξ ξ e * B,
    fun x ((Υ, B), ω, ξ) => T x ω + (L x ω * correct ξ Υ + (codeword (Ξ ξ) (ψ ξ) + X ξ)) * B,
    fun x ((Υ, B), ω, ξ) => L x ω * Q x ω + (L x ω * correct ξ Υ + X ξ) * B, fun (_, _, ξ) => ψ ξ,
    ?known, ?equation, ?noise, ?pseudorandom⟩
  case known =>
    rintro ⟨⟨Υ, B⟩, ω, ξ⟩
    dsimp only
    affine
  case equation =>
    rintro x ⟨⟨Υ, B⟩, ω, ξ⟩
    have : codeword (fun e => Ξ ξ e * B) (ψ ξ) = codeword (Ξ ξ) (ψ ξ) * B := by
      simp only [codeword, Matrix.sum_mul, Matrix.smul_mul]
    refine Set.mem_of_eq_of_mem ?_ (mem x ω)
    simp only [this, Matrix.add_mul]
    cancel_pairs
  case noise =>
    refine fun x => Eq.trans ?_ ((μ.prod μ').bind_congr fun ω => ((unif (Matrix κ c F2)).bind_congr fun Υ =>
      (separated ω.2 Υ).law_flooded (L x ω.1) (Q x ω.1)).trans (Law.bind_const _ _))
    same_law
  case pseudorandom =>
    have uncorrected : 𝒟.Pseudorandom (ε + ε) (π.dist.prod ((unif (Matrix κ c F2 × Matrix c C F2)).prod (μ.prod μ')))
        (fun (x, (_, B), _, ξ) => (π.view x, fun e => Ξ ξ e * B))
        fun (x, (Υ, B), ω, ξ) => T x ω + (L x ω * Υ + (codeword (Ξ ξ) (ψ ξ) + X ξ)) * B :=
      .bind_right _ fun (Υ, B) _ => (fools.flood short (fun x ω => L x ω * Υ) B).of_eq (by same_law)
    have marginal : μ'.prod (unif (Matrix κ c F2)) =
        (π.dist.prod ((unif (Matrix κ c F2 × Matrix c C F2)).prod (μ.prod μ'))).map fun (_, (Υ, _), _, ξ) => (ξ, Υ) := by same_law
    have corrected : ((μ'.prod (unif (Matrix κ c F2))).pr fun p => correct p.1 p.2 ≠ p.2) ≤ ε :=
      (μ'.ex_le_const seldom).trans rare
    rw [marginal, Law.pr_map] at corrected
    refine (uncorrected.of_near (ε := ε) (.of_agree (le_trans (Law.pr_mono _ ?_) corrected))).mono (by linarith)
    rintro ⟨_, ⟨Υ, _⟩, _, ξ⟩ ne (same : correct ξ Υ = Υ)
    exact ne (by simp only [same])

/-- **Lemma 15.4.** After garbling, the right factor `Q` of the noise is uniform. The price is a list `O` of further uniform
public matrices, one for each wire. -/
theorem garble (hint : 𝒟.Hint ε M g k) (gates : g + 2 * M * k ≤ G) :
    ∃ (κ : Type) (_ : Fintype κ) (Ω : Type) (μ : Law Ω) (s : Ω → ι → F2) (s' : Ω → Fin M ⊕ Fin G → F2)
      (L : π.Ω → Ω → Matrix R κ F2), Fintype.card κ ≤ M * (w + Fintype.card c) + G * w ∧ (∀ ω, AffineIn π.view fun x => L x ω) ∧
      𝒟.Fools ((2 * (M + G) + 1 : ℕ) * (4 * ε)) (π.withUniform (Fin M ⊕ Fin G → Matrix R C F2)) (μ.prod (unif (Matrix κ C F2)))
        fun (x, O) (ω, Q) => codeword (P x) (s ω) + codeword O (s' ω) + L x ω * Q := by
  have le : ε ≤ 4 * ε := by linarith [short.nonneg]
  obtain ⟨ν, flooded, input⟩ := pad.hasInput hP short wide hu rare
  obtain ⟨κ₀, _, card₀, gate⟩ := (pad.mono le fun _ => subset_rfl).hasGate hP
  have garbled := garbling (hint.imp fun _ h => ⟨h.1, h.2.mono le⟩) gates hP input gate
  have fresh : π.UniformRight w fun _ => law fun f : Matrix R κ₀ F2 × Matrix κ₀ C F2 => matrixProduct κ₀ f.1 f.2 :=
    ⟨κ₀, inferInstance, _, unif (Matrix R κ₀ F2), fun _ L => L, card₀, fun _ => .const _, fun _ => law_prod _⟩
  obtain ⟨κ, _, Ω, μ, L, card, hL, eq⟩ := (flooded.sumOf M).plus (fresh.sumOf G)
  refine ⟨κ, inferInstance, _, μ.prod (unif (ι ⊕ (Fin M ⊕ Fin G) ⊕ Fin G × Empty → F2)), fun ω f => ω.2 (.inl f),
    fun ω v => ω.2 (.inr (.inl v)), fun x ω => L x ω.1, card, fun ω => hL ω.1,
    (garbled.given (σ' := fun y => (y.1.1, y.1.2.1))).of_eq ?_⟩
  have none (A : Fin G × Empty → Matrix R C F2) (s) : codeword A s = 0 := by simp [codeword]
  simp only [garbledNoise, show ∀ x, plus _ _ = _ from eq, codeword_sumElim, none, add_zero]
  same_law

end Tests.PublicPad

/-! ## Stacking -/

/-- There is a pseudorandom matrix that lies in `𝒮` up to noise with a uniform right factor of `w` rows. -/
def Tests.UniformRightPad (𝒟 : Tests) (ε : ℝ) (π : PublicPart) (𝒮 : π.Ω → Set (Matrix R C F2)) (w : ℕ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (Ω : Type) (μ : Law Ω) (Y : π.Ω → Ω → Matrix R C F2) (Ψ : π.Ω → Ω → Matrix R κ F2),
    Fintype.card κ ≤ w ∧ (∀ x ω, Y x ω ∈ 𝒮 x) ∧ 𝒟.Fools ε π (μ.prod (unif (Matrix κ C F2))) fun x p => Y x p.1 + Ψ x p.1 * p.2

/-- **Lemma 15.5.** Stack `N` samples that share the list `O`, and keep `O` secret. Its rows are then rows of the right factor,
and they are counted once, not `N` times. -/
theorem Tests.Fools.stack {μ : Law Ω} {P : π.Ω → ι → Matrix R C F2} {s : Ω → ι → F2} {s' : Ω → V → F2}
    {L : π.Ω → Ω → Matrix R κ F2} (hP : AffineIn π.view P) (hL : ∀ ω, AffineIn π.view fun x => L x ω)
    (one : 𝒟.Fools ε (π.withUniform (V → Matrix R C F2)) (μ.prod (unif (Matrix κ C F2)))
      fun (x, O) (ω, Q) => codeword (P x) (s ω) + codeword O (s' ω) + L x ω * Q)
    (rank : Fintype.card N * Fintype.card κ + Fintype.card V * Fintype.card R ≤ w) :
    𝒟.UniformRightPad (Fintype.card N * ε) π
      (fun x => {T : Matrix (N × R) C F2 | ∀ n, T.submatrix (n, ·) id ∈ code (P x)}) w := by
  classical
  let sample (y : π.Ω × (V → Matrix R C F2)) (p : Ω × Matrix κ C F2) :=
    codeword (P y.1) (s p.1) + codeword y.2 (s' p.1) + L y.1 p.1 * p.2
  have many := Pseudorandom.iid (μ := π.dist.prod (unif _)) (μ' := μ.prod (unif _)) (Y := sample)
    (σ := fun y : π.Ω × (V → Matrix R C F2) => (π.view y.1, y.2)) one N (by simp only [sample]; affine)
  have stacked := (many.given (σ' := fun p => π.view p.1.1)).image
    (.mk' (fun T => Matrix.of fun i : N × R => T i.1 i.2) fun _ _ => rfl) fun T => ⟨fun n => T.submatrix (n, ·) id, rfl⟩
  refine ⟨V × R ⊕ N × κ, inferInstance, _, μ.iid N, fun x ω => .of fun i => codeword (P x) (s (ω i.1)) i.2,
    fun x ω => fromCols (.of fun i v => if i.2 = v.2 then s' (ω i.1) v.1 else 0)
      (.of fun i c => if i.1 = c.1 then L x (ω i.1) i.2 c.2 else 0),
    by simp only [Fintype.card_sum, Fintype.card_prod]; omega, fun x ω n => codeword_mem (P x) (s (ω n)), stacked.of_eq ?_⟩
  rw [Law.iid.eq_1 (Law.prod _ _), Law.pi_prod, ← unif_pi,
    ← law_of_onto (fun y : (V → Matrix R C F2) × (N → Matrix κ C F2) =>
      fromRows (.of fun v : V × R => y.1 v.1 v.2) (.of fun c : N × κ => y.2 c.1 c.2))
      fun T => ⟨(fun v i => T (.inl (v, i)), fun n c => T (.inr (n, c))), by ext (i | i) j <;> rfl⟩]
  same_law x ω O Q
  refine congrArg _ (Matrix.ext fun i j => ?_)
  change _ = sample (x, O) (ω i.1, Q i.1) i.2 j
  simp only [sample, fromCols_mul_fromRows, Matrix.add_apply, add_assoc, of_apply]
  congr 2
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, codeword, Matrix.sum_apply]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type_right]

end PlainMinRank
