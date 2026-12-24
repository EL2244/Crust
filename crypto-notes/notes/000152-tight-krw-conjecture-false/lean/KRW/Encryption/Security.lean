import KRW.Encryption.Scheme
import KRW.Inversion.AverageCase

/-!
# Security against cheap formulas (Lemmas 9.9 and 9.10)

The plaintext is added along the diagonal of the mask `B U⁻¹ Y`. We change it one entry at a time, and plant an instance of
inversion at the entry that changes.
-/

noncomputable section

namespace KRW

open Complexity Matrix Measure

variable {l t : ℕ}

/-- Two matrices of the shapes of `B` and `Y`. -/
abbrev MatrixPair (l t : ℕ) : Type := Matrix (Fin t) (Fin l) F2 × Matrix (Fin l) (Fin t) F2

/-- The tuple `(U, B, Y, B U⁻¹ Y + P)`, in which the matrix `P` takes the place of `μ I`. -/
def mask (P : Matrix (Fin t) (Fin t) F2) (U : UT l) (ω : MatrixPair l t) : Puzzle l t := ((U, ω.1), ω.2, ω.1 * U.1⁻¹ * ω.2 + P)

theorem holds_mask (b : Bool) (U : UT l) (ω : MatrixPair l t) : (mask (toF2 b • 1) U ω).Holds b := rfl

/-- That tuple for uniform `U`, `B` and `Y`. For `P = μ I` this is a random puzzle that encrypts `μ`. -/
def masked (l : ℕ) (P : Matrix (Fin t) (Fin t) F2) : Law (Puzzle l t) := (unif (UT l)).bind fun U => law (mask P U)

/-- `B = R U + e b` and `Y = U W + y eᵀ`: we choose the secrets `ω = (R, W)`, and add the challenge in row and column `e`. -/
def plantPair (e : Fin t → F2) (τ : Triple l) (ω : MatrixPair l t) : MatrixPair l t :=
  (ω.1 * τ.1.1 + vecMulVec e τ.2.1, τ.1.1 * ω.2 + vecMulVec τ.2.2 e)

/-- The secrets give the whole mask except at one entry, where we put the claimed answer `x.2` to the challenge `x.1`. -/
def plant (e : Fin t → F2) (P : Matrix (Fin t) (Fin t) F2) (ω : MatrixPair l t) (x : Triple l × F2) : Puzzle l t :=
  ((x.1.1, (plantPair e x.1 ω).1), (plantPair e x.1 ω).2,
    ω.1 * (plantPair e x.1 ω).2 + vecMulVec e x.1.2.1 * ω.2 + x.2 • vecMulVec e e + P)

theorem law_plantPair (e : Fin t → F2) (τ : Triple l) : law (plantPair e τ) = unif (MatrixPair l t) := by
  refine law_bijective (Finite.injective_iff_bijective.1 fun ω ω' h => ?_)
  simp only [plantPair, Prod.mk.injEq, add_left_inj] at h
  exact Prod.ext (by simpa [Matrix.mul_assoc] using congrArg (· * τ.1.1⁻¹) h.1)
    (by simpa [← Matrix.mul_assoc] using congrArg (τ.1.1⁻¹ * ·) h.2)

/-- An error `δ` in the claimed answer changes the masked matrix at the planted entry. -/
theorem plant_eq (e : Fin t → F2) (P : Matrix (Fin t) (Fin t) F2) (ω : MatrixPair l t) (τ : Triple l) (δ : F2) :
    plant e P ω (τ, invert τ + δ) = mask (P + δ • vecMulVec e e) τ.1 (plantPair e τ ω) := by
  have entry : vecMulVec e τ.2.1 * τ.1.1⁻¹ * (plantPair e τ ω).2 = vecMulVec e τ.2.1 * ω.2 + invert τ • vecMulVec e e := by
    rw [plantPair, Matrix.mul_assoc, Matrix.mul_add τ.1.1⁻¹, ← Matrix.mul_assoc τ.1.1⁻¹, UT.inv_mul, Matrix.one_mul,
      Matrix.mul_add, mul_vecMulVec τ.1.1⁻¹, vecMulVec_mul_vecMulVec, vecMulVec_smul, invert]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change _ + (invert τ + δ) • vecMulVec e e + P = (ω.1 * τ.1.1 + vecMulVec e τ.2.1) * τ.1.1⁻¹ * (plantPair e τ ω).2 + _
  rw [Matrix.add_mul, Matrix.add_mul, entry, Matrix.mul_assoc ω.1, UT.mul_inv, Matrix.mul_one, add_smul]
  abel

theorem law_plant (e : Fin t → F2) (P : Matrix (Fin t) (Fin t) F2) (δ : F2) :
    ((law fun τ : Triple l => (τ, invert τ + δ)).bind fun x => (unif _).map (plant e P · x)) =
      masked l (P + δ • vecMulVec e e) := by
  simp only [law_bind, unif_map, plant_eq, fun τ : Triple l => law_comp (law_plantPair e τ) (mask (P + δ • vecMulVec e e) τ.1)]
  exact congrArg (Law.bind · fun U => law (mask (P + δ • vecMulVec e e) U))
    (law_fst (Ξ := (Fin l → F2) × (Fin l → F2)) fun U : UT l => U)

theorem computes_plant (M : Measure) (e : Fin t → F2) (P : Matrix (Fin t) (Fin t) F2) (ω : MatrixPair l t) :
    M.Computes (4 * lg l + 12) (plant e P ω) := by
  have dim : lg (Fintype.card (Fin l)) ≤ lg l := by simp
  have := lg_nonneg l
  have U : M.Computes 0 fun x : Triple l × F2 => x.1.1.1 := .proj (isProj_val IsProj.id.fst.fst)
  have eb : M.Computes 0 fun x : Triple l × F2 => vecMulVec e x.1.2.1 :=
    .proj (isProj_matrix fun i j => .const_mul (e i) ((IsProj.apply j).comp IsProj.id.fst.snd.fst))
  have ye : M.Computes 0 fun x : Triple l × F2 => vecMulVec x.1.2.2 e := .matrix le_rfl fun i j =>
    (Computes.proj (.const_mul (e j) ((IsProj.apply i).comp (IsProj.id (α := Triple l × F2)).fst.snd.snd))).congr
      fun _ => mul_comm _ _
  have RU := Computes.matMul dim (.const le_rfl ω.1) U
  have B := RU.add (eb.mono RU.nonneg)
  have Y := (U.matMul dim (.const le_rfl ω.2)).add (ye.mono RU.nonneg)
  have known := (Computes.matMul dim (.const Y.nonneg ω.1) Y).add ((eb.mono Y.nonneg).matMul dim (.const Y.nonneg ω.2))
  have claimed : M.Computes (0 + 1) fun x : Triple l × F2 => x.2 • vecMulVec e e := .smul .proj (.const le_rfl _)
  have Z := (known.add (claimed.mono (by linarith))).add_const P
  exact (((Computes.proj (IsProj.id (α := Triple l × F2)).fst.fst).mono (by linarith)).prod (B.mono (by linarith))).prod
    ((Y.mono (by linarith)).prod (Z.mono (by linarith)))

/-- **Lemma 9.9.** A formula that is a little cheaper than inversion cannot tell which bit a random puzzle encrypts. -/
theorem masked_indist : ∃ C : ℕ, ∀ (M : Measure) (u t s : ℕ), 1 ≤ t → 2 ≤ s →
    M.Indist (Δ M u - C * lg (s * 2 ^ u * t)) (1 / s) (masked (t := t) (2 ^ u) 1) (masked (2 ^ u) 0) := by
  obtain ⟨C, hard⟩ := invert_indist
  refine ⟨C + 12, fun M u t s ht hs => ?_⟩
  have two : 2 ≤ s * t := Nat.mul_le_mul hs ht
  rw [mul_right_comm, lg_mul (by omega) (by positivity), lg_two_pow]
  let P (n : ℕ) : Matrix (Fin t) (Fin t) F2 := diagonal fun i => if i.val < n then 1 else 0
  have step (j : ℕ) (hj : j < t) : M.Indist (Δ M u - (C + 12 : ℕ) * (lg (s * t) + u)) (1 / (s * t : ℕ))
      (masked (2 ^ u) (P (j + 1))) (masked (2 ^ u) (P j)) := by
    let e : Fin t → F2 := fun i => if i.val = j then 1 else 0
    have next : P j + (1 : F2) • vecMulVec e e = P (j + 1) := by
      ext r c
      simp only [P, e, one_smul, Matrix.add_apply, diagonal_apply, vecMulVec_apply, Fin.ext_iff]
      split_ifs <;> first | rfl | omega
    have planted := (hard M u (s * t) two).symm.randomMap (unif _) (computes_plant M e (P j))
    have right := law_plant (l := 2 ^ u) e (P j) 0
    simp only [add_zero, zero_smul] at right
    rw [law_plant, next, right, lg_two_pow] at planted
    refine planted.mono ?_ le_rfl
    push_cast
    linarith [one_le_lg two, u.cast_nonneg (α := ℝ)]
  have all := Indist.hybrid (μ := fun n => masked (2 ^ u) (P n)) step
  have t0 : (0 : ℝ) < t := Nat.cast_pos.2 (by omega)
  rw [show P t = 1 by simp [P], show P 0 = 0 by simp [P]] at all
  exact all.mono le_rfl (le_of_eq (by push_cast; field_simp))

/-- The case that the counterexamples use. -/
theorem masked_indist_quarter : ∃ C : ℕ, ∀ (M : Measure) (u t : ℕ), 2 ≤ t → 2 ^ u ≤ t →
    M.Indist (Δ M u - C * lg t) (1 / 4) (masked (t := t) (2 ^ u) 1) (masked (2 ^ u) 0) := by
  obtain ⟨C, secure⟩ := masked_indist
  refine ⟨C * 4, fun M u t ht hu => (secure M u t 4 (by omega) (by norm_num)).mono ?_ (by norm_num)⟩
  rw [Nat.cast_mul, mul_assoc (C : ℝ)]
  gcongr
  exact lg_le_of_le_pow ((show 2 * 2 * 2 ^ u * t ≤ t * t * t * t by gcongr).trans_eq (by ring))

/-- Without its public key, a random puzzle is a random ciphertext. -/
theorem map_masked (μ : F2) : (masked (t := t) l (μ • 1)).map Prod.snd = encryption l t μ := by
  rw [masked, Law.bind_map, ← (unif (UT l)).bind_const (encryption l t μ)]
  refine Law.bind_congr _ fun U => ?_
  exact law_equiv (Ω' := MatrixPair l t) (Ω := MatrixPair l t)
    ⟨fun ω => (ω.1 * U.1⁻¹, ω.2), fun ω => (ω.1 * U.1, ω.2),
      fun _ => by simp [Matrix.mul_assoc], fun _ => by simp [Matrix.mul_assoc]⟩
    fun ω => (ω.2, ω.1 * ω.2 + μ • 1)

/-- **Lemma 9.10.** A formula that is a little cheaper than inversion cannot tell the plaintext from the ciphertext. -/
theorem encryption_indist : ∃ C : ℕ, ∀ (M : Measure) (u t : ℕ), 2 ≤ t → 2 ^ u ≤ t →
    M.Indist (Δ M u - C * lg t) (1 / 4) (encryption (2 ^ u) t 1) (encryption (2 ^ u) t 0) :=
  masked_indist_quarter.imp fun C h M u t ht hu => by
    simpa only [← map_masked, one_smul, zero_smul, sub_zero] using (h M u t ht hu).map (φ := Prod.snd) (.proj IsProj.id.snd)

/-- Opening a puzzle is hard on average. -/
theorem puzzles_hardOnAverage : ∃ C : ℕ, ∀ (M : Measure) (u t : ℕ), 2 ≤ t → 2 ^ u ≤ t →
    M.HardOnAverage (Δ M u - C * lg t) (1 / 4) (Puzzle.Valid (l := 2 ^ u) (t := t)) (Puzzle.Holds · true) := by
  refine masked_indist_quarter.imp fun C h M u t ht hu =>
    ⟨fun b => masked _ (toF2 b • 1), fun b χ hχ => ?_, by simpa using h M u t ht hu⟩
  obtain ⟨U, -, hχ⟩ := Law.mem_support_bind.1 hχ
  obtain ⟨ω, rfl⟩ := mem_support_law.1 hχ
  exact ⟨⟨b, holds_mask b U ω⟩, (holds_mask b U ω).true_iff (by omega)⟩

end KRW
