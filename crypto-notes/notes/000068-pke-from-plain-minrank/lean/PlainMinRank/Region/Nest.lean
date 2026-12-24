import PlainMinRank.Region.PublicPad
import Shared.LinearAlgebra.RankNormalForm
import Shared.Algebra.Counting.RandomMatrix

/-!
# Less noise for more matrices (Lemma 16.3)

The first rows of a noisy codeword are uniform, so they can be made public. They determine most of the right factor of the
noise, as an affine function of the secret. The left factor is still uniform, and a second pad is substituted for it.
-/

noncomputable section
namespace PlainMinRank
open Complexity Matrix Noise

variable {Ω' ι κ R R₁ U C : Type} [Fintype ι] [Fintype κ] [Fintype R] [Fintype R₁] [Fintype U] [Fintype C] {𝒟 : Tests}
  {ε ε' : ℝ} {K K' w : ℕ}

/-- The noise of MinRank: a product of uniform matrices, with the inner index `κ`. -/
def uniformProduct (R κ C : Type) [Fintype R] [Fintype κ] [Fintype C] : Law (Matrix R C F2) :=
  law fun f : Matrix R κ F2 × Matrix κ C F2 => f.1 * f.2

/-- MinRank with any types of indices. -/
theorem Tests.Near.minRank_on {m b r : ℕ} (h : 𝒟.Near ε (minRank m b K r) (unif _)) (R κ C : Type) [Fintype R] [Fintype κ]
    [Fintype C] (rows : Fintype.card R ≤ m) (rank : r ≤ Fintype.card κ) (columns : Fintype.card C ≤ b) :
    𝒟.HidesCode ε K (uniformProduct R κ C) := by
  have h := Tests.hides_unif_iff.1 (near_minRank_iff_hides.1 (h.minRank_mono rows columns le_rfl rank))
  let e (X : Type) [Fintype X] := (Fintype.equivFin X).toEmbedding
  have factors := law_of_onto (fun f : Mat _ _ × Mat _ _ => (f.1.submatrix (e R) (e κ), f.2.submatrix (e κ) (e C))) fun f =>
    (submatrix_onto (e R) (e κ) f.1).elim fun L hL => (submatrix_onto (e κ) (e C) f.2).elim fun Q hQ => ⟨(L, Q), Prod.ext hL hQ⟩
  convert h.image (.mk' (fun T : Mat _ _ => T.submatrix (e R) (e C)) fun _ _ => rfl) (submatrix_onto _ _) using 1
  rw [uniformProduct, ← law_comp factors, law_map]
  exact law_congr fun f => Matrix.ext fun i j => Equiv.sum_comp (Fintype.equivFin κ) fun c => f.1 (e R i) c * f.2 c (e C j)

omit [Fintype R₁] [Fintype R] [Fintype C] in
theorem law_fromRows [Finite R₁] [Finite R] [Finite C] :
    (law fun f : Matrix R₁ C F2 × Matrix R C F2 => f.1.fromRows f.2) = unif _ :=
  law_of_onto _ fun T => ⟨(T.submatrix .inl id, T.submatrix .inr id), by ext (i | i) j <;> rfl⟩

omit [Fintype ι] [Fintype R₁] [Fintype R] [Fintype C] in
theorem law_fromRows_list [Finite ι] [Finite R₁] [Finite R] [Finite C] :
    (law fun (A : (ι → Matrix R₁ C F2) × (ι → Matrix R C F2)) k => (A.1 k).fromRows (A.2 k)) = unif _ :=
  law_of_onto _ fun A => ⟨(fun k => (A k).submatrix .inl id, fun k => (A k).submatrix .inr id), by ext k (i | i) j <;> rfl⟩

/-- A uniform matrix with `u` more columns than rows almost always has independent rows. -/
theorem pr_dependent_rows {u : ℕ} (wide : Fintype.card R + u ≤ Fintype.card C) :
    ((unif (Matrix R C F2)).pr fun X => ¬X.rank = Fintype.card R) ≤ 1 / 2 ^ u := by
  refine pr_rank_ne_card_height_le.trans ?_
  simp only [Nat.card_eq_fintype_card, ZMod.card, Nat.cast_ofNat]
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ one_le_two wide

/-- The first rows of the noise are uniform, and the others are uniform combinations of these and a few more. -/
theorem near_systematic_noise : 𝒟.Near (1 / 2 ^ Fintype.card U)
    (law fun f : (Matrix R R₁ F2 × Matrix R U F2) × Matrix R₁ C F2 × Matrix U C F2 =>
      f.2.1.fromRows (f.1.1 * f.2.1 + f.1.2 * f.2.2)) (uniformProduct (R₁ ⊕ R) (R₁ ⊕ U) C) := by
  classical
  refine ((Tests.Near.bind_mostly (unif (Matrix R₁ (R₁ ⊕ U) F2)) (μ := fun _ => _)
    (ν := fun X => law fun f : Matrix R (R₁ ⊕ U) F2 × Matrix (R₁ ⊕ U) C F2 => X.fromRows f.1 * f.2) le_rfl
    (pr_dependent_rows (u := Fintype.card U) (by simp)) fun X full => .of_eq le_rfl ?_).congr (Law.bind_const _ _) ?_).mono
    (zero_add _).le
  · obtain ⟨G, rfl⟩ := exists_eq_mul_unit_of_rank_eq_height (A := fromCols (1 : Matrix R₁ R₁ F2) (0 : Matrix R₁ U F2))
      (rank_eq_card_height_iff_exists_right_inverse.2 ⟨fromRows 1 0, by simp [fromCols_mul_fromRows]⟩) full
    obtain ⟨G, G', right, left⟩ := G
    have change := law_of_onto (fun f : (Matrix R R₁ F2 × Matrix R U F2) × Matrix R₁ C F2 × Matrix U C F2 =>
      (f.1.1.fromCols f.1.2 * G, G' * f.2.1.fromRows f.2.2)) fun f =>
      ⟨(((f.1 * G').submatrix id .inl, (f.1 * G').submatrix id .inr), (G * f.2).submatrix .inl id, (G * f.2).submatrix .inr id),
        by simp only [fromCols_submatrix_self, fromRows_submatrix_self]
           rw [Matrix.mul_assoc, ← Matrix.mul_assoc G', left, Matrix.mul_one, Matrix.one_mul]⟩
    rw [← law_comp change]
    refine law_congr fun f => ?_
    dsimp only
    rw [← fromRows_mul, Matrix.mul_assoc, ← Matrix.mul_assoc G, right]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, fromRows_mul, fromCols_mul_fromRows]
  · rw [uniformProduct, law_prod, ← law_fromRows]
    same_law

/-- What Step 1 makes public: the two blocks of rows `A₁` and `A₂` of the public matrices, and the first block `Z` of the noisy
codeword. -/
abbrev firstRows (K : ℕ) (R₁ R C : Type) [Fintype R₁] [Fintype R] [Fintype C] : PublicPart :=
  .uniform ((Fin K → Matrix R₁ C F2) × (Fin K → Matrix R C F2) × Matrix R₁ C F2)

/-- **Step 1.** The other rows of the noisy codeword are still pseudorandom. Most of their noise is a uniform matrix `F` times an
affine function of the secret. -/
theorem Tests.HidesCode.other_rows (hard : 𝒟.HidesCode ε K (uniformProduct (R₁ ⊕ R) (R₁ ⊕ U) C)) :
    𝒟.Fools (1 / 2 ^ Fintype.card U + ε) (firstRows K R₁ R C)
      (((unif ((Fin K → F2) × Matrix U C F2)).prod (unif (Matrix R U F2))).prod (unif (Matrix R R₁ F2)))
      fun (A₁, A₂, Z) (((s, Q), P), F) => codeword A₂ s + (F * (Z + codeword A₁ s) + P * Q) := by
  refine (Tests.pseudorandom_iff_near_unif (Law.prod_map_fst _ _)).2 <|
    (Tests.Near.unif_map (hard.of_near near_systematic_noise) (fun y => ((fun k => (y.1 k).submatrix .inl id,
      fun k => (y.1 k).submatrix .inr id, y.2.submatrix .inl id), y.2.submatrix .inr id))
      fun y => ⟨(fun k => (y.1.1 k).fromRows (y.1.2.1 k), y.1.2.2.fromRows y.2), rfl⟩).congr ?_ rfl
  have split (A : Fin K → Matrix R₁ C F2) (B : Fin K → Matrix R C F2) (s) :
      codeword (fun k => (A k).fromRows (B k)) s = (codeword A s).fromRows (codeword B s) := by
    ext (i | i) j <;> simp [codeword, Matrix.sum_apply]
  rw [noisyCodeword, ← law_fromRows_list]
  dsimp only
  to_expectations
  match_sample A₁
  match_sample A₂
  match_sample s
  draw Z from (unif (Matrix R₁ C F2)) adding codeword A₁ s
  repeat match_sample _
  simp only [split, fromRows_add, fromRows_submatrix_inl, fromRows_submatrix_inr,
    show codeword A₁ s + (Z + codeword A₁ s) = Z by cancel_pairs]

/-- The public matrices after a codeword of `P` has been substituted for `F`. -/
def multipliedOut (A₁ : Fin K → Matrix R₁ C F2) (A₂ : Fin K → Matrix R C F2) (Z : Matrix R₁ C F2) (P : ι → Matrix R R₁ F2) :
    Fin K ⊕ ι ⊕ ι × Fin K → Matrix R C F2 := Sum.elim A₂ (Sum.elim (fun f => P f * Z) fun f => P f.1 * A₁ f.2)

omit [Fintype R] [Fintype C] in
/-- The new secret consists of the two old secrets and their products. -/
theorem mem_code_multipliedOut (A₁ : Fin K → Matrix R₁ C F2) (A₂ : Fin K → Matrix R C F2) (Z : Matrix R₁ C F2) (s : Fin K → F2)
    {P : ι → Matrix R R₁ F2} {F : Matrix R R₁ F2} (mem : F ∈ code P) :
    codeword A₂ s + F * (Z + codeword A₁ s) ∈ code (multipliedOut A₁ A₂ Z P) := by
  obtain ⟨s', rfl⟩ := mem
  refine ⟨Sum.elim s (Sum.elim s' fun f => s' f.1 * s f.2), ?_⟩
  simp only [multipliedOut, codeword_sumElim, Sum.elim_inl, Sum.elim_inr, Matrix.mul_add]
  simp only [codeword, Matrix.sum_mul, Matrix.smul_mul]
  simp only [Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum, Fintype.sum_prod_type, mul_smul]

/-- **Step 2.** Substituting the pad `T` for `F` multiplies its noise `E` by a public matrix `W`. -/
theorem Tests.HidesCode.nest {π' : PublicPart} {μ' : Law Ω'} {P : π'.Ω → ι → Matrix R R₁ F2} {T E : π'.Ω → Ω' → Matrix R R₁ F2}
    (hard : 𝒟.HidesCode ε K (uniformProduct (R₁ ⊕ R) (R₁ ⊕ U) C)) (pad : 𝒟.Fools ε' π' μ' T) (hP : AffineIn π'.view P)
    (mem : ∀ x ω, T x ω + E x ω ∈ code (P x)) :
    ∃ (π : PublicPart) (Ω : Type) (μ : Law Ω) (W : π.Ω → Ω → Matrix R₁ C F2) (Q : Ω → Matrix U C F2)
      (P' : π.Ω × π'.Ω → Fin K ⊕ ι ⊕ ι × Fin K → Matrix R C F2) (T' : _ → _ → Matrix R C F2),
      (∀ ω, AffineIn π.view fun x => W x ω) ∧ AffineIn (π.prod π').view P' ∧
      𝒟.Fools (ε' + (1 / 2 ^ Fintype.card U + ε)) (π.prod π') ((μ.prod (unif (Matrix R U F2))).prod μ') T' ∧
      ∀ x ω, T' x ω + (E x.2 ω.2 * W x.1 ω.1.1 + ω.1.2 * Q ω.1.1) ∈ code (P' x) := by
  have substituted := hard.other_rows.subst pad fun (A₁, A₂, Z) ((s, Q), P) => by
    dsimp only
    generalize Z + codeword A₁ s = W
    affine
  refine ⟨firstRows K R₁ R C, _, _, fun x ω => x.2.2 + codeword x.1 ω.1, Prod.snd,
    fun x => multipliedOut x.1.1 x.1.2.1 x.1.2.2 (P x.2), _, by dsimp only; affine, by unfold multipliedOut; biaffine,
    substituted, ?_⟩
  rintro ⟨⟨A₁, A₂, Z⟩, x⟩ ⟨⟨⟨s, Q⟩, P'⟩, ω⟩
  refine Set.mem_of_eq_of_mem ?_ (mem_code_multipliedOut A₁ A₂ Z s (mem x ω))
  simp only [Matrix.add_mul]
  cancel_pairs

/-- **Lemma 16.3.** The rank of the noise hardly grows, and the numbers of public matrices multiply. -/
theorem Tests.HasPublicPad.nest (pad : 𝒟.HasPublicPad ε' R R₁ K' w)
    (hard : 𝒟.HidesCode ε K (uniformProduct (R₁ ⊕ R) (R₁ ⊕ U) C)) :
    𝒟.HasPublicPad (ε' + (1 / 2 ^ Fintype.card U + ε)) R C (K + (K' + K' * K)) (w + Fintype.card U) := by
  obtain ⟨π', P, hP, Ω', μ', T, E, pad, rank, mem⟩ := pad
  obtain ⟨π, Ω, μ, W, Q, P', T', hW, hP', fools, mem⟩ := hard.nest (E := E) pad hP mem
  have old := rank.mul (π' := π) (fun x (ω : Ω × Matrix R U F2) => W x ω.1) fun ω => hW ω.1
  have new := PublicPart.LowRank.of_left (π := π.prod π') (fun ω : (Ω × Matrix R U F2) × Ω' => ω.1.2) fun _ ω => Q ω.1.1
  exact .of (π := π.prod π') P' hP' (by simp) ⟨_, _, T', _, fools, old.add new, mem⟩

/-- There is a pad with a public part and `K` public matrices, whose noise has a uniform left factor with the columns `κ`. -/
def Tests.HasUniformLeftPad (𝒟 : Tests) (ε : ℝ) (R κ C : Type) [Fintype R] [Fintype κ] [Fintype C] (K : ℕ) : Prop :=
  ∃ (π : PublicPart) (P : π.Ω → Fin K → Matrix R C F2) (Ω : Type) (μ : Law Ω) (W : π.Ω → Ω → Matrix κ C F2)
    (T : π.Ω → Ω × Matrix R κ F2 → Matrix R C F2), AffineIn π.view P ∧ (∀ ω, AffineIn π.view fun x => W x ω) ∧
    𝒟.Fools ε π (μ.prod (unif _)) T ∧ ∀ x ω, T x ω + ω.2 * W x ω.1 ∈ code (P x)

namespace Tests.HasUniformLeftPad

/-- A uniform matrix is such a pad, with noise of full rank. -/
theorem trivial : 𝒟.HasUniformLeftPad 0 R C C K := by
  classical
  exact ⟨.uniform F2, 0, Unit, .pure (), fun _ _ => 1, fun _ ω => ω.2, .const _, fun _ => .const _,
    Pseudorandom.of_uniform _ _ fun _ _ => rfl, fun _ ω => by rw [Matrix.mul_one, ZModModule.add_self]; exact zero_mem _⟩

theorem hasPublicPad (h : 𝒟.HasUniformLeftPad ε R κ C K) : 𝒟.HasPublicPad ε R C K (Fintype.card κ) :=
  let ⟨π, P, _, _, W, _, hP, hW, fools, mem⟩ := h
  ⟨π, P, hP, _, _, _, _, fools, .of_left Prod.snd (fun x ω => W x ω.1) fun ω => hW ω.1, mem⟩

/-- Deleting columns, and adding zeros to the right factor and to the list. -/
theorem mono {κ' C' : Type} [Fintype κ'] [Fintype C'] (h : 𝒟.HasUniformLeftPad ε R κ C K) (hε : ε ≤ ε')
    (inner : Fintype.card κ ≤ Fintype.card κ') (columns : Fintype.card C' ≤ Fintype.card C) (hK : K ≤ K') :
    𝒟.HasUniformLeftPad ε' R κ' C' K' := by
  classical
  obtain ⟨π, P, Ω, μ, W, T, hP, hW, fools, mem⟩ := h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le inner
  obtain ⟨column⟩ := Function.Embedding.nonempty_of_card_le columns
  obtain ⟨f, hf, same⟩ := exists_extension (ι := Fin K) (K := K') (Matrix R C' F2) (by simpa using hK)
  rw [← law_of_onto _ (submatrix_onto (.refl R) e)] at fools
  refine ⟨π, fun x => f fun k => (P x k).submatrix id column, Ω, μ,
    fun x ω => (1 : Matrix κ' κ' F2).submatrix id e * (W x ω).submatrix id column,
    fun x ω => (T x (ω.1, ω.2.submatrix id e)).submatrix id column, AffineIn.map (by affine) hf, by affine,
    (fools.image _ (submatrix_onto (.refl R) column)).mono hε, fun x ω => ?_⟩
  have : ω.2 * (1 : Matrix κ' κ' F2).submatrix id e = ω.2.submatrix id e := congrArg (submatrix · id e) (Matrix.mul_one ω.2)
  rw [same, ← Matrix.mul_assoc, this]
  exact map_mem_of_mem_code (.mk' (fun T : Matrix R C F2 => T.submatrix id column) fun _ _ => rfl)
    (self_mem_code fun k => (P x k).submatrix id column) (mem x (ω.1, ω.2.submatrix id e))

/-- **Lemma 16.3,** for a uniform left factor. -/
theorem nest (pad : 𝒟.HasUniformLeftPad ε' R κ R₁ K') (hard : 𝒟.HidesCode ε K (uniformProduct (R₁ ⊕ R) (R₁ ⊕ U) C)) :
    𝒟.HasUniformLeftPad (ε' + (1 / 2 ^ Fintype.card U + ε)) R (κ ⊕ U) C (K + (K' + K' * K)) := by
  obtain ⟨π', P, Ω', μ', W', T, hP, hW', pad, mem⟩ := pad
  obtain ⟨π, Ω, μ, W, Q, P', T', hW, hP', fools, mem⟩ := hard.nest pad hP mem
  obtain ⟨f, hf, same⟩ :=
    exists_extension (ι := Fin K ⊕ Fin K' ⊕ Fin K' × Fin K) (K := K + (K' + K' * K)) (Matrix R C F2) (by simp)
  refine ⟨π.prod π', fun x => f (P' x), _, μ.prod μ', fun x ω => (W' x.2 ω.2 * W x.1 ω.1).fromRows (Q ω.1),
    fun x ω => T' x ((ω.1.1, ω.2.submatrix id .inr), ω.1.2, ω.2.submatrix id .inl), hP'.map hf,
    fun ω => by biaffine, Pseudorandom.of_eq fools ?_, fun x ω => ?_⟩
  · rw [← law_of_onto (fun F : Matrix R κ F2 × Matrix R U F2 => F.1.fromCols F.2) fun F => ⟨(_, _), fromCols_submatrix_self F⟩]
    same_law
    rfl
  · convert mem x ((ω.1.1, ω.2.submatrix id .inr), ω.1.2, ω.2.submatrix id .inl) using 2
    · exact same _
    · dsimp only
      rw [Matrix.mul_assoc, ← fromCols_mul_fromRows, fromCols_submatrix_self]

end Tests.HasUniformLeftPad

end PlainMinRank
