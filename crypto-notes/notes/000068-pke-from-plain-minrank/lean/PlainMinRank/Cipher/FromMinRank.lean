import PlainMinRank.Cipher.Ciphers
import PlainMinRank.Cipher.Elimination
import PlainMinRank.Cipher.Syndromes

/-!
# A cipher for key-dependent messages from MinRank (Lemma 13.4(b))

A bit is encrypted by adding it to a random linear function of the solution of a MinRank instance. The key consists of a few
entries of that solution, which determine the rest. Adding a key bit to the message has the same effect as changing one
coefficient of the linear function, so encryptions of key bits look like any others.
-/

noncomputable section
namespace PlainMinRank
open Complexity Cryptography Matrix Elimination

variable {ι I : Type} [Fintype ι] [Fintype I] {𝒟 : Tests} {ε δ : ℝ} {n K r M g : ℕ}

/-- Pseudorandom syndromes of a vector that can nearly always be computed from `M` of its entries give such a cipher. -/
theorem Tests.Near.hasKDMCipher_of_syndromes {ν : Law (I → F2)} (hard : 𝒟.Near ε (PlainMinRank.syndromes ι ν) (unif _))
    (key : Fin M → I) {f : (I → F2) → I → F2} (computes : Computes g (fun z i => z (key i)) f) (zero : f 0 = 0)
    (rare : (ν.pr fun z => f z ≠ z) ≤ δ) : 𝒟.HasKDMCipher (δ + ε) M ι (Fintype.card (ι × I) + g) := by
  classical
  obtain ⟨recover, computes, recovers⟩ := computes.exists_function
  let good (z : I → F2) := if f z = z then z else 0
  have recover_good (z) : recover (fun i => good z (key i)) = good z := by
    rw [recovers]; simp only [good]; split_ifs <;> assumption
  have close : 𝒟.Near δ (PlainMinRank.syndromes ι (ν.map good)) (PlainMinRank.syndromes ι ν) :=
    (of_agree (X := good) (Y := id) ((ν.pr_mono fun z ne e => ne (ite_eq_left e)).trans rare)).process' (unif (Matrix ι I F2))
      fun z H => (H, H *ᵥ z)
  refine ⟨⟨Matrix ι I F2 × (ι → F2), ν.bind fun z => law fun H =>
    (fun i => good z (key i), fun message => (H, H *ᵥ good z + message)), unif _, fun x => x.1.1 *ᵥ recover x.2 + x.1.2, ?_, ?_⟩,
    fun message affine_message => ?_⟩
  · have terms := Computes.products (σ := fun x : (Matrix ι I F2 × (ι → F2)) × Str M => (x, recover x.2))
      (fun x (c : ι × I) => x.1.1 c.1 c.2) fun x c => recover x.2 c.2
    exact (computes.apply fun x : (Matrix ι I F2 × (ι → F2)) × Str M => x.2).trans
      (terms.map fun y i => ∑ j, y.2 (i, j) + y.1.1.1.2 i)
  · simp only [Law.mem_support_bind, mem_support_law]
    rintro _ ⟨z, -, H, rfl⟩ message
    simp only [recover_good, add_add_cancel_left]
  · obtain ⟨ℓ, c, eq⟩ : Affine fun z : I → F2 => message fun i => z (key i) := AffineIn.map (by affine) affine_message
    obtain ⟨F, hF⟩ : ∃ F : Matrix ι I F2, ∀ z, F *ᵥ z = ℓ z := ⟨_, (ℓ.toZModLinearMap 2).toMatrix'_mulVec⟩
    refine ((close.trans hard).map (· + (F, c))).congr ?_ (law_add_right _)
    simp only [PlainMinRank.syndromes, law]
    conv_rhs => rw [← law_add_right F]
    same_law z H
    refine Prod.ext rfl ?_
    simp only [eq, add_mulVec, hF, Prod.snd_add]
    cancel_pairs

/-- Any `2r` rows of a product with a uniform left factor span all rows, except with probability `2⁻ʳ`. -/
theorem pr_not_rowsSpan_le {ρ : Fin (r + r) → Fin n} (inj : Function.Injective ρ) (R : Mat r n) :
    ((unif (Mat n r)).pr fun L => ¬RowsSpan ρ (L * R)) ≤ 1 / 2 ^ r := by
  have top : (law fun L : Mat n r => L.submatrix ρ id) = unif _ :=
    law_of_surjective (.mk' _ fun _ _ => rfl) (inj.surjective_comp_right (γ := Str r))
  have rare := pr_rank_ne_card_width_le (K := F2) (m := Fin (r + r)) (n := Fin r)
  rw [← top, pr_law] at rare
  refine ((Law.pr_mono _ fun L bad full => bad ?_).trans rare).trans_eq (by simp [pow_add])
  obtain ⟨B, hB⟩ := rank_eq_card_width_iff_exists_left_inverse.1 full
  have : L * R = L * B * (L.submatrix ρ id * R) := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hB, Matrix.one_mul]
  exact ⟨L * B, fun a b => congrFun (congrFun this a) b⟩

/-- The same for rows and columns together. -/
theorem pr_not_spans_le {ρ : Fin (r + r) → Fin n} (inj : Function.Injective ρ) :
    ((unif (Mat n r × Mat r n)).pr fun x => ¬Spans ρ (x.1 * x.2)) ≤ 1 / 2 ^ r + 1 / 2 ^ r := by
  rw [← unif_prod_unif]
  refine (Law.pr_le_add _ fun _ => not_and_or.1).trans (add_le_add ?_ ?_)
  · rw [Law.pr_prod']
    exact Law.ex_le_const _ (pr_not_rowsSpan_le inj)
  · rw [Law.pr_prod]
    refine Law.ex_le_const _ fun L => le_of_eq_of_le ?_ (pr_not_rowsSpan_le inj Lᵀ)
    simp only [transpose_mul]
    exact pr_unif_equiv (transposeAddEquiv (Fin r) (Fin n) F2).toEquiv fun R => ¬RowsSpan ρ (R * Lᵀ)

/-- **Lemma 13.4(b).** The key is the secret, with `2r` rows and `2r` columns of the noise. It can encrypt almost `n²` bits. -/
theorem Tests.Near.hasKDMCipher (hard : 𝒟.Near ε (minRank n n n r) (unif _)) (small : 1 / 2 ^ r ≤ ε) (pos : 0 < r)
    (fits : r + r ≤ n) (keys : 5 * r * n ≤ M) (few : Fintype.card ι + r ≤ n * n) : 𝒟.HasKDMCipher (4 * ε) M ι (4 * n ^ 4) := by
  let ρ := Fin.castLE fits
  obtain ⟨f, computes, recovers⟩ := exists_recovery ρ
  obtain ⟨e⟩ : Nonempty (Fin n ⊕ Fin (r + r) × Fin n ⊕ Fin n × Fin (r + r) ↪ Fin M) :=
    Function.Embedding.nonempty_of_card_le (by simp; nlinarith)
  let key : Fin M → Fin n ⊕ Fin n × Fin n :=
    Function.extend e (Sum.map id (Sum.elim (Prod.map ρ id) (Prod.map id ρ))) fun _ => .inl ⟨0, by omega⟩
  let noise (z : Fin n ⊕ Fin n × Fin n → F2) : Mat n n := .of fun a b => z (.inr (a, b))
  have known (c) : AffineIn (fun (z : Fin n ⊕ Fin n × Fin n → F2) i => z (key i))
      fun z => z (Sum.map id (Sum.elim (Prod.map ρ id) (Prod.map id ρ)) c) :=
    ((AffineIn.refl _).additive (fun u : Str M => u (e c)) fun _ _ => rfl).congr (by simp [key, e.injective.extend_apply])
  have whole := ((computes.comap noise).given (.pair (.entries fun i b => known (.inr (.inl (i, b))))
    (.entries fun a j => known (.inr (.inr (a, j)))))).finish
    (h := fun z => Sum.elim (fun k => z (.inl k)) fun p : Fin n × Fin n => f (noise z) p.1 p.2)
    (.sumElim (.pi fun k => (AffineIn.refl _).fst.trans (known (.inl k))) (by affine))
  have correct (z) (h : Spans ρ (noise z)) :
      (Sum.elim (fun k => z (.inl k)) fun p : Fin n × Fin n => f (noise z) p.1 p.2) = z := by
    rw [recovers _ h]
    ext (_ | _) <;> rfl
  have zero : RowsSpan ρ (0 : Mat n n) := ⟨0, by simp⟩
  obtain ⟨C, hides⟩ := (hard.syndromes few).hasKDMCipher_of_syndromes key whole (correct 0 ⟨zero, zero⟩) <|
    ((unif _).pr_mono fun (x : Str n × Mat n r × Mat r n) ne (h : Spans ρ (x.2.1 * x.2.2)) => ne (correct (solution x) h)).trans
      ((pr_unif_snd fun x : Mat n r × Mat r n => ¬Spans ρ (x.1 * x.2)).trans_le (pr_not_spans_le (Fin.castLE_injective fits)))
  refine ⟨{ C with computes := C.computes.mono ?_ }, fun f hf => Near.mono (hides f hf) (by linarith)⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  calc _ ≤ n * n * (n * n + n * n) + n * (n * (2 * n ^ 2)) := by
        have := Nat.le_mul_self n
        have : Fintype.card ι ≤ n * n := by omega
        gcongr
    _ = _ := by ring

end PlainMinRank
