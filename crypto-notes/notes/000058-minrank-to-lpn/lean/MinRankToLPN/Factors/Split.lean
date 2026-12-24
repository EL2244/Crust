import MinRankToLPN.Factors.Fuse

/-!
# Proposition 7.5 over the field

The decomposition of *Encryption from plain MinRank* is turned into a pad with two modes, on index sets of any size.
-/

noncomputable section
namespace MinRankToLPN.Factors
open Complexity PlainMinRank Module
open Fintype (card)

variable {𝒟 : Tests} {ε : ℝ} {w n k r d : ℕ}

/-- A large set fits into a product of `Fin n` and a smaller set, with little waste. -/
theorem exists_embedding_prod (X : Type) [Fintype X] (pos : 0 < n) (large : n ≤ card X) :
    ∃ m ≤ card X, n * m ≤ 2 * card X ∧ Nonempty (X ↪ Fin n × Fin m) := by
  have := Nat.div_le_self (card X - 1) n
  have := Nat.mul_div_le (card X - 1) n
  have := Nat.lt_mul_div_succ (card X - 1) pos
  refine ⟨(card X - 1) / n + 1, by omega, by rw [Nat.mul_succ]; omega, Function.Embedding.nonempty_of_card_le ?_⟩
  simp only [Fintype.card_prod, Fintype.card_fin]
  omega

/-- Write the indices along the line and apply Φ. The public part of the decomposition becomes the bilinear forms, and the term of each cut
joins one of the other three terms. -/
theorem splits_of_decomposition (h : 𝒟.Decomposition ε (6 * w) n k r) (n_pos : 0 < n) (d_pos : 0 < d)
    (narrow : 3 * d * ((6 * w + 1) * r) ≤ n) (short : 4 * d * k ≤ n * n) : Splits d n (2 ^ w) 𝒟 ε := by
  intro K X A S B Y _ _ _ _ _ _ _ _ hK hX hS hB hY nX hA nY u f t hu hf ht
  obtain ⟨ι, _, coefficients, noise, few, mem, pseudorandom⟩ := h
  obtain ⟨mX, le_X, wasteX, ⟨x⟩⟩ := exists_embedding_prod X n_pos nX
  obtain ⟨mY, le_Y, wasteY, ⟨y⟩⟩ := exists_embedding_prod Y n_pos nY
  have digit (T : Type) [Fintype T] (small : card T ≤ 2 ^ w) : T ↪ Fin (2 ^ w) :=
    (Function.Embedding.nonempty_of_card_le (by simpa using small)).some
  obtain ⟨θ, injective, cuts⟩ := exists_line (H := Fin n) (r := r) (digit (Fin mX) (by simpa using le_X.trans hX))
    (digit A ((Nat.le_mul_of_pos_left _ n_pos).trans (hA.trans hX))) (digit S hS) (digit B hB)
    (digit (Fin mY) (by simpa using le_Y.trans hY))
  obtain ⟨ϑ, spans⟩ := exists_powers_span hK
  let Φ : (Fin (2 ^ (6 * w)) → Mat n n) →+ (X → A × S × B → Y → K) :=
    (fuse ϑ x y).comp (.mk' (fun E m => E (θ m)) fun _ _ => rfl)
  have onto : Function.Surjective Φ := (fuse_surjective ϑ x y spans x.injective y.injective).comp injective.surjective_comp_right
  -- The part with the public coefficients becomes the bilinear forms.
  obtain ⟨pad, affine, same⟩ := exists_extension (ι := ι × Fin mX × Fin mY) (A × S × B → K) (K := f) <| by
    simp only [Fintype.card_prod, Fintype.card_fin]
    refine (Nat.mul_le_mul_right _ few).trans (Nat.le_of_mul_le_mul_left ?_ d_pos)
    linarith [Nat.mul_le_mul_right (mX * mY) short, Nat.mul_le_mul wasteX wasteY]
  let Γ (γ : Fin (2 ^ (6 * w)) → ι → F2) (q : ι × Fin mX × Fin mY) (c : A × S × B) :=
    ∑ j, γ (θ (q.2.1, c.1, c.2.1, j, c.2.2, q.2.2)) q.1 • ϑ ^ (j : ℕ)
  have bilinear γ (H : ι → Mat n n) i k : (fun c => Φ (fun m => codeword H (γ m)) i c k) ∈ code (pad (Γ γ)) := by
    rw [same]
    refine code_le (fun q => self_mem_code (Γ γ) (q, (x i).2, (y k).2)) ⟨fun q => H q (x i).1 (y k).1, funext fun c => ?_⟩
    refine Eq.trans ?_ (fuse_apply ϑ x y (fun m => codeword H (γ (θ m))) i c k).symm
    simp only [codeword, Γ, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, Finset.smul_sum,
      Finset.sum_smul, smul_smul, smul_eq_mul]
    exact Finset.sum_comm.trans (by simp only [mul_comm])
  choose P hP using fun γ H i k => mem_code.1 (bilinear γ H i k)
  -- The cuts give the other three terms.
  have others (E) (hE : E ∈ noise.support) : IsNoise ((6 * w + 1) * ((mX + card A) * r)) ((6 * w + 1) * r)
      ((6 * w + 1) * (mY * r)) ((6 * w + 1) * (card B * r)) (Φ E) := by
    obtain ⟨E, factors, rfl⟩ := mem E hE
    rw [map_sum]
    refine .sum _ fun c lt => ?_
    have := (cuts c (by omega) _ (factors c)).isNoise ϑ x y
    rwa [Fintype.card_fin, Fintype.card_fin] at this
  have rank : (6 * w + 1) * r ≤ n := (Nat.le_mul_of_pos_left _ (by omega)).trans narrow
  have pads (γ) (E) : ∃ (p : Pad K X A S B Y u f (Fin n)) (U : _) (Υ : _), p.Thin t (n * card B) ∧ p.Γ = pad (Γ γ) ∧
      (E ∈ noise.support → ∀ P i, p.tensor U P Υ i = forms (pad (Γ γ)) (P i) + Φ E i) := by
    by_cases hE : E ∈ noise.support
    · obtain ⟨p, U, Υ, thin, hΓ, eq⟩ := (others E hE).exists_pad (u' := u) (n' := t) (w' := n * card B)
        (Nat.le_of_mul_le_mul_left (by linarith [Nat.mul_le_mul_right (mX + card A) narrow]) d_pos) rank
        (Nat.le_of_mul_le_mul_left (by linarith [Nat.mul_le_mul_right mY narrow]) d_pos)
        (by linarith [Nat.mul_le_mul_right (card B) rank]) (pad (Γ γ))
      exact ⟨p, U, Υ, thin, hΓ, fun _ => eq⟩
    · exact ⟨⟨0, _, 0, 0⟩, 0, 0, ⟨⊥, isThin_bot, fun _ _ => zero_mem _⟩, rfl, fun h => (hE h).elim⟩
  choose p U Υ thin hΓ eq using pads
  refine ⟨_, _, fun ω => p ω.1.1 ω.1.2, fun ω => U ω.1.1 ω.1.2, fun ω i q k => P ω.1.1 ω.2 i k q, fun ω => Υ ω.1.1 ω.1.2,
    fun _ => thin _ _, ((pseudorandom.image Φ onto).given (((AffineIn.refl _).additive Γ fun _ _ => ?_).map affine)).congr
      (fun _ _ => hΓ _ _) fun ω hω => funext fun i => ?_⟩
  · ext; simp only [Γ, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · refine (eq _ _ (Law.mem_support_prod.1 (Law.mem_support_prod.1 hω).1).2 _ i).trans
      (Eq.trans (congrArg (· + Φ ω.1.2 i) ?_) (congrFun (map_add Φ (fun m => codeword ω.2 (ω.1.1 m)) ω.1.2) i).symm)
    funext c k
    exact (codeword_at (pad (Γ ω.1.1)) _ c).symm.trans (congrFun (hP ω.1.1 ω.2 i k) c)

end MinRankToLPN.Factors
