import BlockCiphers.SumsOfProducts.BilinearMasks.GroupedPairsOfBlocks
import ThreeXors.Pads.TwoPartDecomposition.LeadingDigitExpansion

/-! Suppose a mask serves the products `∂^i u · t` whenever the order `i` of the Hasse derivative has few nonzero
coordinates. Then it serves them for every `i`, with a degree bound exponential in the total binary length of `i`
(`served_descent`). The proof is a descent on this length. -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

open MvPolynomial Finset

variable {σ J T W : Type} [Fintype σ] [DecidableEq σ] [Finite J] [Add W] {B : T → (J → F2) → W}

/-- The descent. Assume the products `∂^i u · t` are `0`-served whenever `i` has few nonzero coordinates; then
every `o` units of binary length cost one application of `Served.step`. -/
theorem served_descent {n o : ℕ} (e : (J → F2) →ₗ[F2] MvPolynomial σ F2)
    (ρ : J → MvPolynomial σ F2 →ₗ[F2] MvPolynomial σ F2)
    (hρ : ∀ p μ u, ρ p (μ ^ 2 ^ n * e u) = μ * algebraMap F2 _ (u p)) (a : T → MvPolynomial σ F2)
    (hbase : ∀ i : σ →₀ ℕ, i.support.card ≤ (2 * 2 ^ n - 2) * o * 2 * o →
      Served B 0 fun t u => hasse i (e u) * a t)
    (h : ℕ) (i : σ →₀ ℕ) (hi : sizeSum i ≤ h * o) :
    Served B ((2 * 2 ^ n + 1) ^ h) fun t u => hasse i (e u) * a t := by
  induction h generalizing i with
  | zero =>
    refine (hbase i ?_).mono (Nat.zero_le _)
    have : i = 0 := by
      ext j
      simpa [Nat.size_eq_zero] using sum_eq_zero_iff.1 (Nat.le_zero.1 (hi.trans (zero_mul o).le)) j (mem_univ j)
    simp [this]
  | succ h ih =>
  induction hb : sizeSum i using Nat.strong_induction_on generalizing i with
  | _ b ihb =>
  subst hb
  rcases le_total i.support.card ((2 * 2 ^ n - 2) * o * 2 * o) with hc | hc
  · exact (hbase i hc).mono (Nat.zero_le _)
  obtain ⟨O, hOi, hO⟩ := exists_subset_card_eq hc
  have hpos : ∀ j ∈ O, 0 < topDigit (i j) := fun j hj => topDigit_pos (Finsupp.mem_support_iff.1 (hOi hj))
  have hterm : ∀ x ∈ antidiagonal (topOn i O), mchoose (x.1 + (i - topOn i O)) x.1 ≠ 0 →
      sizeSum (x.1 + (i - topOn i O)) + x.2.support.card ≤ sizeSum i := fun x hx h0 => by
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    refine sizeSum_add_card_le (hx ▸ le_self_add) h0 fun j hj => ?_
    have := DFunLike.congr_fun hx j
    simp only [Finsupp.add_apply, topOn_apply, Finsupp.mem_support_iff] at this hj
    split_ifs at this with hj'
    · exact ⟨hj', by omega⟩
    · omega
  rw [add_mul, one_mul] at hi
  obtain ⟨P, hP, hμ⟩ := Served.exists_step (B := B) (G := (2 * 2 ^ n + 1) ^ h) O hO e (degLE_linearMap e) ρ hρ
    (fun P u => hasse (i - topOn i P) (e u)) (fun P => degLE_linearMap (hasse _ ∘ₗ e))
    (fun P t => hasse (topOn i P) (a t)) (antidiagonal (topOn i O)) (fun x => x.2.support)
    (fun x t u => descentTerm i O x (e u) (a t))
    (fun P hP P' _ hPP => by
      simp only [hasse_mul_hasse]
      refine Served.sum _ fun x hx => Served.smul_hasse _ fun h0 => ih _ ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      have := sizeSum_add_card_le (S := P \ P') (hx ▸ le_self_add) h0 fun j hj => by
        obtain ⟨hj, hj'⟩ := mem_sdiff.1 hj
        have := DFunLike.congr_fun hx j
        simp only [Finsupp.add_apply, topOn_apply, hj', ite_false] at this
        exact ⟨hj, by have := hpos j (hP hj); omega⟩
      omega)
    (fun P hP t u => hasse_mul_hasse_topOn i hP _ _)
    (fun x hx hcard => Served.smul_hasse _ fun h0 => ih _ (by have := hterm x hx h0; omega))
    (fun P hP => by
      simp only [mul_hasse]
      refine Served.sum _ fun x hx => ((hbase x.1 ?_).mono (Nat.zero_le _)).map (hasse x.2)
      refine (card_le_card fun j hj => hP ?_).trans hO.le
      have := DFunLike.congr_fun (HasAntidiagonal.mem_antidiagonal.1 hx) j
      by_contra hj'
      simp only [Finsupp.add_apply, topOn_apply, hj', ite_false, Finsupp.mem_support_iff] at this hj
      omega)
  have hG : 2 * 2 ^ n * (2 * 2 ^ n + 1) ^ h + 1 ≤ (2 * 2 ^ n + 1) ^ (h + 1) := by
    have : 0 < (2 * 2 ^ n + 1) ^ h := Nat.pow_pos (Nat.succ_pos _)
    rw [pow_succ', add_mul]
    omega
  have hrest : Served B ((2 * 2 ^ n + 1) ^ (h + 1)) fun t u =>
      ∑ x ∈ ((antidiagonal (topOn i O)).filter fun x => x.2.support ⊆ P).erase (topOn i O, 0),
        descentTerm i O x (e u) (a t) := by
    refine Served.sum _ fun x hx => Served.smul_hasse _ fun h0 => ?_
    obtain ⟨hne, hx⟩ := mem_erase.1 hx
    have hx := (mem_filter.1 hx).1
    have h₁ := hterm x hx h0
    have h₂ : 0 < x.2.support.card := card_pos.2 <| Finsupp.support_nonempty_iff.2 fun h2 =>
      hne (Prod.ext (by simpa [h2] using HasAntidiagonal.mem_antidiagonal.1 hx) h2)
    exact ihb _ (by omega) _ (by rw [add_mul, one_mul]; omega) rfl
  convert (hμ.mono hG).add hrest using 3 with t u
  rw [hasse_mul_hasse_topOn i hP, ← add_sum_erase _ _ (a := (topOn i O, 0)) (by simp), descentTerm_zero,
    add_add_cancel_right]

end Pke.NormalForm
