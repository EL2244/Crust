import KRW.Formulas.Arithmetic
import KRW.Formulas.Amplification
import KRW.Chains.RandomChoices

/-!
# Sparse parities (Lemma 10.6)

A parity of `n` bits has depth `2 log n`, but if at most one of the bits is `1` then it is an OR, of depth `log n`. In between,
with at most `k` ones, depth `log(kn)` is enough.
-/

noncomputable section

namespace KRW

open Complexity Finset Measure

theorem lg_le_sub {a k b : ℕ} (h : a * k ≤ b) (hk : 1 ≤ k) (hb : k ≤ b) : lg a ≤ lg b - lg k := by
  rcases a.eq_zero_or_pos with rfl | pos
  · simpa using lg_mono hb
  · linarith [lg_mono h, lg_mul pos.ne' (show k ≠ 0 by omega)]

open Classical in
/-- If no two ones fall into the same bucket, then the parity of each bucket is its OR. -/
theorem sum_or_buckets {ι κ : Type} [Fintype κ] {B : Finset ι} {z : ι → F2} {ψ : ι → κ}
    (h : Set.InjOn ψ ↑(B.filter (z · = 1))) : ∑ p, (if ∃ i ∈ B, z i = 1 ∧ ψ i = p then 1 else 0) = ∑ i ∈ B, z i := by
  rw [F2.sum_eq_card B, ← card_image_of_injOn h, ← natCast_card_filter]
  exact congrArg (fun s : Finset κ => (#s : F2)) (by ext; simp [and_assoc])

/-- With at most `ℓ` ones, a parity costs only `O(log ℓ)` more than an OR: hash into `4ℓ²` buckets, and amplify. -/
theorem computes_very_sparse_sum : ∃ C : ℕ, ∀ (M : Measure) (α ι : Type) [Bits α] [Fintype ι] (B : Finset ι)
    (𝒮 : Finset (Finset ι)) (z : ι → α → F2) (ℓ : ℕ) (d : ℝ), 4 ≤ ℓ → 0 ≤ d → #𝒮 ≤ 2 ^ ℓ → (∀ S ∈ 𝒮, #S ≤ ℓ) →
    (∀ x, ∃ S ∈ 𝒮, ∀ i ∈ B, z i x = 1 → i ∈ S) → (∀ i ∈ B, M.Computes d (z i)) →
    M.Computes (d + lg #B + C * lg ℓ) fun x => ∑ i ∈ B, z i x := by
  classical
  obtain ⟨C, amplify⟩ := amplification
  refine ⟨C + 10, fun M α ι _ _ B 𝒮 z ℓ d hℓ hd few small sparse hz => ?_⟩
  choose S mem ones using sparse
  have : NeZero (4 * ℓ ^ 2) := ⟨by positivity⟩
  let hashed (ψ : ι → Fin (4 * ℓ ^ 2)) (x : α) : F2 := ∑ p, if ∃ i ∈ B, z i x = 1 ∧ ψ i = p then 1 else 0
  have cheap (ψ : ι → Fin (4 * ℓ ^ 2)) : M.Computes (d + 1 + lg #B + 1 + 2 * (3 * lg ℓ) + 2) (hashed ψ) :=
    .sum (by positivity)
      (by simpa using lg_le_of_le_pow (k := 3) (by linarith [Nat.mul_le_mul_right (ℓ ^ 2) hℓ] : 4 * ℓ ^ 2 ≤ ℓ ^ 3))
      fun p _ => ((Decides.exists_mem (by linarith) le_rfl fun i hi => (hz i hi).eq_one.and (.const hd (ψ i = p))).congr
        fun x => by split_ifs with h <;> simp only [h, zero_ne_one]).computes
  have likely (c : 𝒮) : 1 / 2 + 1 / ℓ ≤ (unif (ι → Fin (4 * ℓ ^ 2))).pr fun ψ => Set.InjOn ψ c.1 := by
    have : (1 / ℓ : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le four_pos (by exact_mod_cast hℓ)
    have : (#c.1 : ℝ) ^ 2 / (4 * ℓ ^ 2 : ℕ) ≤ 1 / 4 := by
      have : (#c.1 : ℝ) ^ 2 ≤ ℓ ^ 2 := by exact_mod_cast Nat.pow_le_pow_left (small c c.2) 2
      rw [div_le_iff₀ (by positivity)]
      push_cast
      linarith
    linarith [le_pr_injOn c.1 (4 * ℓ ^ 2)]
  refine ((amplify M α 𝒮 (fun x => ⟨S x, mem x⟩) (fun x => ∑ i ∈ B, z i x = 1) (law fun ψ x => hashed ψ x = 1) ℓ
    (d + 1 + lg #B + 1 + 2 * (3 * lg ℓ) + 2) (by omega) (by simpa using few) (fun q hq => ?_) fun c => ?_).mono ?_).computes
  · obtain ⟨ψ, rfl⟩ := mem_support_law.1 hq
    exact (cheap ψ).eq_one
  · rw [pr_law]
    refine (likely c).trans (Law.pr_mono _ ?_)
    rintro ψ injective x rfl
    rw [← sum_or_buckets (B := B) (z := (z · x)) (injective.mono fun i hi => ones x i (mem_filter.1 hi).1 (mem_filter.1 hi).2)]
    exact Eq.congr_left (sum_congr rfl fun _ _ => by congr)
  · push_cast
    linarith [one_le_lg (show 2 ≤ ℓ by omega)]

/-- **Lemma 10.6.** Let the ones among `n` bits always lie in one of `2ᵐ` sets of size `k`. Then their parity costs
`log(kn) + O(log m)`: split the bits into `k` buckets, each of about `n / k` bits with `O(m)` ones. -/
theorem computes_sparse_sum : ∃ C : ℕ, ∀ (M : Measure) (α ι : Type) [Bits α] [Fintype ι] (I : Finset ι) (𝒮 : Finset (Finset ι))
    (z : ι → α → F2) (m k : ℕ) (d : ℝ), 2 ≤ m → 1 ≤ k → k ≤ #I → #I ≤ 2 ^ m → #𝒮 ≤ 2 ^ m → (∀ S ∈ 𝒮, #S ≤ k) →
    (∀ x, ∃ S ∈ 𝒮, ∀ i ∈ I, z i x = 1 → i ∈ S) → (∀ i ∈ I, M.Computes d (z i)) →
    M.Computes (d + lg (k * #I) + C * lg m) fun x => ∑ i ∈ I, z i x := by
  classical
  obtain ⟨C, very_sparse⟩ := computes_very_sparse_sum
  refine ⟨3 * C + 5, fun M α ι _ _ I 𝒮 z m k d hm hk hI hIm few small sparse hz => ?_⟩
  have hd : 0 ≤ d := let ⟨i, hi⟩ := card_pos.1 (hk.trans hI); (hz i hi).nonneg
  obtain ⟨h, balanced⟩ := exists_balanced_partition (insert I 𝒮) (y := 2 * m + 2) hk <|
    calc #(insert I 𝒮) * k ≤ 2 ^ (m + 1) * 2 ^ m :=
          Nat.mul_le_mul (by have := card_insert_le I 𝒮; omega) (hI.trans hIm)
      _ < 2 ^ (2 * m + 2) := pow_add 2 _ _ ▸ Nat.pow_lt_pow_right one_lt_two (by omega)
  have hℓ : lg (2 * m + 4) ≤ 3 * lg m := by
    simpa using lg_le_of_le_pow (by linarith [Nat.mul_le_mul_right m (Nat.mul_le_mul hm hm)] : 2 * m + 4 ≤ m ^ 3)
  have bucket (j : Fin k) :
      M.Computes (d + (3 * lg m + lg #I - lg k) + C * (3 * lg m)) fun x => ∑ i ∈ I with h i = j, z i x := by
    have size : lg #{i ∈ I | h i = j} ≤ lg ((2 * m + 4) * #I) - lg k :=
      lg_le_sub (by linarith [balanced I (mem_insert_self _ _) j, Nat.mul_le_mul_left m hI]) hk
        (hI.trans (Nat.le_mul_of_pos_left _ (by omega)))
    refine (very_sparse M α ι {i ∈ I | h i = j} (𝒮.image (filter (h · = j))) z (2 * m + 4) d (by omega) hd
      (card_image_le.trans (few.trans (Nat.pow_le_pow_right two_pos (by omega)))) (forall_mem_image.2 fun S hS => ?_)
      (fun x => ?_) fun i hi => hz i (mem_filter.1 hi).1).mono ?_
    · exact Nat.le_of_mul_le_mul_right (by linarith [balanced S (mem_insert_of_mem hS) j, small S hS]) hk
    · obtain ⟨S, hS, ones⟩ := sparse x
      exact ⟨_, mem_image_of_mem _ hS, fun i hi one => mem_filter.2 ⟨ones i (mem_filter.1 hi).1 one, (mem_filter.1 hi).2⟩⟩
    · linarith [lg_mul_le (2 * m + 4) #I, mul_le_mul_of_nonneg_left hℓ C.cast_nonneg]
  refine ((Computes.sum (s := univ) (b := lg k) (bucket ⟨0, hk⟩).nonneg (by simp) fun j _ => bucket j).mono ?_).congr
    fun x => sum_fiberwise I h _
  push_cast
  linarith [one_le_lg hm, lg_mul (show k ≠ 0 by omega) (show #I ≠ 0 by omega)]

end KRW
