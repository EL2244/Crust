import FiveNGates.HardLanguage
import FiveNGates.RandomExtractors

/-!
# Checks on the definitions

The probabilities in the definitions are plain counts, and the usual definition of an extractor implies the one here.
Parity has a small circuit, and no linear function is an extractor. An extractor has no sumset decomposition, so the
conclusions of Theorems 5.2 and 8.1 do not hold for every function. Some language has the property that Chattopadhyay
and Liao achieve in polynomial time, and a language with small circuits is not hard.
-/

namespace FiveNGates

open Filter Finset Real Classical
open Complexity (Lang SIZE atLength InSize IsProj)

variable {n : ℕ} {g : BitString n → F2} {δ ε c : ℝ}

/-! ## Circuits -/

/-- The two forms of circuit also agree when the bits are elements of `F2`, as they are in the statements. -/
theorem hasCirc_slice_iff {L : Lang} {s : ℕ} : HasCirc (slice L n) s ↔ InSize .binary (atLength L n) s :=
  ⟨fun h => ((h.comp_proj (.pi fun i => (IsProj.apply i).ofBool)).toBool.congr fun x => by
    simp [slice, Complexity.F2.toBool]).inSize, hasCirc_slice⟩

/-- Parity takes at most one gate for each bit. -/
theorem hasCirc_parity : HasCirc (fun x : BitString n => ∑ i, x i) n := by
  have part (T : Finset (Fin n)) : HasCirc (fun x : BitString n => ∑ i ∈ T, x i) #T := by
    induction T using Finset.cons_induction with
    | empty => exact (IsProj.const 0).hasCirc
    | cons i T new ih =>
      exact ((((IsProj.apply i).hasCirc (s := 0)).op (· + ·) ih).congr fun x => sum_cons new).mono (by simp [new])
  simpa using part univ

/-! ## Probabilities as counts -/

/-- Agreement is the fraction of the `2 ^ n` inputs on which the two functions are equal. -/
theorem agreement_eq_card (f g : BitString n → F2) : agreement f g = #{x | f x = g x} / 2 ^ n := by
  simp [agreement, pr_unif]

/-- An extractor is one on about half of the pairs in `A × B`, for all large sets `A` and `B`. -/
theorem isSumsetExtractor_iff_card {k : ℝ} : IsSumsetExtractor g k δ ↔
    ∀ A B : Finset (BitString n), (2 : ℝ) ^ k ≤ #A → (2 : ℝ) ^ k ≤ #B →
      |(#{p ∈ A ×ˢ B | g (p.1 + p.2) = 1} : ℝ) / (#A * #B) - 1 / 2| ≤ δ := by
  have count (S : Sumset n) : (S.source.pr fun x => g x = 1) =
      (#{p ∈ S.A ×ˢ S.B | g (p.1 + p.2) = 1} : ℝ) / (#S.A * #S.B) := by
    rw [Law.pr, S.ex_source, card_filter, sum_product]
    simp only [unifOn, Law.ofFinset, ← mul_sum]
    push_cast
    field_simp
    congr!
  have nonempty {A : Finset (BitString n)} (large : (2 : ℝ) ^ k ≤ #A) : A.Nonempty :=
    card_pos.1 (Nat.cast_pos.1 ((rpow_pos_of_pos two_pos k).trans_le large))
  exact ⟨fun h A B hA hB => count ⟨A, B, nonempty hA, nonempty hB⟩ ▸ h _ ⟨hA, hB⟩,
    fun h S large => count S ▸ h S.A S.B large.1 large.2⟩

/-- The usual definition asks for more: it allows any two independent sources of min-entropy `k`. -/
theorem isSumsetExtractor_of_minEntropy {k : ℝ}
    (h : ∀ X Y : Law (BitString n), (∀ x, X.mass x ≤ 2 ^ (-k)) → (∀ y, Y.mass y ≤ 2 ^ (-k)) →
      |((X.prod Y).pr fun p => g (p.1 + p.2) = 1) - 1 / 2| ≤ δ) : IsSumsetExtractor g k δ := by
  have flat {A : Finset (BitString n)} (hA : A.Nonempty) (large : (2 : ℝ) ^ k ≤ #A) (x) :
      (unifOn A hA).mass x ≤ 2 ^ (-k) := by
    rw [mass_unifOn, rpow_neg two_pos.le]
    split_ifs
    · exact (one_div _).trans_le (inv_anti₀ (rpow_pos_of_pos two_pos k) large)
    · positivity
  exact fun S large => h _ _ (flat S.A_nonempty large.1) (flat S.B_nonempty large.2)

/-! ## Extractors and decompositions -/

/-- A linear function vanishes on the sumset of its kernel with itself, so it is no extractor. -/
theorem not_isSumsetExtractor_linear (g : BitString n →+ F2) (hδ : δ < 1 / 2) : ¬IsSumsetExtractor g (n - 1) δ := by
  let K : Finset (BitString n) := {x | g x = 0}
  have nonempty : K.Nonempty := ⟨0, by simp [K]⟩
  have half : #Kᶜ ≤ #K := by
    obtain empty | ⟨y, hy⟩ := Kᶜ.eq_empty_or_nonempty
    · simp [empty]
    · have one (x) (hx : x ∈ Kᶜ) : g x = 1 := Complexity.F2.eq_one_of_ne_zero (by simpa [K] using hx)
      refine card_le_card_of_injOn (· + y) (fun x hx => ?_) (add_left_injective y).injOn
      simpa [K, one x hx, one y hy] using CharTwo.add_self_eq_zero (1 : F2)
  have large : (2 : ℝ) ^ (n - 1 : ℝ) ≤ #K := by
    have all : #K + #Kᶜ = 2 ^ n := by simp
    rw [rpow_sub_one two_ne_zero, rpow_natCast, div_le_iff₀ two_pos]
    exact_mod_cast (by omega : 2 ^ n ≤ #K * 2)
  intro extractor
  have bias := extractor ⟨K, K, nonempty, nonempty⟩ ⟨large, large⟩
  rw [Law.pr_eq_zero_iff.2 ?_, zero_sub, abs_neg, abs_of_pos one_half_pos] at bias
  · exact hδ.not_ge bias
  · intro x hx
    obtain ⟨a, ha, hx⟩ := Law.mem_support_bind.1 hx
    obtain ⟨b, hb, hx⟩ := Law.mem_support_bind.1 hx
    rw [support_unifOn] at ha hb
    obtain rfl : x = a + b := mem_singleton.1 (Law.support_pure (a + b) ▸ hx)
    simp [(mem_filter.1 ha).2, (mem_filter.1 hb).2]

/-- An extractor has no sumset decomposition. -/
theorem IsSumsetExtractor.not_hasSumsetDecomposition (h : IsSumsetExtractor g (ε * n) δ) (hn : 0 < n)
    (error : δ + 2 ^ (-√n) < 1 / 2) : ¬HasSumsetDecomposition g ε := fun decomposition => by
  have := decomposition.agreement_le h hn
  simp only [agreement, Law.pr_true] at this
  linarith

/-- In particular, Theorem 1.1 says that no circuit with `5.23 n` gates computes the extractor. -/
theorem ExtractorsNeedManyGates.not_hasCirc (h : ExtractorsNeedManyGates) (large : 2 ^ 524900 ≤ n)
    (extractor : IsSumsetExtractor g (n / 10 ^ 9) δ) (error : δ + 2 ^ (-√n) < 1 / 2) :
    ¬HasCirc g ⌊5.23 * (n : ℝ)⌋₊ := fun small => by
  have := h n large g δ extractor g small
  simp only [agreement, Law.pr_true] at this
  linarith

/-! ## Languages -/

/-- If we do not ask for polynomial time, there is an extractor language. -/
theorem exists_isExtractorLanguage : ∃ L, IsExtractorLanguage L := by
  choose! g extractor using @exists_isSumsetExtractor
  let L : Lang := .ofFamily fun n x => Complexity.F2.toBool (g (n := n) fun i => Complexity.F2.ofBool (x i))
  have family (n) (x : Fin n → Bool) :
      List.ofFn x ∈ L ↔ g (n := n) (fun i => Complexity.F2.ofBool (x i)) = 1 := by
    have general (w : List Bool) (m) (eq : w.length = m) (y : Fin m → Bool) (same : ∀ i, w.get i = y (i.cast eq)) :
        w ∈ L ↔ g (n := m) (fun i => Complexity.F2.ofBool (y i)) = 1 := by
      subst eq
      rw [show y = w.get from funext fun i => (same i).symm]
      exact Complexity.F2.toBool_eq_true
    exact general _ n (List.length_ofFn) x fun i => by simp [Fin.cast]
  have eq (n) : slice L n = g (n := n) := funext fun x => by
    have bits : (fun i => Complexity.F2.ofBool (decide (x i = 1))) = x := funext fun i => Complexity.F2.ofBool_toBool _
    simp only [slice, atLength, family, bits, decide_eq_true_eq]
    exact (Complexity.F2.eq_ite _).symm
  refine ⟨L, 2, 1, one_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ 30)] with n large
  have thirty : 30 ≤ logb 2 n := by
    rw [le_logb_iff_rpow_le one_lt_two (Nat.cast_pos.2 (by omega)), rpow_ofNat]
    exact_mod_cast large
  rw [eq, rpow_neg_one, ← one_div]
  exact (extractor (by omega)).mono (by nlinarith) le_rfl

/-- At every positive rate and every large length, some function has no sumset decomposition. -/
theorem eventually_exists_not_hasSumsetDecomposition (rate : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ f : BitString n → F2, ¬HasSumsetDecomposition f ε := by
  obtain ⟨L, C, γ, pos, extractor⟩ := exists_isExtractorLanguage
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [extractor, eventually_gt_atTop 0, cast.eventually (eventually_logb_pow_le C rate),
    cast.eventually (eventually_error_le pos),
    cast.eventually ((tendsto_rpow_neg_atTop (half_pos pos)).eventually (gt_mem_nhds one_half_pos))]
    with n extractor large entropy error half
  exact ⟨_, (extractor.mono entropy le_rfl).not_hasSumsetDecomposition large (error.trans_lt half)⟩

/-- Small circuits at infinitely many lengths are enough to spoil hardness. -/
theorem not_isHard_of_frequently {L : Lang} (easy : ∃ᶠ n : ℕ in atTop, InSize .binary (atLength L n) ⌊c * n⌋₊) :
    ¬IsHard L c := by
  rintro ⟨-, γ, pos, hard⟩
  have half := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((tendsto_rpow_neg_atTop pos).eventually (gt_mem_nhds one_half_pos))
  obtain ⟨n, small, hard, half⟩ := (easy.and_eventually (hard.and half)).exists
  have := hard _ (hasCirc_slice small)
  simp only [agreement, Law.pr_true] at this
  linarith

end FiveNGates
