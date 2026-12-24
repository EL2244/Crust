import KRW.Chains.SparseParity
import KRW.Formulas.Functions
import Shared.LinearAlgebra.Binomial

/-!
# Checks that finish halfway are early enough (Lemma 10.7)

A multilinear polynomial `∑ w_A ∏_{i ∈ A} vᵢ` in `m` variables has a formula with the coefficients `2m` levels below the root, and
the variables only `m` levels below it. We write `W` for the set of variables that are `1`, so that the value is `∑_{A ⊆ W} w_A`.
-/

noncomputable section

namespace KRW

open Complexity Finset Measure

/-- A distinction of cases: each case has a test, and a formula that need only be right in that case. -/
theorem Measure.Computes.by_cases {α ι : Type} [Bits α] {M : Measure} {d b : ℝ} {f : α → F2} {s : Finset ι} (P : ι → α → Prop)
    (hd : 0 ≤ d) (hs : lg #s ≤ b) (cover : ∀ x, ∃ i ∈ s, P i x) (test : ∀ i ∈ s, M.Decides d (P i))
    (h : ∀ i ∈ s, M.Computes d fun x : {x // P i x} => f x) : M.Computes (d + b + 2) f := by
  have case (i : ι) (hi : i ∈ s) : M.Decides (d + 1) fun x => P i x ∧ f x = 1 := by
    obtain ⟨F, cost, hF⟩ := (h i hi).eq_one
    exact ((test i hi).and (q := fun x : α => F.eval (input (α := α) x) = true) ⟨F, cost, fun _ => Iff.rfl⟩).congr
      fun x => and_congr_right fun hx => hF ⟨x, hx⟩
  exact (((Decides.exists_mem (by linarith) hs case).mono (by linarith)).congr fun x =>
    ⟨fun ⟨_, _, _, h⟩ => h, fun h => (cover x).imp fun _ hi => ⟨hi.1, hi.2, h⟩⟩).computes

/-- A subset of `W` is a subset `A` of `T` together with a set `B` of some `j` further elements. -/
theorem sum_powerset_eq {ι : Type} [Fintype ι] [DecidableEq ι] {T W : Finset ι} (sub : T ⊆ W) (w : Finset ι → F2) :
    ∑ A ∈ W.powerset, w A =
      ∑ j ∈ range (#W - #T + 1), ∑ B ∈ Tᶜ.powersetCard j, if B ⊆ W then ∑ A ∈ T.powerset, w (A ∪ B) else 0 := by
  have split : ∑ A ∈ W.powerset, w A = ∑ B ∈ (W \ T).powerset, ∑ A ∈ T.powerset, w (A ∪ B) := by
    rw [← sum_product']
    refine sum_nbij' (fun A => (A \ T, A ∩ T)) (fun p => p.2 ∪ p.1) ?_ ?_ ?_ ?_ fun A _ => congrArg w (by ext; simp; tauto) <;>
      simp only [mem_product, mem_powerset, subset_iff, Prod.ext_iff, Finset.ext_iff, mem_sdiff, mem_inter,
        mem_union] at sub ⊢ <;>
      grind
  rw [split, ← sum_fiberwise_of_maps_to (g := card) (t := range (#W - #T + 1)) fun B hB => mem_range.2 (by
    have := card_le_card (mem_powerset.1 hB)
    have := card_sdiff_add_card_eq_card sub
    omega)]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter]
  refine sum_congr (Finset.ext fun B => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_powerset, mem_powersetCard, subset_iff, mem_sdiff, mem_compl]
  grind

/-- The sums that remain are sparse, by Vandermonde's identity. -/
theorem choose_mul_choose_le {m s h j : ℕ} (hs : h ≤ s) (hm : s ≤ m) (half : s = h ∨ m ≤ 2 * h) (hj : j ≤ s - h) :
    (s - h).choose j * (m - h).choose j ≤ s.choose h := by
  rcases half with rfl | half
  · simp [show j = 0 by omega]
  calc (s - h).choose j * (m - h).choose j ≤ (s - h).choose j * h.choose (h - j) := by
        rw [Nat.choose_symm (show j ≤ h by omega)]
        exact Nat.mul_le_mul_left _ (Nat.choose_le_choose j (by omega))
    _ ≤ (s - h + h).choose (j + (h - j)) := Nat.choose_mul_choose_le_add_choose ..
    _ = s.choose h := by congr 1 <;> omega

/-- Step 1. Suppose that `W` has `s` elements and contains a known set `T`, which is all of `W` or at least half of the variables.
Once the partial sums over `T` are ready, a sparse parity finishes the job in `log (s choose |T|)` more levels. -/
theorem computes_polynomial_given_subset : ∃ C : ℕ, ∀ (M : Measure) (α : Type) [Bits α] (m s : ℕ) (T : Finset (Fin m))
    (W : α → Finset (Fin m)) (w : Finset (Fin m) → α → F2) (d : ℝ), 2 ≤ m → #T ≤ s → s ≤ m → (s = #T ∨ m ≤ 2 * #T) →
    (∀ x, T ⊆ W x ∧ #(W x) = s) → (∀ B, M.Decides d (B ⊆ W ·)) →
    (∀ B, M.Computes d fun x => ∑ A ∈ T.powerset, w (A ∪ B) x) →
    M.Computes (d + lg (s.choose #T) + C * lg m) fun x => ∑ A ∈ (W x).powerset, w A x := by
  obtain ⟨C, sparse⟩ := computes_sparse_sum
  refine ⟨C + 8, fun M α _ m s T W w d hm hT hs half promise hW hw => ?_⟩
  have size (j : ℕ) : #(Tᶜ.powersetCard j) = (m - #T).choose j := by rw [card_powersetCard, card_compl, Fintype.card_fin]
  have few (𝒜 : Finset (Finset (Fin m))) : #𝒜 ≤ 2 ^ m := by simpa using card_le_univ 𝒜
  have level (j : ℕ) (hj : j ∈ range (s - #T + 1)) : M.Computes (d + 2 + lg (s.choose #T) + C * lg m)
      fun x => ∑ B ∈ Tᶜ.powersetCard j, if B ⊆ W x then ∑ A ∈ T.powerset, w (A ∪ B) x else 0 := by
    have hj : j ≤ s - #T := Nat.le_of_lt_succ (mem_range.1 hj)
    refine (sparse M α _ (Tᶜ.powersetCard j) ((univ.powersetCard (s - #T)).image (powersetCard j))
      (fun B x => if B ⊆ W x then ∑ A ∈ T.powerset, w (A ∪ B) x else 0) m ((s - #T).choose j) (d + 2) hm (Nat.choose_pos hj)
      ((Nat.choose_le_choose j (by omega)).trans (size j).ge) (few _) (card_image_le.trans (few _))
      (forall_mem_image.2 fun S hS => by rw [card_powersetCard, (mem_powersetCard.1 hS).2]) (fun x => ?_)
      fun B _ => .ite (hW B) (hw B) (.const (hw B).nonneg 0)).mono ?_
    · obtain ⟨sub, card⟩ := promise x
      have := card_sdiff_add_card_eq_card sub
      refine ⟨(W x \ T).powersetCard j, mem_image_of_mem _ (mem_powersetCard_univ.2 (by omega)), fun B hB one => ?_⟩
      have inside : B ⊆ W x := by_contra fun h => by simp [h] at one
      rw [mem_powersetCard] at hB ⊢
      exact ⟨fun i hi => mem_sdiff.2 ⟨inside hi, mem_compl.1 (hB.1 hi)⟩, hB.2⟩
    · rw [size]
      linarith [lg_mono (choose_mul_choose_le hT hs half hj)]
  have levels : lg #(range (s - #T + 1)) ≤ 2 * lg m := by
    simpa using lg_le_of_le_pow (by linarith [Nat.sub_le s #T, Nat.mul_le_mul_right m hm] : s - #T + 1 ≤ m ^ 2)
  refine ((Computes.sum (level 0 (by simp)).nonneg levels level).mono ?_).congr fun x => ?_
  · push_cast
    linarith [one_le_lg hm]
  · rw [sum_powerset_eq (promise x).1 (w · x), (promise x).2]

/-- Step 2. If `W` has `s` elements, try every `T` in a covering family. The more sets there are to try, the sparser the sums of
Step 1, and the two together take `m` levels. -/
theorem computes_polynomial_given_size : ∃ C : ℕ, ∀ (M : Measure) (α : Type) [Bits α] (m s : ℕ) (W : α → Finset (Fin m))
    (w : Finset (Fin m) → α → F2) (d : ℝ), 2 ≤ m → s ≤ m → (∀ x, #(W x) = s) → (∀ B, M.Decides d (B ⊆ W ·)) →
    (∀ A, M.Computes (d - (m + 1)) (w A)) → M.Computes (d + m + C * lg m) fun x => ∑ A ∈ (W x).powerset, w A x := by
  obtain ⟨C, given_subset⟩ := computes_polynomial_given_subset
  refine ⟨C + 4, fun M α _ m s W w d hm hs promise hW hw => ?_⟩
  obtain ⟨h, hh⟩ : ∃ h, h = min s ((m + 1) / 2) := ⟨_, rfl⟩
  obtain ⟨𝓕, size, few, covers⟩ := exists_covering (m := m) (s := s) (h := h) (by omega) (by omega) hs
  have sets : lg #𝓕 ≤ 2 * lg m + m - lg (s.choose h) := by
    have := lg_le_sub few (Nat.choose_pos (by omega))
      (((Nat.choose_le_choose h hs).trans (m.choose_le_two_pow h)).trans (Nat.le_mul_of_pos_left _ m.succ_pos))
    have : lg (m + 1) ≤ 2 * lg m := by simpa using lg_le_of_le_pow (by linarith [Nat.mul_le_mul_right m hm] : m + 1 ≤ m ^ 2)
    linarith [lg_mul_le (m + 1) (2 ^ m), lg_two_pow m]
  have later : d ≤ d + lg (s.choose h) + C * lg m := by linarith [lg_nonneg (s.choose h), mul_nonneg C.cast_nonneg (lg_nonneg m)]
  refine (Computes.by_cases (fun T x => T ⊆ W x) ((hW ∅).nonneg.trans later) sets (fun x => covers _ (promise x))
    (fun T _ => (hW T).mono later) fun T hT => ?_).mono (by push_cast; linarith [one_le_lg hm])
  obtain rfl := size T hT
  have half : 2 * (#T : ℝ) ≤ m + 1 := by exact_mod_cast (by omega : 2 * #T ≤ m + 1)
  have partial_sums (B : Finset (Fin m)) : M.Computes d fun x => ∑ A ∈ T.powerset, w (A ∪ B) x :=
    (Computes.sum_of_card_le (hw ∅).nonneg (card_powerset T).le fun A _ => hw (A ∪ B)).mono (by linarith)
  exact given_subset M {x // T ⊆ W x} m s T (fun x => W x) (fun A x => w A x) d hm (by omega) hs (by omega)
    (fun x => ⟨x.2, promise x⟩) (fun B => (hW B).comp_proj _ (isProj_val .id))
    fun B => (partial_sums B).comp_proj _ (isProj_val .id)

/-- **Lemma 10.7.** If the variables cost `d₁` and the coefficients `d₂`, then the polynomial costs
`max {m + d₁, 2m + d₂} + O(log m)`. -/
theorem computes_polynomial : ∃ C : ℕ, ∀ (M : Measure) (α : Type) [Bits α] (m : ℕ) (W : α → Finset (Fin m))
    (w : Finset (Fin m) → α → F2) (d₁ d₂ : ℝ), 2 ≤ m → (∀ i, M.Decides d₁ (i ∈ W ·)) → (∀ A, M.Computes d₂ (w A)) →
    M.Computes (max (m + d₁) (2 * m + d₂) + C * lg m) fun x => ∑ A ∈ (W x).powerset, w A x := by
  obtain ⟨C, given_size⟩ := computes_polynomial_given_size
  refine ⟨C + 7, fun M α _ m W w d₁ d₂ hm hW hw => ?_⟩
  have hd₁ := (hW ⟨0, by omega⟩).nonneg
  have := one_le_lg hm
  have := mul_nonneg C.cast_nonneg (lg_nonneg m)
  have := le_max_left (m + d₁) (2 * m + d₂)
  have := le_max_right (m + d₁) (2 * m + d₂)
  obtain ⟨d, hd⟩ : ∃ d, d = max (m + d₁) (2 * m + d₂) - m + lg m + 2 := ⟨_, rfl⟩
  have subsets (B : Finset (Fin m)) : M.Decides d (B ⊆ W ·) :=
    ((Decides.forall_mem (b := lg m) hd₁ (lg_mono (by simpa using card_le_univ B)) fun i _ => hW i).mono (by linarith)).congr
      fun x => ⟨fun h i hi => h i hi, fun h _ hi => h hi⟩
  -- The size of `W` is needed only at the root, so there is time to find it from a truth table.
  have sizes (s : ℕ) : M.Decides (d + m + C * lg m) fun x => #(W x) = s := by
    have table := M.of_le_truthTable fun v : Fin m → Bool => decide (#{i | v i = true} = s)
    exact ((Decides.boolFn (fun v : Fin m → Bool => decide (#{i | v i = true} = s)) (v := fun x i => decide (i ∈ W x)) hd₁
      fun i => (hW i).congr (by simp)).mono (by linarith)).congr (by simp)
  have few : lg #(range (m + 1)) ≤ 2 * lg m := by
    simpa using lg_le_of_le_pow (by linarith [Nat.mul_le_mul_right m hm] : m + 1 ≤ m ^ 2)
  refine (Computes.by_cases (fun s x => #(W x) = s) (sizes 0).nonneg few
    (fun x => ⟨_, mem_range.2 (Nat.lt_succ_of_le (by simpa using card_le_univ (W x))), rfl⟩) (fun s _ => sizes s)
    fun s hs => ?_).mono (by push_cast; linarith)
  exact given_size M {x // #(W x) = s} m s (fun x => W x) (fun A x => w A x) d hm (Nat.le_of_lt_succ (mem_range.1 hs)) (·.2)
    (fun B => (subsets B).comp_proj _ (isProj_val .id)) fun A => ((hw A).comp_proj _ (isProj_val .id)).mono (by linarith)

end KRW
