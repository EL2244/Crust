import QuantumEvenMansour.Cycle.Coupling
import QuantumEvenMansour.Basic.Computable
import Shared.Probability.Birthday

/-! # Counting transcripts

The sum over transcripts is at most the ideal probability, and the sum over pairs is almost the real one. -/

noncomputable section
namespace QuantumEvenMansour.Cycle
open Finset Equiv Majority Ties Matrix
open Fintype (card)
open scoped BigOperators
variable {X ι κ ρ : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype ι] [Fintype κ] {r t q : ℕ}

omit [AddCommGroup X] [Fintype ι] [Fintype κ] in
theorem classicalQuery_sub (x : κ → Bool × X) (u v : Table X → ι ⊕ κ → ℝ) (τ : Table X) :
    classicalQuery x (fun τ => u τ - v τ) τ = classicalQuery x u τ - classicalQuery x v τ := by
  funext i
  obtain i | ⟨i, y⟩ := i
  · rfl
  · simp only [Pi.sub_apply, classicalQuery]
    split_ifs <;> simp [sub_div]

/-- A classical query is a contraction. -/
theorem sum_sqLen_classicalQuery_le (x : κ → Bool × X) (v : Table X → ι ⊕ κ → ℝ) :
    ∑ τ, sqLen (classicalQuery x v τ) ≤ ∑ τ, sqLen (v τ) := by
  have each (i : κ) (y : X) : ∑ τ, classicalQuery x v τ (.inr (i, y)) ^ 2 ≤ (∑ τ, v τ (.inr i) ^ 2) / card X := by
    simp only [classicalQuery, ite_pow, zero_pow two_ne_zero, ← sum_filter, div_pow, ← sum_div,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    gcongr ?_ / _
    exact sum_comp_le _ ((erase_injOn' (entry (x i) y)).mono fun _ hτ => (mem_filter.1 hτ).2.2) (v · (.inr i) ^ 2)
      fun _ => sq_nonneg _
  simp only [sqLen, Fintype.sum_sum_type, sum_add_distrib, Fintype.sum_prod_type]
  refine add_le_add le_rfl (le_of_eq_of_le sum_comm (le_of_le_of_eq (sum_le_sum fun i _ => ?_) sum_comm))
  rw [sum_comm]
  refine (sum_le_sum fun y _ => each i y).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

variable {ψ : Table X → (ρ → Perm X) → ι → ℝ}

theorem sum_sqLen_le_one (h : ComputableQ1 t ψ) (P : ρ → Perm X) : ∑ τ, sqLen (ψ τ P) ≤ 1 := by
  induction h with
  | start t v hv => simpa [apply_ite sqLen] using hv
  | map M hM _ ih => exact (sum_le_sum fun τ _ => hM τ _).trans ih
  | query x φ hφ _ ih => exact (sum_le_sum fun τ _ => sqLen_mul_le (fun i => hφ i _) _).trans ih
  | classical x _ ih => exact (sum_sqLen_classicalQuery_le x _).trans ih

omit [AddCommGroup X] in
/-- A transcript has at most one entry for each query. -/
theorem eq_zero_of_long (h : ComputableQ1 t ψ) (P : ρ → Perm X) (τ : Table X) (long : ¬(IsMatching τ ∧ #τ ≤ t)) :
    ψ τ P = 0 := by
  induction h generalizing τ with
  | start t v hv => exact ite_eq_right fun empty => long (by simp [empty, IsMatching])
  | map M hM _ ih => simp only [ih τ long, mulVec_zero]
  | query x φ hφ _ ih => funext i; simp [query, ih τ fun h => long ⟨h.1, by omega⟩]
  | classical x _ ih =>
    funext i
    obtain i | ⟨i, y⟩ := i
    · exact congrFun (ih τ fun h => long ⟨h.1, by omega⟩) _
    · refine ite_eq_right_iff.2 fun ⟨matching, mem⟩ => ?_
      have := card_erase_add_one mem
      simp [ih (τ.erase (entry (x i) y)) fun h => long ⟨matching, by omega⟩]

/-- Each transcript is consistent with a uniform permutation with probability at least N^(−|τ|). -/
theorem sum_sqLen_le_ideal {v : Table X → ι → ℝ} (short : ∀ τ, ¬(IsMatching τ ∧ #τ ≤ q) → v τ = 0) :
    ∑ τ, sqLen (v τ) ≤ 𝔼 E : Perm X, sqLenGiven E v := by
  unfold sqLenGiven
  rw [expect_sum_comm]
  refine sum_le_sum fun τ _ => ?_
  by_cases matching : IsMatching τ
  swap
  · simp [short τ fun h => matching h.1]
  have inputs : Set.InjOn Prod.fst (τ : Set (X × X)) :=
    fun e he e' he' same => Prod.ext same ((matching e he e' he').1 same)
  have outputs : Set.InjOn Prod.snd (τ : Set (X × X)) :=
    fun e he e' he' same => inputs he he' ((matching e he e' he').2 same)
  have prob : ((unif (Perm X)).pr fun E => Extends E⁻¹ τ) = 1 / (card X).descFactorial #τ := by
    rw [← pr_perm_forall_mem_eq τ outputs inputs]
    exact Law.pr_congr _ fun E => forall₂_congr fun _ _ => E.symm_apply_eq.trans eq_comm
  have pos : 0 < (card X).descFactorial #τ := Nat.descFactorial_pos.2 (card_le_card_of_injOn _ (by simp) inputs)
  simp only [← ind_mul]
  rw [← expect_mul, expect_ind, prob, ← mul_assoc]
  refine le_mul_of_one_le_left (sqLen_nonneg _) ?_
  rw [one_div, le_inv_mul_iff₀ (Nat.cast_pos.2 pos), mul_one]
  exact_mod_cast Nat.descFactorial_le_pow _ _

omit [AddCommGroup X] in
/-- There are many ways to give partners to the elements of a small set. -/
theorem le_card_pairings {A : Finset X} (small : #A ≤ q) :
    (card X - 2 * q) ^ #A ≤ #{μ ∈ pairings X | μ.image Prod.fst = A} := by
  let graph (f : A ↪ ↥Aᶜ) : Finset (X × X) := univ.image fun a : A => (a.1, (f a).1)
  have outside (f : A ↪ ↥Aᶜ) (a b : A) : a.1 ≠ (f b).1 := fun h => mem_compl.1 (f b).2 (h ▸ a.2)
  calc _ ≤ (card X - #A + 1 - #A) ^ #A := Nat.pow_le_pow_left (by omega) _
    _ ≤ (card X - #A).descFactorial #A := Nat.pow_sub_le_descFactorial _ _
    _ = #(univ : Finset (A ↪ ↥Aᶜ)) := by
      rw [card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe, card_compl]
    _ ≤ _ := card_le_card_of_injOn graph (fun f _ => mem_filter.2 ⟨mem_pairings.2 ⟨?_, ?_⟩, ?_⟩) fun f _ f' _ same => ?_
  · exact forall_mem_image.2 fun a _ => outside f a a
  · refine forall_mem_image.2 fun a _ => forall_mem_image.2 fun b _ u ha hb => ?_
    obtain rfl : a = b := by
      rcases mem_members.1 ha with ha | ha <;> rcases mem_members.1 hb with hb | hb
      exacts [Subtype.ext (ha.symm.trans hb), (outside f a b (ha.symm.trans hb)).elim,
        (outside f b a (hb.symm.trans ha)).elim, f.injective (Subtype.ext (ha.symm.trans hb))]
    rfl
  · ext a
    simp only [graph, image_image, mem_image, mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨b, h⟩ => h ▸ b.2, fun h => ⟨⟨a, h⟩, rfl⟩⟩
  · refine Function.Embedding.ext fun a => ?_
    obtain ⟨b, -, h⟩ := mem_image.1 (show (a.1, (f a).1) ∈ graph f' from same ▸ mem_image_of_mem _ (mem_univ a))
    obtain rfl : b = a := Subtype.ext (congrArg Prod.fst h)
    exact Subtype.ext (congrArg Prod.snd h).symm

/-- Each transcript of the true cipher comes from almost N^|τ| sets of pairs. -/
theorem real_le_sum_sqLen (k : ℕ → X) (H : Layers r X) (small : 2 * q ≤ card X) {v : Table X → ι → ℝ}
    (short : ∀ τ, ¬(IsMatching τ ∧ #τ ≤ q) → v τ = 0) :
    (1 - 2 * q ^ 2 / card X) * sqLenGiven (Equiv.addRight (k r) * endToEnd H) v ≤
      ∑ μ ∈ pairings X, sqLen (v (realTranscript k μ H)) := by
  have hN : (0 : ℝ) < card X := Nat.cast_pos.2 Fintype.card_pos
  rw [← sum_fiberwise' (pairings X) (realTranscript k · H) fun τ => sqLen (v τ), sqLenGiven, mul_sum]
  refine sum_le_sum fun τ _ => ?_
  by_cases few : #τ ≤ q
  swap
  · simp [short τ fun h => few h.2]
  split_ifs with consistent
  swap
  · rw [mul_zero]; exact sum_nonneg fun _ _ => sqLen_nonneg _
  have on_path (d) (hd : d ∈ τ) : ends k H ((H 0).symm d.2, (H 0).symm d.2) = d :=
    Prod.ext ((Equiv.symm_apply_eq _).1 (consistent d hd)).symm ((H 0).apply_symm_apply _)
  let A := τ.image fun d => (H 0).symm d.2
  have size : #A = #τ := card_image_of_injOn fun d hd d' hd' same =>
    (on_path d hd).symm.trans ((congrArg (fun a => ends k H (a, a)) same).trans (on_path d' hd'))
  have count : (card X - 2 * q) ^ #τ ≤ #{μ ∈ pairings X | realTranscript k μ H = τ} := by
    refine (size ▸ le_card_pairings (A := A) (size.trans_le few)).trans (card_le_card fun μ hμ => ?_)
    refine mem_filter.2 ⟨(mem_filter.1 hμ).1, ?_⟩
    calc _ = (μ.image Prod.fst).image fun a => ends k H (a, a) := by rw [image_image]; rfl
      _ = τ := by rw [(mem_filter.1 hμ).2, image_image]; exact (image_congr (g := id) on_path).trans image_id
  rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (Nat.cast_le.2 count)) (sqLen_nonneg _)
  have ratio : (2 * q / card X : ℝ) ≤ 1 := (div_le_one hN).2 (by exact_mod_cast small)
  have bernoulli := one_add_mul_le_pow (a := -(2 * q / card X : ℝ)) (by linarith) #τ
  have : (#τ : ℝ) * (2 * q / card X) ≤ q * (2 * q / card X) := by gcongr
  calc _ ≤ (1 + -(2 * q / card X : ℝ)) ^ #τ * card X ^ #τ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [show (2 * q ^ 2 / card X : ℝ) = q * (2 * q / card X) by ring]
        linarith
    _ = _ := by rw [← mul_pow]; push_cast [small]; congr 1; field_simp; ring

end QuantumEvenMansour.Cycle
