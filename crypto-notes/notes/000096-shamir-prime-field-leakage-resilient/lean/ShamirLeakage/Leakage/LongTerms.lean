import ShamirLeakage.Expansion
import ShamirLeakage.Relations.Large
import ShamirLeakage.Relations.SmallModulus
import ShamirLeakage.Leakage.Fading

/-!
# The main term, and a few terms of long relations

The trivial relation gives the main term of the expansion. Any other large relation has a modulus of degree `o(k)`, and
so involves `k - o(k)` parties.
-/

noncomputable section

namespace ShamirLeakage.Resilience

open Finset Real

variable {p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)} {d k : ℕ}

/-- The parties that a relation involves. -/
def involved (R : Relation I d k) : Finset (ZMod p) := {z ∈ I | R.modulus.eval z ≠ 0 ∧ R.poly z ≠ 0}

/-- A relation with a small modulus involves nearly `k` parties, unless it is trivial. -/
theorem lt_card_involved {R : Relation I d k} {ν : ℕ} (admissible : R.IsAdmissible ν)
    (nontrivial : ¬R.Equivalent (.trivial I d k)) : k < #(involved R) + 2 * ν := by
  refine lt_of_not_ge fun short => nontrivial (Relation.equivalent_iff.2 fun z hz hq _ => Polynomial.ext fun j => ?_)
  rw [Relation.trivial_poly, Polynomial.coeff_zero]
  obtain _ | j := j
  · exact (R.isPhase z).2
  have := admissible.modulus_le
  exact (admissible.orthogonal (j + 1)).eq_zero_of_light (T := involved R)
    (fun y hy hq ne => mem_filter.2 ⟨hy, hq, fun zero => ne (by simp [zero])⟩) (by rw [add_mul]; omega) hz hq

/-- **Relations are long.** Any large relation but the trivial one is equivalent to one that involves `(1 - γ) k`
parties. -/
theorem large_relations_are_long : ForLargeK fun d K k => ∀ C γ : ℝ, 1 ≤ C → 0 < γ → γ ≤ 1 → C / γ ≤ K →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (I : Finset (ZMod p)) (R : Relation I d k) (ψ : ZMod p → ZMod p → ℂ),
      (∀ z x, ‖ψ z x‖ ≤ 1) → R.IsLarge C ψ → ¬R.Equivalent (.trivial I d k) →
        ∃ R', R.Equivalent R' ∧ (1 - γ) * k ≤ #(involved R') := by
  for_large_k [ForLargeK.le fun d K => 2 ^ (16 * 8 ^ d * (404 * K))]
  intro d K k large C γ hC hγ hγ' hK p _ hp I R ψ hψ big nontrivial
  set G := ⌈100 / γ⌉₊
  have hG : 100 ≤ G * γ := (div_le_iff₀ hγ).1 (Nat.le_ceil _)
  have size : (⌈C⌉₊ + 1 + 1) * G ≤ 404 * K := by
    have := one_le_one_div hγ hγ'
    have upper : (G : ℝ) ≤ 100 / γ + 1 / γ := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 100 / γ)]
    refine (Nat.cast_le (α := ℝ)).1 ?_
    push_cast
    calc _ ≤ 4 * C * (100 / γ + 1 / γ) :=
          mul_le_mul (by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ C)]) upper G.cast_nonneg (by linarith)
      _ = 404 * (C / γ) := by ring
      _ ≤ _ := by gcongr
  -- The modulus can have degree at most `k / G`.
  obtain ⟨_, -, small⟩ := exists_small_moduli (p := p) (d := d) (C := ⌈C⌉₊ + 1) (G := G)
    (by exact_mod_cast hG.trans (mul_le_of_le_one_right G.cast_nonneg hγ'))
    (le_trans (Nat.pow_le_pow_right two_pos (by rw [mul_assoc _ _ G]; exact Nat.mul_le_mul_left _ size)) large) hp
  obtain ⟨R', same, -, admissible⟩ := small I R ψ hψ ((half_pow_le_rpow (Nat.le_ceil C) k).trans big)
  have length : (k : ℝ) < #(involved R') + 2 * (k / G : ℕ) := by
    exact_mod_cast lt_card_involved admissible fun main => nontrivial (same.trans main)
  have slack : ((k / G : ℕ) : ℝ) * G ≤ k := by exact_mod_cast Nat.div_mul_le_self k G
  exact ⟨R', same, by nlinarith only [length, slack, hG, hγ, (k / G).cast_nonneg (α := ℝ)]⟩

/-- The expansion with its main term set apart, for all the allowed tuples of functions at once. -/
theorem exists_nontrivial_terms {C : ℝ} (holds : ExpansionHolds d C k) (conf : IsConfiguration I d k) (large : 512 ≤ k)
    {allowed : (ZMod p → ZMod p → ℂ) → Prop} (bounded : ∀ ψ, allowed ψ → ∀ z x, ‖ψ z x‖ ≤ 1)
    {𝓡 : Finset (Relation I d k)} (count : #𝓡 ≤ few k) (lists : ∀ ψ, allowed ψ → ListsLarge 𝓡 C ψ) :
    ∃ 𝓢 ⊆ 𝓡, (∀ R ∈ 𝓢, ¬R.Equivalent (.trivial I d k) ∧ ∃ ψ, allowed ψ ∧ R.IsLarge C ψ) ∧ ∀ ψ, allowed ψ →
      ‖productMean I k ψ - ∏ z ∈ I, 𝔼 x ∼ unif (ZMod p), ψ z x‖ ≤ 2 ^ (-(C * k)) + ∑ R ∈ 𝓢, ‖R.term ψ‖ := by
  classical
  set 𝓢 := {R ∈ 𝓡 | ¬R.Equivalent (.trivial I d k) ∧ ∃ ψ, allowed ψ ∧ R.IsLarge C ψ}
  have sub : 𝓢 ⊆ 𝓡 := filter_subset _ _
  have nontrivial {R} (hR : R ∈ 𝓢) : ¬R.Equivalent (.trivial I d k) := (mem_filter.1 hR).2.1
  refine ⟨𝓢, sub, fun R hR => (mem_filter.1 hR).2, fun ψ hψ => ?_⟩
  have count' : #(insert (.trivial I d k) 𝓢) ≤ (2 : ℝ) ^ (k / 2 : ℝ) :=
    calc (#(insert (.trivial I d k) 𝓢) : ℝ) ≤ #𝓡 + 1 := by
          exact_mod_cast (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_card sub))
      _ ≤ few k ^ 2 := by linarith [few_add_one_le (k := k) (by omega)]
      _ ≤ _ := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <| by
        rw [← pow_mul, sq, ← rpow_add two_pos, add_halves, rpow_natCast]
        exact few_pow_le large
  have lists' : ListsLarge (insert (.trivial I d k) 𝓢) C ψ := by
    refine ⟨fun R hR R' hR' same => ?_, fun R big => ?_⟩
    · obtain rfl | hR := mem_insert.1 hR <;> obtain rfl | hR' := mem_insert.1 hR'
      exacts [rfl, (nontrivial hR' same.symm).elim, (nontrivial hR same).elim,
        (lists ψ hψ).distinct R (sub hR) R' (sub hR') same]
    · obtain ⟨R', hR', same⟩ := (lists ψ hψ).complete R big
      by_cases main : R'.Equivalent (.trivial I d k)
      · exact ⟨_, mem_insert_self _ _, same.trans main⟩
      · exact ⟨R', mem_insert_of_mem (mem_filter.2 ⟨hR', main, ψ, hψ, by rwa [Relation.IsLarge, ← same.term_eq]⟩), same⟩
  have error := holds p I conf ψ (bounded ψ hψ) _ count' lists'
  rw [sum_insert fun mem => nontrivial mem (.refl _), Relation.term_trivial, ← sub_sub] at error
  linarith [(norm_sub_norm_le _ _).trans error, norm_sum_le 𝓢 fun R => R.term ψ]

/-- Up to `2 ^ (-C k)`, the average differs from its main term by the terms of few relations, each of which involves at
least `(1 - γ) k` parties. The same relations serve for all choices of functions from the lists `Ψ`. -/
theorem exists_long_terms : ForLargeK fun d K k => 1 ≤ d → ∀ C γ : ℝ, 1 ≤ C → 0 < γ → γ ≤ 1 → C / γ ≤ K →
    ∀ (p : ℕ) [Fact p.Prime] (I : Finset (ZMod p)), IsConfiguration I d k →
    ∀ Ψ : ZMod p → Finset (ZMod p → ℂ), (∀ z, #(Ψ z) ≤ (2 : ℝ) ^ C) → (∀ z, ∀ φ ∈ Ψ z, ∀ x, ‖φ x‖ ≤ 1) →
    ∃ (r : ℕ) (R : Fin r → Relation I d k), r ≤ few k ∧ (∀ j, (1 - γ) * k ≤ #(involved (R j))) ∧
      ∀ ψ : ZMod p → ZMod p → ℂ, (∀ z, ψ z ∈ Ψ z) →
        ‖productMean I k ψ - ∏ z ∈ I, 𝔼 x ∼ unif (ZMod p), ψ z x‖ ≤ 2 ^ (-(C * k)) + ∑ j, ‖(R j).term ψ‖ := by
  obtain ⟨a, expand⟩ := expansion
  obtain ⟨a', list⟩ := few_large_relations
  for_large_k [forLargeK_log a, forLargeK_log a', ForLargeK.le fun _ _ => 512, large_relations_are_long]
  rintro d K k ⟨large, large', large₀, lengthen⟩ hd C γ hC hγ hγ' hK p _ I conf Ψ short bounded
  have le : C ≤ K := (le_div_self (by linarith) hγ hγ').trans hK
  -- The large relations are few.
  obtain ⟨𝓡, count, lists⟩ := list d k C hd hC (large' C le) p I conf Ψ short bounded
  -- By the expansion, there is nothing else.
  obtain ⟨𝓢, sub, nontrivial, error⟩ := exists_nontrivial_terms (expand d k C hC (large C le)) conf large₀
    (allowed := fun ψ => ∀ z, ψ z ∈ Ψ z) (fun ψ hψ z => bounded z _ (hψ z)) count lists
  -- They are long.
  have long (R : 𝓢) : ∃ R', R.val.Equivalent R' ∧ (1 - γ) * k ≤ #(involved R') := by
    obtain ⟨other, ψ, hψ, big⟩ := nontrivial R R.2
    exact lengthen C γ hC hγ hγ' hK p conf.lt_prime I R ψ (fun z => bounded z _ (hψ z)) big other
  choose R same length using long
  refine ⟨#𝓢, fun j => R (𝓢.equivFin.symm j), le_trans (Nat.cast_le.2 (card_le_card sub)) count, fun j => length _,
    fun ψ hψ => (error ψ hψ).trans_eq ?_⟩
  rw [← sum_coe_sort 𝓢, ← 𝓢.equivFin.symm.sum_comp]
  simp only [(same _).term_eq]

end ShamirLeakage.Resilience
