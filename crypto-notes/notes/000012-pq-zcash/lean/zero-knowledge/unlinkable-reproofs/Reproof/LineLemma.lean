import Reproof.Indicators
import Reproof.FiveMoveInstance
open Finset Classical
noncomputable section
namespace Reproofs
open Law
attribute [local irreducible] Law.E Law.bind Law.map Law.pi Law.unif Law.ret
variable {F ι : Type} [Field F] {Code : Submodule F (ι → F)} {Δ : ℕ}

theorem line [Finite ι] (hd : DistAbove Code (3 * Δ)) {D : ℕ} (hD : D ≤ Δ) (y₀ y₁ : ι → F) (A : Finset F)
    (hA : D + 2 ≤ A.card) (h : ∀ a ∈ A, Close Code D (y₀ + a • y₁)) :
    ∃ B : Finset ι, B.card ≤ D ∧ Agree Code B y₀ ∧ Agree Code B y₁ := by
  have := Fintype.ofFinite ι
  obtain ⟨a₁, h₁, a₂, h₂, hne⟩ := one_lt_card.mp (show 1 < A.card by omega)
  obtain ⟨B₁, k₁, c₁, m₁, g₁⟩ := h a₁ h₁
  obtain ⟨B₂, k₂, c₂, m₂, g₂⟩ := h a₂ h₂
  have hne : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨d₁, n₁, f₁⟩ : Agree Code (B₁ ∪ B₂) y₁ :=
    ⟨(a₁ - a₂)⁻¹ • (c₁ - c₂), Code.smul_mem _ (Code.sub_mem m₁ m₂), fun i hi => by
      simp only [Pi.smul_apply, Pi.sub_apply, ← g₁ i (by grind), ← g₂ i (by grind), Pi.add_apply,
        smul_eq_mul]
      field_simp; ring⟩
  obtain ⟨d₀, n₀, f₀⟩ : Agree Code (B₁ ∪ B₂) y₀ :=
    ⟨c₁ - a₁ • d₁, Code.sub_mem m₁ (Code.smul_mem _ n₁), fun i hi => by
      simp [← g₁ i (by grind), f₁ i hi]⟩
  let B := univ.filter fun i => ¬ (y₀ i = d₀ i ∧ y₁ i = d₁ i)
  refine ⟨B, ?_, ⟨d₀, n₀, fun i hi => by grind⟩, ⟨d₁, n₁, fun i hi => by grind⟩⟩
  let Z : F → Finset ι := fun a => B.filter fun i => y₀ i - d₀ i + a * (y₁ i - d₁ i) = 0
  have z1 : ∀ a ∈ A, B.card - D ≤ (Z a).card := by
    intro a ha
    obtain ⟨Ba, ka, ca, ma, ga⟩ := h a ha
    have e := hd (ca - d₀ - a • d₁) (Code.sub_mem (Code.sub_mem ma n₀) (Code.smul_mem _ n₁))
      (B₁ ∪ B₂ ∪ Ba) (by have := card_union_le (B₁ ∪ B₂) Ba; have := card_union_le B₁ B₂; omega)
      fun i hi => by simp [← ga i (by grind), f₀ i (by grind), f₁ i (by grind)]
    have s : B \ Ba ⊆ Z a := fun i hi => mem_filter.mpr ⟨(mem_sdiff.mp hi).1, by
      have a1 := ga i (mem_sdiff.mp hi).2
      have a2 := congrFun e i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at a1 a2
      linear_combination a1 + a2⟩
    have := card_le_card s; have := le_card_sdiff Ba B; omega
  have z2 : ∑ a ∈ A, (Z a).card ≤ B.card := by
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.mpr fun a _ => filter_subset _ _)
    · intro a _ a' _ haa
      refine disjoint_filter.mpr fun i hi p q => (mem_filter.mp hi).2 ?_
      have : y₁ i - d₁ i = 0 := (mul_eq_zero.mp (show (a - a') * (y₁ i - d₁ i) = 0 by
        linear_combination p - q)).resolve_left (sub_ne_zero.mpr haa)
      exact ⟨by rw [this] at p; linear_combination p, by linear_combination this⟩
  have z3 := (card_nsmul_le_sum A _ _ z1).trans z2
  by_contra hc
  obtain ⟨k, hk⟩ : ∃ k, B.card = D + (k + 1) := ⟨B.card - D - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel_left, smul_eq_mul] at z3
  nlinarith [Nat.mul_le_mul_right (k + 1) hA]

theorem correlated_agreement {κ : Type} [Fintype κ] [Finite ι] [Finite F] (hd : DistAbove Code (3 * Δ))
    (hF : Δ + 2 ≤ Nat.card F) (u₀ : ι → F) (u : κ → ι → F)
    (h : (Δ + 1 : ℝ) / (Nat.card F - 1) < (unif (κ → F)).Pr fun α => Close Code Δ (u₀ + ∑ k, α k • u k)) :
    ∃ B : Finset ι, B.card ≤ Δ ∧ Agree Code B u₀ ∧ ∀ k, Agree Code B (u k) := by
  have := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at h hF
  have ln : ∀ (α δ : κ → F) (t : F), u₀ + ∑ k, (α + t • δ) k • u k
      = (u₀ + ∑ k, α k • u k) + t • ∑ k, δ k • u k := fun α δ t => by
    simp only [Pi.add_apply, Pi.smul_apply, add_smul, sum_add_distrib, smul_sum, smul_assoc, add_assoc]
  have all : ∀ α : κ → F, Close Code Δ (u₀ + ∑ k, α k • u k) := by
    intro α
    by_contra hn
    have c2 : (Δ + 2 : ℝ) ≤ Fintype.card F := by exact_mod_cast hF
    rw [div_lt_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) Δ])] at h
    refine absurd h (not_lt.mpr ?_)
    have e : ∀ t ∈ univ.erase (0 : F), ((unif (κ → F)).Pr fun α => Close Code Δ (u₀ + ∑ k, α k • u k))
        = (unif (κ → F)).E fun δ => ind (Close Code Δ (u₀ + ∑ k, (α + t • δ) k • u k)) := fun t ht =>
      (E_unif_inj (g := fun δ => α + t • δ) (fun a b e => smul_right_injective _ (ne_of_mem_erase ht)
        (add_left_cancel e)) fun α => ind (Close Code Δ (u₀ + ∑ k, α k • u k))).symm
    have s := sum_congr rfl e
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_one, mul_comm] at s
    rw [s, ← E_sum]
    refine E_le _ fun δ => le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ =>
      le_trans (by simp [ind]) (ind_mono False.elim)) ?_
    rw [sum_ind, ← Nat.cast_succ, Nat.cast_le]
    by_contra hc
    obtain ⟨B, a, b, -⟩ := line hd le_rfl _ _ _ (not_le.mp hc) fun t ht => ln α δ t ▸ (mem_filter.mp ht).2
    exact hn ⟨B, a, b⟩
  have ex : ∀ α : κ → F, ∃ D, Close Code D (u₀ + ∑ k, α k • u k) := fun α => ⟨Δ, all α⟩
  obtain ⟨α, hα⟩ := Finite.exists_max fun α => Nat.find (ex α)
  have hD : Nat.find (ex α) ≤ Δ := Nat.find_min' _ (all α)
  obtain ⟨B, kB, c, mc, gc⟩ := Nat.find_spec (ex α)
  have ag : ∀ k, Agree Code B (u k) := by
    intro k
    obtain ⟨B', k', ⟨c', m', g'⟩, d, md, gd⟩ := line hd hD (u₀ + ∑ k, α k • u k) (u k) univ
      (by rw [card_univ]; omega) fun t _ => by
        obtain ⟨B, a, b⟩ := Nat.find_spec (ex (α + t • Pi.single k 1))
        rw [ln] at b
        exact ⟨B, a.trans (hα _), by simpa [Pi.single_apply] using b⟩
    have e : c = c' := sub_eq_zero.mp (hd _ (Code.sub_mem mc m') (B ∪ B')
      (by have := card_union_le B B'; omega) fun i hi => by
        rw [Pi.sub_apply, ← gc i (by grind), ← g' i (by grind), sub_self])
    have m := Nat.find_min' (ex α) (m := (B ∩ B').card) ⟨B ∩ B', le_rfl, c, mc, fun i hi => by
      by_cases q : i ∈ B
      · rw [e]; exact g' i (by grind)
      · exact gc i q⟩
    have := eq_of_subset_of_card_le (inter_subset_right (s₁ := B) (s₂ := B')) (k'.trans m)
    exact ⟨d, md, fun i hi => gd i fun q => hi (mem_inter.mp (this ▸ q)).1⟩
  refine ⟨B, kB.trans hD, ?_, ag⟩
  choose d md gd using ag
  exact ⟨c - ∑ k, α k • d k, Code.sub_mem mc (Code.sum_mem fun k _ => Code.smul_mem _ (md k)),
    fun i hi => by simp [← gc i hi, gd _ i hi]⟩
end Reproofs
