import RandomShortening.Tower.Definitions
import RandomShortening.Round.Few

/-!
# A set of maps is spread or has few kernels

Keep removing large classes of maps that agree modulo some subspace. Either this stops, and what is left is spread, or it
uses up all the maps in few steps.
-/

noncomputable section

namespace RandomShortening

open Finset Module Submodule

/-- Greedy covering. If some allowed set covers more than its cost of every nonempty part of `Ψ`, then all of `Ψ` can be
covered at a logarithmic cost. -/
theorem exists_cheap_cover {α ι : Type} (allowed : Set ι) (cost : ι → ℝ) (nonneg : ∀ i, 0 ≤ cost i) (covers : ι → α → Prop)
    (Ψ : Finset α) (step : ∀ Ψ' ⊆ Ψ, Ψ'.Nonempty → ∃ i ∈ allowed, ∃ C ⊆ Ψ', (∀ x ∈ C, covers i x) ∧ cost i * #Ψ' < #C) :
    ∃ I : Finset ι, ↑I ⊆ allowed ∧ (∀ x ∈ Ψ, ∃ i ∈ I, covers i x) ∧ ∑ i ∈ I, cost i ≤ 2 * Real.log (#Ψ + 1) := by
  classical
  induction Ψ using Finset.strongInduction with | H Ψ ih => ?_
  rcases Ψ.eq_empty_or_nonempty with rfl | nonempty
  · exact ⟨∅, by simp⟩
  obtain ⟨i, hi, C, hC, covered, gain⟩ := step Ψ (Subset.refl _) nonempty
  have C_pos : (0 : ℝ) < #C := (mul_nonneg (nonneg i) (Nat.cast_nonneg _)).trans_lt gain
  obtain ⟨I, hI, rest, total⟩ := ih (Ψ \ C) (sdiff_ssubset hC (card_pos.1 (Nat.cast_pos.1 C_pos)))
    fun Ψ' h => step Ψ' (h.trans sdiff_subset)
  refine ⟨insert i I, by simp [Set.insert_subset_iff, hi, hI], fun x hx => ?_, ?_⟩
  · by_cases h : x ∈ C
    · exact ⟨i, mem_insert_self _ _, covered x h⟩
    · exact (rest x (mem_sdiff.2 ⟨hx, h⟩)).imp fun j hj => ⟨mem_insert_of_mem hj.1, hj.2⟩
  have added : ∑ j ∈ insert i I, cost j ≤ cost i + ∑ j ∈ I, cost j := by
    by_cases h : i ∈ I <;> simp [h, nonneg]
  have sizes : (#(Ψ \ C) : ℝ) + #C = #Ψ := by exact_mod_cast card_sdiff_add_card_eq_card hC
  have one_le : (1 : ℝ) ≤ #Ψ := by exact_mod_cast nonempty.card_pos
  have pos : (0 : ℝ) < #(Ψ \ C) + 1 := Nat.cast_add_one_pos _
  have pos' : (0 : ℝ) < #Ψ + 1 := Nat.cast_add_one_pos _
  have log := Real.log_le_sub_one_of_pos (div_pos pos pos')
  rw [Real.log_div pos.ne' pos'.ne'] at log
  have : (#(Ψ \ C) + 1) / (#Ψ + 1) ≤ 1 - cost i / 2 := by
    rw [div_le_iff₀ pos']
    linarith [mul_le_mul_of_nonneg_left one_le (nonneg i)]
  linarith

variable {F : Type} [Field F] {K ω : ℕ}

/-- The kernel of `ψ` lies in one of the subspaces of `S`. -/
def Caught (S : Set (Submodule F (Fin K → F))) (ψ : Map F K ω) : Prop := ∃ Φ ∈ S, LinearMap.ker ψ ≤ Φ

variable [Finite F] (p : Params F)

theorem log_card_maps_le (Ψ : Finset (Map F K ω)) (hω : ω ≤ K) (large : p.D ≤ K) :
    2 * Real.log (#Ψ + 1) ≤ (2 : ℝ) ^ (4 * K) := by
  have sizes := p.sizes
  have card : #Ψ ≤ 2 ^ (K * K * K) :=
    calc #Ψ ≤ Nat.card (Map F K ω) := by simpa using Set.ncard_le_card (Ψ : Set (Map F K ω))
      _ = Nat.card F ^ (K * ω) := by rw [natCard_eq_pow_finrank (K := F), finrank_linearMap]; simp
      _ ≤ (2 ^ p.a) ^ (K * ω) := Nat.pow_le_pow_left p.card_le _
      _ ≤ _ := by rw [← pow_mul, ← mul_assoc]; gcongr <;> omega
  have log : Real.log (#Ψ + 1) ≤ (K * K * K + 1 : ℕ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (Nat.cast_add_one_pos _) (by have := (K * K * K).one_le_two_pow; norm_cast; omega)
  have cube : 2 * (K * K * K + 1) ≤ 2 ^ (4 * K) :=
    have lt := K.lt_two_pow_self
    (Nat.mul_le_mul (by omega : 2 ≤ 2 ^ K) (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' lt lt) lt)).trans_eq (by ring)
  calc 2 * Real.log (#Ψ + 1) ≤ 2 * (K * K * K + 1 : ℕ) := mul_le_mul_of_nonneg_left (log.trans
        (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_le_sub_one_of_pos two_pos]))) zero_le_two
    _ ≤ _ := by exact_mod_cast cube

/-- **Spread or covered.** If no part of `Ψ` is spread, then the kernel of each map lies either in one of about `2 ^ (h K)`
subspaces that are hardly larger, or in one of about `2 ^ (s K)` subspaces that keep `1/40` of its codimension. -/
theorem covered_of_not_spread {h s : ℝ} (hω : ω ≤ K) (large : p.D ≤ K) (Ψ : Set (Map F K ω))
    (onto : ∀ ψ ∈ Ψ, Function.Surjective ψ) (none : ∀ Ψ' : Finset (Map F K ω), ↑Ψ' ⊆ Ψ → ¬Spread p h s Ψ') :
    ∃ tight loose, Few ((h + 4) * K) tight ∧ Few ((s + 4) * K) loose ∧ (∀ Φ ∈ tight, ω ≤ codim Φ + ω / p.D ^ 4) ∧
      (∀ H ∈ loose, ω ≤ 40 * codim H) ∧ ∀ ψ ∈ Ψ, Caught tight ψ ∨ Caught loose ψ := by
  classical
  obtain ⟨Ψ, rfl⟩ := Ψ.toFinite.exists_finset_coe
  -- A subspace comes with its rate, `h` or `s`.
  let cost (i : Submodule F (Fin K → F) × ℝ) : ℝ := (2 ^ (i.2 * K))⁻¹
  have nonneg (i) : 0 ≤ cost i := by positivity
  obtain ⟨I, allowed, covered, total⟩ := exists_cheap_cover
      {i | i.2 = h ∧ ω ≤ codim i.1 + ω / p.D ^ 4 ∨ i.2 = s ∧ ω ≤ 40 * codim i.1} cost nonneg
      (fun i ψ => LinearMap.ker ψ ≤ i.1) Ψ fun Ψ' sub nonempty => by
    by_contra small
    have bound (rate : ℝ) (ψ₀ U) (hU : rate = h ∧ ω ≤ codim U + ω / p.D ^ 4 ∨ rate = s ∧ ω ≤ 40 * codim U) :
        #(agreeing Ψ' ψ₀ U) * (2 : ℝ) ^ (rate * K) ≤ #Ψ' := by
      rcases (agreeing Ψ' ψ₀ U).eq_empty_or_nonempty with empty | ⟨ψ₁, h₁⟩
      · simp [empty]
      have mem {ψ} : ψ ∈ agreeing Ψ' ψ₀ U → ψ ∈ Ψ' ∧ ∀ x, ψ x - ψ₀ x ∈ U := by simp [agreeing]
      refine not_lt.1 fun big => small ⟨(U.comap ψ₁, rate), ?_, agreeing Ψ' ψ₀ U, fun _ hψ => (mem hψ).1, ?_, ?_⟩
      · rwa [← codim_comap (onto ψ₁ (sub (mem h₁).1))] at hU
      · intro ψ hψ x (hx : ψ x = 0)
        simpa [hx] using sub_mem ((mem h₁).2 x) ((mem hψ).2 x)
      · exact (inv_mul_lt_iff₀ (by positivity)).2 (by rwa [mul_comm])
    refine none Ψ' (coe_subset.2 sub) ⟨nonempty, fun ψ₀ U hU => bound h ψ₀ U (.inl ⟨rfl, ?_⟩),
      fun ψ₀ U hU => bound s ψ₀ U (.inr ⟨rfl, hU⟩)⟩
    have := (Nat.le_div_iff_mul_le (Nat.pow_pos p.D_pos)).2 hU
    have := (finrank_add_codim U).trans (finrank_fin_fun F)
    omega
  have few (rate : ℝ) : Few ((rate + 4) * K) (Prod.fst '' {i | i ∈ I.filter (·.2 = rate)}) := by
    refine (Few.of_card (s := I.filter (·.2 = rate)) ?_).image _
    have := ((sum_le_sum_of_subset_of_nonneg (filter_subset (·.2 = rate) I) fun i _ _ => nonneg i).trans total).trans
      (log_card_maps_le p Ψ hω large)
    rw [sum_congr rfl (g := fun _ => (2 ^ (rate * K))⁻¹) fun i hi => by rw [← (mem_filter.1 hi).2], sum_const,
      nsmul_eq_mul, mul_inv_le_iff₀ (by positivity), ← Real.rpow_natCast, ← Real.rpow_add two_pos] at this
    exact this.trans_eq (by push_cast; congr 1; ring)
  refine ⟨_, _, (few h).subset (Set.sep_subset _ fun Φ => ω ≤ codim Φ + ω / p.D ^ 4),
    (few s).subset (Set.sep_subset _ fun H => ω ≤ 40 * codim H), fun _ => And.right, fun _ => And.right, fun ψ hψ => ?_⟩
  obtain ⟨i, hi, inside⟩ := covered ψ hψ
  exact (allowed hi).imp (fun h => ⟨i.1, ⟨⟨i, mem_filter.2 ⟨hi, h.1⟩, rfl⟩, h.2⟩, inside⟩)
    fun h => ⟨i.1, ⟨⟨i, mem_filter.2 ⟨hi, h.1⟩, rfl⟩, h.2⟩, inside⟩

end RandomShortening
