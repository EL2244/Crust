import Vrf.Transparency.Statement.Move
/-! # Proof that labels must move -/
noncomputable section
namespace Vrf.Transparency
open Common Finset
open scoped Classical

theorem stay_count {U Y : Type} [Fintype U] (old L : U → Y) (N M : ℕ) (hM : M ≤ N) :
    #{x : Fin N → U | M ≤ staying old L x} ≤ N.choose M * (#{u | L u = old u} ^ M * Fintype.card U ^ (N - M)) := by
  let box (S : Finset (Fin N)) : Finset (Fin N → U) := Fintype.piFinset fun i => if i ∈ S then ({u | L u = old u} : Finset U) else univ
  have sub : ({x : Fin N → U | M ≤ staying old L x} : Finset _) ⊆ (powersetCard M univ).biUnion box := by
    intro x hx
    obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (mem_filter.1 hx).2
    refine mem_biUnion.2 ⟨S, mem_powersetCard.2 ⟨subset_univ _, hc⟩, Fintype.mem_piFinset.2 fun i => ?_⟩
    split
    · next h => simpa using hS h
    · exact mem_univ _
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ (#{u | L u = old u} ^ M * Fintype.card U ^ (N - M)) ?_).trans (by simp))
  intro S hS
  have hc := (mem_powersetCard.1 hS).2
  simp only [box, Fintype.card_piFinset, apply_ite card, prod_ite, prod_const, card_univ]
  have h1 : #{i | i ∈ S} = M := by simpa using hc
  have h2 : #{i | i ∉ S} = N - M := by
    have := card_compl S
    simp only [Fintype.card_fin, hc] at this
    rw [← this]; congr 1; ext; simp
  rw [h1, h2]

theorem choose_exp (N M : ℕ) (ε : ℝ) (h : 0 ≤ ε) : N.choose M * ε ^ M ≤ (Real.exp 1 * N * ε / M) ^ M := by
  rcases M.eq_zero_or_pos with rfl | hM
  · simp
  have h1 : (N.choose M : ℝ) ≤ (N : ℝ) ^ M / M.factorial := Nat.choose_le_pow_div M N
  have h2 := Real.pow_div_factorial_le_exp (M : ℝ) (by positivity) M
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [div_pow, mul_pow, mul_pow, ← Real.exp_nat_mul, mul_one, le_div_iff₀ (by positivity)]
  calc (N.choose M : ℝ) * ε ^ M * M ^ M ≤ N ^ M / M.factorial * ε ^ M * M ^ M := by gcongr
    _ = M ^ M / M.factorial * N ^ M * ε ^ M := by ring
    _ ≤ _ := by gcongr

theorem mustMove : MustMove := by
  intro U Y _ _ old keys κ N M ε hε hk hp
  refine ⟨?_, choose_exp N M ε hε⟩
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have e : stayChance old keys N M = (#{x : Fin N → U | ∃ L ∈ keys, M ≤ staying old L x} : ℝ) / (Fintype.card U : ℝ) ^ N := by
    rw [stayChance, PMF.toOuterMeasure_uniformOfFintype_apply]
    simp [Fintype.card_subtype]
  rw [e, div_le_iff₀ (by positivity)]
  by_cases hM : M ≤ N
  swap
  · have : ({x : Fin N → U | ∃ L ∈ keys, M ≤ staying old L x} : Finset _) = ∅ := by
      refine filter_eq_empty_iff.2 fun x _ ⟨L, _, h⟩ => hM (h.trans ?_)
      simpa [staying] using card_filter_le (univ : Finset (Fin N)) _
    rw [this]; simp only [card_empty, Nat.cast_zero]; positivity
  have sub : ({x : Fin N → U | ∃ L ∈ keys, M ≤ staying old L x} : Finset _) =
      keys.biUnion fun L => {x | M ≤ staying old L x} := by ext; simp
  have one : ∀ L ∈ keys, (#{x : Fin N → U | M ≤ staying old L x} : ℝ) ≤ N.choose M * ε ^ M * (Fintype.card U : ℝ) ^ N := by
    intro L hL
    have h := hp L hL
    unfold Private at h
    calc _ ≤ (N.choose M : ℝ) * ((#{u | L u = old u} : ℝ) ^ M * (Fintype.card U : ℝ) ^ (N - M)) := by
          exact_mod_cast stay_count old L N M hM
      _ ≤ N.choose M * ((ε * Fintype.card U) ^ M * (Fintype.card U : ℝ) ^ (N - M)) := by gcongr
      _ = _ := by rw [mul_pow, mul_assoc (ε ^ M), ← pow_add, Nat.add_sub_cancel' hM, mul_assoc]
  rw [sub]
  calc _ ≤ ∑ L ∈ keys, (#{x : Fin N → U | M ≤ staying old L x} : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ #keys • (N.choose M * ε ^ M * (Fintype.card U : ℝ) ^ N) := sum_le_card_nsmul _ _ _ one
    _ ≤ _ := by
      rw [nsmul_eq_mul, mul_assoc ((2 : ℝ) ^ κ)]
      gcongr
      exact_mod_cast hk

theorem mustMove_figure : MustMoveFigure := by
  intro U Y _ _ old keys hk hp
  obtain ⟨h1, h2⟩ := mustMove U Y old keys 256 (10 ^ 11) 51 (1 / 2 ^ 40) (by positivity) hk hp
  have he := Real.exp_one_lt_d9.le
  calc _ ≤ _ := h1
    _ ≤ 2 ^ 256 * (Real.exp 1 * (10 ^ 11 : ℕ) * (1 / 2 ^ 40) / (51 : ℕ)) ^ 51 := by gcongr
    _ ≤ 2 ^ 256 * (2.7182818286 * (10 ^ 11 : ℕ) * (1 / 2 ^ 40) / (51 : ℕ)) ^ 51 := by gcongr
    _ ≤ _ := by norm_num

end Vrf.Transparency
