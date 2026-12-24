import LinearLength.Attacks.Tests
import LinearLength.Blocks.Multipliers

/-!
# The attacker's multipliers (Section 5.1)

An attacker who keeps one equation from each block needs multipliers of low degree in only three parts. Their rate is
the cube of the local rate, apart from the offsets. The attacker makes those negligible by a factorization of `q` that
has a factor of only `2` in each of the other twelve parts.
-/

noncomputable section

namespace LinearLength.Blocks
open Finset Hypergraph Tanner.LargeGirth

variable {F : Type} [Field F] [Fintype F] {j : ℕ}

theorem prod_three_parts {R : Type} [CommMonoid R] (p : Fin 3 ↪ Fin 15) (x y : R) :
    ∏ i, (if i ∈ univ.map p then x else y) = x ^ 3 * y ^ 12 := by
  rw [prod_ite, filter_not, filter_univ_mem]
  simp [card_univ_sdiff]

/-- A factorization of `q` whose offsets in the parts `p` are at most `q / 2 ^ 29`. -/
theorem exists_lopsided_factorization (large : 7 ≤ j) (p : Fin 3 ↪ Fin 15) :
    ∃ h : Fin 15 → ℕ, ∏ i, h i = 2 ^ (15 * j) ∧ ∀ i ∈ univ.map p, 2 ^ 29 * Tanner.offset h i ≤ 2 ^ (15 * j) := by
  let h (i : Fin 15) := if i ∈ univ.map p then 2 ^ (5 * j - 4) else 2
  have product : ∏ i, h i = 2 ^ (15 * j) := by
    rw [prod_three_parts, ← pow_mul, ← pow_add]
    congr 1
    omega
  have factor : 2 ^ 31 ≤ 2 ^ (5 * j - 4) := Nat.pow_le_pow_right two_pos (by omega)
  refine ⟨h, product, fun i used => ?_⟩
  have factor_i : (2 ^ 31 : ℝ) ≤ h i := by exact_mod_cast factor.trans_eq (ite_eq_left used).symm
  have bound := (Tanner.offset_bounds 15 i).1 h fun k => by dsimp only [h]; split_ifs <;> omega
  rw [product] at bound
  generalize 2 ^ (15 * j) = q at bound ⊢
  have quotient : (q / h i : ℝ) ≤ q / 2 ^ 31 := div_le_div_of_nonneg_left q.cast_nonneg (by norm_num) factor_i
  exact_mod_cast (by linarith : (2 ^ 29 * Tanner.offset h i : ℝ) ≤ q)

theorem edgesAt_select {s m : ℕ} {θ : Fin s → F} (p : Fin 3 ↪ Fin s) (g : group m θ) (i : Fin 3) :
    ((blocks θ m).select p).edgesAt ((blocks θ m).unknown g (p i)) = univ.map (star g (p i)) := by
  ext g'
  rw [mem_edgesAt, exists_congr fun _ => eq_comm.trans unknown_eq_iff]
  simp

/-- For the local rate `ρ = (x + 1) / 2 ^ 29`, there are `(ρ - 2 ^ (-29)) ^ 3 M` multipliers. -/
theorem exists_localCodes (large : 7 ≤ j) (size : Fintype.card F = 2 ^ (15 * j)) (θ : Fin 15 → F) (p : Fin 3 ↪ Fin 15)
    (m : ℕ) {x : ℕ} (pos : 0 < x) (below : x < 2 ^ 29) :
    ∃ (T : LinearCode F (blocks θ m).Edge) (L : _),
      ((blocks θ m).select p).HasLocalCodes T L ((x / 2 ^ 29) ^ 3) ((x + 1) / 2 ^ 29) := by
  obtain ⟨h, factorization, offsets⟩ := exists_lopsided_factorization large p
  obtain ⟨u, hu⟩ : 2 ^ 29 ∣ Fintype.card F := (pow_dvd_pow 2 (by omega)).trans size.symm.dvd
  rw [← size] at factorization offsets
  have u_pos : 0 < u := by have := Fintype.card_pos (α := F); omega
  have fraction (y : ℕ) : ((y * u : ℕ) / Fintype.card F : ℝ) = y / 2 ^ 29 := by
    rw [hu, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 u_pos.ne'),
      Nat.cast_pow, Nat.cast_ofNat]
  let o (i : Fin 15) := if i ∈ univ.map p then u else Tanner.offset h i
  let l (i : Fin 15) := if i ∈ univ.map p then x * u else Fintype.card F
  let T := code m θ h fun i => l i + o i - 1
  have many : (x / 2 ^ 29 : ℝ) ^ 3 * (blocks θ m).M ≤ T.dim := by
    have rate := le_dim_code (m := m) (θ := θ) (o := o) (l := l) factorization (fun i => ?_) (fun i => ?_) univ
    · simp only [l, Nat.cast_ite, ite_div, fraction,
        div_self (Nat.cast_ne_zero (R := ℝ).2 Fintype.card_ne_zero)] at rate
      rwa [prod_three_parts, one_pow, mul_one, restricted_univ] at rate
    · dsimp only [o]
      split_ifs with used
      exacts [by have := offsets i used; omega, le_rfl]
    · dsimp only [l]
      split_ifs
      exacts [⟨Nat.mul_pos pos u_pos, hu ▸ Nat.mul_le_mul_right u below.le⟩, ⟨Fintype.card_pos, le_rfl⟩]
  have around (v : (blocks θ m).Unknown) : ∃ L, restricted T (((blocks θ m).select p).edgesAt v) ≤ L ∧
      HasUniformRate L (((blocks θ m).select p).edgesAt v) ((x + 1) / 2 ^ 29) := by
    obtain unused | ⟨g, used⟩ := (((blocks θ m).select p).edgesAt v).eq_empty_or_nonempty
    · rw [unused]
      exact ⟨_, le_rfl, by simp [Nat.le_zero.1 (dim_restricted_le_card T ∅)], by simp⟩
    obtain ⟨i, rfl⟩ := mem_edgesAt.1 used
    have degree : l (p i) + o (p i) - 1 + 1 = (x + 1) * u := by
      simp only [l, o, mem_map', mem_univ, ite_true, add_mul]
      omega
    have uniform := hasUniformRate_reedSolomon (point_injective factorization g (p i)) (d := (x + 1) * u)
      (hu ▸ Nat.mul_le_mul_right u below)
    rw [fraction, Nat.cast_succ, ← degree] at uniform
    exact edgesAt_select p g i ▸ uniform.exists_localCode (star g (p i)) fun β hβ => comp_star_mem hβ g (p i)
  choose L contained uniform using around
  exact ⟨T, L, many, contained, uniform⟩

end LinearLength.Blocks
