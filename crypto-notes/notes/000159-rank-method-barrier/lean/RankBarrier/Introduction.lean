import RankBarrier.Circuits
import RankBarrier.Circuits.Simulation
import RankBarrier.Permanent
import RankBarrier.Restricted
import RankBarrier.Tools.PolyMatrix

/-! # The consequences drawn in the introduction -/

namespace RankBarrier

open MvPolynomial

/-- For the determinant, pad with a new variable and then set it to 1. -/
theorem circuit_and_determinant : Statements.CircuitAndDeterminant := by
  refine fun F _ n d w f hn hd program => ⟨program.hasCircuit hn hd, fun k hk => ?_⟩
  obtain ⟨L, linear, det⟩ := (program.rename some).exists_det hd hk none
  let value (i : Option (Fin n)) : MvPolynomial (Fin n) F := i.elim 1 X
  refine ⟨(bind₁ value).mapMatrix L, fun i j => ?_, ?_⟩
  · exact (totalDegree_bind₁_le (e := 1) (by rintro (_ | _) <;> simp [value]) (L i j)).trans
      (by simpa using (linear i j).totalDegree_le)
  · rw [← AlgHom.map_det, det]
    simp [bind₁_rename, value, Function.comp_def]

/-- Rank is subadditive. -/
theorem adding_ranks : Statements.AddingRanks := by
  intro F _ n d _ _ r s k Ψ pieces hr low target form high hk few
  have half (f) (easy : f ∈ sums k pieces) : (2 * (Ψ f).rank : ℝ) < (Ψ target).rank := by
    obtain ⟨j, hj, le⟩ := sums_induction (P := fun j f => (Ψ f).rank ≤ j * r) hk (by simp) (fun j f g hg ih => by
      rw [map_add]
      linarith [Matrix.rank_add_le (Ψ g) (Ψ f), low g hg]) easy
    have le : ((Ψ f).rank : ℝ) ≤ j * r := by exact_mod_cast le
    linarith [mul_lt_mul_of_pos_right (hj.trans_lt few) (Nat.cast_pos.2 hr)]
  obtain ⟨N, same⟩ := exists_polyMatrix_of_linear Ψ d
  refine ⟨fun f easy => by exact_mod_cast half f easy, N, target, form, fun f hf easy => ?_⟩
  rw [same f (IsHomogeneous.totalDegree_le hf), same target (IsHomogeneous.totalDegree_le form)]
  linarith [half f easy]

/-- A barrier leaves no rank method that excludes the easy polynomials, or any larger class. -/
theorem Barrier.not_excludes {F ι : Type} [Field F] {a : ℕ} {δ : ℝ} {W : Set (AddMonoidAlgebra F ι)}
    {Easy Easy' : AddMonoidAlgebra F ι → Prop} (h : Barrier a δ W Easy) (larger : ∀ f, Easy f → Easy' f) :
    ¬ Excludes a δ W Easy' := fun ⟨N, target, mem, gap⟩ =>
  let ⟨f, hf, easy, attains⟩ := h N
  (gap f hf (larger f easy)).not_ge (attains target mem)

/-- Every size in Theorems 1.1, 6.1(a) and 7.1 is at most a fixed power of any bound `B` on `n`, `d`, `a/δ` and the
constants. -/
theorem no_superpolynomial_bound : Statements.NoSuperpolynomialBound := by
  obtain ⟨C, circuits⟩ := circuits
  obtain ⟨C', restricted⟩ := restricted_circuits
  refine fun c => ⟨(c + C + 96) * (14 + 2 * C'), fun F _ _ n d a δ s h hd hgap hs => ?_⟩
  have two : 2 ≤ n := h.n_pos.lt_of_ne (by rintro rfl; have := h.two_le_d; simp at hd; omega)
  rw [pow_mul] at hs
  have power {e : ℕ} (le : e ≤ c + C + 96) : (n : ℝ) ^ e ≤ n ^ (c + C + 96) := by
    exact_mod_cast Nat.pow_le_pow_right h.n_pos le
  have constant {e : ℕ} (le : e ≤ c + C + 96) : (e : ℝ) ≤ n ^ (c + C + 96) :=
    le_trans (by exact_mod_cast (Nat.lt_pow_self two).le) (power le)
  generalize (n : ℝ) ^ (c + C + 96) = B at *
  have bn : (n : ℝ) ≤ B := by simpa using power (e := 1) (by omega)
  have bd : (d : ℝ) ≤ B := le_trans (by exact_mod_cast hd) (power (e := c) (by omega))
  have bC : (C : ℝ) ≤ B := constant (by omega)
  have b96 : 96 ≤ B := by simpa using constant (e := 96) (by omega)
  have b2 : 2 ≤ B := by linarith
  have : 0 ≤ B := by linarith
  have : 0 ≤ kappa F a δ := le_trans (by norm_num) (four_le_kappa h.a_pos h.δ_pos h.δ_lt_one)
  have bκ : kappa F a δ ≤ B * B ^ 4 := (kappa_le h.a_pos h.δ_pos h.δ_lt_one).trans <| by
    have := h.δ_pos
    gcongr
    exacts [by linarith, hgap.trans (power (by omega))]
  have fits (e : ℕ) (le : e ≤ 14 + 2 * C') : B ^ e ≤ s := (pow_le_pow_right₀ (by linarith) le).trans hs
  have width : 96 * kappa F a δ * n * d ^ 6 ≤ s :=
    calc _ ≤ B * (B * B ^ 4) * B * B ^ 6 := by gcongr
      _ ≤ s := le_of_eq_of_le (by ring) (fits 13 (by omega))
  have size : C * kappa F a δ * n ^ 3 * d ^ 5 ≤ s :=
    calc _ ≤ B * (B * B ^ 4) * B ^ 3 * B ^ 5 := by gcongr
      _ ≤ s := le_of_eq_of_le (by ring) (fits 14 (by omega))
  have size' {x y : ℝ} (_ : 0 ≤ x) (_ : 0 ≤ y) (_ : x ≤ B) (_ : y ≤ B) : kappa F a δ * (x * y) ^ C' ≤ s :=
    calc _ ≤ B * B ^ 4 * (B * B) ^ C' := by gcongr
      _ ≤ s := le_of_eq_of_le (by ring) (fits (5 + 2 * C') (by omega))
  have nd := size' n.cast_nonneg d.cast_nonneg bn bd
  obtain ⟨noncommutative, setMultilinear, -⟩ := restricted F n d a δ h
  obtain ⟨-, -, multilinear⟩ := restricted F n n a δ { h with two_le_d := two }
  exact ⟨(programs F n d a δ h).not_excludes fun _ easy => easy.mono width,
    (circuits F n d a δ h).not_excludes fun _ easy => easy.hasCircuit.mono size,
    noncommutative.not_excludes fun _ ⟨circuit, le, rest⟩ => ⟨circuit, le.trans nd, rest⟩,
    setMultilinear.not_excludes fun _ ⟨circuit, le, rest⟩ => ⟨circuit, le.trans nd, rest⟩,
    multilinear.not_excludes fun _ ⟨circuit, le, rest⟩ => ⟨circuit, le.trans (size' zero_le_two n.cast_nonneg b2 bn), rest⟩⟩

theorem no_superpolynomial_determinant : Statements.NoSuperpolynomialDeterminant := by
  refine fun c => ⟨4 * c + 22, fun F _ _ m k a δ hm ha hδ hδ' gap hk => permanent F m k a δ hm ha hδ hδ' ?_⟩
  have κ : kappa F a δ ≤ 64 * (m ^ c) ^ 4 := (kappa_le ha hδ hδ').trans (by gcongr)
  have constant : (96 * 64 : ℝ) ≤ m ^ 13 := by exact_mod_cast le_trans (by norm_num) (Nat.pow_le_pow_left hm 13)
  calc _ ≤ (96 * 64 * (m ^ c) ^ 4 * m ^ 9 : ℝ) := by rw [mul_assoc 96 64]; gcongr
    _ ≤ m ^ 13 * (m ^ c) ^ 4 * m ^ 9 := by gcongr
    _ = m ^ (4 * c + 22) := by ring
    _ ≤ k := by exact_mod_cast hk

/-- The number of products in Theorem 6.1(c) is at most `n^(4c + 6 + 4k)`, and `k < 2d/b`. -/
theorem no_bound_that_lifts : Statements.NoBoundThatLifts := by
  refine fun c => ⟨4 * c + 22, fun d b hb hd => ?_⟩
  obtain ⟨k, hk, barrier⟩ := depth_four d b hb hd
  refine ⟨k, hk, fun F _ _ n a δ h gap => (barrier F n a δ h).not_excludes fun f hf => sums_mono ?_ subset_rfl hf⟩
  have ratio : 1 < a / δ := (one_lt_div h.δ_pos).2 (h.δ_lt_one.trans_le (Nat.one_le_cast.2 h.a_pos))
  have two : (2 : ℝ) ≤ n := by exact_mod_cast h.n_pos.lt_of_ne (by rintro rfl; simp at gap; linarith)
  have κ : kappa F a δ ≤ n ^ 6 * (n ^ c) ^ 4 := (kappa_le h.a_pos h.δ_pos h.δ_lt_one).trans <| by
    gcongr
    linarith [pow_le_pow_left₀ zero_le_two two 6]
  have base : (2 * n + 6 : ℝ) ≤ n ^ 4 := by nlinarith [pow_le_pow_left₀ zero_le_two two 3]
  have exponent : 6 + c * 4 + 4 * (k - 1) ≤ (4 * c + 22) * (d / b) := by
    have : k < 2 * (d / b + 1) := Nat.lt_of_mul_lt_mul_right (a := b) (by linarith [Nat.lt_mul_div_succ d hb])
    nlinarith [Nat.div_pos hd hb, Nat.sub_le k 1]
  calc _ ≤ (n ^ 6 * (n ^ c) ^ 4 * (n ^ 4) ^ (k - 1) : ℝ) := by gcongr
    _ = n ^ (6 + c * 4 + 4 * (k - 1)) := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) exponent

end RankBarrier
