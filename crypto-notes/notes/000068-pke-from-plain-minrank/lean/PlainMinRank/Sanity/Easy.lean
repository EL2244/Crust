import PlainMinRank.Attackers.Levels
import PlainMinRank.Attackers.Matrices
import Shared.Algebra.Counting.RandomMatrix
import Shared.LinearAlgebra.GrowthTactic

/-!
# With fewer than `n / r` matrices, MinRank is easy

This is the known fact behind the grey corner of Figure 1. The noise annihilates a vector that is supported on the first `r + 1`
columns. So these columns of all the matrices are linearly dependent, while fewer than `n` uniform columns rarely are.
-/

namespace PlainMinRank.Sanity
open Complexity Cryptography Filter Matrix Shared

/-- The first `c` columns of each matrix of an instance. -/
def columns {n K : ℕ} (c : ℕ) (x : (Fin K → Mat n n) × Mat n n) : (Fin K × Fin c) ⊕ Fin c → Fin n → F2 :=
  let column (A : Mat n n) (j : Fin c) : Fin n → F2 := A *ᵥ fun i => if i.1 = j.1 then 1 else 0
  Sum.elim (fun p => column (x.1 p.1) p.2) (column x.2)

/-- In an instance, the first `r + 1` columns of all matrices are linearly dependent (Kipnis and Shamir). -/
theorem columns_dependent {n K r : ℕ} (A : Fin K → Mat n n) (s : Str K) (L : Mat n r) (R : Mat r n) :
    ¬LinearIndependent F2 (columns (r + 1) (A, codeword A s + L * R)) := by
  let e (j : Fin (r + 1)) (i : Fin n) : F2 := if i.1 = j.1 then 1 else 0
  obtain ⟨u, kernel, j, hj⟩ := Fintype.not_linearIndependent_iff.1 fun h : LinearIndependent F2 fun j => R *ᵥ e j => by
    simpa using h.fintype_card_le_finrank
  refine Fintype.not_linearIndependent_iff.2 ⟨Sum.elim (fun p => s p.1 * u p.2) u, ?_, .inr j, hj⟩
  have combine {m} (B : Mat m n) : ∑ j, u j • B *ᵥ e j = B *ᵥ ∑ j, u j • e j := by simp only [mulVec_sum, mulVec_smul]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  change ∑ k, ∑ j, (s k * u j) • A k *ᵥ e j + ∑ j, u j • (codeword A s + L * R) *ᵥ e j = 0
  simp only [mul_smul, ← Finset.smul_sum, combine] at kernel ⊢
  rw [add_mulVec, ← mulVec_mulVec, kernel, mulVec_zero, add_zero]
  simp only [codeword, sum_mulVec, smul_mulVec, ZModModule.add_self]

theorem law_columns {n K c : ℕ} (le : c ≤ n) : law (columns (n := n) (K := K) c) = unif _ := by
  have pick (j : Fin c) (i : Fin n) : i.1 = j.1 ↔ i = j.castLE le := by simp [Fin.ext_iff]
  refine law_of_surjective (.mk' (columns c) fun _ _ => funext fun p => by cases p <;> simp [columns, add_mulVec]) fun v =>
    ⟨(fun k => of fun i j => if h : j.1 < c then v (.inl (k, ⟨j, h⟩)) i else 0,
      of fun i j => if h : j.1 < c then v (.inr ⟨j, h⟩) i else 0), ?_⟩
  change columns c _ = v
  ext (p | j) i <;> simp [columns, mulVec, dotProduct, pick]

open Classical in
/-- The test: accept if the first `r + 1` columns of all matrices are linearly dependent. -/
noncomputable def rankTest {n K : ℕ} (r : ℕ) (I : (Fin K → Mat n n) × Mat n n) : F2 :=
  if LinearIndependent F2 (columns (r + 1) I) then 0 else 1

theorem rankTest_eq_one {n K r : ℕ} {I : (Fin K → Mat n n) × Mat n n} :
    rankTest r I = 1 ↔ ¬LinearIndependent F2 (columns (r + 1) I) := by
  simp only [rankTest, ite_eq_right_iff, zero_ne_one, imp_false]

/-- The test accepts every instance, and at most a quarter of all lists of matrices. -/
theorem rankTest_advantage {n K r : ℕ} (few : K * (r + 1) + (r + 1) + 2 ≤ n) :
    3 / 4 ≤ (minRank n n K r).pr (rankTest r · = 1) - (unif ((Fin K → Mat n n) × Mat n n)).pr (rankTest r · = 1) := by
  have always : (minRank n n K r).pr (fun I => ¬LinearIndependent F2 (columns (r + 1) I)) = 1 := Law.pr_eq_one_iff.2 fun I h => by
    simp [minRank] at h
    obtain ⟨A, s, L, R, rfl⟩ := h
    exact columns_dependent A s L R
  have rare := (pr_not_linearIndependent_le (K := F2) (V := Fin n → F2) (ι := (Fin K × Fin (r + 1)) ⊕ Fin (r + 1))).trans
    (show _ ≤ (1 / 2 ^ 2 : ℝ) by
      rw [div_le_div_iff₀ (by simp) (by positivity)]
      simpa [← pow_add] using pow_le_pow_right₀ (one_le_two (α := ℝ)) few)
  simp only [rankTest_eq_one]
  rw [always, pr_unif_comp (law_columns (by omega)) (¬LinearIndependent F2 ·)]
  linarith

/-- Gaussian elimination has circuits of polynomial size. -/
theorem polySize_rankTest {K r : ℕ → ℕ} (hK : PolyBounded K) (hr : PolyBounded r) :
    PolySize fun n => rankTest (n := n) (K := K n) (r n) := by
  refine .of_advice (fun n => (K n, r n)) ((short_advice hK).pair (short_advice hr)) fun e hn h => ?_
  have : PTime e K := h.fst
  have : PTime e r := h.snd
  unfold rankTest columns
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> ptime

/-- A test with a Boolean circuit of polynomial size and a large advantage refutes hardness, for each kind of circuit. -/
theorem not_indist_of_test {X : ℕ → Type} [∀ n, Bits (X n)] {μ ν : ∀ n, Law (X n)} {test : ∀ n, X n → F2} (small : PolySize test)
    (advantage : ∀ᶠ n in atTop, 3 / 4 ≤ (μ n).pr (test n · = 1) - (ν n).pr (test n · = 1)) (𝒞 : Circuits) (level : Growth) :
    ¬level.holds fun n => 𝒞.Indist (μ n) (ν n) := fun hard => by
  obtain ⟨s, hs, circuit⟩ := small
  obtain ⟨c, small⟩ := polyBounded_iff_eventually.1 (((PolyBounded.const 9).mul hs).add (.const 2))
  have fooled := Level.polynomially (L := level.holds) hard (fun _ _ _ _ _ h => Circuits.Indist.mono h) c
  obtain ⟨n, small, advantage, fooled⟩ := (small.and (advantage.and fooled)).exists
  dsimp only at small fooled
  have boolean : μ n ≈[s n, 1 / (n ^ c : ℕ)] ν n := by
    rcases 𝒞 with _ | ⟨G, hG, advice⟩
    exacts [Cryptography.Indist.mono fooled (by omega) le_rfl, Quantum.QIndist.indist hG.contains fooled small]
  have half := (advantage.trans ((le_abs_self _).trans (boolean _ (circuit n)))).trans (one_div_natCast_le two_pos (by omega))
  norm_num at half

/-- **MinRank is easy below the line `x + y = 1`,** as the introduction says. So the circuits can do what they should. -/
theorem easy_with_very_few_matrices {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (below : x + y < 1) (level : Growth)
    (𝒞 : Circuits := .classical) : ¬Hard 𝒞 level (minRankAt x y) := by
  have few : ∀ᶠ n : ℕ in atTop, power n x * (power n y + 1) + (power n y + 1) + 2 ≤ n := by
    unfold power
    growth
  exact not_indist_of_test (polySize_rankTest (polyBounded_power x) (polyBounded_power y))
    (few.mono fun _ => rankTest_advantage) 𝒞 level

end PlainMinRank.Sanity
