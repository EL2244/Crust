import FiveNGates.Gates.Codes
import FiveNGates.Gates.GoodRegions
import FiveNGates.Kernel.Concentration

/-!
# Some outcome of the random regions is good (Section 9.5, Step 3)

On each typical input, a party that expects `3 · 10⁻⁵ n` hidden bits almost surely has `η n` of them. By averaging, one
pair of regions works for both parties on almost all inputs.
-/

namespace FiveNGates

open Finset Real Classical

variable {n : ℕ} {D : Drawing n} {C : Circuit D} {k : ℝ}

theorem two_rpow_le_exp {x : ℝ} (h : 0 ≤ x) : 2 ^ x ≤ exp x :=
  (rpow_le_rpow zero_le_two exp_one_gt_two.le h).trans_eq (exp_one_rpow x)

theorem exp_neg_le_error {x : ℝ} (h : √n + 4 ≤ x) : exp (-x) ≤ 2 ^ (-√n) / 16 := calc
  exp (-x) ≤ (exp (√n + 4))⁻¹ := by rw [exp_neg]; gcongr
  _ ≤ (2 ^ (√n + 4))⁻¹ := inv_anti₀ (by positivity) (two_rpow_le_exp (by positivity))
  _ = 2 ^ (-√n) / 16 := by rw [rpow_add two_pos, rpow_neg zero_le_two, rpow_ofNat]; ring

/-- Each party holds the vertices in `both` and its random region. If it has a code in which it expects enough hidden
bits on every typical input, then some outcome is a pair of good regions. -/
theorem Snipping.hasGoodRegions_of_random (K : Snipping D) (X : RandomRegions K.Vertex k) (hk : 1 ≤ k)
    (large : 10 ^ 14 * k ≤ √n) (wires : Fintype.card D.Wire ≤ 15 * (n : ℝ))
    {both : Set D.Vertex} (shared : K.shared ⊆ both) (affine : both ⊆ {v | ¬C.IsAnd v})
    (disjoint : ∀ R ∈ X.law.support, ∀ v, C.IsAnd v → ∃ ς, K.home v ∉ R ς)
    {μ : Law (BitString n)} {Typical : BitString n → Prop} (typical : μ.pr (¬Typical ·) ≤ 2 ^ (-√n) / 16)
    (hidden : ∀ ς, ∃ code : Code C, ∀ t, Typical t → (∀ w, 0 ≤ code.bits t w ∧ code.bits t w ≤ 4) ∧
      3 * n / 10 ^ 5 ≤ X.law.ex fun R => D.hiddenBits (K.region both (R ς)) (code.bits t)) : K.HasGoodRegions C μ := by
  choose code hidden using hidden
  let Unlucky (ς : Bool) (R : Bool → Set K.Vertex) (t : BitString n) :=
    D.hiddenBits (K.region both (R ς)) ((code ς).bits t) < n / 10 ^ 6
  have pos : (0 : ℝ) < n := sqrt_pos.1 (by linarith)
  have exponent : √n + 4 ≤ (2 * n / 10 ^ 5) ^ 2 / (352 * k * (15 * n)) := by
    have square := mul_le_mul_of_nonneg_right large (sqrt_nonneg n)
    rw [mul_self_sqrt pos.le] at square
    have : 10 ^ 14 * k * (√n + 4) ≤ 2 * n := by
      linarith [mul_le_mul_of_nonneg_left (by linarith : 4 ≤ √n) (by linarith : 0 ≤ k)]
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right this pos.le, sq_nonneg (n : ℝ)]
  have rare (ς) : (X.law.ex fun R => μ.pr (Unlucky ς R)) ≤ 2 ^ (-√n) / 16 + 2 ^ (-√n) / 16 := by
    refine (X.law.ex_comm μ fun R t => ind (Unlucky ς R t)).trans_le
      ((μ.ex_le_add_pr (by positivity) (fun t => X.law.pr_le_one _) fun t h => ?_).trans (add_le_add le_rfl typical))
    obtain ⟨bounded, mean⟩ := hidden ς t (not_not.1 h)
    exact (K.pr_hiddenBits_lt X (by linarith) ς both bounded (by positivity) wires (le_trans (by linarith) mean)).trans
      (exp_neg_le_error exponent)
  obtain ⟨R, hR, lucky⟩ := X.law.exists_mem_le_ex fun R => μ.pr (Unlucky false R) + μ.pr (Unlucky true R)
  rw [Law.ex_add] at lucky
  refine ⟨fun ς => K.region both (R ς), fun ς v hv => .inl (shared hv),
    fun v and => (disjoint R hR v and).imp fun ς h => not_or.2 ⟨fun hv => affine hv and, h⟩,
    fun ς => ⟨univ.filter fun t : BitString n => ¬Unlucky ς R t, ?_,
      (code ς).card_views_le fun t ht => not_lt.1 (mem_filter.1 ht).2⟩⟩
  rw [μ.pr_congr (F := Unlucky ς R) (by simp)]
  cases ς <;> linarith [rare false, rare true, μ.pr_nonneg (Unlucky false R), μ.pr_nonneg (Unlucky true R)]

end FiveNGates
