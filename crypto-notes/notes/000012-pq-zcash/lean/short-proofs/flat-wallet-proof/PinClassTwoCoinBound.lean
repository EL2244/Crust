import SharpSplitFormula
import Support.PinInduction
import Support.PackedStepBound
import BlockFoldMonic
import SharpSplitPackedRows

/-! The test with samples drawn from classes. -/
open Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr)

/-- rational z, t_j under the bound -/
lemma xi_exists {p : ℕ} (hp : 0 < p) (N : Fin p → ℕ) (hN : ∀ j, 0 < N j) (d : ℕ) {c : ℚ} (hc : 0 < c)
    (ε : Fin p → ℚ) (hε : ∀ j, 0 < ε j) : ∃ (z : ℚ) (t : Fin p → ℚ), 1 ≤ z ∧
      (∀ j (δ : ℕ), (δ : ℚ) / N j + c ≤ t j * z ^ δ) ∧ z ^ d * ∏ j, (t j + ε j) ≤
        (∏ j, (1 + 2.72 * ε j * N j / ((d + c * ∑ j, (N j : ℚ)) / p))) * Ecal N d c := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have n0 : ∀ j, (0 : ℝ) < N j := fun j => by exact_mod_cast hN j
  have c0 : (0 : ℝ) < c := by exact_mod_cast hc
  have e0 : ∀ j, (0 : ℝ) < ε j := fun j => by exact_mod_cast hε j
  have s0 : (0 : ℝ) < ∑ j, (N j : ℝ) := sum_pos (fun j _ => n0 j) univ_nonempty
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (d + c * ∑ j, (N j : ℝ)) / p := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; positivity
  let t0 : Fin p → ℝ := fun j => l / N j * Real.exp (c * N j / l - 1)
  have tp : ∀ j, 0 < t0 j := fun j => by have := n0 j; positivity
  have key : Real.exp (1 / l) ^ d * ∏ j, t0 j = l ^ p / ∏ j, (N j : ℝ) := by
    rw [prod_mul_distrib, prod_div_distrib, prod_const, card_fin, ← Real.exp_sum, ← Real.exp_nat_mul,
      mul_left_comm, ← Real.exp_add, sum_sub_distrib, ← sum_div, ← mul_sum]
    have : (d : ℝ) + c * ∑ j, (N j : ℝ) = l * p := by rw [hl]; field_simp
    rw [show d * (1 / l) + ((c * ∑ j, (N j : ℝ)) / l - ∑ _j : Fin p, 1) = 0 by
      simp only [sum_const, card_fin, nsmul_eq_mul]; field_simp; linarith]
    simp
  have lt : (Real.exp (1 / l) + 0) ^ d * ∏ j, (t0 j + 0 + ε j) <
      (∏ j, (1 + 2.72 * ε j * N j / l)) * (l ^ p / ∏ j, (N j : ℝ)) := by
    rw [← key, mul_left_comm, ← prod_mul_distrib, add_zero]
    refine mul_lt_mul_of_pos_left (prod_lt_prod_of_nonempty₀ (fun j _ => by have := tp j; have := e0 j; positivity)
      (fun j _ => ?_) univ_nonempty) (by positivity)
    have a : 1 < 2.72 * Real.exp (c * N j / l - 1) := by
      have := n0 j
      rw [Real.exp_sub, ← mul_div_assoc, lt_div_iff₀ (Real.exp_pos _)]
      have := Real.one_le_exp (show 0 ≤ c * N j / l by positivity)
      have := Real.exp_one_lt_d9
      linarith
    have b : 2.72 * ε j * N j / l * t0 j = ε j * (2.72 * Real.exp (c * N j / l - 1)) := by
      have := n0 j; simp only [t0]; field_simp
    rw [add_zero, add_mul, one_mul, b]
    nlinarith [e0 j]
  have ct : Continuous fun s : ℝ => (Real.exp (1 / l) + s) ^ d * ∏ j, (t0 j + s + ε j) := by fun_prop
  obtain ⟨s, s2, s1⟩ := (((ct.tendsto 0).eventually_lt_const lt).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin |>.exists
  have s1 : 0 < s := s1
  obtain ⟨z, z1, z2⟩ := exists_rat_btwn (lt_add_of_pos_right (Real.exp (1 / l)) s1)
  choose t t1 t2 using fun j => exists_rat_btwn (lt_add_of_pos_right (t0 j) s1)
  have z0 := (Real.one_le_exp (show 0 ≤ 1 / l by positivity)).trans z1.le
  refine ⟨z, t, by exact_mod_cast z0, fun j δ => ?_, ?_⟩ <;> rw [← Rat.cast_le (K := ℝ)]
  · push_cast
    refine le_trans ?_ (mul_le_mul (t1 j).le (pow_le_pow_left₀ (Real.exp_pos _).le z1.le δ) (by positivity)
      ((tp j).trans (t1 j)).le)
    have := n0 j
    rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    refine le_trans (le_of_eq (by field_simp; ring)) (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  · unfold Ecal
    push_cast
    rw [Fintype.card_fin, ← hl]
    refine le_trans (mul_le_mul (pow_le_pow_left₀ (by linarith) z2.le d) (prod_le_prod₀ (fun j _ => ?_)
      fun j _ => add_le_add (t2 j).le le_rfl) (prod_nonneg fun j _ => ?_) (by positivity)) s2.le <;>
      linarith [tp j, t1 j, e0 j]

variable {F ι R K : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R]
  [Field K] [Algebra F K] [Fintype K] {η κ a t0 D D' s0 : ℕ} {mm : ℕ → ℕ → ℕ} {ee τ mu al : ℚ}
  {w p : ℕ} {e : R → ℕ} {be : R → K}

/-- sp; un = unpacked -/
def spSplit (un : Bool) (q D : ℕ) {p : ℕ} (N : Fin p → ℕ) (c1 : ℚ) (m ρ : ℕ) : ℚ :=
  (1 + (m + 1).choose 2) * ((q : ℚ) / (q - 1)) ^ 2 *
    (if un then (p + 1) * ((q : ℚ) / (q - 1)) ^ p else
      ∏ j, (1 + 2.72 * ((1 + 1 / q) * c1 + 2 / q * (m / N j)) * N j / (((m - 2 : ℕ) + c1 * ∑ j, (N j : ℚ)) / p))) *
    q ^ max ρ (3 * ρ + (if un then 2 * D - 2 else 2 * D * D - 2 * D) + 1 - m) * Ecal N (m - 2) c1

set_option maxHeartbeats 800000 in
/-- Classes, two coins.  mq ρ = m' picks s⁺, mq ρ = 0 picks s⁰. -/
theorem twoCoins (P : Par (Fintype.card F) η (Fintype.card ι) κ a t0 D D' s0 mm ee τ mu al) (un : Bool)
    (he : ∀ i, e i < w) (hb : ∀ t, LinearIndependent F fun l : {l // e l = t} => be l.1)
    (hu : un → Function.Injective e) (hK : finrank F K = D) (hp : 0 < p) (hw : 0 < w)
    (A : Fin p → Finset K) (hA : Pairwise fun j j' => Disjoint (A j) (A j')) (hN : ∀ j, 0 < (A j).card)
    (hS : ∀ ξ : Fin p → K, (∀ j, ξ j ∈ A j) → Sep F ξ D) (mq : ℕ → ℕ) (x : ι → F) (v : ι → R → F) :
    let ε1 := pinP2 (Fintype.card F) η (Fintype.card ι) κ a t0 D mm ee τ mu al 0
      (fun δ om => Ecal (fun j => (A j).card) δ (((w - 1 : ℕ) : ℚ) / Fintype.card K + om)) mq
      fun ρ => spSplit un (Fintype.card F) D (fun j => (A j).card) (w / Fintype.card K) (mq ρ) ρ
    let ε2 := projP (Fintype.card F) η (Fintype.card ι) κ a t0 D' s0 ee mu al
    PinOK (Fin η → F) (fun (ω : ∀ j, A j × K) j => (ω j).1.1) (fun ω j i => (ω j).2 ^ e i * be i)
      x v κ a D' s0 ε1 ε2 ∧ ∀ u0,
    PinOKu u0 (Fin η → F) (fun (ω : ∀ j, A j × K) j => (ω j).1.1) (fun ω j i => (ω j).2 ^ e i * be i)
      x v κ a D' s0 ε1 (ε2 + wt0 (Fintype.card ι) (Fintype.card F ^ η) ee 0 (u0 + 1)) := by
  have q1 : (0 : ℚ) ≤ Fintype.card F - 1 := sub_nonneg.2 (by exact_mod_cast Fintype.card_pos)
  have kp : (0 : ℚ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hD := P.hD
  have G := gen_two' he hb (by simpa using hp) A hA hN hS (κ + 2 * t0)
  have S : ∀ m ρ (T : Finset ι), Tr x T → T.card = κ + m → Pr (fun ω : ∀ j, A j × K => SpT x v κ T m ρ
      (fun j => (ω j).1.1) fun j i => (ω j).2 ^ e i * be i) ≤
      spSplit un (Fintype.card F) D (fun j => (A j).card) (w / Fintype.card K) m ρ := fun m ρ T b c => by
    cases un
    · obtain ⟨z, t, z1, z2, z3⟩ := xi_exists hp (fun j => (A j).card) hN (m - 2)
        (c := w / Fintype.card K) (by positivity) (fun j => (1 + 1 / Fintype.card F : ℚ) * (w / Fintype.card K) +
          2 / Fintype.card F * (m / (A j).card)) fun j => by positivity
      refine (split_bound_pk_sharp b c he hb hK hD (θ := 2 * D * D - 2 * D)
        (X := max ρ (3 * ρ + (2 * D * D - 2 * D) + 1 - m)) (by omega) hw A hN hS (by omega) (by omega) z1
        fun j δ _ => z2 j δ).trans ((mul_le_mul_of_nonneg_left z3 (by unfold cS; positivity)).trans (le_of_eq ?_))
      simp only [spSplit, cS, Bool.false_eq_true, ite_false]; push_cast; ring
    · have h0 : ∀ i, be i ≠ 0 := fun i => (hb (e i)).ne_zero ⟨i, rfl⟩
      refine (strata_roots_unpacked b c he (hu rfl) h0 hK hD hp hw A hN hS
        (X := max ρ (3 * ρ + (2 * D - 2) + 1 - m)) (by omega) (by omega)).trans (le_of_eq ?_)
      simp only [spSplit, cS, ite_true]; ring
  have s0 : ∀ ρ, 0 ≤ spSplit un (Fintype.card F) D (fun j => (A j).card) (w / Fintype.card K) (mq ρ) ρ := fun ρ => by
    refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity) ?_) (by positivity)) (Ecal_nonneg _ _ (by positivity))
    cases un
    · exact prod_nonneg fun j _ => by positivity
    · exact mul_nonneg (by positivity) (by positivity)
  have a1 := sharp_bound_gen P G (by omega) x v mq s0 fun ρ _ _ T b c => S (mq ρ) ρ T b c
  have a2 := fun u0 => sharp_bound_gen_u u0 P G (by omega) x v mq s0 fun ρ _ _ T b c => S (mq ρ) ρ T b c
  exact ⟨a1, a2⟩
end SampledLists
#print axioms SampledLists.twoCoins
