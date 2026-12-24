import OneKey.FewKeys
import OneKey.Numerics
import OneKey.Ratio.RatioLemma
import Shared.LinearAlgebra.Estimates

/-!
# The advantage for a uniform key

The two halves of the proof meet here. All but about `M` keys have few chains on every arc of the cycle, and for those keys
the ratio is within about `M / N` of 1. We choose `M` just large enough that "few" full chains means none.
-/

namespace OneKey
open Cryptography Equiv Finset

variable {K X : Type} {r n qe qp : ℕ}

/-! ## The budgets around the cycle -/

/-- An arc contains the cipher at most once. -/
private theorem endsRecur_cycle (φ : K → Fin (r + 1) → Perm X) {i j : ℕ} (short : j ≤ i + r) :
    EndsRecur (fun t => budgets qe qp ((cycle φ).letter t).1) i j := fun s t hs long ht => by
  have once (u v : ℕ) (lt : u < v) (le : v ≤ u + r) : u % (r + 1) < r ∨ v % (r + 1) < r := by
    have hu := Nat.mod_lt u r.add_one_pos
    have hv := Nat.mod_lt v r.add_one_pos
    by_contra both
    have := Nat.ModEq.add_le_of_lt (show u % (r + 1) = v % (r + 1) by omega) lt
    omega
  simp only [budgets_cycle]
  by_cases first : s % (r + 1) < r ∧ (t - 1) % (r + 1) < r
  · exact .inl (by rw [ite_eq_left first.1, ite_eq_left first.2])
  · have a := once s t (by omega) (by omega)
    have b := once (t - 1) t (by omega) (by omega)
    have c := once s (s + 1) (by omega) (by omega)
    have d := once (s + 1) (t - 1) (by omega) (by omega)
    exact .inr (by rw [ite_eq_left (by tauto), ite_eq_left (by tauto)])

/-- The bound on the number of chains, with one factor for each position. -/
private theorem threshold_le {W M : ℝ} (hW : 1 ≤ W) (hM : 0 < M) (q : ℕ → ℕ) {i j : ℕ} (lt : i < j)
    (short : j ≤ i + (r + 1)) :
    W ^ (j - i).choose 2 * (∏ t ∈ Ico i j, (q t : ℝ)) / M ^ (j - i - 1) ≤ M * ∏ t ∈ Ico i j, (√W ^ r / M * q t) := by
  obtain ⟨l, length⟩ : ∃ l, j - i = l + 1 := ⟨j - i - 1, by omega⟩
  have : W ^ (l + 1).choose 2 ≤ (√W ^ r) ^ (l + 1) := by
    conv_lhs => rw [← Real.sq_sqrt (zero_le_one.trans hW)]
    rw [← pow_mul, ← pow_mul]
    refine pow_le_pow_right₀ (Real.one_le_sqrt.2 hW) ?_
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm r]
    exact (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left _ (by omega))
  rw [prod_mul_distrib, prod_const, Nat.card_Ico, length, Nat.add_sub_cancel, ← Nat.cast_prod, div_pow, pow_succ M]
  calc _ ≤ (√W ^ r) ^ (l + 1) * (∏ t ∈ Ico i j, q t : ℕ) / M ^ l := by gcongr
    _ = _ := by field_simp

variable [Fintype X] [DecidableEq X]

/-! ## Keys with few chains -/

/-- If every position thins the chains by a factor `ρ t`, and a whole turn leaves none, then the ratio is nearly 1. -/
theorem deficit_le_of_thin (φ : K → Fin (r + 1) → Perm X) (k : K) {h : History (Option (Fin r)) X}
    {ω : World (Option (Fin r)) X} (c : Consistent ω h)
    (half : ∀ i, 2 * (#(table h (none, true)) + #(table h (some i, true))) ≤ Fintype.card X)
    {M : ℝ} {ρ : ℕ → ℝ} (hM : 0 ≤ M) (small : r * (2 * M / Fintype.card X) ≤ 1 / 2)
    (turn : ∀ a, M * ∏ t ∈ Ico a (a + (r + 1)), ρ t < 1)
    (thin : ∀ i j, i ≤ r → i < j → j ≤ i + (r + 1) → (cycle φ).chains h k i j ≤ M * ∏ t ∈ Ico i j, ρ t) :
    deficit (sequential (φ k)) h ≤ (r + 1) ^ 2 * (4 * M / Fintype.card X) := by
  set ξ : ℝ := 2 * M / Fintype.card X with hξ
  have nonneg : 0 ≤ ξ := by positivity
  have term (a b : ℕ) (ab : a ≤ b) (br : b ≤ r) : (cycle φ).chains h k b (a + (r + 1)) *
      bias (fun i j => 2 * (cycle φ).chains h k i j / Fintype.card X) a b ≤ ξ * 2 := by
    have arc := thin b (a + (r + 1)) br (by omega) (by omega)
    obtain rfl | lt := ab.eq_or_lt
    · have none : (cycle φ).chains h k a (a + (r + 1)) < 1 := by exact_mod_cast arc.trans_lt (turn a)
      rw [Nat.lt_one_iff.1 none, Nat.cast_zero, zero_mul]
      positivity
    have rest := bias_le_prod (z := fun i j => 2 * (cycle φ).chains h k i j / Fintype.card X) (ξ := ξ) (ρ := ρ)
      (fun _ _ => by positivity) lt fun i j _ ij _ =>
        calc _ ≤ 2 * (M * ∏ t ∈ Ico i j, ρ t) / Fintype.card X := by gcongr; exact thin i j (by omega) ij (by omega)
          _ = _ := by rw [hξ]; ring
    have power : (1 + ξ) ^ (b - a - 1) ≤ 2 :=
      calc _ ≤ (1 + ξ) ^ r := pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ 1 + 2 * (r * ξ) := Real.one_add_pow_le_one_add_two_mul nonneg (by linarith)
        _ ≤ 2 := by linarith
    calc _ ≤ _ := mul_le_mul arc rest (bias_nonneg (fun _ _ => by positivity) a b) ((Nat.cast_nonneg _).trans arc)
      _ = (M * ∏ t ∈ Ico a (a + (r + 1)), ρ t) * (ξ * (1 + ξ) ^ (b - a - 1)) := by
        rw [← prod_Ico_consecutive ρ ab (by omega : b ≤ a + (r + 1))]
        ring
      _ ≤ _ := (mul_le_of_le_one_left (by positivity) (turn a).le).trans (mul_le_mul_of_nonneg_left power nonneg)
  calc _ ≤ _ := deficit_le_chains φ k c half
    _ ≤ ∑ _b ∈ range (r + 1), ∑ _a ∈ range (r + 1), ξ * 2 := sum_le_sum fun b hb =>
      (sum_le_sum fun a ha => term a b (mem_range_succ_iff.1 ha) (mem_range_succ_iff.1 hb)).trans
        (sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.1 hb)) fun _ _ _ => by positivity)
    _ = _ := by
      simp only [sum_const, card_range, nsmul_eq_mul, hξ]
      push_cast
      ring

/-! ## All keys -/

/-- `x` is at least `qp * qe ^ (1 / r)`, and at least each of the two numbers of queries. -/
structure Dominates (x : ℝ) (r qe qp : ℕ) : Prop where
  cipher : qe ≤ x
  rounds : qp ≤ x
  product : qe * qp ^ r ≤ x ^ r

/-- **A uniform key**, from at most `N` keys, of which at most `n` agree on any one link (Theorem 10.1). -/
theorem Adv_uniformKey_le [Fintype K] [Nonempty K] (hr : 1 ≤ r) (hn : 1 ≤ n) (hX : Fintype.card X = 2 ^ n)
    (hK : Fintype.card K ≤ 2 ^ n) {φ : K → Fin (r + 1) → Perm X} (hφ : ∀ i, Multiplicity (φ · i) n)
    (he : 1 ≤ qe) (hp : 1 ≤ qp) {x : ℝ} (hx : Dominates x r qe qp) :
    Adv (unif K) (fun k => sequential (φ k)) qe qp ≤ 12 * (r + 1) ^ 2 * loss r n ^ r * x / Fintype.card K := by
  classical
  have hW : 1 ≤ loss r n := le_trans (by norm_num) (le_loss hr hn)
  have xpos : 0 < x := (Nat.cast_pos.2 hp).trans_le hx.rounds
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * (loss r n ^ r * x) := ⟨_, rfl⟩
  have xM : x ≤ loss r n ^ r * x := le_mul_of_one_le_left xpos.le (one_le_pow₀ hW)
  have Mpos : 0 < M := by linarith
  have Kpos : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have KX : (Fintype.card K : ℝ) ≤ Fintype.card X := Nat.cast_le.2 (hX ▸ hK)
  rw [show 12 * (r + 1 : ℝ) ^ 2 * loss r n ^ r * x = 6 * (r + 1) ^ 2 * M by rw [hM]; ring]
  refine Adv_le_of_lt_one fun lt => Adv_le_of_deficit fun D hD => ?_
  have room : 6 * M + 12 * (r * M) ≤ Fintype.card X := by
    linarith [(div_lt_one Kpos).1 lt, mul_nonneg (sq_nonneg (r : ℝ)) Mpos.le]
  have rM : 0 ≤ r * M := by positivity
  have half : 2 * (qe + qp) ≤ Fintype.card X := by
    exact_mod_cast show (2 * (qe + qp) : ℝ) ≤ Fintype.card X by linarith [hx.cipher, hx.rounds]
  let q (t : ℕ) := budgets qe qp ((cycle φ).letter t).1
  -- With this `M`, few full chains means none.
  have turn (a : ℕ) : M * ∏ t ∈ Ico a (a + (r + 1)), (√(loss r n) ^ r / M * q t) < 1 := by
    have root : (√(loss r n) ^ r) ^ (r + 1) ≤ (loss r n ^ r) ^ r :=
      calc _ ≤ (√(loss r n) ^ r) ^ (2 * r) := pow_le_pow_right₀ (one_le_pow₀ (Real.one_le_sqrt.2 hW)) (by omega)
        _ = _ := by rw [pow_mul, pow_right_comm _ r 2, Real.sq_sqrt (by linarith)]
    rw [prod_mul_distrib, prod_const, Nat.card_Ico, Nat.add_sub_cancel_left, ← Nat.cast_prod, prod_budgets_cycle]
    calc _ = (√(loss r n) ^ r) ^ (r + 1) * (qe * qp ^ r) / M ^ r := by rw [div_pow, pow_succ M]; push_cast; field_simp
      _ ≤ (loss r n ^ r * x) ^ r / M ^ r := by
        rw [mul_pow]
        exact div_le_div_of_nonneg_right (mul_le_mul root hx.product (by positivity) (by positivity)) (by positivity)
      _ < 1 := (div_lt_one (by positivity)).2 (pow_lt_pow_left₀ (by linarith) (by linarith) (by omega))
  -- The keys that we give up: those with many chains on some arc.
  let many (ω : World (Option (Fin r)) X) (i j : ℕ) (k : K) :=
    loss r n ^ (j - i).choose 2 * (∏ t ∈ Ico i j, (q t : ℝ)) / M ^ (j - i - 1) < (cycle φ).chains (history D ω) k i j
  let bad (w : World (Option (Fin r)) X × K) := ∃ i ∈ range (r + 1), ∃ j ∈ Ioc i (i + (r + 1)), many w.1 i j w.2
  have few : ((unif _).prod (unif K)).pr bad ≤ #(range (r + 1)) * ((r + 1 : ℕ) * (2 * M / Fintype.card K)) := by
    refine Law.pr_exists_mem_le_card_mul _ _ fun i _ =>
      (Law.pr_exists_mem_le_card_mul (p := 2 * M / Fintype.card K) _ _ fun j hj => ?_).trans_eq (by simp)
    obtain ⟨ij, short⟩ := mem_Ioc.1 hj
    simp only [Law.pr_prod, pr_unif, Law.ex_div_const]
    refine div_le_div_of_nonneg_right (few_keys_have_many_chains (qmax := max qe qp) hr hn hX hK hD
      (Option.forall.2 ⟨⟨he, le_max_left _ _⟩, fun _ => ⟨hp, le_max_right _ _⟩⟩) (cycle φ) (fun _ => hφ _) ij short
      (endsRecur_cycle φ (by omega)) ?_) Kpos.le
    rw [Nat.cast_max]
    exact (mul_le_mul_of_nonneg_left (max_le hx.cipher hx.rounds) (by positivity)).trans (by linarith)
  have good (w) (ok : ¬bad w) : deficit (sequential (φ w.2)) (history D w.1) ≤ (r + 1) ^ 2 * (4 * M / Fintype.card K) := by
    refine (deficit_le_of_thin φ w.2 (consistent_history D w.1) (fun i => ?_) Mpos.le ?_ turn fun i j hi ij short => ?_).trans
      (by gcongr)
    · exact (Nat.mul_le_mul_left 2 (add_le_add (hD.card_table_le _ _) (hD.card_table_le _ _))).trans half
    · rw [← mul_div_assoc, div_le_iff₀ (Kpos.trans_le KX)]
      linarith
    · exact (not_lt.1 fun lt => ok ⟨i, mem_range_succ_iff.2 hi, j, mem_Ioc.2 ⟨ij, short⟩, lt⟩).trans
        (threshold_le hW Mpos q ij short)
  refine (((unif _).prod (unif K)).ex_le_add_pr (by positivity) (fun _ => deficit_le_one _ _) good).trans
    ((add_le_add le_rfl few).trans_eq ?_)
  rw [card_range]
  push_cast
  ring

end OneKey
