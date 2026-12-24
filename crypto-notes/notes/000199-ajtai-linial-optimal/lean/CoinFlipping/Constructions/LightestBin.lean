import CoinFlipping.Fibers
import Shared.Probability.Concentration.Chernoff

/-!
# Feige's lightest bin

Each player announces a random bin, and those in a lightly occupied bin form the committee. Every bin gets nearly its
share of honest players, so a light bin has little room for corrupted ones. We fill the committee up to a fixed size
with arbitrary players.
-/

namespace CoinFlipping

open Finset Real

variable {n k : ℕ}

/-- With more than `n / k` bins, some bin fits into a committee of `k` players. -/
theorem exists_light_bin (hk : 0 < k) (hn : k ≤ n) (y : Fin n → Fin (n / k + 1)) :
    ∃ (seat : Fin k ↪ Fin n) (bin : Fin (n / k + 1)), ∀ i, y i = bin → ∃ s, seat s = i := by
  obtain ⟨bin, light⟩ := Fintype.exists_card_fiber_le_of_card_le_mul y (n := k)
    (by simpa [mul_comm] using (Nat.lt_mul_div_succ n hk).le)
  obtain ⟨C, contains, size⟩ := exists_superset_card_eq light (by simpa using hn)
  exact ⟨(C.orderEmbOfFin size).toEmbedding, bin,
    fun i hi => (C.range_orderEmbOfFin size).ge (contains (by simpa using hi))⟩

/-- A bin is unlikely to get fewer than its share of the honest players. -/
theorem pr_few_honest_le (hk : 0 < k) (hn : k ≤ n) (Q : Finset (Fin n)) (bin : Fin (n / k + 1)) {ε : ℝ} (hε : 0 < ε) :
    ((unif (Fin n → Fin (n / k + 1))).pr fun x => (#{i ∈ Qᶜ | x i = bin} : ℝ) ≤ k * (1 - #Q / n - k / n - ε)) ≤
      exp (-(ε ^ 2 * k / 2)) := by
  have k0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 (hk.trans_le hn)
  have q0 : (0 : ℝ) ≤ #Q / n := div_nonneg (Nat.cast_nonneg _) n0.le
  have kn := div_pos k0 n0
  obtain ⟨share, hshare⟩ : ∃ share : ℝ, share = 1 - #Q / n - k / n := ⟨_, rfl⟩
  rw [← hshare]
  rcases le_or_gt share 0 with neg | pos
  · rw [Law.pr_eq_zero _ fun x => not_le.2 ((mul_neg_of_pos_of_neg k0 (by linarith)).trans_le (Nat.cast_nonneg _))]
    exact (exp_pos _).le
  have mean : k * share ≤ #Qᶜ * (unif (Fin (n / k + 1))).pr (· = bin) := by
    have honest : (#Q + #Qᶜ : ℝ) = n := by exact_mod_cast (card_add_card_compl Q).trans (Fintype.card_fin n)
    rw [pr_unif_eq, Fintype.card_fin, mul_one_div, le_div_iff₀ (Nat.cast_pos.2 (Nat.succ_pos _)), Nat.cast_succ]
    calc _ ≤ k * share * (n / k + 1) := by gcongr; exact Nat.cast_div_le
      _ = n - #Q - k * (#Q / n + k / n) := by rw [hshare]; field_simp; ring
      _ ≤ _ := by linarith [mul_nonneg k0.le (add_nonneg q0 kn.le)]
  have chernoff := (Law.subPoisson_count_iid (unif _) Qᶜ (· = bin)).lower mean (by positivity) (div_pos hε pos).le
  rw [unif_fun, show k * (share - ε) = (1 - ε / share) * (k * share) by field_simp]
  refine chernoff.trans (exp_le_exp.2 (neg_le_neg ?_))
  rw [show (ε / share) ^ 2 * (k * share) / 2 = ε ^ 2 * k / 2 / share by field_simp]
  exact le_div_self (by positivity) pos (by linarith)

/-- One round elects a committee of `k` players in which, whatever it announces, a coalition very probably has nearly
the same share as before. -/
theorem exists_election (hk : 0 < k) (hn : k ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ elect : (Fin n → Fin (n / k + 1)) → Fin k ↪ Fin n, ∀ Q : Finset (Fin n),
      ((unif _).pr fun x => ∃ y ∈ fiber Q x, #Q / n + (k / n + ε) ≤ #{s | elect y s ∈ Q} / k) ≤
        (n + 1) * exp (-(ε ^ 2 * k / 2)) := by
  choose elect bin seated using exists_light_bin hk hn
  refine ⟨elect, fun Q => ?_⟩
  refine le_trans (Law.pr_mono _ fun x ⟨y, hy, many⟩ => ⟨bin y, ?_⟩)
    ((Law.pr_exists_le_card_mul_const _ fun bin => pr_few_honest_le hk hn Q bin hε).trans
      (mul_le_mul_of_nonneg_right (by simpa using Nat.div_le_self n k) (exp_pos _).le))
  -- The honest players of the chosen bin all have seats.
  have honest : #{i ∈ Qᶜ | x i = bin y} ≤ #({s | elect y s ∈ Q} : Finset (Fin k))ᶜ := by
    refine (card_le_card fun i hi => ?_).trans (card_image_le (f := elect y))
    obtain ⟨hQ, hi⟩ : i ∉ Q ∧ x i = bin y := by simpa using hi
    obtain ⟨s, rfl⟩ := seated y i ((hy i hQ).trans hi)
    exact mem_image_of_mem _ (by simpa using hQ)
  have seats : (#{s | elect y s ∈ Q} + #{i ∈ Qᶜ | x i = bin y} : ℝ) ≤ k := by
    exact_mod_cast (Nat.add_le_add_left honest _).trans ((card_add_card_compl _).trans (Fintype.card_fin k)).le
  linarith [(le_div_iff₀ (Nat.cast_pos.2 hk)).1 many]

end CoinFlipping
