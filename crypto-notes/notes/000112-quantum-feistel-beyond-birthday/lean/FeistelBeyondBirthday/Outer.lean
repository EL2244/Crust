import FeistelBeyondBirthday.Statements
import FeistelBeyondBirthday.ListRecovery
import FeistelBeyondBirthday.Outer.GoodKeys
import FeistelBeyondBirthday.Outer.Spreading
import Shared.LinearAlgebra.GrowthTactic
import Shared.Probability.Part

/-! # Almost every key is good, and good keys spread every tuple (Lemmas 11.4 and 12.2)

By list recovery the rounds expand, and by a union bound they have few coincidences. Together these give every set of plaintexts many
members that read entries alone. So a tuple can be peeled in few phases, and then no tuple of ciphertexts is much too likely. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Filter Finset Function

open Outer

variable {ε : ℝ} {r : ℕ}

/-- After `48 / ε` rounds, the second term in list recovery has dropped below 1. -/
theorem ListRecoverable.expands {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {key : Fin r → G → G} {Δ : ℝ}
    (h : ListRecoverable key Δ) (hΔ : 0 ≤ Δ) {J : ℕ} (hJ : 48 ≤ J * ε) : Expands key ((Fintype.card G : ℝ) ^ (1 - ε)) Δ J := by
  intro m P T pos small rounds hP narrow
  have hB : (1 : ℝ) ≤ Fintype.card G := Nat.one_le_cast.2 Fintype.card_pos
  refine (h m P T rounds narrow).trans (mul_le_mul_of_nonneg_left (max_le le_rfl ?_) hΔ)
  generalize (Fintype.card G : ℝ) = B at *
  have sparse : m / B ≤ B ^ (-ε) := by
    rwa [div_le_iff₀ (by positivity), ← Real.rpow_add_one (by positivity), neg_add_eq_sub]
  calc B ^ 2 * (m / B) ^ (#P / 24 : ℝ) ≤ B ^ 2 * (B ^ (-ε)) ^ (#P / 24 : ℝ) := by gcongr
    _ = B ^ ((2 : ℕ) + -ε * (J / 24)) := by
      rw [Real.rpow_add (by positivity), Real.rpow_natCast, Real.rpow_mul (by positivity), hP]
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hB (by push_cast; linarith)
    _ ≤ m := Nat.one_le_cast.2 pos

theorem most_keys_have_few_coincidences (r : ℕ) {η : ℝ} {J : ℕ} (hε : 0 < ε) (hη : η < ε / 8) (pos : 0 < J) (hJ : 48 ≤ J * ε) :
    ∀ᶠ b : ℕ in atTop, ((unif (Fin r → Word b → Word b)).pr fun key =>
      ¬FewCoincidences key (((2 : ℝ) ^ b) ^ η) J (J * ((2 : ℝ) ^ b) ^ (1 - ε))) ≤ 2 * (1 / ((2 : ℝ) ^ b) ^ 4) := by
  have large (C a : ℝ) (ha : 0 < a) : ∀ᶠ b : ℕ in atTop, C ≤ ((2 : ℝ) ^ b) ^ a :=
    ((tendsto_rpow_atTop ha).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually_ge_atTop C
  filter_upwards [large ((Real.exp 1 * r) ^ 3 * J) (ε / 2 - η * 4) (by linarith), large 2 _ (half_pos hε)] with b constant two
  have size : (Fintype.card (Word b) : ℝ) = 2 ^ b := by simp
  have hB : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ one_le_two
  generalize (2 : ℝ) ^ b = B at *
  have hB0 : 0 < B := by linarith
  refine (pr_not_fewCoincidences_le (y := B ^ (-(ε / 2))) pos (by positivity) ?_ ?_).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  · calc _ = (Real.exp 1 * r) ^ 3 * J * (B ^ (η * (4 : ℕ)) * B ^ (1 - ε) * B ^ (-1 : ℝ)) := by
          rw [size, Real.rpow_mul hB0.le, Real.rpow_natCast, Real.rpow_neg hB0.le, Real.rpow_one]; ring
      _ ≤ B ^ (ε / 2 - η * 4) * (B ^ (η * (4 : ℕ)) * B ^ (1 - ε) * B ^ (-1 : ℝ)) :=
          mul_le_mul_of_nonneg_right constant (by positivity)
      _ = _ := by simp only [← Real.rpow_add hB0]; congr 1; push_cast; ring
  · rw [Real.rpow_neg hB0.le, ← one_div]
    exact one_div_le_one_div_of_le two_pos two
  · rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hB0.le, one_div, ← Real.rpow_neg hB0.le]
    exact Real.rpow_le_rpow_of_exponent_le hB (by push_cast; linarith)

/-- Almost every key is orderly in both directions, for windows of `⌈48 / ε⌉` rounds and with a loss that is a power of `b`. -/
theorem most_keys_are_orderly (hε : 0 < ε) (r : ℕ) : ∃ k : ℕ, ∀ᶠ b : ℕ in atTop,
    ((unif (Fin r → Word b → Word b)).pr fun key => ¬(Orderly key (((2 : ℝ) ^ b) ^ (1 - ε)) (b ^ k) ⌈48 / ε⌉₊ ∧
      Orderly (reverse key) (((2 : ℝ) ^ b) ^ (1 - ε)) (b ^ k) ⌈48 / ε⌉₊)) ≤ 1 / ((2 : ℝ) ^ b) ^ 3 := by
  have pos : 0 < ⌈48 / ε⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hJ : 48 ≤ ⌈48 / ε⌉₊ * ε := (div_le_iff₀ hε).1 (Nat.le_ceil _)
  generalize ⌈48 / ε⌉₊ = J at *
  obtain ⟨k, hk⟩ := most_keys_listRecoverable r
  have large : ∀ᶠ b : ℕ in atTop, (b : ℝ) ^ k ≤ ((2 : ℝ) ^ b) ^ (ε / 16) ∧ 6 ≤ (2 : ℝ) ^ b := by growth
  refine ⟨k, ?_⟩
  filter_upwards [hk 4, most_keys_have_few_coincidences r hε (by linarith : ε / 16 < ε / 8) pos hJ, large]
    with b recover few ⟨slack, six⟩
  have size : (Fintype.card (Word b) : ℝ) = 2 ^ b := by simp
  let fine (key : Fin r → Word b → Word b) := Orderly key (((2 : ℝ) ^ b) ^ (1 - ε)) (b ^ k) J
  have forwards : ((unif _).pr fun key => ¬fine key) ≤ 1 / ((2 : ℝ) ^ b) ^ 4 + 2 * (1 / ((2 : ℝ) ^ b) ^ 4) :=
    (Law.pr_le_add _ fun key bad => (not_and_or.1 bad).imp
      (mt fun h => by simpa only [size] using ListRecoverable.expands h (by positivity) hJ)
      (mt fun h => FewCoincidences.anti h slack)).trans (add_le_add recover few)
  have backwards : ((unif _).pr fun key => ¬fine (reverse key)) = (unif _).pr fun key => ¬fine key :=
    pr_unif_comp (law_bijective reverse_involutive.bijective) fun key => ¬fine key
  calc _ ≤ ((unif _).pr fun key => ¬fine key) + (unif _).pr fun key => ¬fine (reverse key) :=
        Law.pr_le_add _ fun key bad => not_and_or.1 bad
    _ ≤ 6 * (1 / ((2 : ℝ) ^ b) ^ 4) := by linarith
    _ ≤ 2 ^ b * (1 / ((2 : ℝ) ^ b) ^ 4) := mul_le_mul_of_nonneg_right six (by positivity)
    _ = _ := by rw [pow_succ' _ 3, mul_one_div, ← div_div, div_self (by positivity)]

/-- A key is good if its first rounds are. -/
theorem IsGoodKey.of_castAdd {G : Type} [AddCommGroup G] {s : ℕ} {key : Fin (r + s) → G → G} {D : ℝ}
    (good : IsGoodKey D fun i => key (Fin.castAdd s i)) : IsGoodKey D key := fun T hT hD => by
  obtain ⟨x, hx, h, hr, alone⟩ := good T hT hD
  exact ⟨x, hx, h, by omega, by simpa only [entry, firstRounds_castAdd _ key hr.le] using alone⟩

/-- Bad keys have probability at most `1 / B ^ 3`. -/
theorem pr_isGoodKey (hε : 0 < ε) : ∀ᶠ b : ℕ in atTop, ∀ r : ℕ, 10 * ⌈48 / ε⌉₊ + 2 ≤ r →
    1 - 1 / ((2 : ℝ) ^ b) ^ 3 ≤ (unif (Fin r → Word b → Word b)).pr (IsGoodKey (((2 : ℝ) ^ b) ^ (1 - ε))) := by
  obtain ⟨k, hk⟩ := most_keys_are_orderly hε (10 * ⌈48 / ε⌉₊ + 2)
  filter_upwards [hk] with b rare r hr
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Law.pr_not, ← pr_unif_comp (law_restrict (Fin.castAdd_injective _ s))] at rare
  exact (sub_le_comm.1 rare).trans (Law.pr_mono _ fun key h =>
    (isGoodKey_of_orderly h.1 h.2 (by positivity) (Nat.ceil_pos.2 (by positivity)) le_rfl).of_castAdd)

/-- **Almost every key is good** (Lemma 11.4). -/
theorem most_keys_are_good : MostKeysAreGood := fun ε hε _ => by
  filter_upwards [pr_isGoodKey hε] with b likely r hr
  exact le_trans (sub_le_sub_left
    (one_div_le_one_div_of_le (by positivity) (le_self_pow₀ (one_le_pow₀ one_le_two) three_ne_zero)) 1) (likely r hr)

/-- Under almost every key, a fraction `b ^ (-k)` of every set of up to `B ^ (1 - ε)` plaintexts is alone in two rounds in a row. -/
theorem most_keys_peel (hε : 0 < ε) (hr : 18 * ⌈48 / ε⌉₊ + 4 ≤ r) : ∃ k : ℕ, ∀ᶠ b : ℕ in atTop,
    ((unif (Fin r → Word b → Word b)).pr fun key => ¬Peels key (((2 : ℝ) ^ b) ^ (1 - ε)) (b ^ k)) ≤ 1 / ((2 : ℝ) ^ b) ^ 3 := by
  obtain ⟨k, hk⟩ := most_keys_are_orderly hε r
  refine ⟨k + 1, ?_⟩
  filter_upwards [hk, eventually_ge_atTop r] with b rare long
  refine (Law.pr_mono _ fun key => mt fun h => ?_).trans rare
  exact (peels_of_orderly h.1 h.2 (by positivity) (Nat.ceil_pos.2 (by positivity)) hr).mono (by rw [pow_succ]; gcongr)

/-- The cipher `μ` sends `t` distinct plaintexts to any given ciphertexts with probability at most `(Δ / N) ^ t`. -/
def Spreads {V : Type} [Fintype V] (μ : Law (Perm V)) (t : ℕ) (Δ : ℝ) : Prop :=
  ∀ X Y : Fin t → V, X.Injective → (μ.pr fun π => π ∘ X = Y) ≤ (Δ / Fintype.card V) ^ t

theorem Spreads.mono {V : Type} [Fintype V] {μ : Law (Perm V)} {t : ℕ} {Δ Δ' : ℝ} (h : Spreads μ t Δ) (pos : 0 ≤ Δ) (le : Δ ≤ Δ') :
    Spreads μ t Δ' := fun X Y hX => (h X Y hX).trans (by gcongr)

/-- **The spreading part** (Lemma 12.2). Once the bad keys are discarded, `18 ⌈48 / ε⌉ + 4` rounds spread every tuple evenly, up to a
power of `b` for each plaintext. -/
theorem outer_part {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {r : ℕ} (hr : 18 * ⌈48 / ε⌉₊ + 4 ≤ r) : ∃ k : ℕ, ∀ᶠ b : ℕ in atTop,
    ∃ μ, Close (1 / ((2 : ℝ) ^ b) ^ 3) (balanced b r) μ ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ ((2 : ℝ) ^ b) ^ (1 - ε) → Spreads μ t (b ^ k) := by
  obtain ⟨k, hk⟩ := most_keys_peel hε hr
  have large : ∀ᶠ b : ℕ in atTop, 1 / ((2 : ℝ) ^ b) ^ 3 ≤ 1 / 2 ∧
      ((2 : ℝ) ^ b) ^ (1 - ε) < Real.exp (b ^ 2) ∧ 2 * (r : ℝ) ≤ b ∧ 0 < b := by growth
  refine ⟨k + 3, ?_⟩
  filter_upwards [hk, large] with b rare ⟨half, enough, slack, pos⟩
  have size : (Fintype.card (Word b) : ℝ) = 2 ^ b := by simp
  have hB : (0 : ℝ) < 2 ^ b := by positivity
  generalize (2 : ℝ) ^ b = B at *
  let good (key : Fin r → Word b → Word b) := Peels key (B ^ (1 - ε)) (b ^ k)
  refine ⟨((unif _).cond good).map (network feistelRound), ((close_cond _ good).mono rare).map _, fun t ht hD X Y hX => ?_⟩
  have likely : 1 / 2 ≤ (unif _).pr good := by linarith [(unif _).pr_not good]
  have spread := pr_peels_and_maps_le (r := r) (K := b ^ k) (p := b ^ (k + 2)) (by positivity) hD
    (enough.trans_eq (by push_cast; congr 1; field_simp; ring)) hX Y
  rw [Law.pr_map, Law.pr_cond (by linarith), Fintype.card_prod, Nat.cast_mul, ← sq]
  rw [size, Nat.cast_pow] at spread
  rw [size]
  calc _ ≤ (b ^ (k + 2) * r / B ^ 2) ^ t / (1 / 2) := by gcongr
    _ = 2 * (b ^ (k + 2) * r / B ^ 2) ^ t := by rw [div_div_eq_mul_div, div_one, mul_comm]
    _ ≤ 2 ^ t * (b ^ (k + 2) * r / B ^ 2) ^ t := by gcongr; exact le_self_pow₀ one_le_two (by omega)
    _ ≤ (b ^ (k + 3) / B ^ 2) ^ t := by
      rw [← mul_pow, ← mul_div_assoc, mul_left_comm, pow_succ _ (k + 2)]
      gcongr

end FeistelBeyondBirthday
