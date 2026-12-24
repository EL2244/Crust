import FeistelBeyondBirthday.Statements
import FeistelBeyondBirthday.Networks
import FeistelBeyondBirthday.Degree.Independence
import Shared.Probability.RandomSubsets
import Shared.LinearAlgebra.GrowthTactic

/-! # Exact independence needs `1 / ε` rounds (Section 4 and Proposition 7.3)

Fix any key, and mark `m` random entries in each table. If `m` is large enough, the plaintexts that read only marked entries
outnumber those entries. The marked entries determine these plaintexts and their ciphertexts, so a part of the codebook has a very
short description. That almost never happens to an independent cipher.

The argument applies to any network whose rounds read one entry each. The block `x` reads the entry `index x`. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Filter Finset Function

section OneEntryInEachRound
variable {U G V : Type} {r m D : ℕ} {round : (U → G) → Perm V} {index : V → U}

/-- On the block `x`, the round looks only at the entry `index x` of its table. -/
def ReadsOneEntry (round : (U → G) → Perm V) (index : V → U) : Prop := ∀ x, DependsOn (round · x) {index x}

/-- A ciphertext is determined by the entries that its plaintext reads. -/
theorem ReadsOneEntry.firstRounds_eq (reads : ReadsOneEntry round index) {key key' : Fin r → U → G} {x : V}
    (same : ∀ h : Fin r, key' h (index (firstRounds round key h x)) = key h (index (firstRounds round key h x))) (h : ℕ) :
    firstRounds round key' h x = firstRounds round key h x := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [firstRounds, firstRounds, Perm.mul_apply, Perm.mul_apply, ih]
    split_ifs with hr
    exacts [reads _ fun _ e => e ▸ same ⟨h, hr⟩, rfl]

/-- A short description: `marked` lists `m` entries of each table with their contents, and `2 r m` plaintexts read no others. -/
def Describes (round : (U → G) → Perm V) (index : V → U) (marked : Fin r → Fin m → U × G) (key : Fin r → U → G) : Prop :=
  (∀ h i, key h (marked h i).1 = (marked h i).2) ∧
    ∃ T : Finset V, #T = 2 * (r * m) ∧ ∀ x ∈ T, ∀ h : Fin r, ∃ i, (marked h i).1 = index (firstRounds round key h x)

variable [Fintype V]

/-- An independent cipher is unlikely to fit a given description. -/
theorem ReadsOneEntry.pr_describes_le (reads : ReadsOneEntry round index) {ν : Law (Perm V)} (hν : WiseIndependent D ν)
    (hD : 2 * (r * m) ≤ D) (half : 2 * D ≤ Fintype.card V) (marked : Fin r → Fin m → U × G) :
    (ν.pr fun π => ∃ key, Describes round index marked key ∧ network round key = π) ≤ (2 / Fintype.card V) ^ (2 * (r * m)) := by
  by_cases some : ∃ key, Describes round index marked key
  · obtain ⟨key, contents, T, size, inside⟩ := some
    refine (ν.pr_mono ?_).trans (size ▸ hν.pr_agree_le (network round key) (T := T) (by omega) (by omega))
    rintro _ ⟨key', ⟨contents', -⟩, rfl⟩ x hx
    refine reads.firstRounds_eq (fun h => ?_) r
    obtain ⟨i, hi⟩ := inside x hx h
    rw [← hi, contents, contents']
  · rw [ν.pr_eq_zero fun π ⟨key, h, _⟩ => some ⟨key, h⟩]
    positivity

variable [Fintype U]

/-- Every key has a short description, since on average `N (m / B) ^ r` plaintexts read only marked entries. -/
theorem exists_describes (hm : m ≤ Fintype.card U) (many : 2 * (r * m) ≤ Fintype.card V * (m / Fintype.card U : ℝ) ^ r)
    (key : Fin r → U → G) : ∃ marked : Fin r → Fin m → U × G, Describes round index marked key := by
  classical
  have nonempty : (powersetCard m (univ : Finset U)).Nonempty := powersetCard_nonempty.2 hm
  let inside (x : V) (E : Fin r → Finset U) : Prop := ∀ h : Fin r, index (firstRounds round key h x) ∈ E h
  let marks := (unifOn _ nonempty).iid (Fin r)
  have chance (x : V) : marks.pr (inside x) = (m / Fintype.card U : ℝ) ^ r := by
    refine (Law.pr_pi_forall _ fun (h : Fin r) (E : Finset U) => index (firstRounds round key h x) ∈ E).trans ?_
    simp only [pr_powersetCard_mem nonempty (mem_univ _), prod_const, card_univ, Fintype.card_fin]
  obtain ⟨E, hE, average⟩ := marks.exists_mem_ex_le fun E => #{x | inside x E}
  simp only [Law.ex_card_filter, chance, sum_const, card_univ, nsmul_eq_mul] at average
  obtain ⟨T, hT, size⟩ := exists_subset_card_eq (s := {x | inside x E}) (n := 2 * (r * m)) (by exact_mod_cast many.trans average)
  let list (h : Fin r) : E h ≃ Fin m := equivFinOfCardEq (by simpa using Law.mem_support_pi.1 hE h)
  exact ⟨fun h i => ((list h).symm i, key h ((list h).symm i)), fun _ _ => rfl, T, size,
    fun x hx h => ⟨list h ⟨_, (mem_filter.1 (hT hx)).2 h⟩, by simp⟩⟩

/-- Marking a fraction `p = (4 r / q) ^ (1 / (r - 1))` of the entries is enough. -/
theorem exists_number_of_marks {B q : ℕ} (hq : 0 < q) (hB : q ≤ B) (hr : 2 ≤ r)
    (large : 4 * r * B * (4 * r / q : ℝ) ^ (1 / (r - 1) : ℝ) ≤ D) (half : 2 * D ≤ B * q) :
    ∃ m, 0 < m ∧ m ≤ B ∧ 2 * (r * m) ≤ D ∧ 2 * (r * m) ≤ B * q * (m / B : ℝ) ^ r := by
  have hB0 : 0 < B := hq.trans_le hB
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have split (x : ℝ) : x ^ r = x ^ (r - 1) * x := (pow_sub_one_mul (by omega) x).symm
  have power : ((4 * r / q : ℝ) ^ (1 / (r - 1) : ℝ)) ^ (r - 1) * q = 4 * r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_pred (by omega), one_div_mul_cancel (by linarith),
      Real.rpow_one, div_mul_cancel₀ _ (by positivity)]
  have hp : 0 < (4 * r / q : ℝ) ^ (1 / (r - 1) : ℝ) := by positivity
  generalize (4 * r / q : ℝ) ^ (1 / (r - 1) : ℝ) = p at *
  have hp1 : p ≤ 1 := (pow_le_one_iff_of_nonneg hp.le (by omega : r ≠ 0)).1 <| by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < B * q)
    rw [← power] at large
    rw [split]
    linarith [(by exact_mod_cast (by omega : D ≤ B * q) : (D : ℝ) ≤ B * q)]
  have one : 1 ≤ B * p := by
    have := mul_le_mul (pow_le_of_le_one hp.le hp1 (by omega : r - 1 ≠ 0)) (Nat.cast_le.2 hB) q.cast_nonneg hp.le
    linarith
  refine ⟨⌈B * p⌉₊, Nat.ceil_pos.2 (by linarith), Nat.ceil_le.2 (mul_le_of_le_one_right B.cast_nonneg hp1), ?_, ?_⟩
  · have := Nat.ceil_lt_add_one (by linarith : 0 ≤ B * p)
    exact_mod_cast (by nlinarith : (2 * (r * ⌈B * p⌉₊) : ℝ) ≤ D)
  · have fraction : p ≤ ⌈B * p⌉₊ / B := (le_div_iff₀' (by positivity)).2 (Nat.le_ceil _)
    calc (2 * (r * ⌈B * p⌉₊) : ℝ) ≤ p ^ (r - 1) * q * ⌈B * p⌉₊ := by rw [power, mul_assoc]; gcongr; norm_num
      _ ≤ (⌈B * p⌉₊ / B : ℝ) ^ (r - 1) * q * ⌈B * p⌉₊ := by gcongr
      _ = _ := by rw [split]; field_simp

variable [Fintype G] [Nonempty G]

/-- Proposition 7.3, for any network that reads one entry in each round, and any distribution of the keys. -/
theorem ReadsOneEntry.far_from_independent (reads : ReadsOneEntry round index) (keys : Law (Fin r → U → G))
    (hV : Fintype.card V = Fintype.card U * Fintype.card G) (hU : Fintype.card G ≤ Fintype.card U) (hr : 2 ≤ r)
    (large : 4 * r * Fintype.card U * (4 * r / Fintype.card G : ℝ) ^ (1 / (r - 1) : ℝ) ≤ D)
    (half : D ≤ (Fintype.card V / 2 : ℝ)) {ν : Law (Perm V)} (hν : WiseIndependent D ν) :
    1 - 4 / Fintype.card V ≤ statDist (keys.map (network round)) ν := by
  replace half : 2 * D ≤ Fintype.card V := by exact_mod_cast (le_div_iff₀' two_pos).1 half
  obtain ⟨m, pos, hm, hD, many⟩ := exists_number_of_marks Fintype.card_pos hU hr large (hV ▸ half)
  have hrm : r * m ≠ 0 := by positivity
  have four : (4 : ℝ) ≤ Fintype.card V := by norm_cast; omega
  let short (π : Perm V) : Prop :=
    ∃ (marked : Fin r → Fin m → U × G) (key : _), Describes round index marked key ∧ network round key = π
  have always : (keys.map (network round)).pr short = 1 := keys.pr_eq_one fun key =>
    (exists_describes hm (by rwa [hV, Nat.cast_mul]) key).imp fun _ h => ⟨key, h, rfl⟩
  have rarely : ν.pr short ≤ 4 / Fintype.card V :=
    calc ν.pr short ≤ Fintype.card (Fin r → Fin m → U × G) * (2 / Fintype.card V : ℝ) ^ (2 * (r * m)) :=
          ν.pr_exists_le_card_mul_const (reads.pr_describes_le hν hD half)
      _ = (4 / Fintype.card V) ^ (r * m) := by
          simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, ← hV, Nat.cast_pow]
          rw [← pow_mul', pow_mul _ 2, ← mul_pow]
          congr 1
          field_simp
          norm_num
      _ ≤ _ := pow_le_of_le_one (by positivity) (div_le_one_of_le₀ four (by positivity)) hrm
  linarith [(close_statDist (keys.map (network round)) ν).pr_le short]

end OneEntryInEachRound

/-- **Proposition 7.3.** -/
theorem limit_on_independence : LimitOnIndependence := by
  intro b n r D hn hr q B N large half ν hν
  have reads : ReadsOneEntry (contractingRound (G := Word b) (n := n)) Fin.tail := fun x f f' same => by
    simp only [contractingRound, coe_fn_mk, same _ rfl]
  have := reads.far_from_independent (unif (Fin r → _)) (by simp [pow_succ])
    (by simpa using Nat.le_self_pow (by omega) _) hr (by simpa using large) (by simpa using half) hν
  simpa [contracting] using this

/-- With at most `1 / ε` rounds, a balanced network is far from every `B ^ (1 - ε)`-wise independent cipher. -/
theorem too_few_rounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∀ᶠ b : ℕ in atTop, ∀ r : ℕ, r ≤ 1 / ε →
    ∀ ν, WiseIndependent ⌊((2 : ℝ) ^ b) ^ (1 - ε)⌋₊ ν → 1 - 1 / 2 ^ b ≤ statDist (balanced b r) ν := by
  obtain ⟨R, hR, below, above⟩ : ∃ R : ℕ, 2 ≤ R ∧ 1 / ε ≤ R ∧ R < 1 / ε + 1 :=
    ⟨⌈1 / ε⌉₊, Nat.lt_ceil.2 (by simpa using one_lt_one_div hε hε1), Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have gap : ε < 1 / (R - 1) := (lt_one_div hε (by linarith)).2 (by linarith)
  have large (c θ : ℝ) (hc : 0 < c) (hθ : ε < θ) : ∀ᶠ B : ℕ in atTop,
      c * B * (c / B) ^ θ ≤ ⌊(B : ℝ) ^ (1 - ε)⌋₊ ∧ ⌊(B : ℝ) ^ (1 - ε)⌋₊ ≤ (B * B / 2 : ℝ) ∧ (4 / (B * B) : ℝ) ≤ 1 / B := by
    growth
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))).eventually (large (4 * R) _ (by positivity) gap)]
    with b ⟨large, half, small⟩ r hr ν hν
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.cast_le.1 (hr.trans below))
  have reads : ReadsOneEntry (feistelRound (G := Word b)) Prod.snd := fun x f f' same => by
    simp only [feistelRound, coe_fn_mk, same _ rfl]
  -- Further rounds, added to both ciphers, can only bring them closer.
  calc (1 - 1 / 2 ^ b : ℝ) ≤ 1 - 4 / Fintype.card (Word b × Word b) := sub_le_sub_left (by simpa using small) 1
    _ ≤ statDist (balanced b (r + s)) (andThen ν (balanced b s)) :=
      reads.far_from_independent _ (Fintype.card_prod _ _) le_rfl hR (by simpa using large) (by simpa using half) (hν.andThen _)
    _ ≤ statDist (balanced b r) ν := balanced_add b r s ▸ statDist_bind_le _ _ _

end FeistelBeyondBirthday
