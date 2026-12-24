import AESIndependence.Statements
import AESIndependence.Columns
import AESIndependence.Rounds.Halving
import AESIndependence.Rounds.Probabilities
import AESIndependence.Rounds.SuperBox

/-!
# What all the theorems share

Each theorem bounds `Λ`, the factor with which the super boxes mix their columns. Lemma 9.3 bounds `ν`, the cosine
between the input and the output columns. The two numbers give the cost of a halving, and `n (t - 1) + s` halvings give
the theorem.
-/

noncomputable section
namespace AESIndependence
open Equiv
open Subgroup (normalizer)

/-- On `n` bits, `n (t - 1) + s` halvings bring the relative error down to `2 ^ (-s)`. -/
theorem ShrinksBias.pointwiseClose_of_halvings {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] {π : ℕ → Perm V}
    {n t r : ℕ} {s halvings : ℝ} (h : ShrinksBias (withRandomKeys π r) t (2 ^ (-halvings)))
    (card : Fintype.card V = 2 ^ n) (one_le : 1 ≤ t) (enough : n * (t - 1) + s ≤ halvings) :
    PointwiseClose (withRandomKeys π r) t (2 ^ (-s)) := by
  refine (h.pointwiseClose (by positivity) one_le).mono ?_
  rw [card, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add two_pos]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast [one_le]; linarith)

namespace Setting

variable (σ : Setting) {Λ ν c : ℝ}

instance : CharP σ.F 2 := charP_of_card_eq_prime_pow σ.card_word

theorem le_card {b : ℕ} (h : b ≤ σ.b) : 2 ^ b ≤ Fintype.card σ.F := σ.card_word ▸ Nat.pow_le_pow_right two_pos h

theorem card_state : Fintype.card (Fin σ.m → Fin σ.a → σ.F) = 2 ^ σ.n := by
  simp only [Fintype.card_fun, Fintype.card_fin, σ.card_word, n, k]
  ring

theorem t_add_two_le : σ.t + 2 ≤ 2 ^ σ.n := by
  have : σ.t ≤ 2 ^ σ.n - 2 := σ.t_le
  have := σ.two_le_t
  omega

theorem one_le_m : 1 ≤ σ.m := Nat.pos_of_ne_zero fun h => by simpa [n, k, h] using σ.t_add_two_le

theorem halvings_nonneg : 0 ≤ σ.halvings :=
  add_nonneg (mul_nonneg σ.n.cast_nonneg (sub_nonneg.2 (Nat.one_le_cast.2 (one_le_two.trans σ.two_le_t)))) σ.s_pos.le

/-- Every super box mixes its column with the factor `Λ`. -/
def SuperBoxesMix (Λ : ℝ) : Prop := ∀ c, Mixes (σ.cipher.superBox c) σ.t (alternatingGroup _) Λ

/-- The group `B_in` of the even permutations of each input column. -/
abbrev columnGroup : Subgroup (Perm (Fin σ.m → Fin σ.a → σ.F)) := each _ (alternatingGroup _)

/-- The cosine between the groups of the input and of the output columns is at most `ν`. -/
def ColumnsCosLE (ν : ℝ) : Prop :=
  CosLE (alternatingGroup _) σ.columnGroup (after (moveWords σ.cipher.shuffle)⁻¹ σ.columnGroup) ν

variable {σ}

/-- Lemma 9.3, for words with at least `x²` values. -/
theorem columnsCosLE (connected : Connected σ.cipher.shuffle) (x : ℕ) (hx : x ^ 2 ≤ Fintype.card σ.F) (d : ℝ)
    (hd : d = 3 ∨ d = 2 ∧ Even σ.a) (ν : ℝ) (hν : 4 ≤ x ∧ 1 - (1 - d / x) * (1 - 3 / (2 * x ^ 2)) ≤ ν := by norm_num) :
    σ.ColumnsCosLE ν := by
  let _ := ZMod.algebra σ.F 2
  refine (cosLE_columns σ.card_word σ.four_le_b σ.one_le_m σ.two_le_a connected).mono (le_trans ?_ hν.2)
  have four : (4 : ℝ) ≤ x := mod_cast hν.1
  have hq : (x : ℝ) ^ 2 ≤ Fintype.card σ.F := mod_cast hx
  obtain ⟨parity, pos, three⟩ : (2 + σ.a % 2 : ℕ) ≤ d ∧ 0 ≤ d ∧ d ≤ 3 := by
    obtain rfl | ⟨rfl, half, even⟩ := hd
    · exact ⟨mod_cast (by omega : 2 + σ.a % 2 ≤ 3), by norm_num⟩
    · exact ⟨mod_cast (by omega : 2 + σ.a % 2 ≤ 2), by norm_num⟩
  have first := div_le_div₀ pos parity (show (0 : ℝ) < x by linarith) (Real.le_sqrt_of_sq_le hq)
  have second : 3 / (2 * Fintype.card σ.F : ℝ) ≤ 3 / (2 * x ^ 2) := by gcongr
  have first_le : d / x ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have second_le : 3 / (2 * x ^ 2 : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
  exact sub_le_sub_left (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)) 1

/-- The cosine between the columns and the rows of AES. -/
theorem columnsCosLE_bytes (connected : Connected σ.cipher.shuffle) (ha : σ.a = 4) (hb : σ.b = 8) :
    σ.ColumnsCosLE 0.1302 :=
  columnsCosLE connected 16 (σ.le_card hb.ge) 2 (.inr ⟨rfl, 2, ha⟩) 0.1302

theorem twoDivisions (boxes : σ.SuperBoxesMix Λ) (angle : σ.ColumnsCosLE ν) (hΛ : Λ ^ 2 ≤ 1) :
    TwoDivisions σ.cipher.round σ.t σ.columnGroup Λ ν := by
  have keys : translations (Fin σ.m → Fin σ.a → σ.F) ≤ normalizer σ.columnGroup := fun π hπ => by
    obtain ⟨g, -, rfl⟩ := mem_each.1 (each_translations.ge hπ)
    exact layer_normalizes g
  have output : after σ.cipher.round⁻¹ σ.columnGroup = after (moveWords σ.cipher.shuffle)⁻¹ σ.columnGroup := by
    ext π
    rw [mem_after, mem_after, Subgroup.mem_normalizer_iff.1
      (mul_mem (layer_normalizes fun c => (σ.cipher.mix c).toEquiv)
        (layer_normalizes fun c => layer (σ.cipher.sbox c))) _]
    simp [Cipher.round, mul_assoc]
  refine ⟨σ.cipher.mixes_two_rounds hΛ boxes, output ▸ angle, hΛ, keys,
    fun u hu => Subgroup.mem_normalizer_iff.2 fun π => ?_⟩
  rw [output, mem_after, mem_after,
    Subgroup.mem_normalizer_iff.1 (keys ((inv_mem (moveWords_normalizes σ.cipher.shuffle) u).1 hu)) _]
  simp [mul_assoc]

theorem CloseAfter.mono {r r' : ℝ} (h : σ.CloseAfter r) (le : r ≤ r') : σ.CloseAfter r' := fun n hn => h n (le.trans hn)

theorem closeAfter (h : HalvesEvery σ.cipher.round σ.t c) : σ.CloseAfter (2 + c * σ.halvings) := fun r hr =>
  have halved : ShrinksBias (σ.cipher.rounds r) σ.t (2 ^ (-σ.halvings)) :=
    Mixes.shrinksBias (by rw [List.map_const', List.length_range]; exact h r _ σ.halvings_nonneg hr) (by positivity)
      (σ.t_add_two_le.trans σ.card_state.ge)
  halved.pointwiseClose_of_halvings σ.card_state (one_le_two.trans σ.two_le_t) le_rfl

theorem closeAfter_linear (h : HalvesEvery σ.cipher.round σ.t c) (hc : 2 ≤ c) :
    σ.CloseAfter (c * (σ.n * σ.t + σ.s)) := by
  have : (1 : ℝ) ≤ σ.n := Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h => by simpa [h] using σ.t_add_two_le)
  exact (closeAfter h).mono (by rw [halvings]; nlinarith)

end Setting
end AESIndependence
