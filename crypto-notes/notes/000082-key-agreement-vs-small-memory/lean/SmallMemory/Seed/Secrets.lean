import SmallMemory.Ideal.Protocol
import SmallMemory.Seed.Coins
import Shared.Probability.Birthday

/-!
# The secrets that come from a uniform hash are nearly ideal

This is the second half of the proof of Lemma 6.1. The tokens are uniform, each injection is close to uniform, and all of them are
independent, because each input of the hash says which level, vertex and kind of secret it is for.
-/

noncomputable section
namespace SmallMemory.Seed
open Finset SwapOrNot
variable {n h : ℕ}

/-- The secrets of the vertices that exist. -/
abbrev TreeSecrets (n h : ℕ) := ∀ t : Fin (h + 1),
  (Fin (width n h t) → ZMod (size n h t) → ZMod (size n h (t + 1))) × (Fin (width n h t) → ZMod (size n h (t + 1)) → Word n)

/-- Forgets the values outside the tree. -/
def inTree (S : Secrets n h) : TreeSecrets n h := fun t => (fun v => S.name t v, fun v => S.token t v)

/-! ## Sizes -/

/-- The distance of one shuffle from uniform: it has at most `n + 1` stages, of `8 w` rounds on at most `2 N` points. -/
def shuffleError (n : ℕ) : ℝ :=
  (n + 1) * (8 * n ^ 2 * (2 ^ (n + 1) / 4 ^ n ^ 2) + 2 * 2 ^ (n + 1) * error (2 ^ (n + 1)) (8 * n ^ 2))

theorem width_le_sq (hh : 20 * h ≤ n) (t : ℕ) : width n h t ≤ 2 ^ (n + 1) * 2 ^ (n + 1) :=
  (width_le t).trans <| Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans' n.le_succ) <|
    (pow_mul 2 2 h).ge.trans (Nat.pow_le_pow_right two_pos (by omega))

/-- Every number in one of Bob's inputs is at most `8 (2 N)²`, and so fits in a word. -/
theorem fits (hn : 40 ≤ n) {a : ℕ} (small : a ≤ 8 * (2 ^ (n + 1) * 2 ^ (n + 1))) : a < 2 ^ n ^ 2 :=
  calc a ≤ 2 ^ (2 * n + 5) := small.trans_eq (by ring)
    _ < _ := Nat.pow_lt_pow_right one_lt_two (by nlinarith)

theorem fits_of_le (hn : 40 ≤ n) {a : ℕ} (small : a ≤ 2 ^ (n + 1)) : a < 2 ^ n ^ 2 :=
  fits hn (by have := Nat.le_mul_self (2 ^ (n + 1)); omega)

/-- The errors of all the shuffles together are at most `(2 N)⁸ / 3 ^ w`, which is less than `2 ^ (-w)`. -/
theorem sum_shuffleError_le (hn : 40 ≤ n) (hh : 20 * h ≤ n) :
    ∑ t : Fin (h + 1), width n h t * shuffleError n ≤ 1 / 2 ^ n ^ 2 := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, 2 ^ (n + 1) = B := ⟨_, rfl⟩
  have stages : (n + 1 : ℝ) ≤ B := by rw [← hB]; exact_mod_cast Nat.lt_two_pow_self.le
  have large : (40 : ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < B := by linarith
  have levels : (h + 1 : ℝ) ≤ B := stages.trans' (by exact_mod_cast (by omega : h + 1 ≤ n + 1))
  have vertices (t : ℕ) : (width n h t : ℝ) ≤ B * B := by rw [← hB]; exact_mod_cast width_le_sq hh t
  have mixing : error (2 ^ (n + 1)) (8 * n ^ 2) ≤ B / 3 ^ n ^ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [Nat.cast_pow, Nat.cast_ofNat, hB, pow_mul, div_pow B, pow_right_comm (3 : ℝ), div_eq_mul_inv (B ^ 2), ← inv_pow, sq B]
    gcongr ?_ * _ * ?_ ^ _
    exacts [by linarith, by norm_num]
  have one : shuffleError n ≤ B ^ 5 / 3 ^ n ^ 2 :=
    calc shuffleError n ≤ B * (8 * B ^ 2 * (B / 3 ^ n ^ 2) + B * B * (B / 3 ^ n ^ 2)) := by
          have : 0 ≤ error (2 ^ (n + 1)) (8 * n ^ 2) := Real.sqrt_nonneg _
          rw [shuffleError, hB]
          gcongr <;> linarith
      _ = 9 * B ^ 4 / 3 ^ n ^ 2 := by ring
      _ ≤ _ := by rw [pow_succ' B 4]; gcongr; linarith
  have few : B ^ 8 ≤ (3 / 2) ^ n ^ 2 :=
    calc B ^ 8 ≤ ((3 / 2) ^ 16) ^ (n + 1) := by rw [← hB, pow_right_comm]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by have := Nat.mul_le_mul_right n hn; rw [sq]; omega)
  calc ∑ t : Fin (h + 1), width n h t * shuffleError n ≤ ∑ _t : Fin (h + 1), B * B * (B ^ 5 / 3 ^ n ^ 2) :=
        sum_le_sum fun t _ => mul_le_mul (vertices t) one (by unfold shuffleError error; positivity) (by positivity)
    _ ≤ B * (B * B * (B ^ 5 / 3 ^ n ^ 2)) := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
      gcongr
    _ = B ^ 8 / 3 ^ n ^ 2 := by ring
    _ ≤ (3 / 2) ^ n ^ 2 / 3 ^ n ^ 2 := by gcongr
    _ = _ := by rw [div_pow]; field_simp

/-! ## One vertex -/

variable (z : Word n)

/-- The restriction of a uniform permutation is a uniform injection. -/
theorem law_restrict_perm {I α : Type} [Fintype I] [DecidableEq I] [Fintype α] [DecidableEq α] [Nonempty α] [Nonempty (I ↪ α)]
    {x : I → α} (hx : Function.Injective x) : (law fun (σ : Equiv.Perm α) i => σ (x i)) = law fun π : I ↪ α => ⇑π := by
  have : Nonempty {f : I → α // Function.Injective f} := ⟨x, hx⟩
  rw [law_perm_comp hx, unif_cond_eq_law]
  exact law_equiv (Equiv.subtypeInjectiveEquivEmbedding I α) fun π => ⇑π

/-- Each of Bob's injections is close to uniform. -/
theorem close_name (hn : 40 ≤ n) {t : ℕ} (ht : t ≤ h) (v : ℕ) :
    Close (shuffleError n) (law fun H => (Secrets.ofSeed H z : Secrets n h).name t v)
      (law fun π : ZMod (size n h t) ↪ ZMod (size n h (t + 1)) => ⇑π) := by
  have le : n ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self.le.trans' n.le_succ
  have points : size n h (t + 1) ≤ 2 ^ (n + 1) := size_le (by omega)
  have fresh := freshCoins z t v (R := 8 * n ^ 2) (B := 2 ^ (n + 1)) (by omega)
    (fits hn (by rw [sq]; gcongr)).le (fits_of_le hn le_rfl)
  have rows : Function.Injective fun i : ZMod (size n h t) => (i.val : ZMod (size n h (t + 1))) :=
    Function.LeftInverse.injective (g := fun a => a.val) fun i => by
      simp only [ZMod.val_cast_of_lt (i.val_lt.trans_le (size_le_size_succ t)), ZMod.natCast_zmod_val]
  have := (fresh.close_shuffle (by positivity) points points).map
    fun π (i : ZMod (size n h t)) => (π i.val : ZMod (size n h (t + 1)))
  simp only [law_map, positions, ZMod.natCast_zmod_val, law_restrict_perm rows] at this
  exact this.mono (by push_cast; rfl)

theorem law_token (hn : 40 ≤ n) {t : ℕ} (ht : t ≤ h) (v : ℕ) :
    (law fun H => (Secrets.ofSeed H z : Secrets n h).token t v) = unif _ :=
  law_values z [0, t, v] (by simp) (ZMod.val_injective _)
    (fun a => fits_of_le hn (a.val_lt.le.trans (size_le (by omega)))) law_word

/-- The injection and the tokens of a vertex come from inputs that bear its level and its number. The tokens are of kind 0. -/
theorem dependsOn_ofSeed (hn : 40 ≤ n) (hh : 20 * h ≤ n) (t : Fin (h + 1)) (v : Fin (width n h t)) :
    DependsOn (fun H => (Secrets.ofSeed H z : Secrets n h).name t v) {x | field 0 x ≠ 0 ∧ field 1 x = t ∧ field 2 x = v} ∧
    DependsOn (fun H => (Secrets.ofSeed H z : Secrets n h).token t v) {x | field 0 x = 0 ∧ field 1 x = t ∧ field 2 x = v} := by
  have small : n + 1 < 2 ^ n ^ 2 := fits_of_le hn Nat.lt_two_pow_self.le
  have hv : v.val < 2 ^ n ^ 2 := fits hn (by have := width_le_sq hh t; omega)
  refine ⟨fun H H' same => ?_, fun H H' same => funext fun a => congrArg Prod.snd (same _ ?_)⟩
  · simp only [Secrets.ofSeed]
    rw [shuffle_congr _ fun K _ r => shuffleCoins_congr z fun kind k _ => same _ ?_]
    exact ⟨(field_seedInput z 0 (a := kind) rfl (by omega)).trans_ne (by omega), field_seedInput z 1 rfl (by omega),
      field_seedInput z 2 rfl hv⟩
  · exact ⟨field_seedInput z 0 rfl (by omega), field_seedInput z 1 rfl (by omega), field_seedInput z 2 rfl hv⟩

/-! ## All vertices -/

/-- The secrets that Bob derives are independent. -/
theorem law_ofSeed (hn : 40 ≤ n) (hh : 20 * h ≤ n) :
    (law fun H => inTree (Secrets.ofSeed H z : Secrets n h)) = Law.pi fun t : Fin (h + 1) =>
      (Law.pi fun v : Fin (width n h t) => law fun H => (Secrets.ofSeed H z : Secrets n h).name t v).prod
        (Law.pi fun v : Fin (width n h t) => law fun H => (Secrets.ofSeed H z : Secrets n h).token t v) := by
  have names (t v) := (dependsOn_ofSeed z hn hh t v).1
  have tokens (t v) := (dependsOn_ofSeed z hn hh t v).2
  refine (mutuallyIndep_of_dependsOn (field 1) (f := fun t H => inTree (Secrets.ofSeed H z : Secrets n h) t) fun t H H' same =>
    Prod.ext (funext fun v => names t v fun x hx => same x hx.2.1)
      (funext fun v => tokens t v fun x hx => same x hx.2.1)).trans (congrArg Law.pi (funext fun t => ?_))
  rw [← mutuallyIndep_of_dependsOn (field 2) fun v H H' same => names t v fun x hx => same x hx.2.2,
    ← mutuallyIndep_of_dependsOn (field 2) fun v H H' same => tokens t v fun x hx => same x hx.2.2]
  exact indep_of_dependsOn {x | field 0 x ≠ 0} (fun H H' same => funext fun v => names t v fun x hx => same x hx.1)
    fun H H' same => funext fun v => tokens t v fun x hx => same x (not_not.2 hx.1)

/-- So are the ideal secrets. -/
theorem law_ideal : (law fun ω : IdealSecrets n h => inTree ω.secrets) = Law.pi fun t : Fin (h + 1) =>
    (Law.pi fun _ => law fun π : ZMod (size n h t) ↪ ZMod (size n h (t + 1)) => ⇑π).prod (Law.pi fun _ => unif _) := by
  let forget (t : Fin (h + 1)) (ω : LevelSecrets (Fin (width n h t)) (ZMod (size n h t)) (ZMod (size n h (t + 1))) (Word n)) :=
    (fun v => ⇑(ω.1 v), fun v a => ω.2 (v, a))
  have (ω : IdealSecrets n h) : inTree ω.secrets = fun t => forget t (ω t) :=
    funext fun t => Prod.ext (funext₂ fun v _ => dite_eq_left ⟨t.2, v.2⟩) (funext₂ fun v _ => dite_eq_left ⟨t.2, v.2⟩)
  simp only [this]
  refine (law_pi_eq_pi forget).trans (congrArg Law.pi (funext fun t => ?_))
  rw [← law_pi_eq_pi, ← unif_pi, ← law_bijective (Equiv.curry (Fin (width n h t)) (ZMod (size n h (t + 1))) (Word n)).bijective,
    ← law_pair]
  rfl

/-- **The secrets that Bob derives from a uniform hash are within `2 ^ (-w)` of ideal.** -/
theorem close_ofSeed (hn : 40 ≤ n) (hh : 20 * h ≤ n) :
    Close (1 / 2 ^ n ^ 2) (law fun H => inTree (Secrets.ofSeed H z : Secrets n h))
      (law fun ω : IdealSecrets n h => inTree ω.secrets) := by
  simp only [law_ofSeed z hn hh, law_ideal, law_token z hn (Fin.is_le _)]
  refine (Close.pi fun t : Fin (h + 1) =>
    (Close.pi fun v : Fin (width n h t) => close_name z hn t.is_le v).prod (.refl _)).mono ?_
  simpa using sum_shuffleError_le hn hh

end SmallMemory.Seed
