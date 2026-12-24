import ShannonKEM.Statements.ManyKeys
/-!
# Matching key search

At the assumed costs, the three square roots take the shares α, β and γ of the root of 2^-λ. All other
terms fit into what is left.
-/
noncomputable section
namespace ShannonKEM.KEM.ManyKeys
open ManyKeyLevel
set_option exponentiation.threshold 400
variable {L : ManyKeyLevel} {keys most w w' : ℕ} {α β γ : ℚ}

/-- For so many `keys` and at `most` so many ciphertexts, the costs `w` for each key and `w'` for each
ciphertext are enough, with these shares. -/
abbrev Enough (L : ManyKeyLevel) (keys most w w' : ℕ) (α β γ : ℚ) : Prop :=
  (0 < w ∧ 0 < w' ∧ keys * w ≤ most * w' ∧ most * w' ≤ L.Wmax ∧ 2 ^ 31 ≤ L.GS ∧ 0 < L.GU ∧
    keys ≤ 2 ^ 40 ∧ most ≤ 2 ^ 64) ∧
  (0 < L.params.κ ∧ L.fAll ≤ L.f₁ ∧ L.fAll ≤ L.f₃₂) ∧
  (0 ≤ α ∧ L.ΦA / w ≤ α ^ 2 / 2 ^ L.lam) ∧ (0 ≤ β ∧ L.ΦB / w' ≤ β ^ 2 / 2 ^ L.lam) ∧
  (0 ≤ γ ∧ 102 / 100 * (keys + 2 * (most.sqrt + 1) + 2) / (2 ^ L.params.m * L.params.κ * 2 ^ 14) ≤
    γ ^ 2 / 2 ^ L.lam) ∧
  (α + β + γ) ^ 2 / 2 ^ L.lam + 1004 / 1000 * (1 / 2 ^ L.fAll) / (L.params.κ * 2 ^ 14) +
    keys / 2 ^ 316 + 1 / 2 ^ 283 ≤ 1 / 2 ^ L.lam

theorem perStep_le (enough : Enough L keys most w w' α β γ) {WA WB V N h : ℕ} (U : ℕ) (hV : V ≤ keys)
    (hN : N ≤ most) (hh : 2 ^ 14 ≤ h) (hA : V * w ≤ WA) (hB : N * w' ≤ WB) :
    L.perStep WA WB U V N h + 1 / 2 ^ 283 ≤ 1 / 2 ^ L.lam := by
  obtain ⟨⟨hw, hw', -⟩, ⟨chain, one, many⟩, ofKeys, ofCiphertexts, messages, sum⟩ := enough
  replace hV : (V : ℝ) ≤ keys := mod_cast hV
  replace hh : (2 ^ 14 : ℝ) ≤ h := mod_cast hh
  replace hN : √N ≤ most.sqrt + 1 :=
    (Real.sqrt_le_sqrt (mod_cast hN)).trans Real.real_sqrt_le_nat_sqrt_succ
  have root {x : ℝ} {y share : ℚ} (numbers : 0 ≤ share ∧ y ≤ share ^ 2 / 2 ^ L.lam) (le : x ≤ y) :
      √x ≤ share / √(2 ^ L.lam) := by
    rw [← Real.sqrt_sq (Rat.cast_nonneg.2 numbers.1), ← Real.sqrt_div (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (le.trans (by simpa using (Rat.cast_le (K := ℝ)).2 numbers.2))
  have decoding {n w W : ℕ} (Φ : ℕ) (hw : 0 < w) (le : n * w ≤ W) : (n * Φ / W : ℝ) ≤ (Φ / w : ℚ) := by
    push_cast
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    calc (n * Φ : ℝ) = Φ / w * (n * w) := by field_simp
      _ ≤ _ := by gcongr; exact_mod_cast le
  have first := root ofKeys (decoding L.ΦA hw hA)
  have second := root ofCiphertexts (decoding L.ΦB hw' hB)
  have third := root (x := 1.02 * (V + 2 * √N + 2) / (2 ^ L.params.m * L.params.κ * h)) messages (by
    simp only [Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat,
      Rat.cast_one]
    gcongr
    norm_num)
  have failure : L.δ U ≤ 1 / 2 ^ L.fAll :=
    one_div_pow_le_one_div_pow_of_le one_le_two (by split_ifs <;> omega)
  replace sum := (Rat.cast_le (K := ℝ)).2 sum
  simp only [Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat,
    Rat.cast_one] at sum
  refine le_trans ?_ sum
  unfold perStep
  gcongr ?_ + ?_ + ?_ / _ + _
  · calc _ ≤ (α / √(2 ^ L.lam) + β / √(2 ^ L.lam) + γ / √(2 ^ L.lam)) ^ 2 := by gcongr
      _ = _ := by rw [← add_div, ← add_div, div_pow, Real.sq_sqrt (by positivity)]
  · rw [show (1004 / 1000 : ℝ) = 1.004 by norm_num]
    gcongr

/-- Collisions and guessed seeds take less than 2^-283 for each unit of cost. -/
theorem small_terms {U S T h total : ℕ} {rate most : ℝ} (le : rate + 1 / 2 ^ 283 ≤ 1 / most)
    (hU : U ≤ 2 ^ 40) (hS : S ≤ 2 ^ 64) (hh : 1 ≤ h) (cost : T + 1 + S * 2 ^ 31 + U ≤ total) :
    total * (rate + U / 2 ^ 325) + S ^ 2 / 2 ^ 317 + seedTerm U T h ≤ total / most := by
  replace cost : (T + 1 + S * 2 ^ 31 + U : ℝ) ≤ total := mod_cast cost
  replace hU : (U : ℝ) ≤ 2 ^ 40 := mod_cast hU
  replace hS : (S : ℝ) ≤ 2 ^ 64 := mod_cast hS
  have hT : (0 : ℝ) ≤ T := T.cast_nonneg
  have S0 : (0 : ℝ) ≤ S := S.cast_nonneg
  have U0 : (0 : ℝ) ≤ U := U.cast_nonneg
  have queries : (2 * T / h : ℝ) ≤ 2 * T := div_le_self (by positivity) (mod_cast hh)
  have seeds : seedTerm U T h ≤ 2 ^ 40 * (2 * total) / 2 ^ 384 := by
    unfold seedTerm
    gcongr
    linarith
  have main := mul_le_mul_of_nonneg_left le total.cast_nonneg
  rw [mul_one_div] at main
  linarith [mul_le_mul_of_nonneg_left hU total.cast_nonneg, mul_le_mul_of_nonneg_left hS S0]

theorem isHard_of_le {p : SD} {W W' : ℝ} (hard : p.IsHard W) (le : W' ≤ W) : p.IsHard W' :=
  fun M cheap => hard M (cheap.trans le)

theorem below_keySearch (general : L.GeneralBound) (enough : Enough L keys most w w' α β γ) {U S : ℕ}
    (hU : U ≤ keys) (hS : S ∈ Finset.Ioc 0 most) (hardA : L.problem.IsHard (U * w : ℕ))
    (hardB : L.problem.IsHard (S * w' : ℕ)) :
    L.AdvantageAtMost U S fun T h => L.totalCost U S T h / 2 ^ L.lam := by
  intro X recipient h d hh price E
  obtain ⟨some, hS⟩ := Finset.mem_Ioc.1 hS
  obtain ⟨hw, hw', ordered, covered, perCiphertext, perKey, fewKeys, few⟩ := enough.1
  refine (general _ (Finset.mem_Ioc.2 ⟨Nat.mul_pos (recipient ⟨0, some⟩).pos hw,
      (Nat.mul_le_mul_right w hU).trans (ordered.trans covered)⟩) _
    (Finset.mem_Ioc.2 ⟨Nat.mul_pos some hw', (Nat.mul_le_mul_right w' hS).trans covered⟩)
    hardA hardB U S (by omega)
    X recipient h d hh price E).trans (le_trans ?_ (small_terms (U := U) (S := S) (T := E.cost) (h := h)
      (perStep_le enough U hU hS hh le_rfl le_rfl) (by omega) (by omega) (by omega) ?_))
  · dsimp only
    gcongr _ * ?_ + _ / ?_ + _
    · exact le_add_of_nonneg_right (by positivity)
    · norm_num
  · unfold totalCost
    gcongr ?_ + S * ?_ + ?_
    · omega
    · omega
    · exact Nat.le_mul_of_pos_right U perKey

theorem matchesKeySearchAt (general : L.GeneralBound)
    (enough : Enough L (2 ^ 10) (2 ^ 20) w w' α β γ) {a b : ℝ}
    (ha : (w : ℝ) ≤ 2 ^ a) (hb : (w' : ℝ) ≤ 2 ^ b) : L.MatchesKeySearchAt a b :=
  fun U S hU hS hardA hardB => below_keySearch general enough hU hS
    (isHard_of_le hardA (by push_cast; gcongr)) (isHard_of_le hardB (by push_cast; gcongr))

/-- Without ciphertexts the two experiments are the same. -/
theorem no_ciphertexts {P : Params} {U : ℕ} (X : P.Implementation) (recipient : Fin 0 → Fin U) (accepts) :
    X.manyKeyAdvantage recipient accepts = 0 := by
  have same : X.world recipient true = X.world recipient false := by
    funext H s₀ sk x random
    unfold Params.Implementation.world
    exact congrFun (congrArg _ (funext fun s => s.elim0)) _
  unfold Params.Implementation.manyKeyAdvantage Params.Implementation.experiment
  rw [same, sub_self, abs_zero]

theorem manyKeysMatchKeySearch (general : L.GeneralBound) (enough : Enough L keys most w w' α β γ) {W : ℝ}
    (le : (most * w' : ℕ) ≤ W) (numbers : 2 ^ 30 * (L.c₁ + L.c₂ + 1) + L.params.digestGates +
        2 * (L.params.ℓB * (L.params.k + L.params.ℓA) + L.params.fill) ≤ L.d ∧
      L.GU ≤ 2 ^ 37 ∧ L.GS + L.params.digestGates + 2 + 2 ^ 14 ≤ 2 ^ 36) :
    L.ManyKeysMatchKeySearch keys most W := by
  have paid : L.price (2 ^ 14) ≤ L.d := by
    simp only [price, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    linarith [numbers.1]
  intro hard X U S hU hS recipient E
  obtain rfl | some := S.eq_zero_or_pos
  · rw [no_ciphertexts]; positivity
  have ordered := enough.1.2.2.1
  refine (below_keySearch general enough hU (Finset.mem_Ioc.2 ⟨some, hS⟩)
    (isHard_of_le hard ((Nat.cast_le.2 ((Nat.mul_le_mul_right w hU).trans ordered)).trans le))
    (isHard_of_le hard ((Nat.cast_le.2 (Nat.mul_le_mul_right w' hS)).trans le))
    X recipient _ _ le_rfl paid E).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have total : L.totalCost U S E.cost (2 ^ 14) ≤ E.cost + L.G + 2 ^ 37 * (U + S) := by
    have keys := Nat.mul_le_mul_left U numbers.2.1
    have ciphertexts := Nat.mul_le_mul_left S numbers.2.2
    unfold totalCost
    linarith
  exact_mod_cast total

theorem matchesKeySearchWithCorruptionsAt (general : L.GeneralBoundWithCorruptions)
    (enough : Enough L (2 ^ 10) (2 ^ 20) w w' α β γ) {a b : ℝ}
    (ha : (w : ℝ) ≤ 2 ^ a) (hb : (w' : ℝ) ≤ 2 ^ b) :
    L.MatchesKeySearchWithCorruptionsAt a b := by
  intro U S net hU hS N V hV hN hardA hardB X h d hh price E
  obtain ⟨some, hN⟩ := Finset.mem_Ioc.1 hN
  obtain ⟨hw, hw', ordered, covered, perCiphertext, -⟩ := enough.1
  have someone : 0 < V := Finset.card_pos.2 ((Finset.card_pos.1 some).image _)
  refine (general (V * w) (Finset.mem_Ioc.2 ⟨Nat.mul_pos someone hw,
      (Nat.mul_le_mul_right w hV).trans (ordered.trans covered)⟩)
    (N * w') (Finset.mem_Ioc.2 ⟨Nat.mul_pos some hw', (Nat.mul_le_mul_right w' hN).trans covered⟩)
    (isHard_of_le hardA (by push_cast; gcongr)) (isHard_of_le hardB (by push_cast; gcongr))
    U S net (by omega) hS X h d hh price E).trans
    (small_terms (perStep_le enough U hV hN hh le_rfl le_rfl) hU hS (by omega) ?_)
  unfold networkCost
  gcongr ?_ + S * ?_ + ?_
  · omega
  · omega
  · exact Nat.le_mul_of_pos_right U (by omega)

end ShannonKEM.KEM.ManyKeys
