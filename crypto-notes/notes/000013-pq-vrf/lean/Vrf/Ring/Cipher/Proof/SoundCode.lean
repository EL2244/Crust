import Vrf.Ring.Cipher.Statement.Sound
import Vrf.Ring.Proof.PresetsCode
/-! # The code meets the premises, and the figures -/
noncomputable section
namespace Vrf.Ring
open Classical Fintype Function Vrf.Vole Vrf.Select
namespace Code
theorem wire_lt (w : Wire c10) : wire w < 1195 := by
  rcases w with j | j | j | j | ⟨g, i, j⟩ | p
  any_goals have := ZMod.val_lt j
  any_goals simp only [wire]; omega
  revert p; decide
theorem wire_inj : Injective wire := fun w w' e => by
  have s (p) : 1184 ≤ wire (.s p) := by simp only [wire]; omega
  have v {a b : ZMod 64} (h : a.val = b.val) : a = b := ZMod.val_injective _ h
  have l := @ZMod.val_lt 64 _
  rcases w with j | j | j | j | ⟨g, i, j⟩ | p <;> rcases w' with k | k | k | k | ⟨h, m, k⟩ | q
  case s.s => exact congrArg _ ((by decide : ∀ p q, wire (.s p) = wire (.s q) → p = q) p q e)
  all_goals
    try have := l j
    try have := l k
    try have := s p
    try have := s q
    simp only [wire] at *
    first
      | omega
      | exact congrArg _ (v (by omega))
      | exact congrArg _ (Fin.ext (by omega))
      | rw [show g = h from Fin.ext (by omega), show i = m from Fin.ext (by omega), v (show j.val = k.val by omega)]
theorem check_lt (w) : check w < 2544 ∧ (w.isLeft ↔ check w < 1349) := by
  rcases w with (j | ⟨g, i, j⟩ | p | r) | w
  any_goals have := ZMod.val_lt j
  · simp [check]; omega
  · simp [check]; omega
  · revert p; decide
  · simp [check]; omega
  · have := wire_lt w; simp [check]; omega
theorem check_inj : Injective check := fun w w' e => by
  have s (p) : 1344 ≤ check (.inl (.oneHot p)) ∧ check (.inl (.oneHot p)) < 1346 := by revert p; decide
  have v {a b : ZMod 64} (h : a.val = b.val) : a = b := ZMod.val_injective _ h
  have l := @ZMod.val_lt 64 _
  rcases w with (j | ⟨g, i, j⟩ | p | j) | w <;> rcases w' with (k | ⟨h, m, k⟩ | q | k) | w'
  case inl.oneHot.inl.oneHot =>
    rw [(by decide : ∀ p q, check (.inl (.oneHot p)) = check (.inl (.oneHot q)) → p = q) p q e]
  case inr.inr => exact congrArg _ (wire_inj (Nat.add_left_cancel e))
  all_goals
    try have := l j
    try have := l k
    try have := s p
    try have := s q
    try have := wire_lt w
    try have := wire_lt w'
    simp only [check] at *
    first
      | omega
      | (have e := v (show j.val = k.val by omega); subst e; congr 2 <;> exact Fin.ext (by omega))
      | rw [show j = k from Fin.ext (by omega)]
theorem column_lt (k) : column k < 1203 := by
  rcases k with ((k | k) | k) | k | k
  exacts [k.elim, (wire_lt k).trans (by omega), k.elim, by have : k.val < 8 := k.2; simp only [column]; omega, k.elim]
theorem column_inj : Injective column := fun k k' e => by
  have a (k : Rel.Col (S := W.S) W.R) : (∃ w, k = .inl (.inl (.inr w))) ∨ ∃ i, k = .inr (.inl i) := by
    rcases k with ((k | k) | k) | k | k
    exacts [Empty.elim k, .inl ⟨k, rfl⟩, Empty.elim k, .inr ⟨k, rfl⟩, Empty.elim k]
  rcases a k with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rcases a k' with ⟨k', rfl⟩ | ⟨k', rfl⟩
  · rw [wire_inj e]
  · have := wire_lt k; change wire k = 1195 + _ at e; omega
  · have := wire_lt k'; change 1195 + _ = wire k' at e; omega
  · rw [show k = k' from Fin.ext (Nat.add_left_cancel e)]
theorem ofNat_inj {c : BitVec 128} {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) (e : c ^^^ .ofNat 128 a = c ^^^ .ofNat 128 b) : a = b := by
  have := congrArg BitVec.toNat ((BitVec.xor_right_inj c).1 e)
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
theorem joined_low (y : Fin 13 → BitVec 128) : joined y % 2 ^ 256 = (y 0).toNat + (y 1).toNat * 2 ^ 128 := by
  obtain ⟨k, hk⟩ : 2 ^ 256 ∣ ∑ i : Fin 11, (y i.succ.succ).toNat <<< (128 * i.succ.succ.val) := Finset.dvd_sum fun i _ => by
    rw [Nat.shiftLeft_eq]; exact Dvd.dvd.mul_left (pow_dvd_pow 2 (by simp only [Fin.val_succ]; omega)) _
  have a := (y 0).isLt; have b := (y 1).isLt
  rw [joined, Fin.sum_univ_succ, Fin.sum_univ_succ, hk, Nat.shiftLeft_eq, Nat.shiftLeft_eq, ← add_assoc, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (show (y 0).toNat * 1 + (y 1).toNat * 2 ^ 128 < _ by omega) |>.trans (by simp)
theorem joined_inj {y y' : Fin 13 → BitVec 128} (e : word (joined y) 0 256 = word (joined y') 0 256) : y 0 = y' 0 ∧ y 1 = y' 1 := by
  have := congrArg BitVec.toNat e
  change (joined y >>> 0) % 2 ^ 256 = (joined y' >>> 0) % 2 ^ 256 at this
  rw [Nat.shiftRight_zero, Nat.shiftRight_zero, joined_low, joined_low] at this
  have a := (y 0).isLt; have b := (y' 0).isLt
  exact ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩
theorem flip_ne (x : BitVec 128) : x ^^^ 1 ≠ x := fun e => by
  have := (BitVec.xor_right_inj x).1 (e.trans (BitVec.xor_zero (x := x)).symm); cases this
theorem input_one (σ p) : input σ p 1 = input σ p 0 ^^^ 1 := by simp [input]
theorem binds (s X M) : (aes s X M).Binds where
  commits _ _ _ := joined_inj
  pair := ⟨fun x : BitVec 128 => x ^^^ 1, fun x => by simp, flip_ne, fun σ _ => input_one σ _⟩
  line := fun ⟨r, k⟩ ⟨r', k'⟩ e => by
    have a := column_lt k; have b := column_lt k'; have := r.2; have := r'.2
    have := ofNat_inj (a := 1203 * r + column k) (b := 1203 * r' + column k') (by omega) (by omega) e
    exact Prod.ext (Fin.ext (by dsimp only; omega)) (column_inj (show column k = column k' by omega))
  weight k k' e := check_inj (ofNat_inj (by have := (check_lt k).1; omega) (by have := (check_lt k').1; omega) e)
theorem sized (s) : (salted s).Sized :=
  ⟨small.exact, small.basis, small.field, small.work, small.seed, small.salt, small.digest, small.com, small.groups, rfl⟩
theorem card_wire : card (Wire c10) = 1195 := by decide +kernel
theorem card_check : card (Check c10) = 1349 := by decide +kernel
theorem counts (s X M) : (salted s).nv X M = 90752 ∧ (salted s).calls X M = 90784 ∧ (aes s X M).calls = 1209232 := by
  have n : (salted s).nv X M = 90752 := by
    rw [Setup.nv_eq, show Nat.card (salted s).G.E = 312 from Crt.card_products,
      show ∑ i, 2 ^ ((salted s).G.n i + 1) = ∑ _i : Fin 11, 2048 from rfl]
    simp
  refine ⟨n, by rw [Setup.calls, n], ?_⟩
  change (11 + 2) * _ + 4 * (5 * card (Wire c10) + card (Check c10) + 40) = _
  rw [card_wire, card_check, n]
end Code
theorem codeBinds : CodeBinds := fun s X M => by
  obtain ⟨n, k, m⟩ := Code.counts s X M
  exact ⟨Code.sized s, ⟨Code.card_wire.trans_le (by norm_num), Code.card_check.trans_le (by norm_num)⟩, Code.binds s X M,
    by rw [m, n]; norm_num, by rw [k]; norm_num⟩

/-- The bound on a chain of digests between two values, from bounds on its roots. -/
theorem chain_le {W ε a b : ℝ} (hW : 0 ≤ W) (ha : ε ≤ a ^ 2) (hb : W ≤ b ^ 2) (a0 : 0 ≤ a) (b0 : 0 ≤ b) :
    chainBound W ε (2 ^ 256) 13 ≤ (1 + 8 * W ^ 2 / 2 ^ 256) ^ 13 * W * (a + 13 * b / 2 ^ 128) ^ 2 := by
  rw [chainBound, show √((2 : ℝ) ^ 256) = 2 ^ 128 by rw [show (2 : ℝ) ^ 256 = (2 ^ 128) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]]
  have := Real.sqrt_le_iff.2 ⟨a0, ha⟩; have := Real.sqrt_le_iff.2 ⟨b0, hb⟩
  push_cast; gcongr
theorem chain_ge {W ε a b : ℝ} (hW : 0 ≤ W) (ha : a ^ 2 ≤ ε) (hb : b ^ 2 ≤ W) (a0 : 0 ≤ a) (b0 : 0 ≤ b) :
    W * (a + 13 * b / 2 ^ 128) ^ 2 ≤ chainBound W ε (2 ^ 256) 13 := by
  rw [chainBound, show √((2 : ℝ) ^ 256) = 2 ^ 128 by rw [show (2 : ℝ) ^ 256 = (2 ^ 128) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]]
  have := Real.le_sqrt_of_sq_le ha; have := Real.le_sqrt_of_sq_le hb
  have : (1 : ℝ) ≤ (1 + 8 * W ^ 2 / 2 ^ 256) ^ 13 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  push_cast
  exact mul_le_mul (le_mul_of_one_le_left hW this) (by gcongr) (by positivity) (by positivity)
set_option exponentiation.threshold 4000
theorem soundFigures : SoundFigures := by
  have up (W b : ℝ) (hW : 0 ≤ W) (hb : W ≤ b ^ 2) (b0 : 0 ≤ b) := chain_le (ε := 3 / 2 ^ 128) (a := 1.7321 / 2 ^ 64) hW (by norm_num) hb (by positivity) b0
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold soundErr
  · have := (up (2 ^ 100) (2 ^ 50) (by positivity) (by norm_num) (by positivity)).trans (show _ ≤ (3.1 / 2 ^ 28 : ℝ) by norm_num)
    norm_num at this ⊢; linarith
  · have := (up (2 ^ 106) (2 ^ 53) (by positivity) (by norm_num) (by positivity)).trans (show _ ≤ (3.1 / 2 ^ 22 : ℝ) by norm_num)
    norm_num at this ⊢; linarith
  · have := (up (2 ^ 122) (2 ^ 61) (by positivity) (by norm_num) (by positivity)).trans (show _ ≤ (0.2 : ℝ) by norm_num)
    norm_num at this ⊢; linarith
  · have := (show (0.49 : ℝ) ≤ _ by norm_num).trans (chain_ge (W := 2 ^ 123) (ε := 3 / 2 ^ 128) (a := 1.732 / 2 ^ 64) (b := 1.414 * 2 ^ 61)
      (by positivity) (by norm_num) (by norm_num) (by positivity) (by positivity))
    norm_num at this ⊢; linarith
theorem aesFigures : AesFigures := by
  have up (W b : ℝ) (hW : 0 ≤ W) (hb : W ≤ b ^ 2) (b0 : 0 ≤ b) := add_le_add
    (chain_le (ε := 1 / 2 ^ 130) (a := 1 / 2 ^ 65) hW (by norm_num) hb (by positivity) b0)
    (chain_le (ε := 3 / 2 ^ 128) (a := 1.7321 / 2 ^ 64) hW (by norm_num) hb (by positivity) b0)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold aesErr
  · have := (up (2 ^ 100) (2 ^ 50) (by positivity) (by norm_num) (by positivity)).trans (show _ ≤ (3.4 / 2 ^ 28 : ℝ) by norm_num)
    norm_num at this ⊢; linarith
  · have := (up (2 ^ 105) (1.5 * 2 ^ 52) (by positivity) (by norm_num) (by positivity)).trans (show _ ≤ (3.4 / 2 ^ 23 : ℝ) by norm_num)
    norm_num at this ⊢; linarith
  · have := (up (2 ^ 122) (2 ^ 61) (by positivity) (by norm_num) (by positivity)).trans (show _ ≤ (0.3 : ℝ) by norm_num)
    norm_num at this ⊢; linarith
  · have := (show (0.49 : ℝ) ≤ _ by norm_num).trans (chain_ge (W := 2 ^ 123) (ε := 3 / 2 ^ 128) (a := 1.732 / 2 ^ 64) (b := 1.414 * 2 ^ 61)
      (by positivity) (by norm_num) (by norm_num) (by positivity) (by positivity))
    have z : 0 ≤ chainBound (2 ^ 123) (1 / 2 ^ 130) (2 ^ 256) 13 := by unfold chainBound; positivity
    norm_num at this z ⊢; linarith
end Vrf.Ring
