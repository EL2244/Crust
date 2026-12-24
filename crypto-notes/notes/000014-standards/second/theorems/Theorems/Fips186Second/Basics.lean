import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Size
import Standards.Fips186Second
import Theorems.Fips186.Numbers

/-! # The second text of FIPS 186-5: first trials, symbols, inverses and conversions -/
namespace Standards.Fips186Second
open Finset

variable {α : Type}

theorem least_eq (P : ℕ → Prop) [DecidablePred P] (h) : least P h = Nat.find h :=
  ((Nat.find_eq_iff h).2 least_spec).symm

theorem search_from {trial : ℕ → IfEnds (Option α)} {a : α} {s : ℕ} :
    search trial s = some a ↔ ∃ i, trial (s + i) = some (some a) ∧ ∀ j < i, trial (s + j) = some none := by
  constructor
  · refine search.partial_correctness trial (fun s a => ∃ i, trial (s + i) = some (some a) ∧
      ∀ j < i, trial (s + j) = some none) (fun next ih s a h => ?_) s a
    split at h
    · cases h
    · cases h; exact ⟨0, ‹_›, by simp⟩
    · obtain ⟨i, hi, below⟩ := ih _ _ h
      refine ⟨i + 1, by rwa [← add_assoc, add_right_comm], fun j hj => ?_⟩
      rcases j with _ | j
      · assumption
      · rw [← add_assoc, add_right_comm]; exact below j (by omega)
  · rintro ⟨i, hi, below⟩
    induction i generalizing s with
    | zero => rw [search, show trial s = _ from hi]
    | succ i ih =>
      rw [search, show trial s = _ from below 0 (by omega)]
      exact ih (by rwa [add_right_comm, add_assoc]) fun j hj => by
        rw [add_right_comm, add_assoc]; exact below _ (by omega)

theorem search_eq_some {trial : ℕ → IfEnds (Option α)} {a : α} :
    search trial = some a ↔ ∃ i, trial i = some (some a) ∧ ∀ j < i, trial j = some none := by
  simpa using search_from (s := 0)

theorem count_eq (P : ℕ → Bool) (i : ℕ) : count P i = Nat.count (P ·) i := by simp [count, Nat.count]

theorem after_eq (step : α → α) (start : α) (k : ℕ) : after step start k = step^[k] start := by
  induction k <;> simp_all [after, Function.iterate_succ_apply']

theorem len_agrees (a : ℕ) : len a = Fips186.len a :=
  (Fips186.len_least a).unique ⟨lt_len a, fun n h => by rw [len, least_eq]; exact Nat.find_min' _ h⟩ |>.symm

theorem len_eq (a : ℕ) : len a = a.size :=
  eq_of_forall_ge_iff fun n => by rw [len, least_eq, Nat.find_le_iff, Nat.size_le]; exact
    ⟨fun ⟨m, hm, h⟩ => h.trans_le (Nat.pow_le_pow_right two_pos hm), fun h => ⟨n, le_rfl, h⟩⟩

theorem len_eq_iff {a L : ℕ} (h : 0 < L) : len a = L ↔ 2 ^ (L - 1) ≤ a ∧ a < 2 ^ L := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_one.2 h
  rw [len_agrees, Fips186.len_eq_succ]; rfl

theorem ceilLog_agrees (n : ℕ) : ceilLog n = Fips186.ceilLog2 n :=
  eq_of_forall_ge_iff fun k => by
    rw [(Fips186.ceilLog2_eq n).1, ceilLog, least_eq, Nat.find_le_iff, Nat.clog_le_iff_le_pow one_lt_two]
    exact ⟨fun ⟨m, hm, h⟩ => h.trans (Nat.pow_le_pow_right two_pos hm), fun h => ⟨k, le_rfl, h⟩⟩

theorem ceilLog_eq (n : ℕ) : ceilLog n = ⌈Real.logb 2 n⌉₊ := (ceilLog_agrees n).trans (Fips186.ceilLog2_eq n).2

theorem power_eq (x k n : ℕ) : power x k n = x ^ k % n :=
  iterate_induction (fun k y => y = x ^ k % n) rfl (by simp)
    (by rintro _ _ _ _ rfl rfl; rw [pow_add, ← Nat.mul_mod]) k

theorem octets_agrees (N : ℕ) : octets N = Fips186.octetLength N := by rw [octets, len_agrees]; rfl

theorem scalar?_eq_some {n : ℕ} {x : ℤ} {k : Scalar n} : scalar? n x = some k ↔ x = k.val := by
  have := k.2
  unfold scalar?; split
  · exact Option.some_inj.trans (Subtype.ext_iff.trans (by simp; omega))
  · simp; omega

/-- The two forms of the interval `[1, n - 1]`. -/
def Scalar.interval {n : ℕ} : Scalar n ≃ Fips186.Interval n where
  toFun x := ⟨x.val, by have := x.2; omega⟩
  invFun x := ⟨x.val, by have := x.2; omega⟩

/-! ## B.1 -/

theorem reciprocal_spec {z a : ℕ} (h : z < a) (co : z.Coprime a) :
    reciprocal z a < a ∧ z * reciprocal z a ≡ 1 [MOD a] := by
  fun_induction reciprocal z a with
  | case1 z a hz =>
    refine ⟨h, ?_⟩
    rcases z with _ | _ | z
    · rw [Nat.coprime_zero_left] at co; exact co ▸ Nat.modEq_one
    · rfl
    · omega
  | case2 z a hz ih =>
    obtain ⟨lt, e⟩ := ih (Nat.mod_lt _ (by omega)) (by rwa [Nat.Coprime, ← Nat.gcd_rec])
    generalize reciprocal (a % z) z = w at *
    have e : a * w ≡ 1 [MOD z] := ((Nat.mod_modEq a z).mul_right w).symm.trans e
    have hw : 0 < w := Nat.pos_of_ne_zero fun h0 => by
      simp [h0, Nat.ModEq, Nat.mod_eq_of_lt (show 1 < z by omega)] at e
    have pos : a ≤ a * w := Nat.le_mul_of_pos_right a hw
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (by omega)).1 e.symm
    rw [hk, Nat.mul_div_cancel_left _ (by omega)]
    have k0 : 0 < k := Nat.pos_of_ne_zero fun h0 => by subst h0; omega
    have ka : k < a := by
      have : z * k < z * a := by nlinarith [Nat.sub_le (a * w) 1]
      exact lt_of_mul_lt_mul_left this z.zero_le
    refine ⟨by omega, (Nat.modEq_iff_dvd).2 ⟨w - z, ?_⟩⟩
    zify [ka.le, show 1 ≤ a * w by omega] at hk ⊢
    linear_combination -hk

theorem inverse_eq_some {z a : ℤ} {y : ℕ} :
    inverse z a = some y ↔ (0 < z ∧ z < a) ∧ (0 < y ∧ y < a) ∧ z * y ≡ 1 [ZMOD a] := by
  unfold inverse
  constructor
  · intro h
    split at h <;> cases h
    obtain ⟨h0, h1, h2⟩ := ‹_ ∧ _›
    lift z to ℕ using h0.le; lift a to ℕ using by omega
    obtain ⟨lt, e⟩ := reciprocal_spec (z := z) (a := a) (by omega) h2
    refine ⟨⟨h0, h1⟩, ⟨Nat.pos_of_ne_zero fun h => ?_, by simpa using lt⟩, by exact_mod_cast Int.natCast_modEq_iff.2 e⟩
    simp only [Int.toNat_natCast] at h
    simp [h, Nat.ModEq, Nat.mod_eq_of_lt (show 1 < a by omega)] at e
  · rintro ⟨⟨h0, h1⟩, ⟨-, lt⟩, e⟩
    lift z to ℕ using h0.le; lift a to ℕ using by omega
    have e : z * y ≡ 1 [MOD a] := Int.natCast_modEq_iff.1 (by exact_mod_cast e)
    have co := Nat.coprime_of_mul_modEq_one y e
    obtain ⟨lt', e'⟩ := reciprocal_spec (z := z) (a := a) (by omega) co
    rw [if_yes ⟨h0, h1, co⟩, Int.toNat_natCast, Int.toNat_natCast, Option.some.injEq]
    exact Nat.ModEq.eq_of_lt_of_lt ((e'.trans e.symm).cancel_left_of_coprime co.symm) lt' (by omega)

theorem inverse_agrees (z a : ℕ) : inverse z a = Fips186.inverse z a := Option.ext fun y => by
  rw [inverse_eq_some, Fips186.inverse_eq_some]
  constructor
  · rintro ⟨h, ⟨-, lt⟩, e⟩
    have e : z * y ≡ 1 [MOD a] := Int.natCast_modEq_iff.1 (by exact_mod_cast e)
    exact ⟨by omega, by omega, by omega, Eq.trans e (Nat.mod_eq_of_lt (by omega))⟩
  · rintro ⟨h0, h1, h2, e⟩
    refine ⟨by omega, ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at e), by omega⟩, ?_⟩
    exact_mod_cast Int.natCast_modEq_iff.2 (e.trans (Nat.mod_eq_of_lt (show 1 < a by omega)).symm)

/-! ## B.2 -/

theorem integer_agrees (b : Bits) : integer b = Fips186.bitStringToInteger b := by
  have (l : Bits) (k : ℕ) : ((l.zipIdx k).map fun (x, i) => 2 ^ i * x.toNat).sum = 2 ^ k * natOfBitsLsb l := by
    induction l generalizing k <;> simp_all [natOfBitsLsb]; ring
  exact (this b.reverse 0).trans (one_mul _)

theorem integer_eq (b : Bits) : integer b = ∑ i : Fin b.length, 2 ^ (b.length - 1 - i) * b[i].toNat := by
  rw [integer_agrees, Fips186.bitStringToInteger_eq]; simp only [Nat.sub_sub, add_comm 1]

theorem bitString_agrees {n C : ℕ} (h) : bitString n C h = Fips186.integerToBitString n C h := by
  ext i hi
  simp [bitString, Fips186.integerToBitString, bitsMsb, bitsLsb, BitVec.getElem_eq_testBit_toNat,
    Nat.testBit_eq_decide_div_mod_eq]

theorem bitString_eq_iff {n C : ℕ} (h) (b : Vector Bool n) : bitString n C h = b ↔ integer b = C := by
  rw [bitString_agrees, integer_agrees, Fips186.integerToBitString_eq_iff]

theorem octetString_agrees {L C : ℕ} (h) : octetString L C h = Fips186.integerToOctetString C L h := by
  ext1 i hi
  apply BitVec.eq_of_toNat_eq
  simp [octetString, Fips186.integerToOctetString, bytesBE, bytesLE, Nat.shiftRight_eq_div_pow, pow_mul]

theorem octetString_eq_iff {L C : ℕ} (h) (X : Vector Byte L) :
    octetString L C h = X ↔ ∑ i : Fin L, X[L - 1 - i].toNat * 256 ^ i.val = C := by
  rw [octetString_agrees, Fips186.integerToOctetString_eq_iff]

theorem leftmost_eq (k : ℕ) (b : Bits) : leftmost k b = integer (b.take k) := by
  have lt := Fips186.bitStringToInteger_lt (b.drop k)
  rw [leftmost, integer_agrees, integer_agrees]
  have e := natOfBitsLsb_append (b.drop k).reverse (b.take k).reverse
  simp only [Fips186.bitStringToInteger, natOfBitsMsb, ← List.reverse_append, List.length_reverse,
    List.take_append_drop, List.length_drop] at lt e ⊢
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt lt, zero_add]

end Standards.Fips186Second
