import Standards.Sp80038d.Lemmas
import Theorems.Basic.Binary

/-! What SP 800-38D asserts of blocks as polynomials and as elements of a field and of the number of invocations, and its examples. -/
namespace Standards.Sp80038d
open Polynomial

theorem examples :
    ceilDiv 21 10 = 3 ∧ ceilDiv 4 1 = 4 ∧ zeros 8 = #v[0, 0, 0, 0, 0, 0, 0, 0] ∧
    ([0, 0, 1] ++ [1, 0, 1, 1, 1] : Bits) = [0, 0, 1, 1, 0, 1, 1, 1] ∧
    (#v[1, 0, 0, 1, 1] ^^^ #v[1, 0, 1, 0, 1] : Vector Bool 5) = #v[0, 0, 1, 1, 0] ∧ len([0, 0, 0, 1, 0]) = 5 ∧
    LSB 3 [1, 1, 1, 0, 1, 1, 0, 1, 0] = #v[0, 1, 0] ∧ MSB 4 [1, 1, 1, 0, 1, 1, 0, 1, 0] = #v[1, 1, 1, 0] ∧
    shiftRight #v[0, 1, 1, 0, 1, 1, 1] = #v[0, 0, 1, 1, 0, 1, 1] ∧ binary 39 8 = #v[0, 0, 1, 0, 0, 1, 1, 1] ∧
    int [0, 0, 0, 1, 1, 0, 1, 0] = 26 := by
  decide +kernel

theorem polynomialOfBits_eq (x : Block) : polynomialOfBits x = polynomial (value x) := by
  ext i
  rw [coeff_polynomialOfBits, coeff_polynomial]
  by_cases h : i < 128
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge _ i (not_lt.1 h)]

/-- The reduction modulus. -/
theorem polynomialOfBits_R : polynomialOfBits (R ++ ([1] : Bits)) = X ^ 128 + X ^ 7 + X ^ 2 + X + 1 ∧
    polynomialOfBits (R ++ ([1] : Bits)) = modulus 0x87#128 := by
  have hr : 0x87#128 = .twoPow _ 7 ^^^ .twoPow _ 2 ^^^ .twoPow _ 1 ^^^ .twoPow _ 0 := by decide
  have : polynomialOfBits (R ++ ([1] : Bits)) = modulus 0x87#128 := by
    rw [modulus, ← value_R, ← polynomialOfBits_eq]
    ext i
    rcases Nat.lt_trichotomy i 128 with h | rfl | h
    · simp [coeff_polynomialOfBits, coeff_X_pow, List.getElem?_append_left, h, h.ne]
    · simp [coeff_polynomialOfBits, bit]
    · simp [coeff_polynomialOfBits, coeff_X_pow, h.ne', h.le, Nat.succ_le_of_lt h, bit]
  refine ⟨?_, this⟩
  rw [this, modulus, hr]
  simp [polynomial_xor, polynomial_twoPow, add_assoc]

theorem polynomialOfBits_mul (x y : Block) : polynomialOfBits (x • y) =
    polynomialOfBits x * polynomialOfBits y %ₘ polynomialOfBits (R ++ ([1] : Bits)) := by
  simp only [polynomialOfBits_R.2, polynomialOfBits_eq, value_mul, polynomial_mul, mul_comm]

theorem irreducible_R : Irreducible (polynomialOfBits (R ++ ([1] : Bits))) :=
  polynomialOfBits_R.2 ▸ irreducible_modulus 0x87#128 0x9e4af928ddbc838a41a8cafd2c95b018 64 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The blocks with `⊕` and `•` are Mathlib's field of `2^128` elements. -/
theorem exists_galoisField :
    ∃ φ : Block ≃ GaloisField 2 128, ∀ x y, φ (x ^^^ y) = φ x + φ y ∧ φ (x • y) = φ x * φ y := by
  obtain ⟨φ, h⟩ := Standards.exists_galoisField 0x87#128 (polynomialOfBits_R.2 ▸ irreducible_R)
  exact ⟨.trans ⟨value, bitsLsb, bitsLsb_value, value_bitsLsb⟩ φ, fun x y => by
    simp [value_xor, value_mul, h, mul_comm]⟩

theorem pow_example (H : Block) : pow H 2 = H • H ∧ pow H 3 = (H • H) • H := ⟨rfl, rfl⟩

/-- `GHASH` calculates `X₁ • H^m ⊕ X₂ • H^(m - 1) ⊕ … ⊕ X_m • H`. -/
theorem GHASH_sum (H : Block) (x : Bits) (h) : GHASH H x h =
    (List.finRange (len(x) / 128)).foldl (fun S i => S ^^^ block 128 x i • pow H (len(x) / 128 - i)) (zeros 128) := by
  obtain ⟨φ, hφ⟩ := exists_galoisField
  have zero : φ (zeros 128) = 0 := by
    have := (hφ (zeros 128) (zeros 128)).1
    rwa [show zeros 128 ^^^ zeros 128 = zeros 128 by ext; simp, left_eq_add] at this
  have power (i : ℕ) (h) : φ (pow H i h) = φ H ^ i := by
    fun_induction pow H i h <;> simp [*, pow_succ]
  have horner (m : ℕ) (f : Fin m → Block) :
      φ ((List.finRange m).foldl (fun Y i => (Y ^^^ f i) • H) (zeros 128)) = ∑ i, φ (f i) * φ H ^ (m - i) := by
    induction m with
    | zero => simp [zero]
    | succ m ih =>
      simp only [List.finRange_succ_last, List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil, hφ, ih,
        Fin.sum_univ_castSucc, add_mul, Finset.sum_mul, Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel_left, pow_one]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ, Nat.sub_add_comm i.isLt.le]
  have sum (m : ℕ) (g : Fin m → Block) :
      φ ((List.finRange m).foldl (fun S i => S ^^^ g i) (zeros 128)) = ∑ i, φ (g i) := by
    induction m with
    | zero => simp [zero]
    | succ m ih => simp [List.finRange_succ_last, List.foldl_map, hφ, ih, Fin.sum_univ_castSucc]
  apply φ.injective
  simp only [GHASH_eq, horner, sum, hφ, power]

/-! ## Numbers of tags and of invocations -/

theorem invocations_example : PermittedInvocations false (2 ^ 10 * (2 ^ 20 + 2 ^ 21 + 2 ^ 20)) := .inr (by decide)

theorem card_strings (n : ℕ) : Nat.card (Vector Bool n) = 2 ^ n := by
  rw [Nat.card_congr (β := Fin n → Bool) ⟨fun v i => v[i], .ofFn, fun _ => by ext; simp, fun _ => by ext; simp⟩]
  simp

instance (n : ℕ) : Finite (Vector Bool n) := Nat.finite_of_card_ne_zero (by simp [card_strings])

/-- For inputs of supported lengths, one in `2^t` of all tags is accepted. -/
theorem card_tags (CIPH_K : Block → Block) (L : Supported) (t : ℕ) [TagLength t] (IV C A : Bits)
    (h : L.IV len(IV) ∧ L.P len(C) ∧ L.A len(A)) :
    Nat.card {T : Vector Bool t // (GCM_AD CIPH_K L t IV C A T).isSome} * 2 ^ t = Nat.card (Vector Bool t) := by
  simp [GCM_AD_eq, h, Vector.toList_inj, card_strings]

variable {f s : ℕ} {ι κ : Type}

/-- Invocations with one fixed field and distinct IVs are at most `2^s`. -/
theorem invocation_limit (leading : Bool) (fixed : Vector Bool f) (invocation : ι → Vector Bool s)
    (h : Function.Injective fun i => deterministicIV leading fixed (invocation i)) : Nat.card ι ≤ 2 ^ s :=
  card_strings s ▸ Nat.card_le_card_of_injective invocation (.of_comp (f := deterministicIV leading fixed) h)

/-- Devices with distinct fixed fields are at most `2^f`. -/
theorem device_limit (fixed : ι → Vector Bool f) (h : Function.Injective fixed) : Nat.card ι ≤ 2 ^ f :=
  card_strings f ▸ Nat.card_le_card_of_injective fixed h

/-- The invocation `i` has the successor number `steps i` of the direct random string `draw i`, which has
`r (draw i)` bits. For at most one in `2^32` of all values `ω` of these strings do two invocations have one IV. -/
theorem randomIV_unique [Finite ι] [Finite κ] (r : κ → ℕ) (hr : ∀ k, 96 ≤ r k) (draw : ι → κ) (steps f : ι → ℕ)
    (free : ((k : κ) → Vector Bool (r k)) → (i : ι) → Vector Bool (f i))
    (lengths : ∀ i j, r (draw i) + f i = r (draw j) + f j → r (draw i) = r (draw j))
    (preceding : Function.Injective fun i => (draw i, steps i)) (earlier : ∀ i, steps i < Nat.card ι)
    (total : PermittedInvocations false (Nat.card ι)) :
    let IV ω i : Bits := randomIV (successors (steps i) (ω (draw i))) (free ω i) (hr _)
    Nat.card {ω // ¬Function.Injective (IV ω)} * 2 ^ 32 ≤ Nat.card ((k : κ) → Vector Bool (r k)) := by
  intro IV
  have total : Nat.card ι ≤ 2 ^ 32 := by simpa [PermittedInvocations] using total
  let field (ω : (k : κ) → Vector Bool (r k)) (k : κ) (n : ℕ) : Bits := successors n (ω k)
  have fields {ω i j} (e : IV ω i = IV ω j) : field ω (draw i) (steps i) = field ω (draw j) (steps j) := by
    have l := lengths i j (by simpa [IV] using congrArg List.length e)
    simp only [IV, randomIV, Vector.toList_append] at e
    exact (List.append_inj e (by simpa [field] using l)).1
  have apart {ω k k' m n} (e : field ω k m = field ω k' n) (hm : m < 2 ^ 32) (hn : n < 2 ^ 32) (hk : k = k') :
      m = n := by
    subst hk
    have : 2 ^ 32 ≤ 2 ^ r k := Nat.pow_le_pow_right (by decide) (by have := hr k; omega)
    rcases Nat.lt_trichotomy m n with h | h | h
    · exact absurd (Vector.toList_inj.1 e) (successors_distinct _ h (by omega))
    · exact h
    · exact absurd (Vector.toList_inj.1 e.symm) (successors_distinct _ h (by omega))
  classical
  -- A repeated IV is determined by the two invocations and by all strings but one, of which 96 bits are left free.
  have pairs (ω : {ω // ¬Function.Injective (IV ω)}) :
      ∃ p : ι × ι, draw p.1 ≠ draw p.2 ∧ field ω (draw p.1) (steps p.1) = field ω (draw p.2) (steps p.2) := by
    obtain ⟨i, j, e, ne⟩ := Function.not_injective_iff.1 ω.2
    refine ⟨(i, j), fun d => ne (preceding (Prod.ext d ?_)), fields e⟩
    exact apart (fields e) ((earlier i).trans_le total) ((earlier j).trans_le total) d
  choose p ne eq using pairs
  let pad (k : κ) (x : Vector Bool 96) : Vector Bool (r k) := (x ++ zeros (r k - 96)).cast (by have := hr k; omega)
  have := Nat.card_le_card_of_injective (α := {ω // ¬Function.Injective (IV ω)} × Vector Bool 96)
    (fun x => (p x.1, Function.update x.1.1 (draw (p x.1).1) (pad _ x.2))) (by
      rintro ⟨ω, x⟩ ⟨ω', x'⟩ e
      obtain ⟨e₁ : p ω = p ω', e₂⟩ := Prod.mk.inj e
      have h := eq ω; have h' := eq ω'; have d := ne ω
      dsimp only at e₂
      rw [← e₁] at e₂ h'
      generalize draw (p ω).1 = k, draw (p ω).2 = k' at *
      have others (l) (hl : l ≠ k) : ω.1 l = ω'.1 l := by simpa [hl] using congrFun e₂ l
      have here : pad k x = pad k x' := by simpa using congrFun e₂ k
      refine Prod.ext (Subtype.ext (funext fun l => ?_)) ?_
      · by_cases hl : l = k
        · subst hl
          refine successors_inj _ (Vector.toList_inj.1 (h.trans (.trans ?_ h'.symm)))
          simp only [field, others k' d.symm]
        · exact others l hl
      · simp only [pad, ← Vector.toList_inj, Vector.toList_cast, Vector.toList_append] at here ⊢
        exact List.append_cancel_right here)
  simp only [Nat.card_prod, card_strings] at this
  replace := this.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul total total))
  exact (by omega : ∀ a b : ℕ, a * 2 ^ 96 ≤ 2 ^ 32 * 2 ^ 32 * b → a * 2 ^ 32 ≤ b) _ _ this

/-- The hypotheses hold for two strings, each in an IV of 96 bits and its successor in an IV of 128 bits. -/
theorem randomIV_unique_example :
    let IV (ω : Bool → Vector Bool 96) (i : Bool × Bool) : Bits :=
      randomIV (successors i.2.toNat (ω i.1)) (zeros (32 * i.2.toNat))
    Nat.card {ω // ¬Function.Injective (IV ω)} * 2 ^ 32 ≤ Nat.card (Bool → Vector Bool 96) := by
  simpa only using randomIV_unique (ι := Bool × Bool) (fun _ => 96) (fun _ => le_rfl) (·.1) (·.2.toNat) (32 * ·.2.toNat)
    (fun _ _ => zeros _) (fun _ _ _ => rfl) (by decide) (by simp) (.inr (by simp))

end Standards.Sp80038d
