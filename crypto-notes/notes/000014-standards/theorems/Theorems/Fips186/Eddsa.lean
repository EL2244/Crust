import Theorems.Fips186.Numbers
import Theorems.Rfc8032.Ed25519
import Theorems.Rfc8032.Ed448
import Theorems.Sp800186.Maps

/-! 7 and A.2.3: EdDSA and HashEdDSA are Ed25519, Ed25519ph, Ed448 and Ed448ph of RFC 8032. -/
namespace Standards.Fips186.EdDSA
open Rfc7748

private theorem select {p : ℕ} [NeZero p] (x y : GF p) (n k : ℕ) :
    (Sp800186.selectRoot x ((n / 2 ^ k : ℤ) mod 2)).bind (fun x => some (x, y)) =
      if x = 0 ∧ (n.testBit k).toNat = 1 then none else some (if (n.testBit k).toNat ≠ x.val % 2 then -x else x, y) := by
  have x₀ : ((n / 2 ^ k : ℤ) mod 2).val = (n.testBit k).toNat := by
    have := coe_mod (n / 2 ^ k) 2
    rw [Nat.toNat_testBit]; zify at *; exact this
  have m : ((x.val : ℤ) mod 2).val = x.val % 2 := by have := coe_mod x.val 2; omega
  simp only [Sp800186.selectRoot, Fin.ext_iff, x₀, m, Fin.val_one, ne_eq, ite_not, eq_comm (a := x.val % 2)]
  split_ifs <;> rfl

/-- Stated for every modulus and both curves, so that the operations are those of the definitions. -/
private abbrev minusOne (p : ℕ) [NeZero p] : GF p := -1
private abbrev multiple (E : EdDSA) (k : ℕ) := E.D.mul k E.D.G

private theorem sub_minusOne {p : ℕ} [NeZero p] (x : GF p) : x - minusOne p = x + 1 :=
  GF.toZMod_injective (by simp [GF.toZMod_sub, GF.toZMod_neg, GF.toZMod_add])

private theorem five {p : ℕ} [NeZero p] (u v y : GF p) (n k : ℕ) (h) :
    ((Sp800186.sqrtRatio5Mod8 u v h).bind fun x => (Sp800186.selectRoot x ((n / 2 ^ k : ℤ) mod 2)).bind fun x => some (x, y)) =
      let x := u * v ^ 3 * (u * v ^ 7) ^ ((p - 5) / 8)
      let f (x : GF p) := if x = 0 ∧ (n.testBit k).toNat = 1 then none else
        some (if (n.testBit k).toNat ≠ x.val % 2 then -x else x, y)
      if v * x ^ 2 = u then (some x).bind f else if v * x ^ 2 = -u then (some (x * 2 ^ ((p - 1) / 4))).bind f
      else none.bind f := by
  simp only [Sp800186.sqrtRatio5Mod8, select]
  split_ifs <;> rfl

private theorem clear {α : Type} {n : ℕ} (l : List α) (f : α → ℕ) (hf : ∀ a, f a < n) (v : Vector Bool n) (j : ℕ) :
    (Id.run (forIn l v fun a v => pure (.yield (v.set (f a) 0 (hf a)))))[j]?.getD false =
      (decide (j ∉ l.map f) && v[j]?.getD false) := by
  induction l generalizing v with
  | nil => simp
  | cons a l ih =>
    rw [List.forIn_cons]; refine (ih _).trans ?_
    by_cases e : f a = j <;> simp [e, eq_comm (a := j)]

private theorem testBit_bytes {n : ℕ} (v : Vector Bool (8 * n)) (i : ℕ) :
    (natOfBytesLE (bytesOfBitsLsb v)).testBit i = v[i]?.getD false := by
  rw [← natOfBitsLsb_bitsOfBytesLsb, bitsOfBytesLsb_bytesOfBitsLsb, testBit_natOfBitsLsb]; simp

private theorem getD_first {n k : ℕ} (v : Vector Bool n) (h) (i : ℕ) :
    (first k v.toList h)[i]?.getD false = (decide (i < k) && v[i]?.getD false) := by
  by_cases c : i < k
  · simp [first, c, show i < n by simp at h; omega]
  · simp [first, c]

/-- A.2.3, 3 and 4: the bits of `s`. -/
theorem testBit_s_Ed25519 (h) (i : ℕ) :
    (s Ed25519 h).testBit i = (i = 254 || 3 ≤ i && i < 254 && h[i]?.getD false) := by
  have := clear (List.finRange 3) (·.val) (n := b Ed25519) (fun x => x.2.trans (by decide)) (first _ h.toList) i
  simp only [s, Id.run, ite_true, bind, pure, testBit_bytes]
  simp only [Vector.getElem?_set, Id.run, pure, show List.map (·.val) (List.finRange 3) = [0, 1, 2] from rfl] at this ⊢
  rw [getD_first] at this
  split_ifs <;> first | (rw [this]; grind) | (subst i; rfl)

theorem testBit_s_Ed448 (h) (i : ℕ) :
    (s Ed448 h).testBit i = (i = 447 || 2 ≤ i && i < 447 && h[i]?.getD false) := by
  have := clear (List.finRange 2) (·.val) (n := b Ed448) (fun x => x.2.trans (by decide)) (first _ h.toList) i
  have last (v) := clear (between (b Ed448 - 8) (b Ed448 - 1)) (·.val) (n := b Ed448) (fun x => x.2.2.trans_lt (by decide)) v i
  simp only [s, Id.run, reduceCtorEq, ite_false, bind, pure, testBit_bytes] at last ⊢
  rw [last]
  simp only [Vector.getElem?_set, Id.run, pure, show List.map (·.val) (List.finRange 2) = [0, 1] from rfl,
    show List.map (·.val) (between (b Ed448 - 8) (b Ed448 - 1)) = [448, 449, 450, 451, 452, 453, 454,
    455] from rfl] at this ⊢
  rw [getD_first] at this
  split_ifs <;> first | (rw [this]; grind) | (subst i; rfl)

/-! ## Ed25519 -/

section
open Rfc8032.Ed25519 (L B F)

private theorem D25519 : (D Ed25519).toEdwards = edwards25519 ∧ (D Ed25519).G = B :=
  ⟨Sp800186.curves_eq_rfc7748.2.2.1, Sp800186.points_eq_rfc7748.2.2.1⟩

private theorem mul25519 (k : ℕ) (P : edwards25519.Point) : (D Ed25519).mul k P.1 = (k • P).1 := by
  rw [D25519.1]; exact (Edwards.Point.val_nsmul k P).symm

private theorem base25519 (k : ℕ) : multiple Ed25519 k = Rfc8032.Ed25519.mul (k % L) B := by
  rw [multiple, D25519.2]
  exact (mul25519 k edwards25519.base).trans <| .trans (by rw [nsmul_eq_mod_nsmul k Rfc8032.Ed25519.L_nsmul])
    (Rfc8032.Ed25519.mul_eq _ edwards25519.base).symm

/-- 7.2, 7.3. -/
theorem encode_Ed25519 : encode Ed25519 = Rfc8032.Ed25519.encode := (rfl)

theorem decode_Ed25519 : decode Ed25519 = Rfc8032.Ed25519.decode := by
  funext s
  have d : (D Ed25519).d = Rfc8032.Ed25519.d := congrArg Edwards.d D25519.1
  have a : (D Ed25519).a = minusOne p25519 := rfl
  simp only [decode, Rfc8032.Ed25519.decode, root, d, a, sub_minusOne, show b Ed25519 - 1 = 255 from rfl,
    Option.bind_eq_bind, pure]
  exact Option.bind_congr fun y _ => five ..

private theorem scalar25519 (k : Vector Byte 32) (i : ℕ) : (Rfc8032.Ed25519.secretScalar k).testBit i =
    (i = 254 || (3 ≤ i && i < 254 && (natOfBytesLE (first 32 (SHA512 k (by simp)).toList)).testBit i)) := by
  unfold Rfc8032.Ed25519.secretScalar
  dsimp only
  rw [Id.run_pure]
  generalize first 32 _ _ = a
  have hi : i = 8 * (i / 8) + i % 8 := by omega
  have : i % 8 < 8 := by omega
  simp only [Rfc8032.testBit_natOfBytesLE, Vector.getElem_set]
  generalize i / 8 = q, i % 8 = r at *
  subst hi
  split_ifs <;> subst_vars <;> interval_cases r <;> rw [Bool.eq_iff_iff] <;> simp <;> grind

/-- A.2.3: the bits are numbered so that `s`, the second half of `H(d)` and the public key are those of RFC 8032. -/
theorem s_Ed25519 (d) : s Ed25519 (H Ed25519 d) = Rfc8032.Ed25519.secretScalar d := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [scalar25519, testBit_s_Ed25519, ← natOfBitsLsb_bitsOfBytesLsb, testBit_natOfBitsLsb]
  by_cases c : i < 254 <;> simp [H, first, bitsOfBytesLsb_take, List.getElem?_take, c]
  simp [show i < 256 by omega, show i < 512 by omega]

theorem hdigest2_Ed25519 (d : Vector Byte 32) :
    hdigest2 Ed25519 (H Ed25519 d) = first 32 ((SHA512 d (by simp)).toList.drop 32) := by
  refine Vector.toList_inj.1 (bitsOfBytesLsb_injective ?_)
  rw [hdigest2, bitsOfBytesLsb_bytesOfBitsLsb]
  simp [H, first, bitsOfBytesLsb_drop, List.take_of_length_le, show b Ed25519 = 256 from rfl]

theorem publicKey_Ed25519 : publicKey Ed25519 = Rfc8032.Ed25519.publicKey := by
  funext d
  have := (mul25519 (Rfc8032.Ed25519.secretScalar d) edwards25519.base).trans (Rfc8032.Ed25519.mul_eq _ edwards25519.base).symm
  rw [publicKey, s_Ed25519, encode_Ed25519, Rfc8032.Ed25519.publicKey, D25519.2]
  exact congrArg Rfc8032.Ed25519.encode this

theorem keyPair_Ed25519 : keyPair Ed25519 = Rfc8032.Ed25519.keyGeneration := by
  funext x; cases x <;> simp [keyPair, Rfc8032.Ed25519.keyGeneration, publicKey_Ed25519]

private theorem S25519 (r k s : ℕ) : encodeInteger Ed25519 ((r + k * s : ℤ) mod (D Ed25519).n) =
    (GF.ofNat L (r + k % L * s)).bytesLE 32 := by
  refine congrArg (GF.bytesLE 32 · _) (Fin.ext ?_)
  have := coe_mod (r + k * s) L
  change ((r + k * s : ℤ) mod L).val = (r + k % L * s) % L
  rw [Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]; exact_mod_cast this

private theorem holds25519 (e t u) {R A R' A'} (hR : Rfc8032.Ed25519.decode R = some R') (hA : Rfc8032.Ed25519.decode A = some A') :
    holds Ed25519 e t u R' A' = match e with
      | .multiplied => decide (Rfc8032.Ed25519.mul 8 (Rfc8032.Ed25519.mul t B) =
          edwards25519.add (Rfc8032.Ed25519.mul 8 R') (Rfc8032.Ed25519.mul 8 (Rfc8032.Ed25519.mul u A')))
      | .plain => decide (Rfc8032.Ed25519.mul t B = edwards25519.add R' (Rfc8032.Ed25519.mul u A')) := by
  lift R' to edwards25519.Point using (Rfc8032.Ed25519.decode_eq_some.1 hR).1
  lift A' to edwards25519.Point using (Rfc8032.Ed25519.decode_eq_some.1 hA).1
  have G : (D Ed25519).G = edwards25519.base.1 := D25519.2
  have : B = edwards25519.base.1 := rfl
  cases e <;> simp only [holds, G, this, D25519.1, ← Edwards.Point.val_nsmul, Rfc8032.Ed25519.mul_eq, mul_nsmul', c]

variable {M : Bytes} {C : Rfc8032.Context} {d Q : Vector Byte 32} {σ : Vector Byte 64} {e : Rfc8032.Equation}

/-- 7.6, 7.8.1: for a valid key pair. -/
theorem sign_Ed25519 {h h'} : sign Ed25519 M d (publicKey Ed25519 d) C h = Rfc8032.Ed25519.sign .Ed25519 d M h' := by
  have hash (x h) : Rfc8032.Ed25519.Scheme.H .Ed25519 x h = SHA512 x (by bound) := rfl
  have ph (h) : Rfc8032.Ed25519.Scheme.PH .Ed25519 M h = M := rfl
  have base := base25519
  simp only [multiple] at base
  simp only [sign, Rfc8032.Ed25519.sign, dite_true, base, S25519, s_Ed25519, hdigest2_Ed25519,
    publicKey_Ed25519, encode_Ed25519, hash, ph]

theorem signPrehash_Ed25519 {h h'} : signPrehash Ed25519 M d (publicKey Ed25519 d) C h = Rfc8032.Ed25519.sign (.Ed25519ph C) d M h' := by
  have base := base25519
  simp only [multiple] at base
  simp only [signPrehash, prehash, Rfc8032.Ed25519.sign, ite_true, dite_true, base, S25519, s_Ed25519,
    hdigest2_Ed25519, publicKey_Ed25519,
    encode_Ed25519, Rfc8032.Ed25519.Scheme.H, Rfc8032.Ed25519.Scheme.PH, Rfc8032.Ed25519.Scheme.dom2, List.append_assoc]

/-- 7.7, 7.8.2: for all strings of the right lengths, with either equation. -/
theorem verify_Ed25519 {h h'} : verify Ed25519 e M σ Q C h = Rfc8032.Ed25519.verify e .Ed25519 Q M σ h' := by
  simp only [verify, Rfc8032.Ed25519.verify, Id.run, pure, dite_true, decode_Ed25519, GF.ofNat?,
    show (D Ed25519).n = L from rfl,
    Rfc8032.Ed25519.Scheme.H, Rfc8032.Ed25519.Scheme.PH, Rfc8032.Ed25519.Scheme.dom2, List.nil_append, List.append_assoc]
  split <;> rename_i hR <;> simp only [hR]
  by_cases c : natOfBytesLE (first 32 (σ.toList.drop 32)) < L <;> simp only [c, not_true, not_false_eq_true,
    ite_true, ite_false, dite_true, dite_false]
  split <;> rename_i hQ <;> simp only [hQ]
  exact holds25519 _ _ _ hR hQ

theorem verifyPrehash_Ed25519 {h h'} : verifyPrehash Ed25519 e M σ Q C h = Rfc8032.Ed25519.verify e (.Ed25519ph C) Q M σ h' := by
  simp only [verifyPrehash, prehash, Rfc8032.Ed25519.verify, Id.run, pure, ite_true, dite_true, decode_Ed25519,
    GF.ofNat?, show (D Ed25519).n = L from rfl,
    Rfc8032.Ed25519.Scheme.H, Rfc8032.Ed25519.Scheme.PH, Rfc8032.Ed25519.Scheme.dom2, List.append_assoc,
    Vector.toList_append]
  split <;> rename_i hR <;> simp only [hR]
  by_cases c : natOfBytesLE (first 32 (σ.toList.drop 32)) < L <;> simp only [c, not_true, not_false_eq_true,
    ite_true, ite_false, dite_true, dite_false]
  split <;> rename_i hQ <;> simp only [hQ]
  exact holds25519 _ _ _ hR hQ

end

/-! ## Ed448 -/

section
open Rfc8032.Ed448 (L B F)
set_option exponentiation.threshold 456

private theorem D448 : (D Ed448).toEdwards = edwards448 ∧ (D Ed448).G = B :=
  ⟨rfl, Sp800186.points_eq_rfc7748.2.2.2.1⟩

private theorem mul448 (k : ℕ) (P : edwards448.Point) : (D Ed448).mul k P.1 = (k • P).1 := by
  rw [D448.1]; exact (Edwards.Point.val_nsmul k P).symm

private theorem base448 (k : ℕ) : multiple Ed448 k = Rfc8032.Ed448.mul (k % L) B := by
  rw [multiple, D448.2]
  exact (mul448 k edwards448.base).trans <| .trans (by rw [nsmul_eq_mod_nsmul k Rfc8032.Ed448.L_nsmul])
    (Rfc8032.Ed448.mul_eq _ edwards448.base).symm

/-- 7.2, 7.3. -/
theorem encode_Ed448 : encode Ed448 = Rfc8032.Ed448.encode := (rfl)

theorem decode_Ed448 : decode Ed448 = Rfc8032.Ed448.decode := by
  funext s
  have d : (D Ed448).d = Rfc8032.Ed448.d := congrArg Edwards.d D448.1
  have a : (D Ed448).a = Sp800186.Edwards448.a := rfl
  simp only [decode, Rfc8032.Ed448.decode, root, Sp800186.sqrtRatio3Mod4, d, a, Sp800186.Edwards448,
    show b Ed448 - 1 = 455 from rfl,
    Option.bind_eq_bind, pure, ne_eq, ite_not (p := _ * _ = _)]
  refine Option.bind_congr fun y _ => ?_
  split <;> simp only [Option.bind_some, Option.bind_none, select]

private theorem scalar448 (k : Vector Byte 57) (i : ℕ) : (Rfc8032.Ed448.secretScalar k).testBit i =
    (i = 447 || (2 ≤ i && i < 447 && (natOfBytesLE (first 57 (Rfc8032.SHAKE256 k 114).toList)).testBit i)) := by
  unfold Rfc8032.Ed448.secretScalar
  dsimp only
  rw [Id.run_pure]
  generalize first 57 _ _ = a
  have hi : i = 8 * (i / 8) + i % 8 := by omega
  have : i % 8 < 8 := by omega
  simp only [Rfc8032.testBit_natOfBytesLE, Vector.getElem_set]
  generalize i / 8 = q, i % 8 = r at *
  subst hi
  split_ifs <;> subst_vars <;> interval_cases r <;> rw [Bool.eq_iff_iff] <;> simp <;> grind

/-- A.2.3: the bits are numbered so that `s`, the second half of `H(d)` and the public key are those of RFC 8032. -/
theorem s_Ed448 (d) : s Ed448 (H Ed448 d) = Rfc8032.Ed448.secretScalar d := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [scalar448, testBit_s_Ed448, ← natOfBitsLsb_bitsOfBytesLsb, testBit_natOfBitsLsb]
  by_cases c : i < 447 <;> simp [H, first, bitsOfBytesLsb_take, List.getElem?_take, c, SHAKE256]
  simp [show i < 456 by omega, show i < 912 by omega]

theorem hdigest2_Ed448 (d : Vector Byte 57) :
    hdigest2 Ed448 (H Ed448 d) = first 57 ((Rfc8032.SHAKE256 d 114).toList.drop 57) := by
  refine Vector.toList_inj.1 (bitsOfBytesLsb_injective ?_)
  rw [hdigest2, bitsOfBytesLsb_bytesOfBitsLsb]
  simp [H, first, bitsOfBytesLsb_drop, List.take_of_length_le, show b Ed448 = 456 from rfl, SHAKE256]

theorem publicKey_Ed448 : publicKey Ed448 = Rfc8032.Ed448.publicKey := by
  funext d
  have := (mul448 (Rfc8032.Ed448.secretScalar d) edwards448.base).trans (Rfc8032.Ed448.mul_eq _ edwards448.base).symm
  rw [publicKey, s_Ed448, encode_Ed448, Rfc8032.Ed448.publicKey, D448.2]
  exact congrArg Rfc8032.Ed448.encode this

theorem keyPair_Ed448 : keyPair Ed448 = Rfc8032.Ed448.keyGeneration := by
  funext x; cases x <;> simp [keyPair, Rfc8032.Ed448.keyGeneration, publicKey_Ed448]

private theorem S448 (r k s : ℕ) : encodeInteger Ed448 ((r + k * s : ℤ) mod (D Ed448).n) =
    (GF.ofNat L (r + k % L * s)).bytesLE 57 := by
  refine congrArg (GF.bytesLE 57 · _) (Fin.ext ?_)
  have := coe_mod (r + k * s) L
  change ((r + k * s : ℤ) mod L).val = (r + k % L * s) % L
  rw [Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]; exact_mod_cast this

private theorem holds448 (e t u) {R A R' A'} (hR : Rfc8032.Ed448.decode R = some R') (hA : Rfc8032.Ed448.decode A = some A') :
    holds Ed448 e t u R' A' = match e with
      | .multiplied => decide (Rfc8032.Ed448.mul 4 (Rfc8032.Ed448.mul t B) =
          edwards448.add (Rfc8032.Ed448.mul 4 R') (Rfc8032.Ed448.mul 4 (Rfc8032.Ed448.mul u A')))
      | .plain => decide (Rfc8032.Ed448.mul t B = edwards448.add R' (Rfc8032.Ed448.mul u A')) := by
  lift R' to edwards448.Point using (Rfc8032.Ed448.decode_eq_some.1 hR).1
  lift A' to edwards448.Point using (Rfc8032.Ed448.decode_eq_some.1 hA).1
  have G : (D Ed448).G = edwards448.base.1 := D448.2
  have : B = edwards448.base.1 := rfl
  cases e <;> simp only [holds, G, this, D448.1, ← Edwards.Point.val_nsmul, Rfc8032.Ed448.mul_eq, mul_nsmul', c]

variable {M : Bytes} {C : Rfc8032.Context} {d Q : Vector Byte 57} {σ : Vector Byte 114} {e : Rfc8032.Equation}

/-- 7.6, 7.8.1: for a valid key pair. -/
theorem sign_Ed448 {h} : sign Ed448 M d (publicKey Ed448 d) C h = Rfc8032.Ed448.sign (.Ed448 C) d M := by
  have base := base448
  simp only [multiple] at base
  simp only [sign, Rfc8032.Ed448.sign, reduceCtorEq, dite_false, SHAKE256, base, S448, s_Ed448, hdigest2_Ed448,
    publicKey_Ed448, encode_Ed448,
    Rfc8032.Ed448.Scheme.H, Rfc8032.Ed448.Scheme.PH, Rfc8032.Ed448.Scheme.dom4, List.append_assoc]

theorem signPrehash_Ed448 {h} : signPrehash Ed448 M d (publicKey Ed448 d) C h = Rfc8032.Ed448.sign (.Ed448ph C) d M := by
  have base := base448
  simp only [multiple] at base
  simp only [signPrehash, prehash, Rfc8032.Ed448.sign, reduceCtorEq, ite_false, dite_false, SHAKE256, base, S448,
    s_Ed448, hdigest2_Ed448, publicKey_Ed448,
    encode_Ed448, Rfc8032.Ed448.Scheme.H, Rfc8032.Ed448.Scheme.PH, Rfc8032.Ed448.Scheme.dom4, List.append_assoc]

/-- 7.7, 7.8.2: for all strings of the right lengths, with either equation. -/
theorem verify_Ed448 {h} : verify Ed448 e M σ Q C h = Rfc8032.Ed448.verify e (.Ed448 C) Q M σ := by
  simp only [verify, Rfc8032.Ed448.verify, Id.run, pure, reduceCtorEq, dite_false, SHAKE256, decode_Ed448, GF.ofNat?,
    show (D Ed448).n = L from rfl,
    Rfc8032.Ed448.Scheme.H, Rfc8032.Ed448.Scheme.PH, Rfc8032.Ed448.Scheme.dom4, List.append_assoc]
  split <;> rename_i hR <;> simp only [hR]
  by_cases c : natOfBytesLE (first 57 (σ.toList.drop 57)) < L <;> simp only [c, not_true, not_false_eq_true,
    ite_true, ite_false, dite_true, dite_false]
  split <;> rename_i hQ <;> simp only [hQ]
  exact holds448 _ _ _ hR hQ

theorem verifyPrehash_Ed448 {h} : verifyPrehash Ed448 e M σ Q C h = Rfc8032.Ed448.verify e (.Ed448ph C) Q M σ := by
  simp only [verifyPrehash, prehash, Rfc8032.Ed448.verify, Id.run, pure, reduceCtorEq, ite_false, dite_false,
    SHAKE256, decode_Ed448, GF.ofNat?, show (D Ed448).n = L from rfl,
    Rfc8032.Ed448.Scheme.H, Rfc8032.Ed448.Scheme.PH, Rfc8032.Ed448.Scheme.dom4, List.append_assoc, Vector.toList_append]
  split <;> rename_i hR <;> simp only [hR]
  by_cases c : natOfBytesLE (first 57 (σ.toList.drop 57)) < L <;> simp only [c, not_true, not_false_eq_true,
    ite_true, ite_false, dite_true, dite_false]
  split <;> rename_i hQ <;> simp only [hQ]
  exact holds448 _ _ _ hR hQ

end

/-! ## Both curves -/

variable (E : EdDSA)

/-- 7.1, 7.4. -/
theorem parameters : E.D.h = 2 ^ E.c ∧ E.b = if E = Ed25519 then 256 else 456 := by cases E <;> exact ⟨rfl, rfl⟩

/-- 7.1: secret scalars are multiples of `2^c`. -/
theorem dvd_s (h) : 2 ^ E.c ∣ E.s h := by
  refine Nat.dvd_of_mod_eq_zero (Nat.eq_of_testBit_eq fun i => ?_)
  cases E <;> simp [Nat.testBit_mod_two_pow, testBit_s_Ed25519, testBit_s_Ed448, c, -Nat.reducePow] <;> omega

/-- 7.3: decoding undoes encoding, and takes nothing else. -/
theorem decode_eq_some {s P} : E.decode s = some P ↔ E.D.OnCurve P ∧ E.encode P = s := by
  cases E
  · rw [decode_Ed25519, D25519.1]; exact Rfc8032.Ed25519.decode_eq_some
  · rw [decode_Ed448]; exact Rfc8032.Ed448.decode_eq_some

variable {E} {M : Bytes} {C d Q σ e} (hM : E.Short 354 M)
include hM

/-- 7.6 to 7.8: signatures verify, and the equation without the factor `2^c` is sufficient. -/
theorem verify_sign {h h'} : E.verify e M (E.sign M d (E.publicKey d) C h) (E.publicKey d) C h ∧
    E.verifyPrehash e M (E.signPrehash M d (E.publicKey d) C h') (E.publicKey d) C h' := by
  cases E
  · have : Rfc8032.Ed25519.Short M := by have := hM rfl; omega
    rw [sign_Ed25519 (h' := this), signPrehash_Ed25519 (h' := this), verify_Ed25519 (h' := this),
      verifyPrehash_Ed25519 (h' := this), publicKey_Ed25519]
    exact ⟨Rfc8032.Ed25519.verify_sign d, Rfc8032.Ed25519.verify_sign d⟩
  · rw [sign_Ed448, signPrehash_Ed448, verify_Ed448, verifyPrehash_Ed448, publicKey_Ed448]
    exact ⟨Rfc8032.Ed448.verify_sign d, Rfc8032.Ed448.verify_sign d⟩

theorem multiplied_of_plain {h h'} : (E.verify .plain M σ Q C h → E.verify .multiplied M σ Q C h) ∧
    (E.verifyPrehash .plain M σ Q C h' → E.verifyPrehash .multiplied M σ Q C h') := by
  cases E
  · have : Rfc8032.Ed25519.Short M := by have := hM rfl; omega
    simp only [verify_Ed25519 (h' := this), verifyPrehash_Ed25519 (h' := this)]
    exact ⟨Rfc8032.Ed25519.multiplied_of_plain, Rfc8032.Ed25519.multiplied_of_plain⟩
  · simp only [verify_Ed448, verifyPrehash_Ed448]
    exact ⟨Rfc8032.Ed448.multiplied_of_plain, Rfc8032.Ed448.multiplied_of_plain⟩

end Standards.Fips186.EdDSA
