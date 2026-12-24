import Standards.Rfc9106.Lemmas
import Theorems.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Qify

/-! What RFC 9106 asserts of its notation, of the permutation `P` and of the mapping to reference blocks. -/
namespace Standards.Rfc9106
open Function Rfc7693

theorem int32_LE32 (a : ℕ) (h) : int32 (LE32 a h) = a := natOfBytesLE_bytesLE (n := 4) _
theorem int64_LE64 (a : ℕ) (h) : int64 (LE64 a h) = a := natOfBytesLE_bytesLE (n := 8) _

theorem example_LE : LE32 123456 = #v[0x40, 0xE2, 0x01, 0x00] ∧
    LE64 123456 = #v[0x40, 0xE2, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00] := by decide +kernel

/-- The four strings may have the greatest length. -/
theorem longest_inputs : ∃ I : Inputs, [I.P, I.S, I.K, I.X].map (·.length) = .replicate 4 (2 ^ 32 - 1) := by
  obtain ⟨A, hA⟩ : ∃ A : Bytes, A.length = 2 ^ 32 - 1 := ⟨_, List.length_replicate (a := 0)⟩
  exact ⟨{P := A, S := A, p := 1, T := 4, m := 8, t := 1, K := A, X := A, y := 0, range := by simp [hA]}, by simp [hA]⟩

/-- The recommended options take strings of any length that 3.1 allows. They use 2 GiB and 64 MiB of memory,
a 128-bit salt and a 256-bit tag. -/
theorem recommended_sizes (P : Bytes) (S : Vector Byte 16) (K X : Bytes)
    (h : P.length ≤ 2 ^ 32 - 1 ∧ K.length ≤ 2 ^ 32 - 1 ∧ X.length ≤ 2 ^ 32 - 1) :
    [firstRecommended P S K X, secondRecommended P S K X].map (fun I => (1024 * @m' I, 8 * I.S.length, 8 * I.T)) =
    [(2 * 2 ^ 30, 128, 256), (64 * 2 ^ 20, 128, 256)] := by
  show [(1024 * (4 * 4 * (2 ^ 21 / (4 * 4))), 8 * S.toList.length, 8 * 32),
    (1024 * (4 * 4 * (2 ^ 16 / (4 * 4))), 8 * S.toList.length, 8 * 32)] = _
  simp

/-! ## The permutation P -/

private theorem add_mul_injective (b : BitVec 64) : Injective fun a => a + b + 2 * trunc a * trunc b := by
  intro a a' h
  have low : trunc a = trunc a' := by
    have e (a : BitVec 64) : (a + b + 2 * trunc a * trunc b).toNat ≡
        (trunc a).toNat * (1 + 2 * (trunc b).toNat) + b.toNat [MOD 2 ^ 32] := by
      rw [toNat_add_mul, toNat_trunc a]
      refine ((Nat.mod_modEq ..).of_dvd (by norm_num)).trans ?_
      rw [mul_add, mul_one, add_right_comm, mul_left_comm, ← mul_assoc]
      exact ((Nat.mod_modEq ..).symm.add_right _).add_right _
    have := ((e a).symm.trans (congrArg BitVec.toNat h ▸ e a')).add_right_cancel' _
    have := this.cancel_right_of_coprime (Nat.Coprime.pow_left 32 (by simp))
    exact BitVec.eq_of_toNat_eq (by simpa [toNat_trunc, Nat.ModEq] using this)
  simpa [low] using h

private theorem rotr_xor_injective (n : ℕ) (hn) (a : BitVec 64) : Injective fun d => rotr (d ^^^ a) n hn := by
  intro d d' h
  simp only [rotr_eq_rotateRight] at h
  have : d ^^^ a = d' ^^^ a := by
    ext i hi
    have := congrArg (·.getLsbD ((i + 64 - n) % 64)) h
    simp only [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hn] at this
    split at this
    · simpa [show n + (i + 64 - n) % 64 = i by omega, hi] using this
    · simpa [show (i + 64 - n) % 64 - (64 - n) = i by omega, hi, Nat.mod_lt] using this
  simpa using this

theorem GB_injective {a b c d a' b' c' d' : BitVec 64} (h : GB a b c d = GB a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  simp only [GB, Id.run_pure, Prod.mk.injEq] at h
  obtain ⟨ha, hb, hc, hd⟩ := h
  rw [hc] at hb; have hb := rotr_xor_injective _ _ _ hb
  rw [hd] at hc; have hc := add_mul_injective _ hc
  rw [ha] at hd; have hd := rotr_xor_injective _ _ _ hd
  rw [hb] at ha; have ha := add_mul_injective _ ha
  rw [hc] at hb; have hb := rotr_xor_injective _ _ _ hb
  rw [hd] at hc; have hc := add_mul_injective _ hc
  rw [ha] at hd; have hd := rotr_xor_injective _ _ _ hd
  rw [hb] at ha; exact ⟨add_mul_injective _ ha, hb, hc, hd⟩

theorem P_bijective : Bijective P := by
  have : Finite Register := .of_injective _ fun _ _ => BitVec.eq_of_toFin_eq
  have : Finite (Vector Register 8) := .of_injective (fun X (i : Fin 8) => X[i]) fun _ _ h =>
    Vector.ext fun i hi => congrFun h ⟨i, hi⟩
  refine Finite.injective_iff_bijective.1 fun S S' h => ?_
  have join {x y x' y' : BitVec 64} : y ++ x = y' ++ x' ↔ x = x' ∧ y = y' :=
    ⟨fun h => by simpa [halves_append] using congrArg halves h, fun h => by rw [h.1, h.2]⟩
  have inj := @GB_injective
  rw [P_eq_words, P_eq_words] at h
  obtain ⟨g, hg⟩ : ∃ g, GB = g := ⟨_, rfl⟩
  rw [hg] at h inj
  simp only [Vector.mk.injEq, Array.mk.injEq, List.cons.injEq, join] at h
  obtain ⟨⟨e1, f1⟩, ⟨g1, h1⟩, ⟨h2, e2⟩, ⟨f2, g2⟩, ⟨g3, h3⟩, ⟨e3, f3⟩, ⟨f4, g4⟩, ⟨h4, e4⟩, -⟩ := h
  obtain ⟨a1, b2, c3, d4⟩ := inj (Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4)))
  obtain ⟨b1, c2, d3, a4⟩ := inj (Prod.ext f1 (Prod.ext f2 (Prod.ext f3 f4)))
  obtain ⟨c1, d2, a3, b4⟩ := inj (Prod.ext g1 (Prod.ext g2 (Prod.ext g3 g4)))
  obtain ⟨d1, a2, b3, c4⟩ := inj (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4)))
  have a := inj (Prod.ext a1 (Prod.ext a2 (Prod.ext a3 a4)))
  have b := inj (Prod.ext b1 (Prod.ext b2 (Prod.ext b3 b4)))
  have c := inj (Prod.ext c1 (Prod.ext c2 (Prod.ext c3 c4)))
  have d := inj (Prod.ext d1 (Prod.ext d2 (Prod.ext d3 d4)))
  refine Vector.ext fun
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => by
      rw [← append_halves S[_], ← append_halves S'[_]]; simp only [a, b, c, d]

/-- The steps of `GB` on four of sixteen words, with the addition as an argument. -/
def mix (add : BitVec 64 → BitVec 64 → BitVec 64) (v : Vector (BitVec 64) 16) (a b c d : Fin 16) :
    Vector (BitVec 64) 16 :=
  let v := v.set a (add v[a] v[b]); let v := v.set d (rotr (v[d] ^^^ v[a]) 32)
  let v := v.set c (add v[c] v[d]); let v := v.set b (rotr (v[b] ^^^ v[c]) 24)
  let v := v.set a (add v[a] v[b]); let v := v.set d (rotr (v[d] ^^^ v[a]) 16)
  let v := v.set c (add v[c] v[d]); v.set b (rotr (v[b] ^^^ v[c]) 63)

def mixAll (add : BitVec 64 → BitVec 64 → BitVec 64) (v : Vector (BitVec 64) 16) : Vector (BitVec 64) 16 :=
  [(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15), (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13),
    (3, 4, 9, 14)].foldl (fun v (a, b, c, d) => mix add v a b c d) v

/-- The words `v_0, …, v_15`. -/
def labels (S : Vector Register 8) : Vector (BitVec 64) 16 :=
  .ofFn fun k => if k.val % 2 = 0 then (halves S[k.val / 2]).1 else (halves S[k.val / 2]).2

private theorem mix_eq (v : Vector (BitVec 64) 16) (a b c d : Fin 16) (h : [a.val, b, c, d].Nodup) :
    mix (fun a b => a + b + 2 * trunc a * trunc b) v a b c d = let r := GB v[a] v[b] v[c] v[d]
      (((v.set a r.1).set b r.2.1).set c r.2.2.1).set d r.2.2.2 := by
  obtain ⟨⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ : (a.val ≠ b ∧ a.val ≠ c ∧ a.val ≠ d) ∧ (b.val ≠ c ∧ b.val ≠ d) ∧ c.val ≠ d := by
    simpa using h
  ext k hk : 1
  simp only [mix, GB, Id.run_pure, Fin.getElem_fin, Vector.getElem_set, ab, ac, ad, bc, bd, cd, ab.symm, ac.symm,
    ad.symm, bc.symm, bd.symm, cd.symm, ↓reduceIte]
  by_cases ka : a = k <;> by_cases kb : b = k <;> by_cases kc : c = k <;> by_cases kd : d = k <;>
    first | omega | simp only [ka, kb, kc, kd, ↓reduceIte]

private theorem labels_eq (S : Vector Register 8) : labels S = #v[
    (halves S[0]).1, (halves S[0]).2, (halves S[1]).1, (halves S[1]).2, (halves S[2]).1, (halves S[2]).2,
    (halves S[3]).1, (halves S[3]).2, (halves S[4]).1, (halves S[4]).2, (halves S[5]).1, (halves S[5]).2,
    (halves S[6]).1, (halves S[6]).2, (halves S[7]).1, (halves S[7]).2] :=
  Vector.ext fun k hk => by interval_cases k <;> simp [labels]

/-- `P` and a round of BLAKE2b on a message block of zeros differ only in the addition. -/
theorem P_and_round (S : Vector Register 8) (v : Vector (BitVec 64) 16) (i : ℕ) :
    labels (P S) = mixAll (fun a b => a + b + 2 * trunc a * trunc b) (labels S) ∧
    @round BLAKE2b v (.replicate 16 0) i = mixAll (· + ·) v := by
  constructor
  · have e := mix_eq
    obtain ⟨f, hf⟩ : ∃ f, mix (fun a b => a + b + 2 * trunc a * trunc b) = f := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, GB = g := ⟨_, rfl⟩
    rw [hf, hg] at e
    rw [P_eq_words, labels_eq, labels_eq, mixAll, hf, hg]
    simp (disch := decide) only [List.foldl, e, Fin.getElem_fin, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Vector.set_mk,
      Vector.getElem_mk, List.set_toArray, List.getElem_toArray, List.set_cons_succ, List.set_cons_zero,
      List.getElem_cons_succ, List.getElem_cons_zero, halves_append]
  · have e (v a b c d) : @Rfc7693.G BLAKE2b v a b c d 0 0 = mix (· + ·) v a b c d := by
      simp -zeta only [Rfc7693.G, BitVec.add_zero, BitVec.ofNat_eq_ofNat]
      rfl
    simp only [Rfc7693.round, mixAll, List.foldl, Fin.getElem_fin, Vector.getElem_replicate, e, Id.run_pure]

/-! ## The reference block -/

/-- The list `W` has no repeated element, so that its length is `|W|`. -/
theorem W_nodup [Inputs] (r i sl k l) : (W r i sl k l).Nodup := by
  have := sizes; have hk : k.val < q / 4 := k.isLt
  have := Nat.mul_le_mul_left (q / 4) (Nat.min_le_left 3 (4 * r.val + sl))
  have : size r i sl k l ≤ q := by simp only [size]; split_ifs <;> omega
  rw [W_eq]
  refine (List.nodup_range' ..).map_on fun x hx y hy e => ?_
  simp only [List.mem_range'_1] at hx hy
  exact Nat.ModEq.eq_of_abs_lt (congrArg Fin.val e) (by rw [abs_lt]; omega)

/-- How far the integers of Figure 13 are from the mapping of Figure 12. -/
theorem zz_approximates (n J1 : ℕ) (h : 0 < n) (hJ : J1 < 2 ^ 32) :
    (n : ℚ) * (1 - J1 ^ 2 / 2 ^ 64) - 1 ≤ (zz n J1).val ∧ ((zz n J1).val : ℚ) < n * (1 - J1 ^ 2 / 2 ^ 64) + n / 2 ^ 32 := by
  have e := zz_add n J1 h hJ
  have x1 := Nat.div_mul_le_self (J1 ^ 2) (2 ^ 32)
  have x2 := Nat.lt_div_mul_add (a := J1 ^ 2) (show 0 < 2 ^ 32 by norm_num)
  generalize J1 ^ 2 / 2 ^ 32 = x at *
  have y1 := Nat.div_mul_le_self (n * x) (2 ^ 32)
  have y2 := Nat.lt_div_mul_add (a := n * x) (show 0 < 2 ^ 32 by norm_num)
  generalize n * x / 2 ^ 32 = y, (zz n J1).val = z at *
  qify at e x1 x2 y1 y2 h
  constructor <;> nlinarith

end Standards.Rfc9106
