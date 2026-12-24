import Vrf.Symmetric.Rows.Proof.AesEnc
import Vrf.Symmetric.Rows.Statement.AesRows
/-! # The rounds are those of AES -/
noncomputable section
namespace Vrf.Symmetric.Rows.Aes
open Vole Faest

def st {n : ℕ} (l : List B8) : Fin n → Byte F2 := fun i => ofB (l.getD i 0)
theorem getD_add {a b : List B8} {i} (ha : i < a.length) (hb : i < b.length) : (addBytes a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  simp [addBytes, List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]
theorem st_add {n} {a b : List B8} (ha : a.length = n) (hb : b.length = n) : st (n := n) (addBytes a b) = st a + st b :=
  funext fun i => by rw [st, getD_add (by omega) (by omega), ofB_add]; rfl
theorem st_bytes {n m : ℕ} (x : Bits (Fin n)) (a) (h : 8 * (a + m) ≤ n) :
    (fun i : Fin m => ofB ((bytesOf (toVec x)).getD (a + i) 0)) = grid (wire x) (8 * a) m 8 := by
  ext i j
  have := i.2; have := j.2
  rw [bytesOf, Enc.tab_getD _ _ (by omega), ← ofVec_toVec x]
  simp only [ofB, ofVec_toVec, grid, wire, show 8 * a + 8 * i.val + j.val < n by omega, dite_true]
  rw [← ofVec_toVec x]
  simp only [ofVec, BitVec.getLsbD_extractLsb', j.2, decide_true, Bool.true_and, ofVec_toVec, Nat.mul_add]
theorem known_bits (b : Blk) : (known b : State F2) = grid (wire b) 0 16 8 := rfl
theorem known_ofBytes (l : List B8) : (known (ofVec (ofBytes 128 l)) : State F2) = st l := by
  ext i j
  have := i.2; have := j.2
  simp only [known_bits, grid, wire, show 0 + 8 * i.val + j.val < 128 by omega, dite_true, ofVec, ofBytes, getLsbD_bvOfFn, decide_true,
    Bool.true_and, st, ofB, show (0 + 8 * i.val + j.val) / 8 = i by omega, show (0 + 8 * i.val + j.val) % 8 = j by omega]
  simp [List.getD_eq_getElem?_getD]
theorem known_add (a b : Blk) : (known (a + b) : State F2) = known a + known b := by
  ext i j; simp only [known_bits, grid, wire, Pi.add_apply]; split <;> simp
theorem known_inj {a b : Blk} (h : (known a : State F2) = known b) : a = b := funext fun i => by
  have := congrFun (congrFun h ⟨i / 8, by omega⟩) ⟨i % 8, by omega⟩
  simpa only [known_bits, grid, wire, show 0 + 8 * (i.val / 8) + i.val % 8 = i by omega, i.2, dite_true] using this
theorem sbox_ofB (a : B8) : aff (binv (ofB a)) + const 0x63 = ofB (sbox a) := by rw [binv_ofB, aff_ofB, sbox_affine]
theorem st_subShift {s : List B8} (h : s.length = 16) : st (subShift 4 s) = (fun i : Fin 16 => aff (binv (st s (5 * i)))) + fun _ => const 0x63 := by
  ext1 i
  have e : ∀ i : Fin 16, 4 * ((i.val / 4 + rowShift 4 (i.val % 4)) % 4) + i.val % 4 = (5 * i).val := by decide
  rw [Pi.add_apply, st, st, sbox_ofB, subShift, shiftRows, Enc.tab_getD _ _ i.2, e]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show (5 * i).val < s.length by omega)]
theorem st_mix (s : List B8) : st (mixColumns 4 s) = mix ![2, 3, 1, 1] (st s) := by
  have e : ∀ (i : Fin 16) (t : Fin 4), 4 * (i.val / 4) + (i.val % 4 + t.val) % 4 = (at' i t).val := by decide
  refine Eq.trans (funext fun i => ?_) (mix_ofB (by decide) fun i => s.getD i 0).symm
  have one (a : B8) : byte 1 * a = a := GF.one_mul a
  rw [st, mixColumns, Enc.tab_getD _ _ i.2]
  simp only [Function.comp, mixB, ← e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one]; rfl
theorem mix_add {A : Type} [CommRing A] (c) (a b : State A) : mix c (a + b) = mix c a + mix c b := by
  ext1 i; simp only [mix, Pi.add_apply, lin_add, Finset.sum_add_distrib]
theorem mix_const : mix ![2, 3, 1, 1] (fun _ => const 0x63 : State F2) = fun _ => const 0x63 :=
  funext fun _ => (by decide +kernel : ∑ t : Fin 4, lin (gm (![2, 3, 1, 1] t)) (const 0x63 : Byte F2) = const 0x63)
section
variable {R : ℕ} {K inp : List B8} (hK : K.length = 4 * 4 * (R + 1)) (hi : inp.length = 16) {k : ℕ → State F2}
  (hk : ∀ r ≤ R, k r = st (roundKey 4 K r))
include hK hi hk
theorem run_rounds (r) (hr : r < R) : (roundState 4 K inp r).length = 16 ∧ run R k r 0 (k 0 + st inp) = st (roundState 4 K inp r) := by
  induction r with
  | zero => exact ⟨by rw [roundState, addBytes_len, roundKey_length hK (by omega), hi]; rfl,
      by rw [run, roundState, st_add hi (roundKey_length hK (by omega)), hk 0 (by omega), add_comm]⟩
  | succ r ih =>
    obtain ⟨l, e⟩ := ih (by omega)
    have := roundKey_length hK (show r + 1 < R + 1 by omega)
    refine ⟨by rw [roundState, addBytes_len, this, mixColumns_length]; rfl, ?_⟩
    rw [run_add, e, roundState, st_add (mixColumns_length _ _) this, st_mix, st_subShift l, mix_add, mix_const, ← hk _ (by omega)]
    simp only [run, up, zero_add, if_neg (show r + 1 ≠ R by omega)]; rfl
theorem run_encrypt (h : 0 < R) : run R k R 0 (k 0 + st inp) = st (Faest.encrypt 4 R K inp) := by
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 1 := ⟨R - 1, by omega⟩
  obtain ⟨l, e⟩ := run_rounds hK hi hk r (by omega)
  rw [run_add, e, Faest.encrypt, st_add (subShift_length _ _) (roundKey_length hK (by omega)), st_subShift, ← hk _ le_rfl]
  · simp only [run, up, zero_add, if_true]; rfl
  · exact l
end
theorem getD_word (K : List B8) (i) (b : Fin 4) : (word K i).getD b 0 = K.getD (4 * i + b) 0 := by
  simp [word, List.getD_eq_getElem?_getD]
theorem rcon_eq : ∀ j < 10, (const (pmod (2 ^ j) 0x11b) : Byte F2) = ofB (rcon j) := by decide +kernel
theorem expand {m : ℕ} (hm : m = 4 ∨ m = 6) (a : Bits (Fin (32 * m))) : let K := keyExpansion m 4 (m + 6) (bytesOf (toVec a))
    K.length = 4 * 4 * (m + 6 + 1) ∧ ∀ r ≤ m + 6, plainKeys m (wire a) r = st (roundKey 4 K r) := by
  intro K
  have h1 : 1 ≤ m := by omega
  obtain ⟨l, t, f⟩ := build_spec (OWF.stepE_local h1) (init := bytesOf (toVec a)) (by rw [bytesOf, Enc.tab_length]; omega)
    (4 * (m + 6 + 1) - m) fun k i a _ c => OWF.stepE_length h1 k i a c
  change K.length = _ at l; change K.take _ = _ at t; change ∀ i, _ → _ → word K i = OWF.stepE m K i at f
  have W (i) (hi : i < 4 * (m + 7)) : words m (wire a) (fun _ t => binv ∘ t) i = st (word K i) := by
    induction i using Nat.strong_induction_on with | _ i ih =>
    rw [words]
    split
    · rw [show 32 * i = 8 * (4 * i) by omega, ← st_bytes a _ (by omega), ← t]
      ext1 b; rw [st, getD_word]
      simp [List.getD_eq_getElem?_getD, show 4 * i + b.val < 4 * m by omega]
    · have w1 := word_length K (i - 1) (by omega); have w2 := word_length K (i - m) (by omega)
      rw [f i (by omega) (by omega), ih (i - m) (by omega) (by omega)]; dsimp only
      rw [ih (i - 1) (by omega) (by omega), OWF.stepE, if_neg (show ¬ (m > 6 ∧ _) by omega)]
      split
      · rw [st_add w2 (by simp [addBytes, rotWord, w1]), st_add (by simp [rotWord, w1]) rfl, rcon_eq _ (by rcases hm with rfl | rfl <;> omega)]
        congr 1
        obtain ⟨x, y, z, u, e⟩ := List.length_eq_four.1 w1
        rw [e]; ext1 b
        fin_cases b <;> simp [st, rotWord, sbox_ofB, ofB_zero]
      · rw [st_add w2 w1]
  refine ⟨by omega, fun r hr => funext fun i => ?_⟩
  rw [plainKeys, keys, W _ (by omega), st, st, getD_word]
  simp [roundKey, List.getD_eq_getElem?_getD, show 4 * (4 * r + i.val / 4) + i.val % 4 = 16 * r + i.val by omega]
/-- All rounds from the first key give the ciphertext. -/
theorem run_aes {m : ℕ} (hm : m = 4 ∨ m = 6) (a : Bits (Fin (32 * m))) (x : Blk) :
    run (m + 6) (plainKeys m (wire a)) (m + 6) 0 (plainKeys m (wire a) 0 + known x) = known (aes _ a x) := by
  obtain ⟨l, k⟩ := expand hm a
  have e : known x = st (bytesOf (toVec x)) := by
    rw [known_bits, ← st_bytes x 0 le_rfl]; ext1 i; simp only [st, zero_add]
  rw [e, run_encrypt (inp := bytesOf (toVec x)) l (Enc.tab_length _ _) k (by omega), aes,
    aes_eq_encrypt (by omega), known_ofBytes]
  rcases hm with rfl | rfl <;> rfl
open Standards Fips197 in
theorem standard : Standard := fun m R _ h a x i => by
  have main (hm : m = 4 ∨ m = 6) (hR : R = m + 6) (l : (keyExpansion m 4 R (bytesOf (toVec a))).length = 4 * 4 * (R + 1))
      (k : ∀ r ≤ R, plainKeys m (wire a) r = st (roundKey 4 (keyExpansion m 4 R (bytesOf (toVec a))) r)) :
      let k := plainKeys m (wire a); let w := KEYEXPANSION m (bytesLE (toVec a))
      (∀ r : Fin (R + 1), k r i = ofVec w.flatten[16 * r.val + i.val]) ∧
      run R k R 0 (k 0 + known x) i = ofVec (CIPHER (bytesLE (toVec x)) R w)[i] := by
    have e : known x = st (bytesOf (toVec x)) := by
      rw [known_bits, ← st_bytes x 0 le_rfl]; ext1 i; simp only [st, zero_add]
    rw [AESForm.bytesOf_eq, AESForm.keyExpansion_eq] at l k
    refine ⟨fun r => ?_, ?_⟩
    · rw [k r (by omega), st, ofB]
      simp [roundKey, AESForm.elements, List.getElem?_take, show 16 * r.val + i.val < 4 * (R + 1) * 4 by omega]
    · rw [e, run_encrypt (inp := bytesOf (toVec x)) l (Enc.tab_length _ _) k (by omega), AESForm.bytesOf_eq (n := 16),
        AESForm.encrypt_eq, st, ofB]
      simp [AESForm.elements]
  rcases table3 m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [main (.inl rfl) rfl (expand (m := 4) (.inl rfl) a).1 (expand (m := 4) (.inl rfl) a).2,
    main (.inr rfl) rfl (expand (m := 6) (.inr rfl) a).1 (expand (m := 6) (.inr rfl) a).2, absurd h (by decide)]
theorem run_congr {R : ℕ} {k k' : ℕ → State F2} (h : ∀ r ≤ R, k r = k' r) (m r x) (e : r + m ≤ R) : run R k m r x = run R k' m r x := by
  induction m generalizing r x with
  | zero => rfl
  | succ m ih => rw [run, run, ih _ _ (by omega), up, up, h _ (by omega)]
end Vrf.Symmetric.Rows.Aes
