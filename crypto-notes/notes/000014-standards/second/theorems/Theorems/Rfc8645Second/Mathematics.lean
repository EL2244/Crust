import Standards.Rfc8645Second
import Standards.Field.Lemmas
import Theorems.Basic
import Theorems.Basic.Binary
import Mathlib.Algebra.Order.Floor.Semifield

/-! RFC 8645 in Mathlib's terms, and the proofs that the definitions which run compute the same. -/
namespace Standards.Rfc8645Second.Mathematics
open Polynomial
variable {s m n : ℕ}

/-! ## Strings -/

/-- 3: a string as a binary fraction. -/
def fraction (X : V s) : ℚ := X.toNat / 2 ^ s

theorem piece_eq (X : V s) (j : ℕ) : (piece n X j).toNat = ⌊fraction X * (2 ^ n) ^ (j + 1)⌋₊ % 2 ^ n := by
  rw [piece, BitVec.toNat_ofNat, ← Nat.floor_div_eq_div (K := ℚ), fraction, div_mul_eq_mul_div, ← pow_mul]; simp

/-- 3: the bits by their places, counted from the left. -/
theorem getMsbD_piece (X : V s) (j i : ℕ) : (piece n X j).getMsbD i = (i < n && X.getMsbD (n * j + i)) := by
  simp only [piece, BitVec.getMsbD, BitVec.getLsbD_ofNat, Nat.testBit_div_two_pow, Nat.testBit_mul_two_pow,
    BitVec.testBit_toNat, Nat.mul_succ]
  by_cases h : i < n <;> by_cases h' : n * j + i < s
  · simp [h, h', show n - 1 - i < n by omega, show n * j + n ≤ n - 1 - i + s by omega]; congr 1; omega
  · simp [h, h', show ¬n * j + n ≤ n - 1 - i + s by omega]
  all_goals simp [h]

theorem getMsbD_join [NeZero n] (G : ℕ → V n) (p : ℕ) :
    (join s G).getMsbD p = (p < s && (G (p / n)).getMsbD (p % n)) := by
  have hn := NeZero.pos n
  have term (j p : ℕ) : (BitVec.ofNat s ((G j).toNat * 2 ^ s / 2 ^ (n * (j + 1)))).getMsbD p =
      (p < s && p / n = j && (G j).getMsbD (p % n)) := by
    have := Nat.div_add_mod p n; have := Nat.mod_lt p hn
    simp only [BitVec.getMsbD, BitVec.getLsbD_ofNat, Nat.testBit_div_two_pow, Nat.testBit_mul_two_pow,
      BitVec.testBit_toNat, Nat.mul_succ]
    by_cases h : p < s; swap; · simp [h]
    rcases Nat.lt_trichotomy (p / n) j with e | rfl | e
    · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt e)
      rw [BitVec.getLsbD_of_ge _ _ (by rw [Nat.mul_succ] at this; omega)]; simp [e.ne]
    · simp [*, show s - 1 - p < s by omega, show s ≤ s - 1 - p + (n * (p / n) + n) by omega]; congr 1; omega
    · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt e)
      rw [Nat.mul_succ] at this
      simp [e.ne', show ¬s ≤ s - 1 - p + (n * j + n) by omega]
  have sum (b p : ℕ) :
      (BitVec.ofNat s ((List.range b).map fun j => (G j).toNat * 2 ^ s / 2 ^ (n * (j + 1))).sum).getMsbD p =
      (p < s && p / n < b && (G (p / n)).getMsbD (p % n)) := by
    induction b generalizing p with
    | zero => simp
    | succ b ih =>
      rw [List.sum_range_succ, BitVec.ofNat_add, BitVec.add_eq_or_of_and_eq_zero, BitVec.getMsbD_or, ih, term]
      · rcases Nat.lt_trichotomy (p / n) b with e | rfl | e
        · simp [e, e.ne, Nat.lt_succ_of_lt e]
        · simp
        · simp [e.ne', e.not_gt, show ¬p / n < b + 1 by omega]
      · refine BitVec.eq_of_getMsbD_eq fun p _ => ?_
        rw [BitVec.getMsbD_and, ih, term]; simp; omega
  rw [join, sum]
  by_cases h : p < s <;> simp [h]
  exact fun _ => (Nat.div_lt_iff_lt_mul hn).2 (h.trans_le (le_ceilDiv_mul s n))

theorem piece_join [NeZero n] (G : ℕ → V n) {j : ℕ} (h : (j + 1) * n ≤ s) : piece n (join s G) j = G j :=
  BitVec.eq_of_getMsbD_eq fun i hi => by
    rw [Nat.succ_mul, mul_comm] at h
    simp [getMsbD_piece, getMsbD_join, hi, Nat.mul_add_div (NeZero.pos n), Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi,
      show n * j + i < s by omega]

theorem join_piece [NeZero n] (X : V s) {G : ℕ → V n} (h : ∀ j, j * n < s → G j = piece n X j) : join s G = X :=
  BitVec.eq_of_getMsbD_eq fun p hp => by
    simp [getMsbD_join, h _ ((Nat.div_mul_le_self p n).trans_lt hp), getMsbD_piece, hp, Nat.mod_lt _ (NeZero.pos n),
      Nat.div_add_mod]

theorem piece_append (IV : V n) (C : V m) (j : ℕ) :
    piece n (IV ++ C) 0 = IV ∧ piece n (IV ++ C) (j + 1) = piece n C j := by
  constructor <;> refine BitVec.eq_of_getMsbD_eq fun i hi => ?_
  · simp [getMsbD_piece, BitVec.getMsbD_append, hi, hi.not_ge]
  · simp [getMsbD_piece, BitVec.getMsbD_append, Nat.mul_succ, show n ≤ n * j + n + i by omega,
      show n * j + n + i - n = n * j + i by omega]

theorem toNat_advance {c : ℕ} (h : c ≤ s) (X : V s) (j : ℕ) :
    (advance c X j).toNat / 2 ^ c = X.toNat / 2 ^ c ∧ (advance c X j).toNat % 2 ^ c = (X.toNat + j) % 2 ^ c := by
  have pos := Nat.two_pow_pos c
  have low := Nat.mod_lt (X.toNat + j) pos
  have : X.toNat / 2 ^ c < 2 ^ (s - c) := Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.add_sub_cancel' h]; exact X.isLt)
  have := Nat.mul_le_mul_left (2 ^ c) (Nat.succ_le_of_lt this)
  rw [← pow_add, Nat.add_sub_cancel' h, Nat.mul_succ] at this
  rw [advance, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ s) (by omega), Nat.mul_add_div pos, Nat.mul_add_mod,
    Nat.div_eq_of_lt low, Nat.mod_mod]
  exact ⟨rfl, rfl⟩

/-- 3: `Inc_c` keeps the first part and adds 1 in the ring of residues. -/
theorem advance_append {r c : ℕ} (X : V r) (Y : V c) (j : ℕ) : advance c (X ++ Y) j = X ++ (Y + .ofNat c j) := by
  have parts (Y : V c) : (X ++ Y).toNat / 2 ^ c = X.toNat ∧ (X ++ Y).toNat % 2 ^ c = Y.toNat := by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt Y.isLt, Nat.shiftLeft_eq, mul_comm,
      Nat.mul_add_div (Nat.two_pow_pos c), Nat.mul_add_mod, Nat.div_eq_of_lt Y.isLt, Nat.mod_eq_of_lt Y.isLt]
    exact ⟨rfl, rfl⟩
  have := toNat_advance (Nat.le_add_left c r) (X ++ Y) j
  refine BitVec.eq_of_toNat_eq (Nat.ext_div_mod (n := 2 ^ c) ?_ ?_)
  · rw [this.1, (parts _).1, (parts _).1]
  · rw [this.2, (parts _).2, ← Nat.mod_add_mod, (parts _).2]; simp

theorem advance_eq {c : ℕ} (h : c ≤ s) (X : V s) (j : ℕ) : advance c X j = (Inc c · h)^[j] X := by
  induction j with
  | zero => simp [advance, Nat.div_add_mod]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih, Inc, advance, advance, (toNat_advance h X j).1,
      ← Nat.mod_add_mod (advance ..).toNat, (toNat_advance h X j).2, Nat.mod_add_mod, add_assoc]

/-! ## External re-keying -/

/-- 5.1, 6.1. -/
theorem explicit_iff (L : ℕ) (length : ℕ → ℕ) (q : ℕ) :
    Explicit L length q ↔ IsGreatest {q | ∑ i ∈ Finset.range q, length i ≤ L} q := by
  refine and_congr_right fun _ => ⟨fun h q' (h' : _ ≤ L) => ?_, fun h => ?_⟩
  · by_contra e
    exact (h.trans_le ((Finset.sum_le_sum_of_subset (Finset.range_mono (not_le.1 e))).trans h')).false
  · by_contra e
    exact Nat.not_succ_le_self q (h (not_lt.1 e))

theorem implicit_iff (L m q : ℕ) (h : 0 < m) : Implicit L m q ↔ q = ⌊(L / m : ℚ)⌋₊ := by
  rw [Nat.floor_div_eq_div, eq_comm, Nat.div_eq_iff h]
  simp [Implicit, Explicit, Nat.succ_mul]; omega

theorem ceil_succ (i : ℕ) {w : ℕ} (h : 0 < w) : ⌈((i + 1 : ℕ) / w : ℚ)⌉₊ = i / w + 1 := by
  have : NeZero w := ⟨h.ne'⟩
  rw [← ceilDiv_eq, ceilDiv, show i + 1 + (w - 1) = i + w by omega, Nat.add_div_right _ h]

variable {Key : Type}

/-- 5.2.3: the formula for `K^i`, from the root downwards. -/
def descend (i : ℕ) : List (Level Key) → Key → Key
  | [], K => K
  | level :: below, K => descend i below (level.KDF K ⌈(i / width below : ℚ)⌉₊)

theorem ExtKeyTree_eq (levels : List (Level Key)) (K : Key) (i) :
    ExtKeyTree levels K i = descend (i.val + 1) levels K := by
  have (above below : List (Level Key)) (h : 0 < width below) (i : ℕ) :
      node K (below.reverse ++ above) i = descend (i + 1) below (node K above (i / width below)) := by
    induction below generalizing above with
    | nil => simp [descend, width]
    | cons level below ih =>
      have : width (level :: below) = width below * level.W := mul_comm ..
      rw [this] at h ⊢
      rw [List.reverse_cons, List.append_assoc, ih _ (Nat.pos_of_mul_pos_right h), descend,
        ceil_succ _ (Nat.pos_of_mul_pos_right h), ← Nat.div_div_eq_div_mul]; rfl
  simpa [ExtKeyTree, node] using this [] levels i.pos i

theorem renews_iff (below : List (Level Key)) (h : 0 < width below) (i : ℕ) :
    Renews below i ↔ ⌈((i + 1 : ℕ) / width below : ℚ)⌉₊ ≠ ⌈(i / width below : ℚ)⌉₊ := by
  rw [ceil_succ _ h, Renews]
  cases i with
  | zero => simp
  | succ i => rw [ceil_succ _ h, Nat.succ_div]; split <;> simp [*]

/-! ## Internal re-keying -/

theorem sectionOf_div (N : Size n) (p : ℕ) : N.sectionOf (p / n) = p / N := by
  obtain ⟨_, pos, t, rfl⟩ := N
  show p / n * n / (n * t) = p / (n * t)
  rw [mul_comm n t, Nat.mul_div_mul_right _ _ (Nat.pos_of_mul_pos_right pos), Nat.div_div_eq_div_mul, mul_comm]

theorem sectionOf_eq (N : Size n) (j : ℕ) : N.sectionOf j + 1 = ⌈((j + 1) * n / N : ℚ)⌉₊ := by
  have hn := Nat.pos_of_dvd_of_pos N.2.2 N.2.1
  have := ceil_succ (j * n + (n - 1)) N.2.1
  rw [← sectionOf_div, add_comm (j * n), Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt (by omega), zero_add,
    show n - 1 + j * n + 1 = (j + 1) * n by rw [Nat.succ_mul]; omega] at this
  rw [← this]; simp

variable (B : Cipher) (c t : ℕ) (N T : Size B.n) (K : V B.k)

/-- 6.2.1: bit `p` of a message is processed with the key of section `p / N`. -/
theorem getMsbD_counterMode (key : ℕ → V B.k) (first : V B.n) (X : V m) {p : ℕ} (h : p < m) :
    (counterMode B N key c first X).getMsbD p =
      (X.getMsbD p ^^ (B.E (key (p / N)) (advance c first (p / B.n))).getMsbD (p % B.n)) := by
  simp [counterMode, getMsbD_join, h, sectionOf_div]

/-- 6.2.3, 6.3.6: the polynomials. -/
theorem modulus_eq : modulus (f 128) = X ^ 128 + X ^ 7 + X ^ 2 + X ^ 1 + 1 ∧
    modulus (f 256) = X ^ 256 + X ^ 10 + X ^ 5 + X ^ 2 + 1 ∧ modulus (R 64) = X ^ 64 + X ^ 4 + X ^ 3 + X + 1 ∧
    R 128 = f 128 ∧ R 256 = f 256 := by
  rw [show modulus (f 128) = modulus (.twoPow _ 7 ^^^ .twoPow _ 2 ^^^ .twoPow _ 1 ^^^ .twoPow _ 0) by congr 1,
    show modulus (f 256) = modulus (.twoPow _ 10 ^^^ .twoPow _ 5 ^^^ .twoPow _ 2 ^^^ .twoPow _ 0) by congr 1,
    show R 64 = .twoPow _ 4 ^^^ .twoPow _ 3 ^^^ .twoPow _ 1 ^^^ .twoPow _ 0 by decide]
  simp [modulus, polynomial_xor, polynomial_twoPow, add_assoc, R, f]

/-- 6.2.3: a block as a residue, with the first bit at `a^0`. -/
noncomputable def coset (Y : V n) : AdjoinRoot (modulus (f n)) :=
  ∑ i : Fin n, if Y.getMsbD i then AdjoinRoot.root _ ^ i.val else 0

theorem coset_eq (Y : V n) : coset Y = residue (f n) Y.reverse := by
  rw [coset, residue, polynomial, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.getElem_fin, BitVec.getElem_reverse, ← C_mul_X_pow_eq_monomial]
  cases Y.getMsbD i <;> simp [bit]

theorem coset_injective : Function.Injective (coset (n := n)) := fun Y Z h => by
  rw [coset_eq, coset_eq] at h
  simpa using congrArg BitVec.reverse ((residue_bijective _).1 h)

/-- 6.2.3: GHASH is the value at `H` of the polynomial whose coefficients are the blocks. -/
theorem coset_GHASH (hn : 0 < n) (Y : V s) (H : V n) (h) : coset (GHASH Y H h) =
    (∑ i ∈ Finset.range (s / n), monomial (s / n - i) (coset (piece n Y i))).eval (coset H) := by
  let ρ (a : GF2 n (f n)) := residue (f n) a
  have sum (l : List (GF2 n (f n))) : ρ l.sum = (l.map ρ).sum := by
    induction l with
    | nil => exact (congrArg (AdjoinRoot.mk _) polynomial_zero).trans (map_zero _)
    | cons a l ih => exact (residue_xor _ a l.sum).trans (congrArg (ρ a + ·) ih)
  have mul (a b : GF2 n (f n)) : ρ (a * b) = ρ a * ρ b := residue_mul ..
  have pow (a : GF2 n (f n)) (k : ℕ) : ρ (a ^ k) = ρ a ^ k :=
    iterate_induction (α := GF2 n (f n)) (fun k y => ρ y = ρ a ^ k) (residue_one _ hn) (pow_one _).symm
      (fun _ _ _ _ e e' => (mul ..).trans (by rw [e, e', pow_add])) k
  have back (a : GF2 n (f n)) : coset (ofElement a) = ρ a :=
    (coset_eq _).trans (congrArg _ (BitVec.reverse_reverse_eq ..))
  have forth (Y : V n) : ρ (element Y) = coset Y := (coset_eq Y).symm
  rw [GHASH, back, sum, List.map_map, ← Fin.sum_univ_def, eval_finsetSum, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by
    rw [eval_monomial, Function.comp, mul, pow, forth, forth, Fin.val_rev, Nat.sub_add_eq,
      Nat.sub_add_cancel (by omega)]

/-- 6.3.6. -/
theorem residue_subkey (K1 : V n) (hn : 1 < n) {r : ℕ} (h : r < n) :
    residue (R n) (Generate_Subkey K1 r h.le) = AdjoinRoot.root _ * residue (R n) K1 := by
  refine (congrArg _ (if_no h.ne ..)).trans ((residue_mul ..).trans ((mul_comm ..).trans (congrArg (· * _) ?_)))
  rw [show 2#n = .twoPow n 1 from BitVec.eq_of_toNat_eq (by simp), residue, polynomial_twoPow hn]; simp

/-! ## When there is a result -/

theorem bind_eq {α β} (x : Except Refusal α) (g : α → Except Refusal β) (y) :
    x >>= g = .ok y ↔ ∃ a, x = .ok a ∧ g a = .ok y := by cases x <;> simp [bind, Except.bind]

theorem require_eq (p) [Decidable p] (e u) : require p e = .ok u ↔ p := by unfold require; split <;> simp [*]

theorem pure_eq {α} (x y : α) : (pure x : Except Refusal α) = .ok y ↔ x = y := by simp [pure, Except.pure]

theorem material_eq (d m : ℕ) (key) : material B N T K d m = .ok key ↔
    (d ∣ T ∧ ForCTR B (B.n / 2) ∧ 2 * (d * ceilDiv m N) ≤ B.n * 2 ^ (B.n / 2)) ∧ key = piece d
      (counterMode B T (chain B K) (B.n / 2) (piece _ (.allOnes (B.n - B.n / 2)) 0) (0 : V (d * ceilDiv m N))) := by
  simp only [material, ACPKM_Master, CTR_ACPKM, ← bind_pure_comp, bind_eq, require_eq, pure_eq]; grind

/-- 6.3.1, Figure 10: the material for a section does not depend on how many sections follow. -/
theorem material_prefix {d m m' : ℕ} {key key'} (h : material B N T K d m = .ok key)
    (h' : material B N T K d m' = .ok key') (i : ℕ) (hi : i < ceilDiv m N ∧ i < ceilDiv m' N) : key i = key' i := by
  rw [((material_eq ..).1 h).2, ((material_eq ..).1 h').2]
  refine BitVec.eq_of_getMsbD_eq fun j hj => ?_
  have (l : ℕ) (h : i < l) : d * i + j < d * l := by have := Nat.mul_le_mul_left d h; rw [Nat.mul_succ] at this; omega
  simp [getMsbD_piece, getMsbD_counterMode, this, hi]

/-- A string whose complete blocks follow a recurrence holds the terms of that recurrence. -/
private theorem feedback_eq [NeZero n] (IV : V n) (step) (C : V m)
    (h : ∀ j, (j + 1) * n ≤ m → piece n C j = step j (piece n (IV ++ C) j)) (j : ℕ) (hj : j * n ≤ m) :
    feedback IV step j = piece n (IV ++ C) j := by
  induction j with
  | zero => exact (piece_append IV C 0).1.symm
  | succ j ih => rw [feedback, ih (by rw [Nat.succ_mul] at hj; omega), (piece_append ..).2, h j hj]

private theorem piece_feedback [NeZero n] (IV : V n) (step) (j : ℕ) (hj : j * n ≤ m) :
    piece n (IV ++ join m fun j => feedback IV step (j + 1)) j = feedback IV step j := by
  cases j with
  | zero => exact (piece_append IV _ 0).1
  | succ j => rw [(piece_append ..).2, piece_join _ hj]

private theorem whole (h : n ∣ m) {j : ℕ} (hj : j * n < m) : (j + 1) * n ≤ m := by
  obtain ⟨b, rfl⟩ := h
  rw [mul_comm n] at *
  exact Nat.mul_le_mul_right n (Nat.lt_of_mul_lt_mul_right hj)

/-- 6.3.4, 6.3.5: the ciphertext is the solution of the equations that link its blocks. -/
theorem CBC_iff (IV : V B.n) (P C : V m) : CBC_Master.encrypt B N T K IV P = .ok C ↔ B.n ∣ m ∧
    ∃ key, blockKeys B N T K B.k m = .ok key ∧
      ∀ j, j * B.n < m → piece B.n C j = B.E (key j) (piece _ P j ^^^ piece _ (IV ++ C) j) := by
  have := NeZero.pos B.n
  simp only [CBC_Master.encrypt, bind_eq, require_eq, pure_eq, exists_const]
  refine and_congr_right fun h => exists_congr fun key => and_congr_right fun _ => ⟨?_, fun e => ?_⟩
  · rintro rfl j hj
    rw [piece_join _ (whole h hj), piece_feedback _ _ _ hj.le, feedback]
  · refine join_piece _ fun j hj => ?_
    rw [feedback_eq IV _ C (fun j hj => e j (by rw [Nat.succ_mul] at hj; omega)) _ (whole h hj), (piece_append ..).2]

theorem CFB_iff (IV : V B.n) (P C : V m) : CFB_Master.encrypt B N T K IV P = .ok C ↔
    ∃ key, blockKeys B N T K B.k m = .ok key ∧ ∀ p < m, C.getMsbD p =
      (P.getMsbD p ^^ (B.E (key (p / B.n)) (piece _ (IV ++ C) (p / B.n))).getMsbD (p % B.n)) := by
  have pos := NeZero.pos B.n
  simp only [CFB_Master.encrypt, bind_eq, pure_eq]
  refine exists_congr fun key => and_congr_right fun _ => ⟨?_, fun e => BitVec.eq_of_getMsbD_eq fun p hp => ?_⟩
  · rintro rfl p hp
    rw [piece_feedback _ _ _ ((Nat.div_mul_le_self ..).trans hp.le)]
    simp [getMsbD_join, feedback, getMsbD_piece, hp, Nat.mod_lt _ pos, Nat.div_add_mod, Bool.xor_comm]
  · rw [e p hp, ← feedback_eq IV (fun j C => B.E (key j) C ^^^ piece _ P j) C _ _
      ((Nat.div_mul_le_self ..).trans hp.le)]
    · simp [getMsbD_join, feedback, getMsbD_piece, hp, Nat.mod_lt _ pos, Nat.div_add_mod, Bool.xor_comm]
    · refine fun j hj => BitVec.eq_of_getMsbD_eq fun i hi => ?_
      rw [Nat.succ_mul, mul_comm] at hj
      rw [getMsbD_piece, e _ (by omega)]
      simp [getMsbD_piece, hi, Nat.mul_add_div pos, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Bool.xor_comm]

/-- 6.2.3 to 6.3.5: decryption is the inverse of encryption. -/
theorem inverse_CBC (h : B.Permutes) (IV : V B.n) (P C : V m) :
    CBC_Master.decrypt B N T K IV C = .ok P ↔ CBC_Master.encrypt B N T K IV P = .ok C := by
  simp only [CBC_iff, CBC_Master.decrypt, bind_eq, require_eq, pure_eq, exists_const]
  refine and_congr_right fun hm => exists_congr fun key => and_congr_right fun _ => ⟨?_, fun e => ?_⟩
  · rintro rfl j hj
    rw [piece_join _ (whole hm hj), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, (h ..).2]
  · exact join_piece _ fun j hj => by rw [e j hj, (h ..).1, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem inverse_CFB (IV : V B.n) (P C : V m) :
    CFB_Master.decrypt B N T K IV C = .ok P ↔ CFB_Master.encrypt B N T K IV P = .ok C := by
  simp only [CFB_iff, CFB_Master.decrypt, bind_eq, pure_eq]
  refine exists_congr fun key => and_congr_right fun _ => ⟨?_, fun e => BitVec.eq_of_getMsbD_eq fun p hp => ?_⟩
  · rintro rfl p hp; simp [getMsbD_join, hp]
  · rw [BitVec.getMsbD_xor, e p hp]; simp [getMsbD_join, hp]

theorem inverse_GCM {a : ℕ} (ICN) (A : V a) (P C : V m) (tag : V t) :
    (GCM_ACPKM.decrypt B c t N K ICN A C tag = .ok P ↔ GCM_ACPKM.encrypt B c t N K ICN P A = .ok (C ++ tag)) ∧
    (GCM_Master.decrypt B c t N T K ICN A C tag = .ok P ↔ GCM_Master.encrypt B c t N T K ICN P A = .ok (C ++ tag)) := by
  have swap (key first) (X Y : V m) : counterMode B N key c first X = Y ↔ counterMode B N key c first Y = X := by
    constructor <;> rintro rfl <;> simp [counterMode, BitVec.xor_assoc]
  have parts (X : V m) (τ : V t) : X ++ τ = C ++ tag ↔ X = C ∧ τ = tag :=
    ⟨fun e => (Vector.append_inj (by simpa only [bitsMsb_append] using congrArg bitsMsb e)).imp bitsMsb_inj bitsMsb_inj,
      fun e => e.1 ▸ e.2 ▸ rfl⟩
  simp only [GCM_ACPKM.decrypt, GCM_ACPKM.encrypt, GCM_ACPKM.crypt, GCM_Master.decrypt, GCM_Master.encrypt,
    GCM_Master.crypt, GCM_Master.GCTR, bind_eq, require_eq, pure_eq, exists_const, parts, Prod.exists, Prod.mk.injEq]
  grind

end Standards.Rfc8645Second.Mathematics
