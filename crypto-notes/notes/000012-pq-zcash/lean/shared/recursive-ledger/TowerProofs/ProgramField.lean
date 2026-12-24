import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib
import TowerProofs.BinaryField
open Polynomial
set_option maxRecDepth 20000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TowerProofs.Q
abbrev K := BitVec 128
section gen
variable {R : Type*} [CommRing R] (x : R)
def io (a : K) : R := ∑ i ∈ Finset.range 128, if a.getLsbD i then x ^ i else 0
variable (h2 : (2 : R) = 0) (hx : x ^ 128 = x ^ 7 + x ^ 2 + x + 1)
theorem io_zero : io x 0#128 = 0 := by simp [io]
theorem io_one : io x 1#128 = 1 := by simp [io, Finset.sum_range_succ]
theorem io_two : io x 2#128 = x := by simp [io, Finset.sum_range_succ]
theorem io_1b : io x 0x87#128 = x ^ 7 + x ^ 2 + x + 1 := by simp [io, Finset.sum_range_succ]; ring
include h2 in
theorem io_xor (a b : K) : io x (a ^^^ b) = io x a + io x b := by
  unfold io; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [BitVec.getLsbD_xor]; cases a.getLsbD i <;> cases b.getLsbD i <;> simp
  linear_combination (-(x ^ i)) * h2
include h2 hx in
theorem io_xt (a : K) : io x (xt a) = x * io x a := by
  unfold xt; rw [io_xor x h2]
  have e : io x (a <<< 1) = x * ∑ i ∈ Finset.range 127, if a.getLsbD i then x ^ i else 0 := by
    unfold io; rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [BitVec.getLsbD_shiftLeft]
    rw [if_neg (by simp), add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : i + 1 < 128 := by have := Finset.mem_range.1 hi; omega
    simp only [this, show ¬ i + 1 < 1 by omega, decide_true, decide_false, Bool.not_false, Bool.true_and, Nat.add_sub_cancel]
    split <;> ring
  rw [e]; conv_rhs => unfold io; rw [Finset.sum_range_succ]
  rw [mul_add]; congr 1
  split
  · rw [io_1b, ← hx]; ring
  · rw [io_zero]; ring
include h2 hx in
theorem io_go (b : K) (n) : ∀ a i, io x (go b n a i) = io x a * ∑ j ∈ Finset.range n, if b.getLsbD (i + j) then x ^ j else 0 := by
  induction n with
  | zero => intro a i; simp [go, io_zero]
  | succ n ih =>
    intro a i
    rw [go, io_xor x h2, ih, io_xt x h2 hx, Finset.sum_range_succ', mul_add, add_comm, mul_comm x, mul_assoc, Finset.mul_sum]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [show i + 1 + j = i + (j + 1) by omega]; split <;> ring
    · rw [Nat.add_zero]; split <;> simp [io_zero]
include h2 hx in
theorem io_mul (a b : K) : io x (kmul a b) = io x a * io x b := by
  unfold kmul; rw [io_go x h2 hx]; simp [io]
include h2 hx in
theorem io_ksq (n) : ∀ a, io x (ksq n a) = io x a ^ 2 ^ n := by
  induction n with
  | zero => intro a; simp [ksq]
  | succ n ih => intro a; rw [ksq, ih, io_mul x h2 hx, ← sq, ← pow_mul, pow_succ']
end gen
theorem cert128 : ksq 128 2#128 = 2#128 := by decide +kernel
theorem cert64 : ksq 64 2#128 ^^^ 2#128 ≠ 0#128 ∧ kmul (ksq 64 2#128 ^^^ 2#128) 0x9e4af928ddbc838a41a8cafd2c95b018#128 = 1#128 := by decide +kernel

noncomputable def fK : (ZMod 2)[X] := X ^ 128 + X ^ 7 + X ^ 2 + X + 1
theorem fK_deg : fK.natDegree = 128 := by unfold fK; compute_degree!
theorem fK_monic : fK.Monic := by unfold fK; monicity!
theorem two_adj (g : (ZMod 2)[X]) : (2 : AdjoinRoot g) = 0 := by
  have : (2 : AdjoinRoot g) = AdjoinRoot.of g 2 := by rw [map_ofNat]
  rw [this, show (2 : ZMod 2) = 0 from rfl, map_zero]
theorem root_adj (g : (ZMod 2)[X]) (h : g ∣ fK) : let x := AdjoinRoot.root g; x ^ 128 = x ^ 7 + x ^ 2 + x + 1 := by
  intro x
  have := AdjoinRoot.mk_eq_zero.2 h
  simp only [fK, map_add, map_pow, AdjoinRoot.mk_X, map_one] at this
  linear_combination this - (x ^ 7 + x ^ 2 + x + 1) * two_adj g
theorem frob128 (g : (ZMod 2)[X]) (h : g ∣ fK) : AdjoinRoot.root g ^ 2 ^ 128 = AdjoinRoot.root g := by
  have := io_ksq _ (two_adj g) (root_adj g h) 128 2#128
  rw [cert128, io_two] at this; exact this.symm
theorem fK_irr : Irreducible fK := by
  obtain ⟨g, gi, gd⟩ := exists_irreducible_of_natDegree_pos (f := fK) (by rw [fK_deg]; norm_num)
  have card : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have d128 : g.natDegree ∣ 128 := by
    apply gi.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
    rw [card, ← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, frob128 g gd, sub_self]
  have n64 : ¬ g.natDegree ∣ 64 := by
    rw [gi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, card, ← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X]
    intro h
    haveI : Fact (Irreducible g) := ⟨gi⟩
    have := congrArg (io (AdjoinRoot.root g)) cert64.2
    rw [io_mul _ (two_adj g) (root_adj g gd), io_xor _ (two_adj g), io_ksq _ (two_adj g) (root_adj g gd), io_two, io_one, sub_eq_zero.1 h, ← two_mul, two_adj, zero_mul, zero_mul] at this
    exact zero_ne_one this
  have e : g.natDegree = 128 := by
    have : ∀ d ∈ Finset.range 129, d ∣ 128 → ¬ d ∣ 64 → d = 128 := by decide +kernel
    exact this _ (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) d128))) d128 n64
  exact (associated_of_dvd_of_natDegree_le gd fK_monic.ne_zero (by rw [e, fK_deg])).irreducible gi
instance : Fact (Irreducible fK) := ⟨fK_irr⟩
/-- the field K -/
abbrev KK := AdjoinRoot fK
noncomputable def iK (a : K) : KK := io (AdjoinRoot.root fK) a
theorem k2 : (2 : KK) = 0 := two_adj _
theorem iK_xor (a b) : iK (a ^^^ b) = iK a + iK b := io_xor _ k2 a b
theorem iK_mul (a b) : iK (kmul a b) = iK a * iK b := io_mul _ k2 (root_adj fK dvd_rfl) a b
theorem iK_zero : iK 0#128 = 0 := io_zero _
theorem iK_one : iK 1#128 = 1 := io_one _
theorem iK_eq_zero (a) : iK a = 0 ↔ a = 0#128 := by
  refine ⟨fun h => ?_, fun h => h ▸ iK_zero⟩
  have c : ∀ i, (io (X : (ZMod 2)[X]) a).coeff i = if a.getLsbD i then 1 else 0 := by
    intro i; unfold io; rw [finset_sum_coeff, Finset.sum_eq_single i]
    · split <;> simp
    · intro j _ hj; split <;> simp [coeff_X_pow, hj.symm]
    · intro hi; rw [BitVec.getLsbD_of_ge _ _ (by simpa using hi)]; simp
  have m : AdjoinRoot.mk fK (io X a) = iK a := by
    unfold iK io; rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_; split <;> simp
  have d : (io (X : (ZMod 2)[X]) a).natDegree < fK.natDegree := by
    rw [fK_deg]; apply Nat.lt_succ_of_le; rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi; rw [c, BitVec.getLsbD_of_ge _ _ (by omega)]; simp
  have z : io (X : (ZMod 2)[X]) a = 0 := by
    by_contra n; exact AdjoinRoot.mk_ne_zero_of_natDegree_lt fK_monic n d (m.trans h)
  apply BitVec.eq_of_getLsbD_eq; intro i _
  have := c i; rw [z] at this
  cases hb : a.getLsbD i
  · simp
  · simp [hb] at this
theorem iK_inj : Function.Injective iK := by
  intro a b h; rw [← BitVec.xor_eq_zero_iff, ← iK_eq_zero, iK_xor, h, ← two_mul, k2, zero_mul]
instance : CharP KK 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero k2
theorem K_frob (a : KK) : a ^ 2 ^ 128 = a := by
  have : iterateFrobenius KK 2 128 = RingHom.id KK := by
    apply AdjoinRoot.ringHom_ext
    · exact Subsingleton.elim _ _
    · rw [iterateFrobenius_def]; exact frob128 fK dvd_rfl
  rw [← iterateFrobenius_def, this]; rfl
theorem jn_get (h l : UInt64) (i) : (jn h l).getLsbD i = if i < 64 then l.toBitVec.getLsbD i else h.toBitVec.getLsbD (i - 64) := BitVec.getLsbD_append
theorem jn_hl (a : K) : jn (hi a) (lo a) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i h; rw [jn_get]; split
  · next c => simp [lo, c]
  · simp only [hi, BitVec.getLsbD_extractLsb', show 64 + (i - 64) = i by omega, show i - 64 < 64 by omega, decide_true, Bool.true_and]
theorem tst (a : BitVec 64) : (a &&& 1#64 = 1#64) ↔ a.getLsbD 0 = true := by
  constructor
  · intro h; have := congrArg (·.getLsbD 0) h; simpa using this
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases i with
    | zero => simpa using h
    | succ i => simp
theorem top (a : BitVec 64) : (a >>> 63 = 1#64) ↔ a.getLsbD 63 = true := by
  constructor
  · intro h; have := congrArg (·.getLsbD 0) h; simpa using this
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases i with
    | zero => simpa using h
    | succ i => rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge _ _ (by omega)]; simp
theorem jn_xor (a b c d : UInt64) : jn (a ^^^ b) (c ^^^ d) = jn a c ^^^ jn b d := by
  apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [jn_get, BitVec.getLsbD_xor, UInt64.toBitVec_xor]; split <;> rfl
theorem jn_xt (h l : UInt64) : jn (h <<< 1 ||| l >>> 63) (l <<< 1 ^^^ (if h >>> 63 == 1 then 0x87 else 0)) = xt (jn h l) := by
  have e : (h >>> 63 == 1) = (jn h l).getLsbD 127 := by rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toBitVec_inj, jn_get, if_neg (by omega), ← top]; rfl
  have s : jn (h <<< 1 ||| l >>> 63) (l <<< 1) = jn h l <<< 1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    show (jn ⟨h.toBitVec <<< 1 ||| l.toBitVec >>> 63⟩ ⟨l.toBitVec <<< 1⟩).getLsbD i = _
    simp only [jn_get, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, hi]
    by_cases a : i < 64
    · simp [a, show i - 1 < 64 by omega]
    · by_cases b : i = 64
      · subst b; simp
      · rw [if_neg a, if_neg (by omega), BitVec.getLsbD_of_ge l.toBitVec _ (by omega), show i - 64 - 1 = i - 1 - 64 by omega]
        simp [show i - 64 < 64 by omega, show ¬ i - 64 < 1 by omega, show ¬ i < 1 by omega]
  rw [xt, ← s, e, ← UInt64.xor_zero (a := h <<< 1 ||| l >>> 63), jn_xor, UInt64.xor_zero]; cases (jn h l).getLsbD 127 <;> rfl
theorem goU_eq (b : UInt64) (B : K) (o m) (hb : ∀ i < 64, b.toBitVec.getLsbD i = B.getLsbD (o + i)) (k) (hk : ∀ h l s r, k h l s r = jn s r ^^^ go B m (jn h l) (o + 64)) :
    ∀ n (i : UInt64) h l s r, i.toNat + n = 64 → goU b k n i h l s r = jn s r ^^^ go B (n + m) (jn h l) (o + i.toNat)
  | 0, i, h, l, s, r, e => by rw [goU, hk, Nat.zero_add, ← e]; rfl
  | n + 1, i, h, l, s, r, e => by
    have a : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have c : ((b >>> i) &&& 1 == 1) = B.getLsbD (o + i.toNat) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toBitVec_inj, ← hb _ (by omega)]
      show (b >>> i).toBitVec &&& 1#64 = 1#64 ↔ _
      rw [tst]; simp [Nat.mod_eq_of_lt (show i.toNat < 64 by omega)]
    rw [goU, goU_eq b B o m hb k hk n _ _ _ _ _ (by omega), jn_xt, jn_xor, a, show n + 1 + m = n + m + 1 by omega, go, c, BitVec.xor_assoc]
    congr 2; cases B.getLsbD (o + i.toNat)
    · simp [jn]
    · simp only [if_true]; congr 1 <;> exact UInt64.toBitVec_inj.1 BitVec.and_allOnes
theorem fast_eq (a b : K) : iK (fast a b) = iK a * iK b := by
  unfold fast; split
  · next h => rw [h, iK_one, one_mul]
  · rw [goU_eq (lo a) a 0 64 (fun i h => by simp [lo, h]) _ (fun h l s r => goU_eq (hi a) a 64 0 (fun i h => by simp [hi, h]) _ (fun _ _ _ _ => by simp [go]) 64 0 h l s r rfl) 64 0 _ _ _ _ rfl,
      jn_hl, mul_comm, ← iK_mul]; unfold kmul; congr 1; simp [jn]
theorem i_add (a b : Q) : iK (a + b : Q) = iK a + iK b := iK_xor a b
theorem i_mul (a b : Q) : iK (a * b : Q) = iK a * iK b := fast_eq a b
theorem i_zero : iK (0 : Q) = 0 := iK_zero
theorem i_one : iK (1 : Q) = 1 := iK_one
theorem invGo_eq (n) : ∀ s r : Q, iK (invGo n s r) * iK s ^ 2 = iK r * iK s ^ 2 ^ (n + 1) := by
  induction n with
  | zero => intro s r; simp [invGo]
  | succ n ih =>
    intro s r
    have := ih (s * s) (r * (s * s))
    simp only [i_mul] at this
    by_cases h : iK s = 0
    · simp [h]
    · apply mul_right_cancel₀ (pow_ne_zero 2 h)
      rw [invGo, pow_succ' 2 (n+1), pow_mul]
      linear_combination (exp := 1) this + (iK r * iK s ^ 2) * (congrArg (· ^ 2 ^ (n+1)) (sq (iK s)).symm)
theorem invGo_zero : ∀ n (s r : Q), iK r = 0 → iK (invGo n s r) = 0
  | 0, _, _, h => h
  | n + 1, s, r, h => invGo_zero n _ _ (by rw [i_mul, h, zero_mul])
instance : Field Q := Field.ofMinimalAxioms Q
  (fun a b c => iK_inj (by simp only [i_add]; ring)) (fun a => iK_inj (by simp only [i_add, i_zero]; ring)) (fun a => BitVec.xor_self)
  (fun a b c => iK_inj (by simp only [i_mul]; ring)) (fun a b => iK_inj (by simp only [i_mul]; ring)) (fun a => iK_inj (by simp only [i_mul, i_one]; ring))
  (fun a h => iK_inj (by
    have n : iK a ≠ 0 := fun e => h ((iK_eq_zero a).1 e)
    have := invGo_eq 127 a 1
    rw [K_frob, i_one] at this
    rw [i_mul, i_one]; apply mul_right_cancel₀ n; show iK a * iK (invGo 127 a 1) * _ = _; linear_combination this))
  ((iK_eq_zero _).1 (invGo_zero 126 _ _ (by simp only [i_mul, i_zero, mul_zero]))) (fun a b c => iK_inj (by simp only [i_mul, i_add]; ring)) ⟨0, 1, by decide⟩
instance : CharP Q 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (one_add_one_eq_two.symm.trans BitVec.xor_self)
theorem bit_add (a b : Q) (i) : (a + b).bit i = (a.bit i ^^ b.bit i) := BitVec.getLsbD_xor
theorem apl_add (m) (x y : Q) : ∀ n, apl m (x + y) n = apl m x n + apl m y n
  | 0 => (add_zero _).symm
  | n + 1 => by simp only [apl, bit_add, apl_add m x y n]; cases x.bit n <;> cases y.bit n <;> simp <;> grind
theorem apl_zero (m) : ∀ n, apl m 0 n = 0
  | 0 => rfl
  | n + 1 => by rw [apl, if_neg (by simp [bit, show (0 : Q) = 0#128 from rfl]), apl_zero m n]
theorem apl_bool {m} (x) : ∀ n, (∀ i < n, m i = 0 ∨ m i = 1) → apl m x n = 0 ∨ apl m x n = 1
  | 0, _ => .inl rfl
  | n + 1, h => by
    have := apl_bool x n fun i c => h i (by omega)
    rw [apl]; split
    · rcases this with a | a <;> rcases h n (by omega) with b | b <;> rw [a, b] <;> decide
    · exact this
theorem apl_bit (x : Q) (j) : ∀ n ≤ 128, (apl (fun i => of (2 ^ i)) x n).bit j = (decide (j < n) && x.bit j)
  | 0, _ => by simp [apl, bit, show (0 : Q) = 0#128 from rfl]
  | n + 1, h => by
    have e : (of (2 ^ n)).bit j = decide (n = j) := by simp only [bit, of, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]; by_cases c : n = j <;> simp [c]; omega
    rw [apl]; split
    · next c => rw [bit_add, apl_bit x j n (by omega), e]; by_cases c' : n = j
                · subst c'; simp [c]
                · simp [c', show j < n + 1 ↔ j < n by omega]
    · next c => rw [apl_bit x j n (by omega)]; by_cases c' : n = j
                · subst c'; simp [c]
                · simp [show j < n + 1 ↔ j < n by omega]
theorem apl_id (x : Q) : apl (fun i => of (2 ^ i)) x 128 = x := BitVec.eq_of_getLsbD_eq fun j h => (apl_bit x j 128 le_rfl).trans (by simp [h, bit])
theorem apl_congr {m m'} (x) : ∀ n, (∀ i < n, m i = m' i) → apl m x n = apl m' x n
  | 0, _ => rfl
  | n + 1, h => by rw [apl, apl, apl_congr x n fun i c => h i (by omega), h n (by omega)]
/-- an additive map is fixed by the images of the basis -/
theorem apl_of_add (g : Q → Q) (ha : ∀ x y, g (x + y) = g x + g y) (x : Q) : g x = apl (fun i => g (of (2 ^ i))) x 128 := by
  have z : g 0 = 0 := by have := ha 0 0; rw [add_zero] at this; grind
  have : ∀ n, g (apl (fun i => of (2 ^ i)) x n) = apl (fun i => g (of (2 ^ i))) x n := fun n => by
    induction n with
    | zero => exact z
    | succ n ih => rw [apl, apl, apply_ite g, ha, ih]
  rw [← this, apl_id]
end TowerProofs.Q
