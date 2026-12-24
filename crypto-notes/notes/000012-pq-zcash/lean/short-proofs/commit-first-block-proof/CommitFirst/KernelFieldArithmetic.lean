import CommitFirst.SubfieldEmbedding
/-! TerminalVerifier.F on numbers, for the kernel: products and Gauss elimination. -/
set_option autoImplicit false
set_option linter.deprecated false
open Finset
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F)
open TerminalVerifier.F (ofNat bit_ofNat bit_add)
open SampledLists (fc fc_eq)
lemma n_xor (a b : ℕ) : ofNat (a ^^^ b) = ofNat a + ofNat b := TerminalVerifier.F.ext fun i h => by simp only [bit_add, bit_ofNat _ h, Nat.testBit_xor]
lemma n_pow {j} (h : j < 128) : ofNat (2 ^ j) = .pow2 j := TerminalVerifier.F.ext fun i l => by rw [bit_ofNat _ l, TerminalVerifier.F.bit_pow2 _ h _ l, Nat.testBit_two_pow]
def mxN (a : ℕ) : ℕ := (a * 2 % 2 ^ 128).xor (a / 2 ^ 127 % 2 * 0x87)
lemma n_mx (a) : gf.i (ofNat (mxN a)) = gf.x * gf.i (ofNat a) :=
  TerminalVerifier.FieldLiftQuotients.ev_mx (by decide) (TerminalVerifier.FieldLiftQuotients.rt_pow (s := gf.s) (l := gf.low.toBitVec.getLsbD) (by decide)) fun j (e : j < 128) => by
    rw [bit_ofNat _ e, bit_ofNat _ (by omega), bit_ofNat _ (by decide), mxN, Nat.xor_eq, Nat.testBit_xor, Nat.testBit_mod_two_pow, decide_eq_true e,
      show a * 2 = a * 2 ^ 1 from rfl, Nat.testBit_mul_two_pow, show gf.s - 1 = 127 from rfl, Nat.testBit_eq_decide_div_mod_eq (x := a) (i := 127)]
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ 127) with h | h <;> rw [h] <;> simp [Nat.succ_le_iff]; rfl
def goN (n : ℕ) : ℕ → ℕ → ℕ → ℕ := Nat.rec (fun _ _ r => r) (fun _ k a b r => fc (mxN a) fun a' => fc (b / 2) fun b' => fc (r.xor (b % 2 * a)) (k a' b')) n
def nm (a b : ℕ) : ℕ := fc a fun a => fc b fun b => goN 128 a b 0
lemma go_n : ∀ n a b r, gf.i (ofNat (goN n a b r)) = gf.i (ofNat r) + gf.i (ofNat a) * TerminalVerifier.FieldLiftQuotients.ev gf.x n b.testBit
  | 0, _, _, _ => by simp [goN, TerminalVerifier.FieldLiftQuotients.ev]
  | n + 1, a, b, r => by
    have := go_n n (mxN a) (b / 2) (r ^^^ b % 2 * a)
    simp only [goN, fc_eq] at this ⊢
    rw [Nat.xor_eq, this, n_xor, i_add, n_mx, TerminalVerifier.FieldLiftQuotients.ev_succ, Nat.testBit_zero, show (b / 2).testBit = fun j => b.testBit (j + 1) from funext fun _ => (Nat.testBit_succ ..).symm]
    rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp [h, show ofNat 0 = 0 from rfl] <;> ring
lemma n_mul (a b) : ofNat (nm a b) = ofNat a * ofNat b := i_i (by
  rw [nm, fc_eq, fc_eq, go_n, i_m, show ofNat 0 = 0 from rfl, TerminalVerifier.GF.i_zero, zero_add]
  exact congrArg _ (TerminalVerifier.FieldLiftQuotients.ev_congr fun j e => (bit_ofNat _ e).symm))
def sqN (n a : ℕ) : ℕ := Nat.rec (fun a => a) (fun _ k a => fc (nm a a) k) n a
lemma n_sq : ∀ n a, ofNat (sqN n a) = ofNat a ^ 2 ^ n
  | 0, _ => by simp [sqN]
  | n + 1, a => by have := n_sq n (nm a a); simp only [sqN, fc_eq] at this ⊢; rw [this, n_mul, ← sq, ← pow_mul, pow_succ']
/-- xor of f i, i < n -/
def xN' (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun i s => s.xor (f i)) n
lemma n_sum (f) : ∀ n, ofNat (xN' f n) = ∑ i ∈ range n, ofNat (f i)
  | 0 => show ofNat 0 = 0 from rfl
  | n + 1 => by rw [sum_range_succ, ← n_sum f n, ← n_xor]; rfl

def inn (c : ℕ) (p : A × A) (i : ℕ) : A × A := if i ≠ c ∧ p.1[i]!.bit c then (p.1.set! i (p.1[i]! + p.1[c]!), p.2.set! i (p.2[i]! + p.2[c]!)) else p
def outr (s : ℕ) (p : A × A) (c : ℕ) : A × A := let q := ((List.range' c (s - c)).find? fun q => p.1[q]!.bit c).getD c
  (List.range s).foldl (inn c) (p.1.swapIfInBounds q c, p.2.swapIfInBounds q c)
lemma gauss_eq (B : A) : TerminalVerifier.Ext.gauss B = ((List.range B.size).foldl (outr B.size) (B, (Array.range B.size).map F.pow2)).2 := by
  simp only [TerminalVerifier.Ext.gauss, ← apply_ite ForInStep.yield, ← apply_ite pure, List.range_eq_range', bind_pure_comp, map_pure]
  simp [← List.range_eq_range']
  rfl
lemma inn_ok {s c} {p : A × A} (h : p.1.size = s ∧ p.2.size = s) : ∀ n ≤ s, let r := (List.range n).foldl (inn c) p
    (r.1.size = s ∧ r.2.size = s) ∧ ∀ i, (r.1[i]!, r.2[i]!) = if i < n ∧ i ≠ c ∧ p.1[i]!.bit c then (p.1[i]! + p.1[c]!, p.2[i]! + p.2[c]!) else (p.1[i]!, p.2[i]!)
  | 0, _ => ⟨h, by simp⟩
  | n + 1, l => by
    obtain ⟨a, b⟩ := inn_ok h n (by omega)
    rw [List.range_succ, List.foldl_append]
    generalize List.foldl _ p _ = r at a b
    have bn := b n; have bc := b c
    simp only [lt_irrefl, false_and, if_false, ne_eq, not_true, and_false, Prod.mk.injEq] at bn bc
    simp only [List.foldl, inn, bn, bc]
    split <;> rename_i k
    · refine ⟨by simpa using a, fun i => ?_⟩
      by_cases e : i = n
      · subst e; simp [k, a, show i < s from l]
      · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm e), Array.getElem!_set!_ne _ _ _ _ (Ne.symm e), b]; exact if_congr (and_congr_left' (by omega)) rfl rfl
    · refine ⟨a, fun i => (b i).trans (if_congr ⟨fun x => ⟨by omega, x.2⟩, fun x => ⟨by_contra fun y => k ((show i = n by omega) ▸ x.2), x.2⟩⟩ rfl rfl)⟩
def gN (T i : ℕ) : ℕ := T.shiftRight (256 * i) % 2 ^ 256
def pack (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun i s => f i % 2 ^ 256 * 2 ^ (256 * i) + s) n
lemma g_pack (f) : ∀ n, pack f n < 2 ^ (256 * n) ∧ ∀ i < n, gN (pack f n) i = f i % 2 ^ 256
  | 0 => ⟨by simp [pack], nofun⟩
  | n + 1 => by
    obtain ⟨a, b⟩ := g_pack f n
    have m := Nat.mod_lt (f n) (show 0 < 2 ^ 256 by positivity)
    rw [show pack f (n + 1) = f n % 2 ^ 256 * 2 ^ (256 * n) + pack f n from rfl]
    refine ⟨by rw [mul_add, pow_add, mul_one]; nlinarith, fun i l => Nat.eq_of_testBit_eq fun j => ?_⟩
    have := fun l => congrArg (·.testBit j) (b i l)
    simp only [gN, Nat.shiftRight_eq, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at this ⊢
    rw [mul_comm _ (2 ^ _), Nat.testBit_two_pow_mul_add _ a, Nat.testBit_mod_two_pow]
    by_cases c : j < 256; swap; · simp [c]
    split
    · exact this (by omega)
    · rw [show i = n by omega, Nat.add_sub_cancel_left]; simp
def stepN (s T c : ℕ) : ℕ := fc (((List.range' c (s - c)).find? fun q => (gN T q).testBit c).getD c) fun q => fc (gN T q) fun y =>
  pack (fun i => fc (gN T (if i = q then c else if i = c then q else i)) fun x => if i ≠ c ∧ x.testBit c then x ^^^ y else x) s
def runN (s n T : ℕ) : ℕ := Nat.rec T (fun c T => fc T (stepN s · c)) n
def Rel (s : ℕ) (p : A × A) (T : ℕ) : Prop := (p.1.size = s ∧ p.2.size = s) ∧ ∀ i < s, p.1[i]! = ofNat (gN T i) ∧ p.2[i]! = ofNat (gN T i >>> 128)
lemma n_mod (a) : ofNat (a % 2 ^ 256) = ofNat a ∧ ofNat ((a % 2 ^ 256) >>> 128) = ofNat (a >>> 128) := by
  constructor <;> refine TerminalVerifier.F.ext fun i h => ?_ <;> simp (disch := omega) only [bit_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true, Bool.true_and]
lemma step_ok {s c p T} (hs : s ≤ 128) (l : c < s) (h : Rel s p T) : Rel s (outr s p c) (stepN s T c) := by
  have e : ((List.range' c (s - c)).find? fun q => p.1[q]!.bit c) = (List.range' c (s - c)).find? fun q => (gN T q).testBit c := by
    have : ∀ q ∈ List.range' c (s - c), q < s := fun q m => by have := List.mem_range'_1.1 m; omega
    generalize List.range' c (s - c) = L at this
    induction L with
    | nil => rfl
    | cons a L ih => rw [List.find?_cons, List.find?_cons, (h.2 a (this a (by simp))).1, bit_ofNat _ (by omega), ih fun q m => this q (by simp [m])]
  simp only [outr, stepN, fc_eq, e]
  have hq : ((List.range' c (s - c)).find? fun q => (gN T q).testBit c).getD c < s := by
    cases k : List.find? _ _; · exact l
    have := List.mem_range'_1.1 (List.mem_of_find?_eq_some k); simp; omega
  generalize Option.getD _ c = q at *
  have sw : ∀ a : A, a.size = s → ∀ i < s, (a.swapIfInBounds q c)[i]! = a[if i = q then c else if i = c then q else i]! := fun a z i k => by
    subst z; rw [getElem!_pos _ _ (by simpa), Array.getElem_swapIfInBounds]; split_ifs <;> simp_all
  obtain ⟨a, b⟩ := inn_ok (c := c) (p := (p.1.swapIfInBounds q c, p.2.swapIfInBounds q c)) (s := s) (by simpa using h.1) s le_rfl
  refine ⟨a, fun i k => Prod.mk.inj ((b i).trans ?_)⟩
  have x := h.2 (if i = q then c else if i = c then q else i) (by split_ifs <;> omega)
  have y : (if c = q then c else if True then q else c) = q := by split <;> simp [*]
  simp only [sw _ h.1.1 _ k, sw _ h.1.2 _ k, sw _ h.1.1 _ l, sw _ h.1.2 _ l]
  rw [(g_pack _ s).2 i k, (n_mod _).1, (n_mod _).2, y, x.1, x.2, (h.2 q ‹_›).1, (h.2 q ‹_›).2, bit_ofNat _ (by omega)]
  simp only [k, true_and]
  generalize gN T (if i = q then c else _) = z
  split; exacts [by rw [Nat.shiftRight_xor_distrib, n_xor, n_xor], rfl]
/-- gauss on the rows f i < 2^128 -/
def gaussN (f : ℕ → ℕ) : ℕ := runN 128 128 (pack (fun i => 2 ^ 128 * 2 ^ i + f i % 2 ^ 128) 128)
theorem gauss_n {g : ℕ → F} {f} (h : ∀ i < 128, g i = ofNat (f i)) : TerminalVerifier.Ext.gauss (tab 128 g) = tab 128 fun i => ofNat (gN (gaussN f) i >>> 128) := by
  have : ∀ n ≤ 128, Rel 128 ((List.range n).foldl (outr 128) (tab 128 g, (Array.range 128).map F.pow2)) (runN 128 n (pack (fun i => 2 ^ 128 * 2 ^ i + f i % 2 ^ 128) 128)) := fun n => by
    induction n with
    | zero =>
      refine fun _ => ⟨by simp, fun i k => ?_⟩
      have m := Nat.mod_lt (f i) (show 0 < 2 ^ 128 by positivity)
      simp only [List.range_zero, List.foldl_nil, runN, Nat.rec_zero]
      rw [(g_pack _ _).2 i k, (n_mod _).1, (n_mod _).2, tab_get _ k, h i k, Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt m, add_zero, n_pow k]
      exact ⟨TerminalVerifier.F.ext fun j l => by rw [bit_ofNat _ l, bit_ofNat _ l, Nat.testBit_two_pow_mul_add _ m, if_pos l, Nat.testBit_mod_two_pow]; simp [l], by simp [k]⟩
    | succ n ih => intro l; rw [List.range_succ, List.foldl_append, show ∀ T, runN 128 (n + 1) T = stepN 128 (runN 128 n T) n from fun T => fc_eq (runN 128 n T) (stepN 128 · n)]; exact step_ok le_rfl l (ih (by omega))
  obtain ⟨a, b⟩ := this 128 le_rfl
  rw [gauss_eq, tab_size]
  exact Array.ext (by rw [a.2, tab_size]) fun i k l => by rw [← getElem!_pos, ← getElem!_pos, (b i (a.2 ▸ k)).2, tab_get _ (a.2 ▸ k)]; rfl
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.gauss_n
