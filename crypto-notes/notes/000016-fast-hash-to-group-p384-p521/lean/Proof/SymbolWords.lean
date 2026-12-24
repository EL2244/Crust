import Proof.SymbolLong
import NistP.Inversion.SymbolWords
import NistP.Inversion.PackedSteps

/-!
# The steps of the symbol routine on words

A group of 30 steps on packed words yields the matrix of 30 half-delta steps, the counter, and the
terms of the symbol that the steps can see.
-/
namespace Symbol
open NistP.Inversion hiding step sar turn Regs Word start

theorem sar_eq : Symbol.sar = NistP.Inversion.sar := rfl

/-- The registers hold `(f - 1)/2`, `g` and the counter. -/
def Rep (w : Regs) (s : State) : Prop := w.a = word (s.f / 2) ∧ w.g = word s.g ∧ w.c = word s.y

/-- The four bits of the two sums that `symbol` reads. -/
def par (w : Regs) : Bool := w.s.getLsbD 0 ^^ w.t.getLsbD 1 ^^ w.s.getLsbD 63 ^^ w.t.getLsbD 63

/-- The low term of a step, with `phi` taken before the step. -/
def early (f f' : Int) : Bool := phi f ^^ rise (bitOf f 1) (bitOf f' 1)

def earlySum (s : State) (n : Nat) : Bool :=
  xorSum (fun i => early (run halfDelta s i).f (run halfDelta s (i + 1)).f) n

theorem earlySum_eq (s : State) (n : Nat) :
    earlySum s n = (lowSum halfDelta s n ^^ phi s.f ^^ phi (run halfDelta s n).f) := by
  induction n with
  | zero => simp [earlySum, lowSum, xorSum]
  | succ n ih =>
    unfold earlySum lowSum at *
    rw [xorSum, xorSum, ih, early, lowTerm]
    generalize xorSum _ _ = a; generalize phi s.f = b; generalize phi _ = c; generalize phi _ = d
    generalize rise _ _ = e
    revert a b c d e; decide

theorem earlySum_add (s : State) (m n : Nat) :
    earlySum s (m + n) = (earlySum s m ^^ earlySum (run halfDelta s m) n) := by
  unfold earlySum; rw [xorSum_add]
  simp only [Nat.add_assoc, run_add halfDelta s m, halfDelta_drop]

theorem step_rep {w : Regs} {s : State} (h : Rep w s) (hs : s.Fits (2 ^ 63)) (hy : |s.y| < 2 ^ 62) :
    Rep (step w) (NistP.Inversion.step halfKind s) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  obtain ⟨ha, hg', hc⟩ := h
  rw [abs_lt] at hy
  have o1 : ∀ x : Word, word (-1) ||| x = word (-1) := fun x => by rw [word_ones, BitVec.allOnes_or]
  have o2 : ∀ x : Word, word 0 ||| x = x := fun x => by simp [word_zero]
  have xc : ∀ x y : Word, y ^^^ (x ^^^ y) = x := fun x y => by
    rw [BitVec.xor_comm x, ← BitVec.xor_assoc]; simp
  rcases half_cases s with ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ <;>
  simp only [e, step, Rep, ha, hg', hc, sar_eq, word_and_one, hg, sar_one h3 h4, word_neg, word_sub_one] <;>
  first | rw [sar_63_neg (by omega) (by omega)] | rw [sar_63_nonneg (by omega) (by omega)]
  all_goals
    simp only [neg_zero, zero_sub, sub_self, o1, o2, and_word_zero, and_word_ones, xor_word_zero,
      xor_word_ones, word_sub, word_neg, xc]
    refine ⟨?_, ?_, ?_⟩ <;> first | exact True.intro | rfl | (apply word_congr; omega)

theorem half_bits {f : Int} (h : |f| < 2 ^ 64) :
    (word (f / 2)).getLsbD 0 = bitOf f 1 ∧ (word (f / 2)).getLsbD 1 = bitOf f 2 ∧
      (word (f / 2)).getLsbD 63 = isNeg f := by
  have e : word (f / 2) = encF 0 f := by simp [encF, word]
  rw [e]
  exact ⟨encF_bit 0 0 f (by norm_num), encF_bit 0 1 f (by norm_num), encF_sign 0 f (by simpa using h)⟩

theorem step_par {w : Regs} {f f' : Int} (h : w.a = word (f / 2)) (h' : (step w).a = word (f' / 2))
    (b : |f| < 2 ^ 64) (b' : |f'| < 2 ^ 64) :
    par (step w) = (par w ^^ early f f' ^^ rise (isNeg f) (isNeg f')) := by
  have es : (step w).s = w.s ^^^ (w.a ||| (step w).a) := rfl
  have et : (step w).t = w.t ^^^ w.a := rfl
  obtain ⟨a1, a2, a3⟩ := half_bits b
  obtain ⟨b1, -, b3⟩ := half_bits b'
  simp only [par, es, et, h, h', BitVec.getLsbD_xor, BitVec.getLsbD_or, a1, a2, a3, b1, b3, early,
    phi, rise]
  generalize w.s.getLsbD 0 = c1; generalize w.t.getLsbD 1 = c2; generalize w.s.getLsbD 63 = c3
  generalize w.t.getLsbD 63 = c4; generalize bitOf f 1 = c5; generalize bitOf f 2 = c6
  generalize bitOf f' 1 = c7; generalize isNeg f = c8; generalize isNeg f' = c9
  revert c1 c2 c3 c4 c5 c6 c7 c8 c9; decide

theorem steps_rep {w : Regs} {s : State} (h : Rep w s) (hs : s.Fits (2 ^ 63)) (n : Nat)
    (hy : |s.y| + n ≤ 2 ^ 62) :
    Rep (Nat.repeat step n w) (run halfDelta s n) ∧ par (Nat.repeat step n w) =
      (par w ^^ earlySum s n ^^ riseSum (fun i => isNeg (run halfDelta s i).f) n) := by
  induction n with
  | zero => exact ⟨h, by simp [earlySum, riseSum, xorSum, Nat.repeat]⟩
  | succ n ih =>
    push_cast at hy
    obtain ⟨r, p⟩ := ih (by omega)
    have y := run_y_abs_le halfDelta s n
    have F := hs.run (by norm_num) halfDelta n
    have F' := hs.run (by norm_num) halfDelta (n + 1)
    have r' := step_rep r F (by omega)
    refine ⟨r', ?_⟩
    have := step_par r.1 r'.1 (by obtain ⟨-, a, b, -⟩ := F; rw [abs_lt]; omega)
      (by obtain ⟨-, a, b, -⟩ := F'; rw [abs_lt]; exact ⟨by change _ < (run halfDelta s (n + 1)).f; omega,
        by change (run halfDelta s (n + 1)).f < _; omega⟩)
    rw [Nat.repeat, this, p]
    unfold earlySum riseSum
    rw [xorSum, xorSum]
    change _ = (_ ^^ (_ ^^ early _ (NistP.Inversion.step halfKind _).f) ^^
      (_ ^^ rise _ (isNeg (NistP.Inversion.step halfKind _).f)))
    generalize par w = a; generalize xorSum _ _ = b; generalize xorSum _ _ = c
    generalize early _ _ = d; generalize rise _ _ = e
    revert a b c d e; decide

/-- The packed start of a group. -/
def packed (s : State) : State := (s.low 31).mark 62

theorem packed_cong (s : State) : State.Cong 31 s (packed s) := by
  refine ⟨rfl, (s.cong_low 31).2.1, ?_⟩
  simp only [packed, State.mark, State.low]; omega

theorem packed_start {s : State} (ho : s.f % 2 = 1) : PackedStart 30 s (packed s) := by
  refine ⟨(packed_cong s).mono (by norm_num), ?_, 2 ^ 62, 2 ^ 31, ?_, ?_, by norm_num⟩ <;>
    simp only [packed, State.mark, State.low, abs_le] <;> omega

theorem packed_f {s : State} (ho : s.f % 2 = 1) {i k : Nat} (h : i + k ≤ 32) (hk : 1 ≤ k) (hk' : k ≤ 31) :
    (2 : Int) ^ k ∣ (run halfDelta s i).f - (run halfDelta (packed s) i).f := by
  cases i with
  | zero => exact ((packed_cong s).mono hk').2.1
  | succ i =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact run_cong_f halfDelta i k ((packed_cong s).mono (by omega)) ho

theorem packed_early {s : State} (ho : s.f % 2 = 1) : earlySum (packed s) 30 = earlySum s 30 := by
  refine xorSum_congr fun i hi => ?_
  have a := packed_f ho (i := i) (k := 3) (by omega) (by omega) (by omega)
  have b := packed_f ho (i := i + 1) (k := 2) (by omega) (by omega) (by omega)
  unfold early phi
  simp only [bitOf_one, bitOf_two]
  generalize (run halfDelta s i).f = f at *; generalize (run halfDelta s (i + 1)).f = f' at *
  generalize (run halfDelta (packed s) i).f = x at *
  generalize (run halfDelta (packed s) (i + 1)).f = x' at *
  rw [show f % 4 = x % 4 by omega, show f' % 4 = x' % 4 by omega, show f % 8 = x % 8 by omega]

theorem and_low31 {f : Word} {a : Int} (h : (2 : Int) ^ 31 ∣ f.toNat - a) :
    f &&& LOW31 = word (a % 2 ^ 31) := by
  rw [← word_of_toNat f, show LOW31 = word (2 ^ 31 - 1) from rfl, word_and_low _ (by norm_num)]
  congr 1; omega

theorem sx32' {a x : Int} (h : (2 : Int) ^ 32 ∣ a - x) (h1 : -2 ^ 31 ≤ x) (h2 : x < 2 ^ 31) :
    sar (word a <<< 32) 32 = word x := sx32_word h h1 h2

/-- One group. -/
theorem group {w : Regs} {s : State} {f g : Word} (ho : s.f % 2 = 1) (hy : |s.y| + 30 ≤ 2 ^ 62)
    (hc : w.c = word s.y) (hf : (2 : Int) ^ 31 ∣ f.toNat - s.f) (hg : (2 : Int) ^ 31 ∣ g.toNat - s.g) :
    «end» (Nat.repeat step 30 (begin w f g).1) (begin w f g).2 = words (mat halfDelta s 30) ∧
    (Nat.repeat step 30 (begin w f g).1).c = word (run halfDelta s 30).y ∧
    par (Nat.repeat step 30 (begin w f g).1) = (par w ^^ earlySum s 30 ^^ refSum halfDelta s 30) := by
  have P := packed_start ho
  have r0 : Rep (begin w f g).1 (packed s) := by
    simp only [begin, Rep, and_low31 hf, and_low31 hg, packed, State.mark, State.low, hc, word_shr_one,
      show (1 <<< 62 : Word) = word (2 ^ 62) from rfl, word_add, and_true]
    congr 1; omega
  have fit : (packed s).Fits (2 ^ 63) := by
    simp only [State.Fits, packed, State.mark, State.low]; omega
  obtain ⟨⟨ra, rg, rc⟩, p⟩ := steps_rep r0 fit 30 hy
  refine ⟨?_, ?_, ?_⟩
  · set s0 := s.low 31 with hs0
    have o0 : s0.f % 2 = 1 := s.low_odd ho (by norm_num)
    have ep := run_packed halfDelta s0 o0 30 (2 ^ 32)
    rw [show (⟨s0.y, s0.f, s0.g + 2 ^ 32 * 2 ^ 30⟩ : State) = packed s by
      simp only [packed, State.mark, ← hs0]; norm_num] at ep
    have em : mat halfDelta s 30 = mat halfDelta s0 30 := (run_cong halfDelta 30 1 (s.cong_low 31) ho).2
    obtain ⟨z1, z2⟩ := run_low_abs_lt halfDelta s ho (N := 31) (by norm_num) 30
    have z3 := run_odd halfDelta s0 o0 30
    obtain ⟨n1, n2⟩ := mat_rowsLe halfDelta s0 30
    obtain ⟨i, hi, hi'⟩ := inv40_word o0
    obtain ⟨c1, c2⟩ := first_column_dvd halfDelta s0 o0 30 32 (w := -i)
      ((pow_dvd_pow 2 (by norm_num : 32 ≤ 40)).trans (by convert hi'.neg_right using 1; ring))
    have ei : (begin w f g).2 = ⟨word i, word s0.g * word i⟩ := by
      simp only [begin, and_low31 hf, and_low31 hg, ← hi]; rfl
    rw [← hs0] at z1 z2
    rw [ep] at ra rg
    rw [ei, em]
    generalize Nat.repeat step 30 _ = W at *
    generalize mat halfDelta s0 30 = T at *
    generalize run halfDelta s0 30 = t at *
    simp only at ra rg
    have u1 := abs_le.1 (le_refl |T.u|); have q1 := abs_le.1 (le_refl |T.q|)
    have v1 := abs_le.1 (le_refl |T.v|); have r1 := abs_le.1 (le_refl |T.r|)
    have v0 := abs_nonneg T.v; have r0 := abs_nonneg T.r
    have u0 := abs_nonneg T.u; have q0 := abs_nonneg T.q
    rw [abs_lt] at z1 z2
    have ev : sar (W.a + (1 <<< 30)) 31 = word T.v := by
      rw [ra, show (1 <<< 30 : Word) = word (2 ^ 30) from rfl, word_add, sar_eq,
        sar_word (by omega) (by omega)]
      congr 1; omega
    have er : sar (W.g + (1 <<< 31)) 32 = word T.r := by
      rw [rg, show (1 <<< 31 : Word) = word (2 ^ 31) from rfl, word_add, sar_eq,
        sar_word (by omega) (by omega)]
      congr 1; omega
    have ef : 2 * W.a + 1 = word (t.f + 2 ^ 32 * T.v) := by
      rw [ra, word_two, word_mul, word_add_one]; congr 1; omega
    replace ef : ((2 : Nat) : Word) * W.a + ((1 : Nat) : Word) = _ := ef
    simp only [«end», ev, er, ef, words, Matrix.mk.injEq, and_true, true_and]
    rw [rg]
    simp only [word_shl _ 30, word_mul, word_sub]
    constructor
    · refine sx32' ?_ (by omega) (by omega)
      convert c1.add (dvd_mul_right (2 ^ 32) (T.v * i * 2 ^ 30)) using 1; ring
    · refine sx32' ?_ (by omega) (by omega)
      convert c2.add (dvd_mul_right (2 ^ 32) (T.r * i * 2 ^ 30)) using 1; ring
  · rw [rc, (run_cong halfDelta 30 1 (packed_cong s) ho).1.1]
  · rw [p, packed_early ho, riseSum_congr fun i hi => P.isNeg_eq (by norm_num) ho hi]; rfl

end Symbol
