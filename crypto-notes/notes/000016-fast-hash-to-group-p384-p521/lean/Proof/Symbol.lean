import Proof.SymbolWords
import NistP.Inversion.Count

/-!
# The symbol routine returns the Legendre symbol and the inverse
-/
namespace Symbol
open NistP.Inversion hiding step sar turn Regs Word start

theorem turn_msb (a b c : Word) : (turn a b c).msb = NistP.Inversion.turn a.msb b.msb c.msb := by
  simp [turn, NistP.Inversion.turn, BitVec.msb_and, BitVec.msb_xor]

theorem word_msb {a : Int} (h : |a| ≤ 2 ^ 60) : (word a).msb = isNeg a := by
  rw [abs_le] at h; rw [msb_word, isNeg]; congr 1; apply propext; omega

theorem v_msb {s : State} (ho : s.f % 2 = 1) {n : Nat} (hn : n ≤ 60) :
    (word (mat halfDelta s n).v).msb = (mat halfDelta s n).refNeg := by
  have := (mat_rowsLe halfDelta s n).1
  have p : (2 : Int) ^ n ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) hn
  have := abs_nonneg (mat halfDelta s n).u
  rw [word_msb (by omega), refNeg_eq_isNeg_v _ _ ho]

/-- The exponent of the symbol, with `phi` taken before each step. -/
def total (s : State) (n : Nat) : Bool :=
  earlySum s n ^^ riseSum (fun i => isNeg (run halfDelta s i).f) n

theorem total_add (s : State) (m n : Nat) :
    total s (m + n) = (total s m ^^ total (run halfDelta s m) n) := by
  unfold total; rw [earlySum_add, riseSum_add]
  simp only [run_add halfDelta s m, halfDelta_drop]
  generalize earlySum s m = a; generalize earlySum _ n = b
  generalize riseSum _ m = c; generalize riseSum _ n = d
  revert a b c d; decide

/-- The words of a pass: the two groups and the product of their matrices. -/
def twoGroups (w : Regs) (f g : Word) : Regs × Matrix × Matrix × Matrix :=
  let w1 := Nat.repeat step 30 (begin w f g).1
  let a := «end» w1 (begin w f g).2
  let B := begin w1 ((a.u * f + a.v * g) >>> 30) ((a.q * f + a.r * g) >>> 30)
  let w2 := Nat.repeat step 30 B.1
  let b := «end» w2 B.2
  (w2, a, b, ⟨b.u * a.u + b.v * a.q, b.u * a.v + b.v * a.r, b.q * a.u + b.r * a.q, b.q * a.v + b.r * a.r⟩)

theorem next_low {u v f g a : Int} (h : 2 ^ 30 * a = u * f + v * g) :
    (2 : Int) ^ 31 ∣ ((word u * word f + word v * word g) >>> 30).toNat - a := by
  rw [word_mul, word_mul, word_add, ← h]
  have := shr_dvd (w := word (2 ^ 30 * a)) (a := 2 ^ 30 * a) (n := 30) (k := 31)
    (dvd_word (by norm_num) (by simp))
  rwa [Int.mul_ediv_cancel_left _ (by norm_num)] at this

theorem twoGroups_spec {w : Regs} {s : State} (ho : s.f % 2 = 1) (hy : |s.y| ≤ 2 ^ 40)
    (hc : w.c = word s.y) :
    let G := twoGroups w (word s.f) (word s.g)
    G.2.2.2 = words (mat halfDelta s 60) ∧ G.1.c = word (run halfDelta s 60).y ∧
    (par G.1 ^^ (turn G.2.1.v G.2.2.2.v G.2.2.1.v).msb ^^
      NistP.Inversion.turn (isNeg s.f) (isNeg (run halfDelta s 60).f) G.2.2.2.v.msb) =
      (par w ^^ total s 60) := by
  obtain ⟨a1, a2, a3⟩ := group (w := w) (f := word s.f) (g := word s.g) ho (by omega) hc
    (dvd_word (by norm_num) (by simp)) (dvd_word (by norm_num) (by simp))
  have o1 := run_odd halfDelta s ho 30
  have y1 := run_y_abs_le halfDelta s 30
  obtain ⟨m1, m2⟩ := mat_spec halfDelta s ho 30
  intro G
  have eG : G = twoGroups w (word s.f) (word s.g) := rfl
  clear_value G
  unfold twoGroups at eG
  simp only [a1] at eG
  generalize Nat.repeat step 30 (begin w (word s.f) (word s.g)).1 = w1 at *
  obtain ⟨b1, b2, b3⟩ := group (w := w1) o1 (by omega) a2 (next_low m1) (next_low m2)
  simp only [words] at eG b1
  rw [b1] at eG
  have e60 : run halfDelta (run halfDelta s 30) 30 = run halfDelta s 60 :=
    (run_add halfDelta s 30 30).symm
  have m60 : mat halfDelta s 60 = (mat halfDelta (run halfDelta s 30) 30).mul (mat halfDelta s 30) :=
    mat_add halfDelta s 30 30
  have c : G.2.2.2 = words (mat halfDelta s 60) := by
    rw [eG, m60]; simp only [words, Mat.mul, word_mul, word_add]
  refine ⟨c, by rw [eG, ← e60]; exact b2, ?_⟩
  have cv : G.2.2.2.v.msb = (mat halfDelta s 60).refNeg := by rw [c]; exact v_msb ho (by norm_num)
  have av : G.2.1.v.msb = (mat halfDelta s 30).refNeg := by rw [eG]; exact v_msb ho (by norm_num)
  have bv : G.2.2.1.v.msb = (mat halfDelta (run halfDelta s 30) 30).refNeg := by
    rw [eG]; exact v_msb o1 (by norm_num)
  have pG : par G.1 = (par w1 ^^ earlySum (run halfDelta s 30) 30 ^^
      refSum halfDelta (run halfDelta s 30) 30) := by rw [eG]; exact b3
  have r := refSum_add halfDelta_subtracts s 30 30
  have l := earlySum_add s 30 30
  rw [halfDelta_drop] at r
  rw [turn_msb, cv, av, bv, pG, a3, total, riseSum_run halfDelta_subtracts s ho]
  change refSum halfDelta s 60 = (_ ^^ NistP.Inversion.turn _ (mat halfDelta s 60).refNeg _) at r
  change earlySum s 60 = _ at l
  rw [r, l]
  generalize par w = x1; generalize earlySum s 30 = x2; generalize earlySum _ 30 = x3
  generalize refSum halfDelta s 30 = x4; generalize refSum halfDelta _ 30 = x5
  generalize NistP.Inversion.turn (isNeg _) _ _ = x6; generalize NistP.Inversion.turn _ _ _ = x7
  revert x1 x2 x3 x4 x5 x6 x7; decide

theorem pass_eq (invert : Bool) (F : Field) (z : Run) (i : Nat) : pass invert F z i =
    let G := twoGroups z.w (GET (z.f.getD 0 0) + (GET (z.f.getD 1 0) <<< 60))
      (GET (z.g.getD 0 0) + (GET (z.g.getD 1 0) <<< 60))
    let fg := update z.f z.g G.2.2.2 none
    let de := if invert then update z.d z.e G.2.2.2 (some F) else (z.d, z.e)
    let turns := z.turns ^^^ (turn G.2.1.v G.2.2.2.v G.2.2.1.v ^^^
      turn (GET (z.f.getLastD 0)) (GET (fg.1.getLastD 0)) G.2.2.2.v)
    if z.f.length > 2 ∧ 129 * F.bits + 19 ≤ 56 * 60 * i + 73 * 60 * (z.f.length - 1) then
      ⟨G.1, turns, shorten fg.1, shorten fg.2, de.1, de.2⟩
    else ⟨G.1, turns, fg.1, fg.2, de.1, de.2⟩ := rfl

set_option exponentiation.threshold 600 in
/-- `halfDelta_size_coprime` of note 000002 (CountSize.lean), for whole limbs only. -/
theorem size_limbs {b n j : Nat} (h2 : 2 ≤ j) (h8 : j ≤ 8) (h : 129 * b + 19 ≤ 56 * n + 73 * (60 * j)) {f g : Int}
    (hi : Input b f g) (hc : Int.gcd f g = 1) :
    |(run halfDelta (NistP.Inversion.start f g) n).f| < 2 ^ (60 * j) ∧
      |(run halfDelta (NistP.Inversion.start f g) n).g| < 2 ^ (60 * j) := by
  generalize hk : 60 * j = k at *
  have c : Half.cert.linear 65536 65536 56 129 (73 * k) 19 (1105 * 675537 ^ k) (1000 * 1000000 ^ k) (2 ^ k) 1 = true ∧
      Half.cert.linear 65536 65536 56 129 (73 * k) 2 (1009 * 675537 ^ k) (1000 * 1000000 ^ k) 1 (2 ^ k) = true := by
    subst hk; interval_cases j <;> constructor <;> decide +kernel
  refine ⟨?_, by exact_mod_cast g_lt_of_lt_one hi.odd (Cert.input_bound Half.valid Half.describes Half.start_ok c.2 (by omega) hi)⟩
  rcases or_zero (Cert.input_bound Half.valid Half.describes Half.start_ok c.1 h hi) with a | a
  · exact_mod_cast a
  · have := natAbs_f_of_g_zero halfDelta (NistP.Inversion.start f g) hi.odd n a
    have h3 : (2 : Int) ^ 1 ≤ 2 ^ k := pow_le_pow_right₀ (by decide) (by omega)
    have h4 : Int.gcd (NistP.Inversion.start f g).f (NistP.Inversion.start f g).g = 1 := hc
    rw [abs_lt]; omega

/-- The run after `i` passes from `(p, x)`. -/
structure After (invert : Bool) (F : Field) (p x : Int) (i : Nat) (z : Run) : Prop where
  long : ∃ n, 2 ≤ n ∧ n ≤ 9 ∧ Holds z.f n (run halfDelta (NistP.Inversion.start p x) (60 * i)).f ∧
    Holds z.g n (run halfDelta (NistP.Inversion.start p x) (60 * i)).g ∧
    |(run halfDelta (NistP.Inversion.start p x) (60 * i)).f| < 2 ^ (60 * n) ∧
    |(run halfDelta (NistP.Inversion.start p x) (60 * i)).g| < 2 ^ (60 * n)
  counter : z.w.c = word (run halfDelta (NistP.Inversion.start p x) (60 * i)).y
  sum : (par z.w ^^ z.turns.msb) = total (NistP.Inversion.start p x) (60 * i)
  co : invert = true → ∃ d e, Holds z.d F.limbs d ∧ Holds z.e F.limbs e ∧
    Tracks p x 64 (run halfDelta (NistP.Inversion.start p x) (60 * i)).f d ∧
    Tracks p x 64 (run halfDelta (NistP.Inversion.start p x) (60 * i)).g e ∧
    |d| ≤ 64 + i * p ∧ |e| ≤ 64 + i * p

theorem After.pass {invert : Bool} {F : Field} {p : Nat} {x : Int} {i : Nat} {z : Run} (hF : F.Good p)
    (hi : Input F.bits p x) (hc : Int.gcd p x = 1) (hp : 64 ≤ p) (h30 : i ≤ 30)
    (h : After invert F p x i z) : After invert F p x (i + 1) (pass invert F z (i + 1)) := by
  obtain ⟨⟨n, n2, n9, hf, hg, sf, sg⟩, hy, hs, co⟩ := h
  have size := fun k a b c => size_limbs (n := 60 * (i + 1)) (j := k) a b c hi hc
  have y0 := run_y_abs_le halfDelta (NistP.Inversion.start p x) (60 * i)
  have ho := run_odd halfDelta (NistP.Inversion.start p x) hi.odd (60 * i)
  have er : run halfDelta (NistP.Inversion.start p x) (60 * (i + 1)) =
      run halfDelta (run halfDelta (NistP.Inversion.start p x) (60 * i)) 60 := by
    rw [Nat.mul_succ, run_add, halfDelta_drop]
  have et := total_add (NistP.Inversion.start p x) (60 * i) 60
  rw [← Nat.mul_succ, ← hs] at et
  have y00 : |(NistP.Inversion.start p x).y| = 0 := rfl
  rw [er] at size
  generalize hS : run halfDelta (NistP.Inversion.start p x) (60 * i) = S at *
  obtain ⟨g1, g2, g3⟩ := twoGroups_spec (w := z.w) ho (by omega) hy
  obtain ⟨m1, m2⟩ := mat_spec halfDelta S ho 60
  have rows := mat_rowsLe halfDelta S 60
  obtain ⟨s1, s2⟩ := run_abs_le halfDelta S ho (B := 2 ^ (60 * n) - 1) (by omega) (by omega) 60
  have pw : (2 : Int) ^ (60 * n) ≤ 2 ^ (60 * (n - 1) + 63) := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨u1, u2⟩ := update_none n2 hf hg rows m1 m2 (by omega) (by omega)
  rw [pass_eq]
  simp only [low_word n2 hf, low_word n2 hg, hf.length]
  generalize twoGroups z.w (word S.f) (word S.g) = G at *
  rw [← g1] at u1 u2
  have sum : (par G.1 ^^ (z.turns ^^^ (turn G.2.1.v G.2.2.2.v G.2.2.1.v ^^^ turn (GET (z.f.getLastD 0))
      (GET ((update z.f z.g G.2.2.2 none).1.getLastD 0)) G.2.2.2.v)).msb) =
      total (NistP.Inversion.start p x) (60 * (i + 1)) := by
    rw [BitVec.msb_xor, BitVec.msb_xor, turn_msb (GET _), last_msb (by omega) hf, last_msb (by omega) u1, et]
    revert g3
    generalize par G.1 = a; generalize (turn _ _ _).msb = b; generalize NistP.Inversion.turn _ _ _ = c
    generalize par z.w = d; generalize total S 60 = e; generalize z.turns.msb = f
    revert a b c d e f; decide
  have co' : invert = true → ∃ d e,
      Holds (if invert then update z.d z.e G.2.2.2 (some F) else (z.d, z.e)).1 F.limbs d ∧
      Holds (if invert then update z.d z.e G.2.2.2 (some F) else (z.d, z.e)).2 F.limbs e ∧
      Tracks p x 64 (run halfDelta S 60).f d ∧ Tracks p x 64 (run halfDelta S 60).g e ∧
      |d| ≤ 64 + (i + 1 : Nat) * p ∧ |e| ≤ 64 + (i + 1 : Nat) * p := by
    intro hv
    obtain ⟨d, e, hd, he, td, te, sd, se⟩ := co hv
    have ip : (i : Int) * p ≤ 30 * p := by
      apply mul_le_mul_of_nonneg_right <;> omega
    obtain ⟨v1, v2⟩ := update_some hF hd he rows (by omega) (by omega)
    have z1 := montDiv_size (j := 0) (by omega : (0 : Int) ≤ p) hF.inv rows.1 sd se
    have z2 := montDiv_size (j := 0) (by omega : (0 : Int) ≤ p) hF.inv rows.2 sd se
    simp only [pow_zero, one_mul, add_zero] at z1 z2
    simp only [hv, if_true]
    rw [g1]
    refine ⟨_, _, v1, v2, ?_, ?_, by push_cast; linarith, by push_cast; linarith⟩
    · exact Tracks.update (a := 1) hi.odd td te m1 (by rw [one_mul]; exact montDiv_dvd hF.inv _)
        (by rw [one_mul, mul_comm, sub_self]; exact dvd_zero _)
    · exact Tracks.update (a := 1) hi.odd td te m2 (by rw [one_mul]; exact montDiv_dvd hF.inv _)
        (by rw [one_mul, mul_comm, sub_self]; exact dvd_zero _)
  by_cases c : n > 2 ∧ 129 * F.bits + 19 ≤ 56 * 60 * (i + 1) + 73 * 60 * (n - 1)
  · rw [if_pos c]
    obtain ⟨k1, k2⟩ := size (n - 1) (by omega) (by omega) (by omega)
    refine ⟨?_, ?_, sum, ?_⟩ <;> rw [er]
    exacts [⟨n - 1, by omega, by omega, shorten_holds n2 u1 k1, shorten_holds n2 u2 k2, k1, k2⟩, g2, co']
  · rw [if_neg c]
    refine ⟨?_, ?_, sum, ?_⟩ <;> rw [er]
    exacts [⟨n, n2, n9, u1, u2, by omega, by omega⟩, g2, co']

theorem After.passes {invert : Bool} {F : Field} {p : Nat} {x : Int} {z : Run} (hF : F.Good p)
    (hi : Input F.bits p x) (hc : Int.gcd p x = 1) (hp : 64 ≤ p) (h : After invert F p x 0 z)
    (k : Nat) (hk : k ≤ 30) :
    After invert F p x k ((List.range' 1 k).foldl (Symbol.pass invert F) z) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [List.range'_1_concat, List.foldl_append, Nat.add_comm 1 k]
    exact (ih (by omega)).pass hF hi hc hp (by omega)

theorem symbol_eq (z : Run) :
    symbol z = if (par z.w ^^ z.turns.msb) = false then BitVec.allOnes 64 else 0 := by
  have a : ∀ x : Word, (x &&& 1) - 1 = if x.getLsbD 0 = false then BitVec.allOnes 64 else 0 := by
    intro x
    have : x &&& 1 = if x.getLsbD 0 then 1 else 0 := by
      rw [← word_of_toNat x, word_and_one, word_of_toNat, BitVec.getLsbD, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x.toNat with e | e
      · rw [show (x.toNat : Int) % 2 = 0 by omega]; simp [e, word_zero]
      · rw [show (x.toNat : Int) % 2 = 1 by omega]; simp [e, word_one]
    rw [this]; cases x.getLsbD 0 <;> decide
  rw [symbol, a]
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, par, BitVec.msb_eq_getLsbD_last,
    Bool.xor_assoc]

/-- What is used of a curve's prime. -/
structure Field.Fits (F : Field) (p : Nat) : Prop where
  which : F = P384 ∨ F = P521
  good : F.Good p
  le : p ≤ 2 ^ F.bits
  big : 64 ≤ p
  mod : p % 8 = 7

theorem Field.Fits.consts {F : Field} {p : Nat} (h : F.Fits p) : F.limbs ≤ 9 ∧ F.bits < 60 * F.limbs ∧
    F.passes ≤ 30 ∧ 129 * F.bits ≤ 56 * (60 * F.passes) + 110 := by
  rcases h.which with e | e <;> subst e <;> decide

open Classical in
theorem run_spec {F : Field} {p : Nat} [hp : Fact p.Prime] (hF : F.Fits p) {invert : Bool}
    {x : List Word} (hl : x.length = F.words) (h0 : 0 < value x) (hx : value x < p) {d e : List Word}
    (hde : invert = true → Holds d F.limbs 0 ∧ Holds e F.limbs 64) :
    let z := passes { start x F with d := d, e := e } invert F
    symbol z = (if IsSquare (value x : ZMod p) then BitVec.allOnes 64 else 0) ∧
    (invert = true → (finish z F).length = F.words ∧ value (finish z F) = ((value x : ZMod p)⁻¹).val) := by
  intro z
  obtain ⟨c1, c2, c3, c4⟩ := hF.consts
  have m := hF.mod
  have le : (p : Int) ≤ 2 ^ F.bits := by exact_mod_cast hF.le
  have hi : Input F.bits p (value x) := .of_le (by omega) (by omega) (by omega) le
  have hc : Int.gcd (p : Int) (value x) = 1 := by
    simpa using (Nat.coprime_of_lt_prime h0.ne' hx hp.out)
  have lt : (2 : Int) ^ F.bits < 2 ^ (60 * F.limbs) := pow_lt_pow_right₀ (by norm_num) c2
  have A0 : After invert F p (value x) 0 { start x F with d := d, e := e } := by
    refine ⟨⟨F.limbs, hF.good.two, c1, hF.good.p_holds, start_holds hF.which hl (hx.trans_le hF.le), ?_, ?_⟩,
      rfl, (by decide : (par ⟨0, 0, 0, 0, 0⟩ ^^ (0 : Word).msb) = false), fun hv => ⟨0, 64, (hde hv).1, (hde hv).2, ?_, ?_, by simp, by simp⟩⟩
    · show |(p : Int)| < _; rw [abs_lt]; omega
    · show |(value x : Int)| < _; rw [abs_lt]; omega
    · show (p : Int) ∣ 0 * value x - 64 * p; simp
    · show (p : Int) ∣ 64 * value x - 64 * value x; simp
  have A : After invert F p (value x) F.passes z := A0.passes hF.good hi hc hF.big _ c3
  have unit := halfDelta_unit c4 hi hc
  obtain ⟨⟨n, n2, -, hf, -⟩, -, hs, co⟩ := A
  constructor
  · have sq := isSquare_iff_symbolSum halfDelta_subtracts p (by omega) (value x) _ unit
    have e1 : phi (NistP.Inversion.start p (value x)).f = false := by
      show phi p = false
      simp only [phi, bitOf_one, bitOf_two]
      rw [decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
    have e2 : phi (run halfDelta (NistP.Inversion.start p (value x)) (60 * F.passes)).f = false := by
      rcases unit with u | u <;> rw [u] <;> decide
    rw [symbol_eq, hs, total, earlySum_eq, e1, e2, Bool.xor_false, Bool.xor_false, ← symbolSum_eq]
    simp only [← sq, Int.cast_natCast]
  · intro hv
    obtain ⟨d, e, hd, -, td, -, sd, -⟩ := co hv
    have ip : (F.passes : Int) * p ≤ 30 * p := by
      apply mul_le_mul_of_nonneg_right <;> omega
    have := hF.big
    obtain ⟨f1, f2, f3⟩ := finish_spec hF.which hF.good n2 hf unit hd (by omega)
    refine ⟨f1, ?_⟩
    generalize (run halfDelta _ _).f = f at *
    generalize value (finish z F) = y at *
    have ff : f * f = 1 := by rcases unit with u | u <;> rw [u] <;> rfl
    have dv : (p : Int) ∣ 2 ^ 6 * ((y : Int) * value x - 1) := by
      convert (f3.mul_left (value x)).add (Dvd.dvd.mul_left td f) using 1
      linear_combination 64 * ff
    have one : (y : ZMod p) * (value x : ZMod p) = 1 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (odd_dvd_of_dvd_pow_mul (by omega) 6 dv)
      push_cast at this; linear_combination this
    rw [← eq_inv_of_mul_eq_one_left one, ZMod.val_natCast_of_lt f2]

theorem value_zero {x : List Word} (h : value x = 0) : x = List.replicate x.length 0 := by
  induction x with
  | nil => rfl
  | cons a l ih =>
    simp only [value] at h
    rw [List.length_cons, List.replicate_succ, ← ih (by omega), BitVec.eq_of_toNat_eq (x := a) (y := 0) (by simp; omega)]

theorem at_zero : ∀ F ∈ [P384, P521], isSquare (List.replicate F.words 0) F = BitVec.allOnes 64 ∧
    invertIsSquare (List.replicate F.words 0) F = (BitVec.allOnes 64, List.replicate F.words 0) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  decide +kernel

open Classical in
theorem isSquare_spec {F : Field} {p : Nat} [Fact p.Prime] (hF : F.Fits p) {x : List Word}
    (hl : x.length = F.words) (hx : value x < p) :
    isSquare x F = if IsSquare (value x : ZMod p) then BitVec.allOnes 64 else 0 := by
  rcases Nat.eq_zero_or_pos (value x) with h | h
  · rw [h, value_zero h, hl, (at_zero F (by simpa using hF.which)).1]; simp
  · exact (run_spec hF (invert := false) hl h hx (d := []) (e := []) (by simp)).1

open Classical in
theorem invert_spec {F : Field} {p : Nat} [Fact p.Prime] (hF : F.Fits p) {x : List Word}
    (hl : x.length = F.words) (hx : value x < p) :
    (invertIsSquare x F).1 = (if IsSquare (value x : ZMod p) then BitVec.allOnes 64 else 0) ∧
    (invertIsSquare x F).2.length = F.words ∧
    value (invertIsSquare x F).2 = ((value x : ZMod p)⁻¹).val := by
  rcases Nat.eq_zero_or_pos (value x) with h | h
  · have e := value_zero h
    rw [hl] at e
    have := (at_zero F (by simpa using hF.which)).2
    rw [← e] at this
    rw [this, h]; simp [hl, h]
  · have := run_spec hF (invert := true) hl h hx fun _ => zero_holds hF.good.two
    exact ⟨this.1, this.2 rfl⟩

set_option exponentiation.threshold 600

theorem fits384 : P384.Fits (2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1) :=
  ⟨.inl rfl, good384, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem fits521 : P521.Fits (2 ^ 521 - 1) :=
  ⟨.inr rfl, good521, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Symbol
