import ConcreteGap.Parameters.Overhead
import ConcreteGap.Parameters.Range
import ConcreteGap.Parameters.Shapes

/-!
# All large sizes

Beyond the last range the parameters are given by formulas. The fields have degrees proportional to `d = 3 ^ h`, which is about
`log n`. The number of rows is a power of `log n`, and the rows take up the remaining growth. Everything is so far from tight that
pairwise independent masks suffice, and the symbols need no packing.
-/

noncomputable section
namespace ConcreteGap.Large
open Complexity Circuit Layout Parameters Finset

/-- The number of bits in a position. -/
@[irreducible] def bits (h : ℕ) : ℕ := (2 * h + 20) * 50

/-- The hash function. -/
def hash (h logC : ℕ) : Hash := { F := .cyclotomic (3 ^ (h + 2)), V := .cyclotomic (3 ^ (h + 1)), f := 2, η := 2 * 3 ^ h, logC }

/-- The parameters. -/
def parameters (code : BaseCode) (h logC lam : ℕ) : Parameters where
  toLayout := tower 6 (bits h) (2 ^ 100 * 2 ^ bits h)
  code := code
  lam := lam
  W := 2 * bits h + 200
  stage _ := { maskField := .cyclotomic (3 ^ h), θ := 2, μ := 1, κ := 0, hash := hash h logC }

/-- How the three numbers have to be related. -/
structure Balanced (h logC lam : ℕ) : Prop where
  large : 10 ≤ h
  long_rows : 2 ^ bits h ≤ lam ∧ stride (hash h logC) ≤ lam
  period : 2 ^ 103 * 2 ^ bits h * lam ≤ 3 ^ logC ∧ 3 ^ logC ≤ 32 * 2 ^ 3 ^ h

theorem bits_le {h : ℕ} (large : 10 ≤ h) : 18 * bits h + 3000 ≤ 3 ^ h := by
  induction large <;> simp only [bits, Nat.succ_eq_add_one] at * <;> omega

theorem three_pow_le (h : ℕ) : 2 ^ 20 * 3 ^ h ≤ 2 ^ (2 * h + 20) := by
  rw [pow_add, pow_mul, mul_comm]; gcongr; norm_num

theorem degrees (h : ℕ) : 3 ^ (h + 1) = 3 * 3 ^ h ∧ 3 ^ (h + 2) = 9 * 3 ^ h := ⟨by ring, by ring⟩

theorem le_tiles (h : ℕ) : 2 ^ 20 * 3 ^ h ≤ 2 ^ bits h :=
  (three_pow_le h).trans (Nat.pow_le_pow_right two_pos (by unfold bits; omega))

/-- The tower does not depend on the size, so its properties are checked once. -/
theorem shape : (tower 6 0 64).Valid ∧ (tower 6 0 64).Wired ∧ #(tower 6 0 64).classes = 12 ∧ #(tower 6 0 64).forks = 11 ∧
    ∀ j < 48, (tower 6 0 64).hullSize (towerWord 6 j) j ≤ 4 := by decide +kernel

variable {code : BaseCode} {h logC lam j : ℕ}

local notation "p" => parameters code h logC lam

theorem depth_le (j : ℕ) : 2 ≤ (p).depth j ∧ (p).depth j ≤ 6 := by simp [Layout.depth, parameters, tower, towerWord]; omega

theorem hull_le (hj : j < 48) : (p).hullSize ((p).word j) j ≤ 4 :=
  hullSize_congr (L := tower 6 0 64) (L' := (p).toLayout) rfl ▸ shape.2.2.2.2 j hj

theorem talk_le (j : ℕ) : (p).talkLength j ≤ 2 * bits h + 14 :=
  show 2 * bits h + 2 + 2 * (p).depth j ≤ _ by have := @depth_le code h logC lam j; omega

theorem buckets_le (j : ℕ) : (p).buckets j ≤ 2 ^ 100 * 2 ^ bits h := Nat.div_le_self _ _

theorem windows_le (j : ℕ) : (p).windows j ≤ 2 ^ 101 * 2 ^ bits h :=
  show (p).buckets j / 1 + 1 ≤ _ by have := @buckets_le code h logC lam j; have := (bits h).two_pow_pos; omega

theorem classes_eq : (p).classes = (tower 6 0 64).classes := by simp only [classes, parameters, tower]

theorem forks_eq : (p).forks = (tower 6 0 64).forks := by simp only [forks, Layout.depth, parameters, tower]

theorem wired : (p).Wired := by rw [Wired, classes_eq, forks_eq]; exact shape.2.1

theorem valid : (p).Valid :=
  ⟨shape.1.1, fun j _ => (Nat.pow_dvd_pow 2 ((depth_le j).2.trans (by decide))).mul_right _, shape.1.3, shape.1.4, shape.1.5⟩

namespace Balanced
variable (b : Balanced h logC lam)
include b

theorem seed_le (j : ℕ) : (p).seedLength j ≤ 30 * 3 ^ h := by
  have := bits_le b.large
  have sampler (j) : (p).samplerLength j ≤ 3 * 3 ^ h := by
    have := @talk_le code h logC lam j
    have : (((p).stage j).θ - 1) * ((p).stage j).maskField.degree = 2 * 3 ^ h := Nat.one_mul _
    rw [samplerLength]; split_ifs <;> omega
  have : (p).hashLength j ≤ 24 * 3 ^ h := by
    have : ((p).stage j).hash.seedLength = 2 * (3 ^ h * 3 * 3) + 2 * (3 ^ h * 3) := rfl
    rw [hashLength]; split <;> omega
  have := sampler j; have := sampler (j + 1)
  rw [seedLength]; omega

theorem masksFit (j : ℕ) : (p).MasksFit j :=
  have := bits_le b.large
  ⟨Modulus.isField_cyclotomic h, Nat.le_succ 1, Nat.one_pos, (talk_le j).trans (show _ ≤ 2 * 3 ^ h by omega),
    (buckets_le j).trans ((pow_add 2 100 _).ge.trans (Nat.pow_le_pow_right two_pos (show _ ≤ 2 * 3 ^ h by omega)))⟩

theorem hashFits (j : ℕ) : (p).HashFits j := by
  have tiles := le_tiles h
  have rows := b.long_rows.1
  have period := b.period.1
  have many := Nat.le_mul_of_pos_left lam (bits h).two_pow_pos
  have := bits_le b.large
  have := degrees h
  rw [mul_assoc] at period
  refine ⟨Modulus.isField_cyclotomic _, Modulus.isField_cyclotomic _, Nat.pos_of_ne_zero fun (zero : logC = 0) => ?_,
    (Nat.mul_le_mul_left _ (Nat.gcd_le_right _ (show 0 < 2 * 3 ^ (h + 2) by omega))).trans ?_, ?_,
    show 2 * 3 ^ h ≤ 2 * 3 ^ (h + 2) by omega⟩
  · rw [zero] at period; omega
  · change ((p).windows j * 1 * lam / (2 * 3 ^ (h + 2)) + 1) * (2 * 3 ^ (h + 2)) ≤ 2 * 3 ^ logC / 3
    have := (Nat.div_mul_le_self _ (2 * 3 ^ (h + 2))).trans (Nat.mul_le_mul_right lam (@windows_le code h logC lam j))
    rw [mul_assoc] at this
    rw [mul_one, Nat.succ_mul]; omega
  · have := b.seed_le (code := code) (j + 1)
    change 2 * 3 ^ (h + 1) + (p).seedLength (j + 1) ≤ 2 * (2 * 3 ^ (h + 2)); omega

/-- Each block costs its coins, two passes, and at most 73 gates more. -/
theorem size_le (sums : code.sums.length = 0) :
    (p).size ≤ lam * (2 ^ 100 * 2 ^ bits h * 2 ^ bits h * (code.blockLength + 2 * code.gates + 73)) := by
  have := three_pow_le h
  have := degrees h
  have := bits_le b.large
  let s : Scale :=
    ⟨2 ^ 100 * 2 ^ bits h, lam, 2 ^ (2 * h + 20), by positivity, (Nat.two_pow_pos _).trans_le b.long_rows.1, by omega⟩
  have small {x} (le : x ≤ 18 * 3 ^ h) : x ≤ s.X := show x ≤ 2 ^ (2 * h + 20) by omega
  have field {d} (le : d ≤ 9 * 3 ^ h) : s.Small (.cyclotomic d) :=
    ⟨.small (small (show 2 * d ≤ _ by omega)), .const (x := 2) (by decide)⟩
  have on : (p).OnScale s :=
    ⟨⟨rfl, rfl, b.long_rows.1⟩, ⟨small (x := bits h) (by omega), small (x := 2 * bits h + 200) (by omega), sums⟩,
      ⟨rfl, rfl, shape.2.2.1.trans_le (by decide), shape.2.2.2.1.trans_le (by decide)⟩,
      fun j => ⟨(depth_le j).1, (depth_le j).2, rfl⟩,
      fun _ => hull_le, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨field (by omega), field (by omega), field (by omega)⟩,
      fun _ => ⟨rfl, small (x := 2 * 3 ^ h) (by omega), b.long_rows.2⟩⟩
  refine on.size_le.trans_eq ?_
  rw [show s.X ^ 50 = 2 ^ bits h from (pow_mul ..).symm.trans (by rw [bits])]
  dsimp only [parameters, tower]; ring

theorem stageError_le {χ : ℕ} (hχ : lam ≤ χ) {ℓ a : ℕ} (hℓ : ℓ ≤ 30 * 3 ^ h) (ha : a ≤ 46) :
    stageError (hash h logC) 2 (2 ^ 60) χ ((hash h logC).threshold ℓ a) ≤ 1 / 2 ^ 56 := by
  have := bits_le b.large
  have := degrees h
  have threshold : (hash h logC).threshold ℓ a ≤ 3 ^ h * 30 + 60 := by
    have : (ℓ - 1) / (2 * 3 ^ (h + 1)) ≤ 5 := Nat.div_le_of_le_mul (by omega)
    have := Nat.log2_le_self (2 * ((ℓ - 1) / (2 * 3 ^ (h + 1))) + 1)
    simp only [Hash.threshold, hash, Modulus.cyclotomic]; omega
  generalize (hash h logC).threshold ℓ a = T at threshold
  -- One symbol is enough, so Chebyshev's inequality has plenty of room.
  have tail {t : ℕ} (ht : t ≤ T + 61) : lowerTail 2 (2 ^ 60) (t / χ) ≤ 1 / 2 ^ 58 := by
    have : (t / χ : ℚ) ≤ 1 :=
      div_le_one_of_le₀ (Nat.cast_le.2 (by have := le_tiles h; have := b.long_rows.1; omega)) χ.cast_nonneg
    generalize (t / χ : ℚ) = x at this
    have far : 2 ^ 59 ≤ 2 ^ 60 - x := by linarith
    rw [lowerTail, tailBound, ite_eq_left (by simp [List.range_succ, charlier]; linarith), one_div]
    refine inv_anti₀ (by positivity) ?_
    simp [sum_range_succ, charlier]; nlinarith
  have period : (3 ^ logC : ℚ) ≤ 32 * 2 ^ 3 ^ h := by exact_mod_cast b.period.2
  have huge : (2 ^ 200 : ℚ) ≤ 2 ^ 3 ^ h := pow_le_pow_right₀ one_le_two (by omega)
  have error : (hash h logC).error T ≤ 1 / 2 ^ 59 :=
    calc _ = (3 ^ logC / (2 ^ 3 ^ h) ^ 2 + 120 * 2 ^ T * (3 ^ logC / (2 ^ 3 ^ h) ^ 34) + 1 / 2 ^ 60 : ℚ) := by
          simp only [Hash.error, Hash.smallLoss, Hash.crowding, Hash.C, hash, Modulus.cyclotomic, ← pow_mul, ← pow_add]
          rw [show 2 * 3 ^ (h + 2) + (2 * 3 ^ (h + 2) - 2 * 3 ^ h) * (2 - 1) = 3 ^ h * 34 by omega, mul_comm 2 (3 ^ h)]
          simp
      _ ≤ 32 * 2 ^ 3 ^ h / (2 ^ 3 ^ h) ^ 2 + 120 * 2 ^ (3 ^ h * 30 + 60) * (32 * 2 ^ 3 ^ h / (2 ^ 3 ^ h) ^ 34) + 1 / 2 ^ 60 := by
          gcongr; norm_num
      _ = 32 / 2 ^ 3 ^ h + 3840 * 2 ^ 60 / (2 ^ 3 ^ h) ^ 3 + 1 / 2 ^ 60 := by
          rw [pow_add, pow_mul]
          have : (2 ^ 3 ^ h : ℚ) ≠ 0 := by positivity
          generalize (2 ^ 3 ^ h : ℚ) = x at this
          field_simp; ring
      _ ≤ 32 / 2 ^ 200 + 3840 * 2 ^ 60 / (2 ^ 200) ^ 3 + 1 / 2 ^ 60 := by gcongr _ / ?_ + _ / ?_ ^ 3 + _
      _ ≤ _ := by norm_num
  rw [stageError]
  linarith [tail (t := T + 8) (by omega), tail le_rfl]

/-- A stage needs only a tiny part of the string hidden. -/
theorem stageNeeds {e : ℕ} (good : code.IsGood e 0) (short : code.r ≤ 100) (hj : j < 48) :
    (p).StageNeeds j ((1e-7 : ℚ) * (p).q) (1 / 2 ^ 50) := by
  have := bits_le b.large
  have long : 1000 ≤ bits h := by unfold bits; omega
  refine ⟨2 ^ 60, (lam + bits h : ℕ), 2, 2 ^ 113 * 2 ^ bits h * (lam * code.blockLength),
    by norm_cast; omega, by positivity, ?_, ?_, ?_, ?_⟩
  · have shows := good.showsEntropy_of_long (a := bits h) (by omega)
      ((@hull_le code h logC lam j hj).trans_lt (Nat.pow_lt_pow_right one_lt_two (show 2 < _ by omega))) lam
    simp only [Rat.cast_zero, mul_zero, zero_add] at shows
    rwa [Rat.cast_natCast]
  · have spoils (k) : (p).spoils j k ≤ 256 := by
      have run {d} (hd : d ≤ 6) : 2 ^ d ≤ 64 := Nat.pow_le_pow_right two_pos hd
      refine max_le (by decide) ?_
      split_ifs
      exacts [Nat.zero_le _, Nat.mul_le_mul (run (depth_le j).2) (hull_le hj),
        (run ((Nat.sub_le _ _).trans (depth_le k).2)).trans (by decide)]
    calc _ ≤ 19 * ∑ _k ∈ range 48, (2 ^ 100 * 2 ^ bits h : ℕ) * ((256 : ℕ) * (lam * code.blockLength) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => by
            have := spoils k; have := @buckets_le code h logC lam k
            change _ * (_ * (lam * code.blockLength : ℝ)) ^ 2 ≤ _; gcongr) (by norm_num)
      _ ≤ _ := by
        have := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ 2 ^ bits h * (lam * code.blockLength) ^ 2)
          (one_le_pow₀ (n := bits h) one_le_two)
        have : (0 : ℝ) ≤ 2 ^ bits h * (lam * code.blockLength) ^ 2 := by positivity
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; linarith
  · have talk : 2 ^ (p).talkLength j ≤ 2 ^ 14 * (2 ^ bits h * 2 ^ bits h) :=
      (Nat.pow_le_pow_right two_pos (talk_le j)).trans_eq (by ring)
    have symbols := Nat.mul_le_mul (show lam + bits h ≤ 2 * lam by have := le_tiles h; have := b.long_rows.1; omega) talk
    have sample : (p).sampleBound (j + 1) ≤ 2 ^ 101 * 2 ^ bits h := by
      rw [sampleBound]; split; exacts [(Nat.mul_one _).trans_le (windows_le _), Nat.zero_le _]
    have pos : 0 < 2 ^ bits h * (lam * code.blockLength) :=
      Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos ((Nat.two_pow_pos _).trans_le b.long_rows.1) (Nat.succ_pos _))
    have tiles : 2 ^ 100 ≤ 2 ^ bits h := Nat.pow_le_pow_right two_pos (by omega)
    have total : 10 ^ 7 * (2 ^ 60 * (lam + bits h) * 2 ^ (p).talkLength j + 2 * (2 ^ 100 * 2 ^ bits h * 2 ^ bits h) + 180 +
        2 ^ 113 * 2 ^ bits h * (lam * code.blockLength) + (p).sampleBound (j + 1) * (lam * code.blockLength)) ≤
          2 ^ 100 * 2 ^ bits h * 2 ^ bits h * (lam * code.blockLength) := by
      linarith [Nat.mul_le_mul_right (lam * code.blockLength) sample,
        Nat.mul_le_mul_right (2 ^ bits h * (lam * code.blockLength)) tiles,
        Nat.mul_le_mul_left (2 ^ bits h * 2 ^ bits h) (tiles.trans b.long_rows.1),
        Nat.mul_le_mul_left (2 ^ bits h * 2 ^ bits h * lam) (show 1 ≤ code.blockLength from Nat.succ_pos _)]
    have := (Nat.cast_le (α := ℝ)).2 total
    rw [q, show (p).columns = 2 ^ 100 * 2 ^ bits h from rfl, show (p).a = bits h from rfl, show (p).lam = lam from rfl,
      show (p).code = code from rfl]
    push_cast at this ⊢; linarith
  · have error := (Rat.cast_le (K := ℝ)).2 (b.stageError_le (Nat.le_add_right lam (bits h)) (b.seed_le (code := code) (j + 1))
      (a := (p).tolerance j) (by rw [tolerance]; split <;> omega))
    have never (j) : (p).overflowError j = 0 := ite_eq_right fun h => h.2 rfl
    rw [never, never]
    exact (add_le_add (add_le_add (add_le_add error le_rfl) le_rfl) le_rfl).trans (by norm_num)

/-- The parameters meet all conditions of the proof of security. -/
theorem needs {e : ℕ} (good : code.IsGood e 0) (short : code.r ≤ 100) : (p).Needs fun _ => (1e-7 : ℚ) * (p).q := by
  refine ⟨valid, ⟨Nat.succ_pos _, Nat.mul_pos (by decide) (Nat.two_pow_pos _), (Nat.two_pow_pos _).trans_le b.long_rows.1⟩,
    fun j _ => b.masksFit j, fun j _ => b.hashFits j, _, fun j hj => b.stageNeeds good short hj, ?_⟩
  have buckets : #(p).allBuckets ≤ 12 * (2 ^ 100 * 2 ^ bits h) := by
    refine (card_allBuckets_le _).trans ((sum_le_sum fun y _ => Nat.div_le_self _ _).trans_eq ?_)
    rw [sum_const, classes_eq, shape.2.2.1, smul_eq_mul]; rfl
  have orders : (#(p).allBuckets * (bits h / 2 ^ (2 * bits h + 200)) : ℝ) ≤ 12 / 2 ^ 100 :=
    calc _ ≤ ((12 * (2 ^ 100 * 2 ^ bits h) : ℕ) * ((2 ^ bits h : ℕ) / 2 ^ (2 * bits h + 200)) : ℝ) := by
          have := (bits h).lt_two_pow_self.le; gcongr
      _ = _ := by rw [pow_add, two_mul, pow_add]; push_cast; field_simp; norm_num
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left orders zero_le_two)).trans (by rw [show (p).K = 48 from rfl]; norm_num)

end Balanced

theorem excludedShare_le (hj : j < 48) : (p).excludedShare j ≤ 1e-9 := by
  have tiles (k) : (2 ^ 100 : ℚ) ≤ 2 ^ ((p).a + k) := pow_le_pow_right₀ one_le_two (show 100 ≤ bits h + k by unfold bits; omega)
  calc _ ≤ ((4 : ℕ) / 2 ^ 100 + ∑ _k ∈ range 48, 1 / 2 ^ 100 : ℚ) :=
        add_le_add (div_le_div₀ (by positivity) (Nat.cast_le.2 (hull_le hj)) (by positivity) (tiles 0))
          ((sum_le_sum fun k _ => by
            split
            · positivity
            · rw [add_assoc]; exact one_div_le_one_div_of_le (by positivity) (tiles _)).trans
            (sum_le_sum_of_subset_of_nonneg (range_mono hj.le) fun _ _ _ => by positivity))
    _ ≤ _ := by norm_num

end ConcreteGap.Large
