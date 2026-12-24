import Vrf.Vole.Hide.Main
import Vrf.Vole.Witness.Fresh
import Vrf.Vole.Sound.Witness.Real
/-! # Hiding: instances with all premises discharged -/
noncomputable section
namespace Vrf.Vole.Witness
open Classical Common Fintype
theorem bits (k : ℕ) : (card (Bits (Fin k)) : ℝ) = 2 ^ k := by simp [ZMod.card]
theorem hides_derived : (lean.system (Outer.leak (S := lean.S) lean.R).hiding).Hides Pt.law fun q n =>
    n / 2 ^ 1044 + 4 * (q + 2 * n * nv lean.S lean.R : ℝ) ^ 2 / 2 ^ 256 := hides_9_112 leanHides
/-- Fresh coins, with a sent part of k bits that up to t proofs share. -/
abbrev sent (z : Sizes) (k : ℕ) : Sizes := { z with Sent := Bits (Fin k), finSent := inferInstance, neSent := inferInstance }
def leanFresh : LeanForm := { lean with z := sent (sizes (2 ^ 48 / 9)) 256, co := .fresh, sa := .hashed }
theorem hides_fresh : (leanFresh.system (Outer.leak (S := leanFresh.S) leanFresh.R).hiding).Hides Pt.law fun q n =>
    n.choose 2 / 2 ^ 256 + n / 2 ^ 1044 + 4 * (q + 2 * n * nv leanFresh.S leanFresh.R : ℝ) ^ 2 / 2 ^ 256 := fun Q RQ E B q n hB => by
  refine (leanHides leanFresh (2 ^ 256) Crt.exact_9_112 graded trivial one_pos (by positivity)
    ⟨(bits 256).ge, (bits 256).ge.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ one_le_two))⟩ (bits 256).ge
    (le_trans (by norm_num) (congrArg (· ^ 9) (bits 136)).ge) Q RQ E B q n hB).trans ?_
  have := leanFigure G (sent (sizes (2 ^ 48 / 9)) 256) 112 9 0 (by omega) (by omega) (by omega) le_rfl
    (Crt.exact_sets (9, 112) (by decide)).2.2.1 rfl rfl rfl (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin])
  rw [stall, min_eq_left (Nat.succ_le_of_lt card_pos), Nat.cast_succ, Nat.cast_zero, zero_add, one_mul] at this
  have e : leanFresh.faker.stuck ≤ 1 / 2 ^ 1044 := (hashedStuck ..).trans_le this
  have s : shared leanFresh.co n leanFresh.t = n.choose 2 / 2 ^ 256 := congrArg (_ / ·) ((pow_one _).trans (bits 256))
  simp only [s]
  gcongr
  exact (mul_le_mul_of_nonneg_left e n.cast_nonneg).trans_eq (mul_one_div ..)
/-- All bits are bits, and the first one after the head is 1. -/
abbrev tailRel : Rel G.K (Fin 128 ⊕ Fin 8) Empty :=
  plain (St := Unit) (fun _ (k : Fin 128 ⊕ Fin 8) x => x k * x k + x k) fun _ (_ : Unit) x => x (.inr 0) + 1
@[reducible] def headFresh : LeanForm :=
  { G, Tail := Fin 8, Pad := Empty, Com := Bits (Fin 136), dm := 8, ln := 4, z := sent (sizes (2 ^ 48 / 9)) 256, co := .fresh, t := 1,
    Head := Fin 128, R := tailRel, sa := .hashed }
abbrev headOuter := headFresh.headed (St := Unit) (W := Bits (Fin 8)) id (fun _ _ => True) (fun _ w => w) fun _ => ((), fun _ _ => ())
/-- With 128 fresh bits first, at nine trees and 112 bits: the witnesses are the strings that begin with 1, and the proof is zero
knowledge with these numbers. -/
theorem zk_fresh : (∀ w, headOuter.rel () w ↔ w 0 = 1) ∧ ∀ (Q : Type) (RQ : Q → Type) (E : Env Q RQ) B (q n : ℕ), B.Fits q n →
    (headFresh.system headOuter).zk (Nizk.rom E Pt.law) B ≤
      n.choose 2 / 2 ^ 256 + n / 2 ^ 1044 + 4 * (q + 2 * n * nv headFresh.S headFresh.R : ℝ) ^ 2 / 2 ^ 256 + q / (2 ^ 128 - 1) := by
  have sq (b : F2) : algebraMap F2 G.K b * algebraMap F2 G.K b + algebraMap F2 G.K b = 0 := by
    rcases F2_cases b with rfl | rfl <;> simp [add_self2]
  refine ⟨fun w => ⟨fun h => (F2_cases (w 0)).resolve_left fun e => ?_, fun h => ⟨trivial, fun δ _ => ⟨fun k => sq _, fun _ _ _ => ?_⟩⟩⟩,
    fun Q RQ E B q n hB => ?_⟩
  · have : algebraMap F2 G.K (w 0) + 1 = 0 := (h.2 0 Empty.elim).2 [()] rfl ()
    simp [e] at this
  · show algebraMap F2 G.K (w 0) + 1 = 0
    simp [h, add_self2]
  have gr : tailRel.Graded (8 + 1) := ⟨graded.quad, fun _ _ _ _ w v =>
    ⟨.C (w (.inl (.inr 0))) + .X * .C (v (.inl (.inr 0))) + 1, by compute_degree!, fun t => by simp [tailRel, plain]; ring⟩⟩
  refine (freshHeadAt headFresh _ _ _ _ _ _ (2 ^ 256) (card_fin _) rfl Crt.exact_9_112 gr one_pos (by positivity)
    ⟨(bits 256).ge, (bits 256).ge.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ one_le_two))⟩ (bits 256).ge
    (le_trans (by norm_num) (congrArg (· ^ 9) (bits 136)).ge) Q RQ E B q n hB).trans ?_
  have := leanFigure G (sent (sizes (2 ^ 48 / 9)) 256) 112 9 0 (by omega) (by omega) (by omega) le_rfl
    (Crt.exact_sets (9, 112) (by decide)).2.2.1 rfl rfl rfl (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin])
  rw [stall, min_eq_left (Nat.succ_le_of_lt card_pos), Nat.cast_succ, Nat.cast_zero, zero_add, one_mul] at this
  have e : headFresh.faker.stuck ≤ 1 / 2 ^ 1044 := (hashedStuck ..).trans_le this
  have s : shared headFresh.co n headFresh.t = n.choose 2 / 2 ^ 256 := congrArg (_ / ·) ((pow_one _).trans (bits 256))
  simp only [s, Nat.cast_one, one_mul]
  gcongr
  exact (mul_le_mul_of_nonneg_left e n.cast_nonneg).trans_eq (mul_one_div ..)
/-- The same proof with 128 sent bits that up to four proofs share. -/
@[reducible] def headShort : LeanForm := { headFresh with z := sent (sizes (2 ^ 48 / 9)) 128, t := 4, co := .fresh, sa := .hashed }
abbrev shortOuter := headShort.headed (St := Unit) (W := Bits (Fin 8)) id (fun _ _ => True) (fun _ w => w) fun _ => ((), fun _ _ => ())
/-- A nonce of 128 bits serves at t = 4, where the first term is below 2^-192 for 2^64 proofs. With no nonce that term is at
least 1 for more than t proofs. -/
theorem zk_nonce : (∀ (Q : Type) (RQ : Q → Type) (E : Env Q RQ) B (q n : ℕ), B.Fits q n →
    (headShort.system shortOuter).zk (Nizk.rom E Pt.law) B ≤
      n.choose 5 / 2 ^ 512 + n / 2 ^ 1044 + 4 * (q + 2 * n * nv headShort.S headShort.R : ℝ) ^ 2 / 2 ^ 256 + 4 * q / (2 ^ 128 - 1)) ∧
    (∀ n ≤ 2 ^ 64, (n.choose 5 / 2 ^ 512 : ℝ) ≤ 1 / 2 ^ 192) ∧
    ∀ n t, t < n → 1 ≤ shared (Key := Unit) (Sent := Unit) .fresh n t := by
  refine ⟨fun Q RQ E B q n hB => ?_, fun n hn => ?_, fun n t h => ?_⟩
  · have gr : tailRel.Graded (8 + 1) := ⟨graded.quad, fun _ _ _ _ w v =>
      ⟨.C (w (.inl (.inr 0))) + .X * .C (v (.inl (.inr 0))) + 1, by compute_degree!, fun t => by simp [tailRel, plain]; ring⟩⟩
    have m : (2 : ℝ) ^ 128 ≤ 2 ^ card (Fin 128) := by rw [card_fin]
    refine (freshHeadAt headShort _ _ _ _ _ _ (2 ^ 256) (card_fin _) rfl Crt.exact_9_112 gr (by decide) (by positivity)
      ⟨(bits 256).ge, le_trans (by norm_num) (mul_le_mul (bits 128).ge m (by positivity) (by positivity))⟩ (bits 256).ge
      (le_trans (by norm_num) (congrArg (· ^ 9) (bits 136)).ge) Q RQ E B q n hB).trans ?_
    have := leanFigure G (sent (sizes (2 ^ 48 / 9)) 128) 112 9 0 (by omega) (by omega) (by omega) le_rfl
      (Crt.exact_sets (9, 112) (by decide)).2.2.1 rfl rfl rfl (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin])
    rw [stall, min_eq_left (Nat.succ_le_of_lt card_pos), Nat.cast_succ, Nat.cast_zero, zero_add, one_mul] at this
    have e : headShort.faker.stuck ≤ 1 / 2 ^ 1044 := (hashedStuck ..).trans_le this
    have s : shared headShort.co n headShort.t = n.choose 5 / 2 ^ 512 :=
      congrArg (_ / ·) ((congrArg (· ^ 4) (bits 128)).trans (by rw [← pow_mul]))
    simp only [s, Nat.cast_ofNat]
    gcongr
    exact (mul_le_mul_of_nonneg_left e n.cast_nonneg).trans_eq (mul_one_div ..)
  · have a : (n.choose 5 : ℝ) ≤ (2 ^ 64) ^ 5 := by
      exact_mod_cast (Nat.choose_le_pow n 5).trans (Nat.pow_le_pow_left hn 5)
    refine (div_le_div_of_nonneg_right a (by positivity)).trans_eq ?_
    rw [← pow_mul, div_eq_div_iff (by positivity) (by positivity), ← pow_add, one_mul]
  · simp only [shared, card_unique, Nat.cast_one, one_pow, div_one]
    exact_mod_cast Nat.choose_pos h
/-- One tree, with fresh coins and 128 sent bits that up to four proofs share. -/
def wholeFresh : Whole := { Real.whole with z := sent (Real.sizes 1 11) 128, co := .fresh, sa := .hashed, t := 4 }
theorem hides_whole : (wholeFresh.system (Outer.leak (S := wholeFresh.S) wholeFresh.R).hiding).Hides Pt.law fun q n =>
    4 * q / 2 ^ 128 + n.choose 5 / 2 ^ 512 + n * wholeFresh.faker.stuck +
      4 * (q + 2 * n * nv wholeFresh.S wholeFresh.R : ℝ) ^ 2 / 2 ^ 256 := fun Q RQ E B q n hB => by
  have m : (2 : ℝ) ^ 128 ≤ min ((2 : ℝ) ^ card (Fin 840)) (card (Bits (Fin 128)) : ℝ) :=
    le_min (pow_le_pow_right₀ one_le_two (by simp)) (bits 128).ge
  refine (wholeHides wholeFresh (2 ^ 256) Crt.exact_11_121 (Real.graded _) trivial (by decide) (by positivity)
    ⟨(bits 256).ge, le_trans (by norm_num) (mul_le_mul (bits 128).ge m (by positivity) (by positivity))⟩ (bits 256).ge
    (le_trans (by rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by norm_num)) (congrArg (· ^ 11) (bits 256)).ge)
    Q RQ E B q n hB).trans_eq ?_
  have s : shared wholeFresh.co n wholeFresh.t = n.choose 5 / 2 ^ 512 :=
    congrArg (_ / ·) ((congrArg (· ^ 4) (bits 128)).trans (by rw [← pow_mul]))
  have t : (wholeFresh.t * q / card wholeFresh.Seed : ℝ) = 4 * q / 2 ^ 128 :=
    (congrArg (((4 : ℕ) * q : ℝ) / ·) (bits 128)).trans (by rw [Nat.cast_ofNat])
  simp only [s, t]
/-- One tree, with derived coins and a salt of 128 bits that up to four statements share. -/
def wholeShort : Whole :=
  { Real.whole with z := { Real.sizes 1 11 with Salt := Bits (Fin 128), finSalt := inferInstance, neSalt := inferInstance, binds := true }, co := .derived (), sa := .hashed, t := 4 }
theorem hides_short : (wholeShort.system (Outer.leak (S := wholeShort.S) wholeShort.R).hiding).Hides Pt.law fun q n =>
    let N : ℝ := q + 2 * n * nv wholeShort.S wholeShort.R
    12 * N / 2 ^ 128 + (q + n).choose 5 / 2 ^ 512 + n * wholeShort.faker.stuck + 4 * N ^ 2 / 2 ^ 256 := fun Q RQ E B q n hB => by
  refine (wholeHidesShort wholeShort (2 ^ 256) () Crt.exact_11_121 (Real.graded _) rfl rfl rfl (by decide) (by positivity) (bits 256).ge
    (le_trans (by rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by norm_num)) (congrArg (· ^ 11) (bits 256)).ge)
    Q RQ E B q n hB).trans_eq ?_
  have m : min ((2 : ℝ) ^ card wholeShort.Tail) (card wholeShort.Seed : ℝ) = 2 ^ 128 :=
    (min_eq_right ((bits 128).trans_le (pow_le_pow_right₀ one_le_two (show 128 ≤ card (Fin 840) by simp)))).trans (bits 128)
  have s : (card wholeShort.z.Salt : ℝ) ^ wholeShort.t = 2 ^ 512 := (congrArg (· ^ 4) (bits 128)).trans (by rw [← pow_mul])
  have t : (3 * wholeShort.t : ℝ) = 12 := show (3 * (4 : ℕ) : ℝ) = 12 by norm_num
  simp only [m, s, t, show wholeShort.t + 1 = 5 from rfl]
end Vrf.Vole.Witness
