import ConstantNoise.Definitions.Compression
import ConstantNoise.RunCost.Programs

/-! # Drawing the digits

Where the compression reads its coins does not depend on the data, so reading them is wiring. Only the registers have
to be computed. A digit takes one multiplication of a register by a bound of 14 bits, which is twelve look-ups. -/

noncomputable section
namespace ConstantNoise.CompressCost
open Complexity
variable {Env : Type} [Bits Env] {l limbs : ℕ}

/-! ## Multiplying by a short number -/

/-- The number `x`, shifted down by `a` places and then up by `b`. -/
def shifted (n a b : ℕ) (x : Str l) : Str n := bin n (num x / 2 ^ a * 2 ^ b)

@[fun_prop] theorem isProj_shifted {f : Env → Str l} (n a b : ℕ) (h : IsProj f) : IsProj fun x => shifted n a b (f x) :=
  isProj_shift h n a b

theorem num_shifted_down (n a : ℕ) (x : Str l) : num (shifted n a 0 x) = num x / 2 ^ a % 2 ^ n := by
  rw [shifted, num_bin_eq_mod, pow_zero, Nat.mul_one]

/-- The product of `b` with the first `i` limbs of `V`. A limb has 36 bits. -/
def partialProduct (limbs i : ℕ) (b : Str 14) (V : Str l) : Str (36 * limbs + 14) := bin _ (num b * (num V % 2 ^ (36 * i)))

/-- A step of long multiplication. The low bits are final, and the 14 bits above them are carried into limb `i`. -/
def addLimb {m : ℕ} (i : ℕ) (b : Str 14) (V : Str l) (soFar : Str m) : Str m :=
  let high := bin 50 (num b * num (shifted 36 (36 * i) 0 V) + num (shifted 14 (36 * i) 0 soFar))
  fun j => if j.val < 36 * i then soFar j else tape high (j - 36 * i)

theorem partialProduct_succ {i : ℕ} (lt : i < limbs) (b : Str 14) (V : Str l) :
    partialProduct limbs (i + 1) b V = addLimb i b V (partialProduct limbs i b V) := by
  obtain ⟨y, hy⟩ : ∃ y, y = num b * (num V % 2 ^ (36 * i)) := ⟨_, rfl⟩
  have bound : y < 2 ^ 14 * 2 ^ (36 * i) := hy.trans_lt (Nat.mul_lt_mul'' (num_lt b) (Nat.mod_lt _ (Nat.two_pow_pos _)))
  have fits : y < 2 ^ (36 * limbs + 14) := bound.trans_le ((pow_add ..).ge.trans (Nat.pow_le_pow_right two_pos (by omega)))
  have carry : y / 2 ^ (36 * i) < 2 ^ 14 := Nat.div_lt_of_lt_mul (bound.trans_eq (Nat.mul_comm ..))
  have next := Nat.mul_le_mul (Nat.le_sub_one_of_lt (num_lt b)) (Nat.mod_lt (num V / 2 ^ (36 * i)) (Nat.two_pow_pos 36)).le
  have split : num b * (num V % 2 ^ (36 * (i + 1))) =
      2 ^ (36 * i) * (num b * (num V / 2 ^ (36 * i) % 2 ^ 36) + y / 2 ^ (36 * i)) + y % 2 ^ (36 * i) := by
    rw [Nat.mul_succ, pow_add, Nat.mod_mul, Nat.mul_add (2 ^ _), Nat.add_assoc (2 ^ _ * _), Nat.div_add_mod, hy]; ring
  funext j
  simp only [addLimb, num_shifted_down, partialProduct]
  rw [split, ← hy, num_bin fits, Nat.mod_eq_of_lt carry, tape_eq_digit, num_bin (by omega)]
  simp only [bin, binDigit, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt y (Nat.two_pow_pos _)), Nat.testBit_mod_two_pow]
  by_cases h : j.val < 36 * i <;> simp [h]

theorem computes_addLimb {m : ℕ} (i : ℕ) : Computes (fun p : (Str 14 × Str l) × Str m => addLimb i p.1.1 p.1.2 p.2) 117 := by
  have mulAdd := Computes.table (fun p : Str 14 × Str 36 × Str 14 => bin 50 (num p.1 * num p.2.1 + num p.2.2)) 64 50
    (by count_bits; omega)
  exact .of_program (program% ((b, V), soFar) =>
    let high ← mulAdd at (b, shifted 36 (36 * i) 0 V, shifted 14 (36 * i) 0 soFar)
    return fun j => if j.val < 36 * i then soFar j else tape high (j - 36 * i)) le_rfl

theorem computes_mul (fits : l ≤ 36 * limbs) :
    Computes (fun p : Str 14 × Str l => bin (36 * limbs + 14) (num p.1 * num p.2)) (limbs * 117) := by
  have start : Computes (fun p : Str 14 × Str l => partialProduct limbs 0 p.1 p.2) 0 :=
    (IsProj.const (bin _ 0)).computes.congr (by simp [partialProduct, Nat.mod_one])
  have all := Computes.unrolled (n := limbs) (state := fun i (p : Str 14 × Str l) => partialProduct limbs i p.1 p.2)
    start (fun i _ => computes_addLimb i) fun i lt p => partialProduct_succ lt p.1 p.2
  refine .of_program all (by omega) fun p => ?_
  rw [partialProduct, Nat.mod_eq_of_lt ((num_lt p.2).trans_le (Nat.pow_le_pow_right two_pos fits))]

/-! ## One digit -/

/-- The register `V`, without its `low` lowest bits, is multiplied by the bound `b`. The digit is what overflows, and the
rest stays in the register. -/
def drawDigit (low : ℕ) (b : Str 14) (V : Str l) : Str 14 × Str l :=
  let product := num b * (num V / 2 ^ low * 2 ^ low)
  (bin 14 (product / 2 ^ l), bin l product)

theorem masked_lt (low : ℕ) (V : Str l) : num V / 2 ^ low * 2 ^ low < 2 ^ l := (Nat.div_mul_le_self _ _).trans_lt (num_lt V)

theorem overflow_le (low b : ℕ) (V : Str l) : b * (num V / 2 ^ low * 2 ^ low) / 2 ^ l ≤ b - 1 := by
  rcases b.eq_zero_or_pos with rfl | pos
  · simp
  · exact Nat.le_sub_one_of_lt ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos l)).2 (Nat.mul_lt_mul_of_pos_left (masked_lt low V) pos))

theorem num_digit (low : ℕ) (b : Str 14) (V : Str l) :
    num (drawDigit low b V).1 = num b * (num V / 2 ^ low * 2 ^ low) / 2 ^ l :=
  num_bin (((overflow_le low (num b) V).trans (Nat.sub_le _ 1)).trans_lt (num_lt b))

theorem num_register (low : ℕ) (b : Str 14) (V : Str l) :
    num (drawDigit low b V).2 = num b * (num V / 2 ^ low * 2 ^ low) % 2 ^ l := num_bin_eq_mod ..

theorem computes_drawDigit (fits : l ≤ 36 * limbs) (low : ℕ) :
    Computes (fun p : Str 14 × Str l => drawDigit low p.1 p.2) (limbs * 117) := by
  refine .of_program (program% (b, V) =>
    let product ← computes_mul fits at (b, shifted l low low V)
    return (shifted 14 l 0 product, shifted l 0 0 product)) le_rfl fun (b, V) => ?_
  have small : num b * (num V / 2 ^ low * 2 ^ low) < 2 ^ (36 * limbs + 14) :=
    (Nat.mul_lt_mul'' (num_lt b) (masked_lt low V)).trans_le ((pow_add ..).ge.trans (Nat.pow_le_pow_right two_pos (by omega)))
  simp only [drawDigit, shifted, num_bin (masked_lt low V), num_bin small, pow_zero, Nat.mul_one, Nat.div_one]

/-! ## The state of the coins -/

abbrev Registers : Type := Fin 32 → Str 416

/-- The part of the coin state that is known when the program is written: where in the input `Env` the unread coins lie,
and how many draws have been made. -/
structure Cursor (Env : Type) [Bits Env] where
  unread : Env → Tape
  draws : ℕ
  wired : WiredTape unread

namespace Cursor

def state (c : Cursor Env) (env : Env) (registers : Registers) : CoinState := ⟨c.unread env, fun r => num (registers r), c.draws⟩

def skip (c : Cursor Env) (l : ℕ) : Cursor Env := ⟨_, c.draws, c.wired.drop (wholePieces l)⟩

def byte (c : Cursor Env) (bits i : ℕ) (env : Env) : Str bits := ((c.unread env).drop (8 * i)).take bits

@[fun_prop] theorem isProj_byte {α : Type} [Bits α] {f : α → Env} (c : Cursor Env) (bits i : ℕ) (h : IsProj f) :
    IsProj fun a => c.byte bits i (f a) := ((c.wired.drop _).take _).comp h

/-- Filling the registers is wiring. -/
theorem exists_refill (c : Cursor Env) : ∃ (c' : Cursor Env) (fill : Env × Registers → Registers), IsProj fill ∧
    ∀ env registers, (c.state env registers).refill = c'.state env (fill (env, registers)) := by
  by_cases full : c.draws = 16
  · exact ⟨⟨_, 0, c.wired.drop (26 * 512)⟩, fun p r j => c.unread p.1 (512 * (j / 16) + 16 * r + j % 16),
      .pi fun _ => .pi fun _ => (c.wired _).comp IsProj.id.fst, fun _ _ => ite_eq_left full⟩
  · exact ⟨c, Prod.snd, IsProj.id.snd, fun _ _ => ite_eq_right full⟩

/-- A routine makes `count` draws of 32 digits. It gives the digits of the specification, which are below their bounds, and
the new registers. -/
theorem exists_draws (c : Cursor Env) (count : ℕ) : ∃ (c' : Cursor Env)
    (draw : Env × (Fin count → Fin 32 → Str 14) × Registers → (Fin count → Fin 32 → Str 14) × Registers),
    Computes draw (count * (32 * 1404)) ∧ ∀ env bounds registers (b : ℕ → ℕ),
      (∀ (q : Fin count) (r : Fin 32), b (32 * q + r) = num (bounds q r)) →
      let drawn := (c.state env registers).digits count b
      let result := draw (env, bounds, registers)
      drawn.2 = c'.state env result.2 ∧ ∀ (q : Fin count) (r : Fin 32),
        drawn.1 (32 * q + r) = num (result.1 q r) ∧ num (result.1 q r) ≤ num (bounds q r) - 1 := by
  induction count generalizing c with
  | zero => exact ⟨c, Prod.snd, IsProj.id.snd.computes, fun _ _ _ _ _ => ⟨rfl, fun q => q.elim0⟩⟩
  | succ count ih =>
    obtain ⟨c₁, fill, fills, refill⟩ := c.exists_refill
    obtain ⟨c', rest, drawRest, spec⟩ := ih ⟨c₁.unread, c₁.draws + 1, c₁.wired⟩
    have drawOne := computes_drawDigit (l := 416) (limbs := 12) (by omega) (16 * c₁.draws)
    refine ⟨c', _, Computes.mono (program% (env, bounds, registers) =>
      let filled ← fills.computes at (env, registers)
      let first ← drawOne.each 32 at fun r => (bounds 0 r, filled r)
      let later ← drawRest at (env, fun q => bounds q.succ, fun r => (first r).2)
      return (Fin.cons (fun r => (first r).1) later.1, later.2)) (by omega), fun env bounds registers b hb => ?_⟩
    have first (r : Fin 32) : b r = num (bounds 0 r) := by simpa using hb 0 r
    obtain ⟨final, later⟩ := spec env (fun q => bounds q.succ)
      (fun r => (drawDigit (16 * c₁.draws) (bounds 0 r) (fill (env, registers) r)).2) (fun i => b (32 + i))
      fun q r => (congrArg b (by rw [Fin.val_succ]; omega)).trans (hb q.succ r)
    simp only [state, num_register] at final later
    simp only [CoinState.digits, refill]
    simp only [state, first]
    refine ⟨final, fun q r => ?_⟩
    induction q using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add, dite_eq_left r.2, Fin.cons_zero, first, num_digit, true_and]
      exact overflow_le ..
    | succ q =>
      rw [Fin.val_succ, dite_eq_right (by omega), show 32 * (q.val + 1) + r - 32 = 32 * q + r by omega, Fin.cons_succ]
      exact later q r

/-- The same, with one digit for each of `l` positions. -/
theorem exists_digits (c : Cursor Env) (whole : l % 32 = 0) : ∃ (c' : Cursor Env)
    (draw : Env × (Fin l → Str 14) × Registers → (Fin l → Str 14) × Registers),
    Computes draw (l * 1404) ∧ ∀ env bounds registers,
      let drawn := (c.state env registers).digits (l / 32) fun i => if h : i < l then num (bounds ⟨i, h⟩) else 1
      let result := draw (env, bounds, registers)
      drawn.2 = c'.state env result.2 ∧ ∀ i : Fin l, drawn.1 i = num (result.1 i) ∧ num (result.1 i) ≤ num (bounds i) - 1 := by
  obtain ⟨c', draw, draws, spec⟩ := c.exists_draws (l / 32)
  let position (q : Fin (l / 32)) (r : Fin 32) : Fin l := ⟨32 * q + r, by omega⟩
  let round (i : Fin l) : Fin (l / 32) := ⟨i / 32, by omega⟩
  let register (i : Fin l) : Fin 32 := ⟨i % 32, by omega⟩
  refine ⟨c', _, Computes.mono (program% (env, bounds, registers) =>
    let result ← draws at (env, fun q r => bounds (position q r), registers)
    return (fun i => result.1 (round i) (register i), result.2)) (by omega), fun env bounds registers => ?_⟩
  obtain ⟨final, digits⟩ := spec env (fun q r => bounds (position q r)) registers
    (fun i => if h : i < l then num (bounds ⟨i, h⟩) else 1) fun q r => dite_eq_left (position q r).2
  refine ⟨final, fun i => ?_⟩
  simpa only [position, round, register, Nat.div_add_mod] using digits (round i) (register i)

end Cursor
end ConstantNoise.CompressCost
