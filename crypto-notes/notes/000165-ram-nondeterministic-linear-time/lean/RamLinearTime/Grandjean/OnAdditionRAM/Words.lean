import RamLinearTime.Grandjean.OnAdditionRAM.Digits
import Shared.Complexity.WordRAM.Hierarchy.Wide

/-! # Arithmetic on words

A word of the word RAM is a constant number of digits, and the schoolbook methods reduce every operation on words to a constant number
of operations on digits. So whatever a word RAM does in constant time, an addition RAM with tables does in constant time too. The paper
has the machine guess its quotients; here it does long division. -/

namespace RamLinearTime.OnAdditionRAM

open Complexity.WordRAM

variable {K : ℕ}

/-- The number has a constant number of digits, and the machine finds each in constant time. -/
inductive Wide : (Tabulated K → ℕ) → Prop
  | zero : Wide fun _ => 0
  | cons {d f : Tabulated K → ℕ} : Digit d → Wide f → Wide fun a => d a + a.base * f a

variable {d f g : Tabulated K → ℕ}

theorem Wide.congr (h : Wide f) (eq : ∀ a, g a = f a) : Wide g := funext eq ▸ h

theorem Wide.split (h : Wide f) : ∃ d g, Digit d ∧ Wide g ∧ f = fun a => d a + a.base * g a := by
  cases h with
  | zero => exact ⟨_, _, .zero, .zero, rfl⟩
  | cons hd hg => exact ⟨_, _, hd, hg, rfl⟩

theorem Digit.wide (h : Digit d) : Wide d := Wide.cons h .zero

theorem Digit.add_div (h : Digit d) (a : Tabulated K) (n : ℕ) : (d a + a.base * n) / a.base = n := by
  rw [Nat.add_mul_div_left _ _ a.base_pos, Nat.div_eq_of_lt (h.lt a), Nat.zero_add]

theorem Digit.add_mod (h : Digit d) (a : Tabulated K) (n : ℕ) : (d a + a.base * n) % a.base = d a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h.lt a)]

theorem Wide.high (h : Wide f) : Wide fun a => f a / a.base := by
  obtain ⟨d, g, hd, hg, rfl⟩ := h.split
  exact hg.congr fun a => hd.add_div a _

theorem Wide.lt_pow (h : Wide f) : ∃ c, ∀ a, f a < a.base ^ c := by
  induction h with
  | zero => exact ⟨0, fun _ => Nat.one_pos⟩
  | cons hd _ ih => exact ih.elim fun c lt => ⟨c + 1, fun a => (Nat.div_lt_iff_lt_mul a.base_pos).1 ((hd.add_div a _).trans_lt (lt a))⟩

/-! ## Between a register and digits -/

theorem Additive.wide (h : Direct f) (le : ∀ a, f a ≤ a.size) : Wide f := by
  obtain ⟨c, lt⟩ : ∃ c, ∀ a, f a < a.base ^ c := ⟨3, fun a => (le a).trans_lt a.correct.lt_cube⟩
  induction c generalizing f with
  | zero => exact Wide.zero.congr fun a => Nat.lt_one_iff.1 (lt a)
  | succ c ih =>
    have rest := ih (h.high le) (fun a => (Nat.div_le_self ..).trans (le a)) fun a => (Nat.div_lt_iff_lt_mul a.base_pos).2 (lt a)
    exact (rest.cons (h.low le)).congr fun _ => (Nat.mod_add_div ..).symm

theorem Wide.small (h : Wide f) (lt : ∀ a, f a < a.size) : Direct f := by
  induction h with
  | zero => exact .const 0
  | cons hd _ ih =>
    have rest (a) := (Nat.le_add_left ..).trans_lt (lt a)
    exact hd.small.add ((ih fun a => (Nat.le_mul_of_pos_left _ a.base_pos).trans_lt (rest a)).row rest)

namespace Wide

/-! ## Sums, products and differences -/

theorem add_digit (hf : Wide f) (hd : Digit d) : Wide fun a => f a + d a := by
  induction hf generalizing d with
  | zero => exact hd.wide.congr fun _ => Nat.zero_add _
  | @cons e f he _ ih =>
    have le (a) : e a + d a ≤ a.size := by have := he.lt a; have := hd.lt a; have := a.two_base_le; omega
    have sum := he.small.add hd.small
    have carry : Digit fun a => (e a + d a) / a.base := ⟨sum.high le, fun a => Nat.div_lt_of_lt_mul <|
      (Nat.add_lt_add (he.lt a) (hd.lt a)).trans_le ((Nat.two_mul _).ge.trans (Nat.mul_le_mul_right _ a.one_lt_base))⟩
    refine ((ih carry).cons (sum.low le)).congr fun a => ?_
    have := Nat.mod_add_div (e a + d a) a.base
    simp only [Nat.mul_add]
    omega

theorem add (hf : Wide f) (hg : Wide g) : Wide fun a => f a + g a := by
  induction hf generalizing g with
  | zero => exact hg.congr fun _ => Nat.zero_add _
  | cons hd _ ih =>
    obtain ⟨e, g, he, rest, rfl⟩ := hg.split
    exact (((ih rest).cons he).add_digit hd).congr fun _ => by ring

theorem const : ∀ c, Wide fun _ : Tabulated K => c
  | 0 => zero
  | c + 1 => (const c).add_digit .one

theorem mul_digit (hf : Wide f) (hd : Digit d) : Wide fun a => f a * d a := by
  induction hf with
  | zero => exact zero.congr fun _ => Nat.zero_mul _
  | cons he _ ih =>
    have last := (he.mul hd).wide fun a => (Nat.mul_le_mul (he.lt a).le (hd.lt a).le).trans a.correct.square_le
    exact (last.add (ih.cons .zero)).congr fun _ => by ring

theorem mul (hf : Wide f) (hg : Wide g) : Wide fun a => f a * g a := by
  induction hg with
  | zero => exact zero
  | cons hd _ ih => exact ((hf.mul_digit hd).add (ih.cons .zero)).congr fun _ => by ring

theorem ite {p : Tabulated K → Prop} [∀ a, Decidable (p a)] (hp : Known p) (hf : Wide f) (hg : Wide g) :
    Wide fun a => if p a then f a else g a :=
  ((hf.mul_digit (.ite .one .zero hp)).add (hg.mul_digit (.ite .zero .one hp))).congr fun a => by split <;> simp

theorem eq_zero (hf : Wide f) : Known fun a => f a = 0 := by
  induction hf with
  | zero => exact (Additive.const 0).eq (.const 0)
  | cons hd _ ih => exact ((hd.small.eq (.const 0)).and ih).congr fun a => by simp [a.base_pos.ne']

theorem multiples_apart (b m n : ℕ) : m < n ∧ b * m + b ≤ b * n ∨ m = n ∧ b * m = b * n ∨ n < m ∧ b * n + b ≤ b * m := by
  rcases Nat.lt_trichotomy m n with lt | rfl | lt
  exacts [.inl ⟨lt, Nat.mul_le_mul_left b lt⟩, .inr (.inl ⟨rfl, rfl⟩), .inr (.inr ⟨lt, Nat.mul_le_mul_left b lt⟩)]

theorem lt (hf : Wide f) (hg : Wide g) : Known fun a => f a < g a := by
  induction hf generalizing g with
  | zero => exact hg.eq_zero.not.congr fun _ => Nat.pos_iff_ne_zero
  | @cons d f hd _ ih =>
    obtain ⟨e, g, he, rest, rfl⟩ := hg.split
    refine (ih (rest.add_digit (.ite .zero .one (he.le hd)))).congr fun a => ?_
    have := hd.lt a
    have := he.lt a
    have := multiples_apart a.base (f a) (g a)
    dsimp only
    split <;> omega

protected theorem min (hf : Wide f) (hg : Wide g) : Wide fun a => min (f a) (g a) :=
  (ite (hf.lt hg) hf hg).congr fun _ => by split <;> omega

theorem sub (hf : Wide f) (hg : Wide g) : Wide fun a => f a - g a := by
  induction hf generalizing g with
  | zero => exact zero.congr fun _ => Nat.zero_sub _
  | @cons d f hd hf ih =>
    obtain ⟨e, g, he, rest, rfl⟩ := hg.split
    have plain := (ih rest).cons (hd.sub he)
    have borrow := (ih (rest.add_digit .one)).cons (Digit.largest.sub ((he.sub hd).sub .one))
    refine (ite ((hf.cons hd).lt hg) zero (ite (he.le hd) plain borrow)).congr fun a => ?_
    have := hd.lt a
    have := he.lt a
    have := multiples_apart a.base (f a) (g a)
    simp only [Nat.mul_sub, Nat.mul_add_one]
    split_ifs <;> omega

/-! ## Long division

It goes in the base `root`, the fourth root of `base`, so that the tables can divide a three-digit number by a two-digit one. -/

def root (a : Tabulated K) : ℕ := 2 ^ tables a.guess .header 0

theorem root_pos (a : Tabulated K) : 0 < root a := Nat.two_pow_pos _

theorem base_eq_root_pow (a : Tabulated K) : a.base = root a ^ 4 := a.base_eq.trans (pow_mul' ..)

theorem lt_root_pow (hf : Wide f) : ∃ c, ∀ a, f a < root a ^ c :=
  hf.lt_pow.elim fun c lt => ⟨4 * c, by simpa only [pow_mul, base_eq_root_pow] using lt⟩

theorem digit_root_pow {k : ℕ} (lt : k < 4) : Digit fun a : Tabulated K => root a ^ k := by
  have short (a : Tabulated K) : k * tables a.guess .header 0 < a.bits :=
    Nat.mul_lt_mul_of_pos_right lt (Nat.pos_of_mul_pos_left a.correct.bits_pos)
  simp only [root, ← pow_mul']
  exact ⟨((Additive.table .header (.const 0)).times k).power fun a => (short a).le,
    fun a => a.base_eq ▸ Nat.pow_lt_pow_right Nat.one_lt_two (short a)⟩

theorem wide_root : Wide (root (K := K)) := (digit_root_pow (k := 1) (by omega)).wide.congr fun _ => (pow_one _).symm

theorem div_root (hf : Wide f) : Wide fun a => f a / root a :=
  (hf.mul_digit (digit_root_pow (k := 3) (by omega))).high.congr fun a => by
    rw [base_eq_root_pow, pow_succ' _ 3, Nat.mul_div_mul_right _ _ (Nat.pow_pos (root_pos a))]

theorem min_digit (hf : Wide f) (hd : Digit d) : Digit fun a => min (f a) (d a) :=
  have lt (a) : min (f a) (d a) < a.base := (min_le_right ..).trans_lt (hd.lt a)
  ⟨(hf.min hd.wide).small fun a => by have := lt a; have := a.two_base_le; omega, lt⟩

/-- One digit of a quotient. For a short divisor it is in the table. For a long one, dropping the last digits of both numbers gives an
estimate that is too large by at most 1. -/
theorem quotient_digit (hf : Wide f) (hg : Wide g) : Wide fun a => min (f a / g a) (root a) := by
  obtain ⟨c, lt⟩ := hg.lt_root_pow
  induction c generalizing f g with
  | zero => exact zero.congr fun a => by simp [Nat.lt_one_iff.1 (lt a)]
  | succ c ih =>
    have square := digit_root_pow (K := K) (k := 2) (by omega)
    have short := ((hf.min_digit (digit_root_pow (k := 3) (by omega))).div (hg.min_digit square)).wide.min wide_root
    have estimate := ih hf.div_root hg.div_root fun a => (Nat.div_lt_iff_lt_mul (root_pos a)).2 (lt a)
    refine (ite (hg.lt square.wide) short (ite (hf.lt (estimate.mul hg)) (estimate.sub (const 1)) estimate)).congr fun a => ?_
    rcases Nat.lt_or_ge (g a) (root a ^ 2) with short | long
    · exact (Stack.min_div_of_short short).trans (ite_eq_left short).symm
    · exact (Stack.min_div_of_long (root_pos a) long).trans (ite_eq_right (by omega)).symm

theorem div (hf : Wide f) (hg : Wide g) : Wide fun a => f a / g a := by
  obtain ⟨c, lt⟩ := hf.lt_root_pow
  induction c generalizing f with
  | zero => exact zero.congr fun a => by simp [Nat.lt_one_iff.1 (lt a)]
  | succ c ih =>
    have top : Wide fun a => root a * (f a / g a / root a) :=
      (wide_root.mul (ih hf.div_root fun a => (Nat.div_lt_iff_lt_mul (root_pos a)).2 (lt a))).congr fun _ => by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm (g _)]
    refine (top.add ((hf.sub (hg.mul top)).quotient_digit hg)).congr fun a => ?_
    rw [Nat.sub_mul_div, ← Nat.mod_def, min_eq_left (Nat.mod_lt _ (root_pos a)).le, Nat.div_add_mod]

/-! ## Bits -/

theorem shiftRight (hf : Wide f) (hg : Wide g) : Wide fun a => f a >>> g a := by
  have bits : Digit fun a : Tabulated K => a.bits := ⟨.bits, fun a => a.base_eq ▸ Nat.lt_two_pow_self⟩
  induction hf generalizing g with
  | zero => exact zero.congr fun _ => Nat.zero_shiftRight _
  | cons hd hf ih =>
    have power : Wide fun a => 2 ^ min (g a) a.bits := ((hg.min_digit bits).small.power fun _ => min_le_right ..).wide fun a =>
      (Nat.pow_le_pow_right Nat.two_pos (min_le_right ..)).trans (by have := a.two_base_le; have := a.base_eq; omega)
    refine (ite (hg.lt bits.wide) ((hf.cons hd).div power) (ih (hg.sub bits.wide))).congr fun a => ?_
    split_ifs with short
    · rw [min_eq_left short.le, Nat.shiftRight_eq_div_pow]
    · conv_lhs => rw [← Nat.add_sub_of_le (not_lt.1 short), Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ a.bits, ← a.base_eq, hd.add_div]

theorem and (hf : Wide f) (hg : Wide g) : Wide fun a => f a &&& g a := by
  induction hf generalizing g with
  | zero => exact zero.congr fun _ => Nat.zero_and _
  | cons hd _ ih =>
    obtain ⟨e, g, he, rest, rfl⟩ := hg.split
    refine ((ih rest).cons (hd.and he)).congr fun a => (Nat.mod_add_div _ (2 ^ a.bits)).symm.trans ?_
    rw [Nat.and_mod_two_pow, Nat.and_div_two_pow, ← a.base_eq, hd.add_mod, he.add_mod, hd.add_div, he.add_div]

end Wide

/-- The other bitwise operations in terms of `&&&`. -/
theorem or_xor_add_and (u v : ℕ) : (u ||| v) + (u &&& v) = u + v ∧ (u ^^^ v) + 2 * (u &&& v) = u + v := by
  induction u using Nat.strong_induction_on generalizing v with
  | _ u ih =>
    rcases Nat.eq_zero_or_pos u with rfl | pos
    · simp
    have halves := ih (u / 2) (by omega) (v / 2)
    rw [← Nat.or_div_two, ← Nat.and_div_two, ← Nat.xor_div_two] at halves
    have := @Nat.and_mod_two_eq_one u v
    have := @Nat.or_mod_two_eq_one u v
    have := @Nat.xor_mod_two_eq_one u v
    omega

/-- **With its tables, an addition RAM has all the operations of the word RAM.** -/
def words (K : ℕ) : ConstTime (Tabulated K) where
  Num := Wide
  const := Wide.const
  op o f g hf hg := match o with
    | .add => hf.add hg
    | .sub => hf.sub hg
    | .mul => hf.mul hg
    | .div => hf.div hg
    | .mod => (hf.sub (hg.mul (hf.div hg))).congr fun _ => Nat.mod_def ..
    | .and => hf.and hg
    | .or => ((hf.add hg).sub (hf.and hg)).congr fun _ => Nat.eq_sub_of_add_eq (or_xor_add_and ..).1
    | .xor => ((hf.add hg).sub ((Wide.const 2).mul (hf.and hg))).congr fun _ => Nat.eq_sub_of_add_eq (or_xor_add_and ..).2
    | .shiftRight => hf.shiftRight hg
    | .less => .ite (hf.lt hg) (.const 1) .zero

theorem known_of_test {p : Tabulated K → Prop} : (words K).Test p → Known p
  | ⟨_, wide, iff⟩ => (Wide.eq_zero wide).not.congr iff

/-- An array that the machine can index by a register, it can index by a word. -/
theorem list_of_small {m : Tabulated K → ℕ} {F : Tabulated K → ℕ → ℕ} (length : Direct m) (short : ∀ a, 0 < m a ∧ m a ≤ a.size)
    (fits : ∀ a, ∀ j < m a, F a j ≤ a.size) (entry : ∀ {j}, Direct j → (∀ a, j a < m a) → Direct fun a => F a (j a)) :
    (words K).List fun a => (List.range (m a)).map (F a) := by
  have length : Wide m := length.wide fun a => (short a).2
  refine .of_entries (F := fun a j => F a (min j (m a - 1))) length (fun j (hj : Wide j) => ?_) (by simp)
    fun a j lt => by simp [min_eq_left (Nat.le_sub_one_of_lt (show j < m a by simpa using lt))]
  have inside (a) : min (j a) (m a - 1) < m a := by have := short a; omega
  exact (entry ((hj.min (length.sub (.const 1))).small fun a => (inside a).trans_le (short a).2) inside).wide fun a => fits a _ (inside a)

end RamLinearTime.OnAdditionRAM
