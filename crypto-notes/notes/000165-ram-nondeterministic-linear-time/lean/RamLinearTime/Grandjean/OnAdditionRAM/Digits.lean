import RamLinearTime.Grandjean.OnAdditionRAM.Terms
import RamLinearTime.Grandjean.OnAdditionRAM.Tables

/-! # Arithmetic on digits

The tables are interleaved in the guessed cells. The machine can check them, and once they are correct it can do arithmetic on digits in
constant time. -/

namespace RamLinearTime.OnAdditionRAM

def tables (guess : ℕ → ℕ) : Tables := fun r j => guess (11 * j + r.ctorIdx)

/-- Any tables can be guessed. -/
theorem exists_guess {T : Tables} {N : ℕ} (small : ∀ r j, T r j ≤ N) (finite : ∀ r j, N < j → T r j = 0) :
    ∃ guess : ℕ → ℕ, tables guess = T ∧ (∀ j, guess j ≤ N) ∧ ∀ j, 11 * (N + 1) ≤ j → guess j = 0 := by
  refine ⟨fun j => T ([.header, .power, .low, .high, .row, .sub, .mul, .div, .and, .witness].getD (j % 11) .slack) (j / 11),
    funext fun r => funext fun j => ?_, fun _ => small .., fun j le => finite _ _ (by omega)⟩
  have lt : r.ctorIdx < 11 := by cases r <;> decide
  rw [tables, show (11 * j + r.ctorIdx) % 11 = r.ctorIdx by omega, show (11 * j + r.ctorIdx) / 11 = j by omega]
  cases r <;> rfl

section
variable {α : Type} {S : α → Scene} {f g : α → ℕ}

theorem Additive.table (r : Table) (hf : Additive S f) : Additive S fun a => tables (S a).guess r (f a) :=
  ((hf.times 11).add (.const _)).guess

theorem Additive.bits : Additive S fun a => (tables (S a).guess).bits := .times 4 (.table _ (.const 0))

theorem Additive.base : Additive S fun a => (tables (S a).guess).base := .table _ .bits

theorem Additive.pair (r : Table) (hf : Additive S f) (hg : Additive S g) :
    Additive S fun a => (tables (S a).guess).pair r (f a) (g a) := .table r ((hf.table _).add hg)

attribute [local const_time_rule] Additive.table Additive.bits Additive.base Additive.pair in
/-- The laws of the tables use nothing that the machine lacks. -/
theorem checked_laws (K : ℕ) : Checked S fun a => (tables (S a).guess).Laws (K * (S a).x.length) (S a).index := by
  unfold Tables.Laws Tables.Recurrences
  const_time

end

/-- A scene with correct tables of `K n` entries. -/
structure Tabulated (K : ℕ) extends Scene where
  correct : (tables guess).Correct (K * x.length)
  index_lt : index < K * x.length

variable {K : ℕ}

namespace Tabulated

variable (a : Tabulated K)

abbrev size : ℕ := K * a.x.length
abbrev bits : ℕ := (tables a.guess).bits
abbrev base : ℕ := (tables a.guess).base

theorem base_eq : a.base = 2 ^ a.bits := a.correct.power _ le_rfl
theorem one_lt_base : 1 < a.base := a.base_eq ▸ Nat.one_lt_two_pow a.correct.bits_pos.ne'
theorem base_pos : 0 < a.base := Nat.zero_lt_of_lt a.one_lt_base
theorem two_base_le : 2 * a.base ≤ a.size := (Nat.mul_le_mul_right _ a.one_lt_base).trans a.correct.square_le

end Tabulated

/-- With correct tables, the machine has the number in a register after a constant number of steps. -/
abbrev Direct (f : Tabulated K → ℕ) : Prop := Additive Tabulated.toScene f

/-- With correct tables, the machine decides `p` in a constant number of steps. -/
abbrev Known (p : Tabulated K → Prop) : Prop := Checked Tabulated.toScene p

structure Digit (d : Tabulated K → ℕ) : Prop where
  small : Direct d
  lt : ∀ a, d a < a.base

variable {f d e : Tabulated K → ℕ}

theorem Additive.low (h : Direct f) (le : ∀ a, f a ≤ a.size) : Digit fun a => f a % a.base :=
  ⟨(h.table .low).congr fun a => (a.correct.split _ (le a)).1.symm, fun a => Nat.mod_lt _ a.base_pos⟩

theorem Additive.high (h : Direct f) (le : ∀ a, f a ≤ a.size) : Direct fun a => f a / a.base :=
  (h.table .high).congr fun a => (a.correct.split _ (le a)).2.symm

theorem Additive.row (h : Direct f) (lt : ∀ a, a.base * f a < a.size) : Direct fun a => a.base * f a :=
  (h.table .row).congr fun a => (a.correct.row _ (lt a)).symm

theorem Additive.power (h : Direct f) (le : ∀ a, f a ≤ a.bits) : Direct fun a => 2 ^ f a :=
  (h.table .power).congr fun a => (a.correct.power _ (le a)).symm

namespace Digit

theorem zero : Digit fun _ : Tabulated K => 0 := ⟨.const 0, Tabulated.base_pos⟩

theorem one : Digit fun _ : Tabulated K => 1 := ⟨.const 1, Tabulated.one_lt_base⟩

theorem largest : Digit fun a : Tabulated K => a.base - 1 :=
  ⟨(Additive.table .header (.const 1)).congr fun a => Nat.sub_eq_of_eq_add a.correct.largest.symm, fun a => Nat.sub_one_lt a.base_pos.ne'⟩

variable (hd : Digit d) (he : Digit e)
include hd he

theorem arithmetic (a : Tabulated K) : (tables a.guess).Arithmetic (d a) (e a) := a.correct.arithmetic _ (hd.lt a) _ (he.lt a)

theorem sub : Digit fun a => d a - e a :=
  ⟨(hd.small.pair .sub he.small).congr fun a => (hd.arithmetic he a).sub.symm, fun a => (Nat.sub_le ..).trans_lt (hd.lt a)⟩

theorem div : Digit fun a => d a / e a :=
  ⟨(hd.small.pair .div he.small).congr fun a => (hd.arithmetic he a).div.symm, fun a => (Nat.div_le_self ..).trans_lt (hd.lt a)⟩

theorem and : Digit fun a => d a &&& e a :=
  ⟨(hd.small.pair .and he.small).congr fun a => (hd.arithmetic he a).and.symm, fun a => Nat.and_le_left.trans_lt (hd.lt a)⟩

theorem mul : Direct fun a => d a * e a := (hd.small.pair .mul he.small).congr fun a => (hd.arithmetic he a).mul.symm

theorem le : Known fun a => d a ≤ e a := ((hd.sub he).small.eq (.const 0)).congr fun _ => Nat.sub_eq_zero_iff_le.symm

theorem ite {p : Tabulated K → Prop} [∀ a, Decidable (p a)] (hp : Known p) : Digit fun a => if p a then d a else e a :=
  ⟨hp.ite hd.small he.small, fun a => by split; exacts [hd.lt a, he.lt a]⟩

end Digit

end RamLinearTime.OnAdditionRAM
