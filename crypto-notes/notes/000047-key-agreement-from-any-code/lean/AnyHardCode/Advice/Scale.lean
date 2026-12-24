import Shared.Complexity.PolyTime.Tactic

/-! # Quasi-polynomial time as polynomial time

All sizes in the proof of Theorem 11.2 have the form `2 ^ ω ^ k`, where `ω` is logarithmic in the number of points. The machines
are told `ω` by a string of length `2 ^ ω ^ 40`, so that for them these sizes are polynomial. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity

/-- A number of bits that is enough to name two points of `V`. -/
@[ext] structure Scale (V : Type) [Fintype V] where
  ω : ℕ
  large : 64 ≤ ω
  points : Fintype.card V ^ 2 ≤ 2 ^ ω

namespace Scale

section
variable {V : Type} [Fintype V] (s : Scale V) {j k l : ℕ}

/-- The quasi-polynomial bounds. -/
def bound (k : ℕ) : ℕ := 2 ^ s.ω ^ k

instance : Coded (Scale V) :=
  ⟨fun s => enc (s.ω, s.bound 40), fun _ _ same => Scale.ext (congrArg Prod.fst (enc_injective same))⟩

theorem ω_pos : 0 < s.ω := lt_of_lt_of_le (by norm_num) s.large

theorem bound_pos : 0 < s.bound k := Nat.two_pow_pos _

@[simp] theorem bound_one : s.bound 1 = 2 ^ s.ω := by rw [bound, pow_one]

@[simp] theorem log_bound : Nat.log 2 (s.bound k) = s.ω ^ k := Nat.log_pow one_lt_two _

@[gcongr] theorem bound_mono (le : j ≤ k) : s.bound j ≤ s.bound k :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right s.ω_pos le)

theorem bound_pow : s.bound j ^ s.ω ^ k = s.bound (j + k) := by rw [bound, bound, ← pow_mul, pow_add]

theorem bound_mul_le (hj : j < l) (hk : k < l) : s.bound j * s.bound k ≤ s.bound l := calc
  _ ≤ s.bound (l - 1) ^ 2 := by rw [sq]; gcongr <;> omega
  _ ≤ s.bound (l - 1) ^ s.ω ^ 1 := Nat.pow_le_pow_right s.bound_pos (by linarith [s.large])
  _ = s.bound l := by rw [bound_pow, Nat.sub_add_cancel (by omega)]

theorem card_le : Fintype.card V ≤ 2 ^ s.ω := (Nat.le_self_pow two_ne_zero _).trans s.points

end

variable {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Fintype (V a)] {s : ∀ a, Scale (V a)}

@[ptime] theorem ptime_ω (hs : PTime e s) : PTime e fun a => (s a).ω := PTree.fst hs

/-- Whatever lies under one of the first forty bounds is polynomial. -/
theorem pbound (hs : PTime e s) (k : ℕ) {n : α → ℕ} (le : ∀ a, n a ≤ (s a).bound k) (small : k ≤ 40 := by norm_num) :
    PBound e n :=
  (PTime.pbound (n := fun a => (s a).bound 40) (PTree.snd hs)).of_le fun a => (le a).trans ((s a).bound_mono small)

theorem ptime_bound (hs : PTime e s) (k : ℕ) (small : k ≤ 40 := by norm_num) : PTime e fun a => (s a).bound k :=
  (PTime.const 2).powNat ((ptime_ω hs).powConst k) (pbound hs k (fun _ => le_rfl) small)

end Scale

end AnyHardCode.Advice
