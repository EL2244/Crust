import ConstantDepthEncryption.Background.Distinguishers
import ConstantDepthEncryption.Statements
import Shared.Algebra.Primes.Lucas
import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Logb

/-!
# Counting modulo a power of a prime (Section 5)

By Lucas's theorem, `p ^ r` divides `n` if and only if `p` divides the binomial coefficients `choose n (p ^ i)` for `i < r`. These
count the sets of `p ^ i` ones. So three layers of AC⁰[p] can stand in for a gate that counts modulo `p ^ r`.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography Filter Finset Real

variable {ι κ : Type} [Fintype ι] [Fintype κ] {p r N s d : ℕ} [Fact p.Prime]

theorem pow_dvd_iff_dvd_choose (n : ℕ) : p ^ r ∣ n ↔ ∀ i < r, p ∣ n.choose (p ^ i) := by
  simp only [fun i => (Choose.choose_pow_modEq_div (n := n) (p := p) i).dvd_iff dvd_rfl]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.forall_lt_succ_right, ← ih, pow_succ]
    exact ⟨fun h => ⟨(Dvd.intro _ rfl).trans h, (Nat.dvd_div_iff_mul_dvd ((Dvd.intro _ rfl).trans h)).2 h⟩,
      fun h => (Nat.dvd_div_iff_mul_dvd h.1).1 h.2⟩

/-- An AND for each set of `j` literals, and one gate that counts those that are satisfied. -/
theorem inSizeDepth_dvd_choose (j : ℕ) (sign : κ → Bool) :
    InSizeDepth (.andOrMod p) (fun y => decide (p ∣ (#{k | y k = sign k}).choose j)) (Fintype.card κ ^ j + 1) 2 := by
  classical
  let Sets := {S : Finset κ // #S = j}
  have each (S : Sets) : InSizeDepth (.andOrMod p) (fun y : κ → Bool => decide (∀ k ∈ S.1, y k = sign k)) 1 1 :=
    (((inSizeDepth_forall (fun k : S.1 => sign k) false).mono_gates fun _ => GateSet.andOr.andOrMod).rename Subtype.val).congr
      fun y => by simp
  refine (((inSizeDepth_dvd p (fun _ : Sets => true) false).comp (.pi (F := fun _ _ => _) each)).congr fun y => ?_).mono ?_ le_rfl
  · rw [Bool.false_xor, ← card_powersetCard]
    refine congrArg (fun n => decide (p ∣ n)) (card_bij (fun (S : Sets) _ => S.1) (fun S mem => ?_) (fun _ _ _ _ => Subtype.ext)
      fun S mem => ?_).symm
    · exact mem_powersetCard.2 ⟨fun k hk => by simpa using of_decide_eq_true (mem_filter.1 mem).2 k hk, S.2⟩
    · obtain ⟨sub, size⟩ := mem_powersetCard.1 mem
      exact ⟨⟨S, size⟩, mem_filter.2 ⟨mem_univ _, decide_eq_true fun k hk => (mem_filter.1 (sub hk)).2⟩, rfl⟩
  · rw [mul_one, Fintype.card_finset_len]
    exact Nat.add_le_add_right (Nat.choose_le_pow _ _) 1

variable (p r N) in
/-- The number of gates of AC⁰[p] that count `N` literals modulo `p ^ r`. -/
def powerCost : ℕ := r * ((N + 1) ^ p ^ r + 1) + 1

theorem inSizeDepth_pow_dvd (few : Fintype.card κ ≤ N) (sign : κ → Bool) (negated : Bool) :
    InSizeDepth (.andOrMod p) (fun y => negated ^^ decide (p ^ r ∣ #{k | y k = sign k})) (powerCost p r N) 3 := by
  have digit (i : Fin r) := (inSizeDepth_dvd_choose (p := p) (p ^ i.val) sign).mono (s' := (N + 1) ^ p ^ r + 1) (by
    have := (Fact.out : p.Prime).pos
    gcongr <;> omega) le_rfl
  have all : InSizeDepth (.andOrMod p) _ 1 1 :=
    (inSizeDepth_forall (fun _ : Fin r => true) negated).mono_gates fun _ => GateSet.andOr.andOrMod
  refine ((all.comp (.pi (F := fun _ _ => _) digit)).congr fun y => ?_).mono (by simp [powerCost]) le_rfl
  simp only [pow_dvd_iff_dvd_choose, decide_eq_true_eq, Fin.forall_iff]

/-- A gate may read a literal many times, but only the number of times modulo `p ^ r` matters. -/
theorem power_gate_inSizeDepth {g : Gate} (kind : GateSet.andOrMod (p ^ r) g) (arg : Fin g.arity → ι)
    (few : Fintype.card ι * 2 * p ^ r ≤ N) :
    InSizeDepth (.andOrMod p) (fun y => g.fn fun a => y (arg a)) (powerCost p r N) 3 := by
  classical
  rcases GateSet.andOrMod_iff.1 kind with plain | ⟨sign, negated, counts⟩
  · exact ((InSizeDepth.gate plain.andOrMod).rename arg).mono (Nat.le_add_left ..) (by omega)
  let times (l : ι × Bool) : ℕ := ∑ a, if (arg a, sign a) = l then 1 else 0
  have short : Fintype.card (Σ l, Fin (times l % p ^ r)) ≤ N := by
    rw [Fintype.card_sigma]
    refine (sum_le_sum (g := fun _ => p ^ r) fun l _ => ?_).trans (by simpa using few)
    exact (Fintype.card_fin _).trans_le (Nat.mod_lt _ (Nat.pow_pos (Fact.out : p.Prime).pos)).le
  refine ((inSizeDepth_pow_dvd (r := r) short (·.1.2) negated).rename (·.1.1)).congr fun y => ?_
  have count : #{a | y (arg a) = sign a} = ∑ l with y l.1 = l.2, times l := by
    rw [sum_comm, card_filter]
    exact sum_congr rfl fun a _ => by rw [sum_ite_eq]; simp
  have reduced : #{k : Σ l, Fin (times l % p ^ r) | y k.1.1 = k.1.2} = ∑ l with y l.1 = l.2, times l % p ^ r := by
    rw [card_filter, Fintype.sum_sigma, sum_filter]
    exact sum_congr rfl fun l _ => by by_cases h : y l.1 = l.2 <;> simp [h]
  rw [counts, count, reduced]
  refine congrArg _ (decide_eq_decide.2 ?_)
  simp only [← ZMod.natCast_eq_zero_iff, Nat.cast_sum, ZMod.natCast_mod]

/-- So security against AC⁰[p] is security against circuits that count modulo `p ^ r`, of a third of the depth. -/
theorem LookAlike.mod_pow {X : Type} [Bits X] {μ ν : Law X} {ε : ℝ} (few : (len X + 2 + s) * 2 * p ^ r ≤ N)
    (h : LookAlike (.andOrMod p) (s * powerCost p r N) (d * 3) ε μ ν) : LookAlike (.andOrMod (p ^ r)) s d ε μ ν := by
  rintro eve ⟨C, kinds, size, depth, computes⟩
  refine h eve (hasCircuit_iff.2 ⟨_, (C.replace_gates depth fun j => power_gate_inSizeDepth (N := N) (kinds j) (C.arg j) ?_).mono
    (Nat.mul_le_mul_right _ size) le_rfl, computes⟩)
  rw [Source.card, card_idx]
  exact le_trans (by gcongr) few

/-- A larger exponent in Eve's size makes room for any polynomial overhead. -/
private theorem room_for_polynomial {f : ℕ → ℕ} (polynomial : Shared.PolyBounded f) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, f (n + ⌊(2 : ℝ) ^ (logb 2 n ^ A)⌋₊) ≤ ⌊(2 : ℝ) ^ (logb 2 n ^ (A + 2))⌋₊ := by
  obtain ⟨c, bound⟩ := Shared.polyBounded_iff_eventually.1 polynomial
  obtain ⟨n₀, bound⟩ := eventually_atTop.1 bound
  have large : ∀ᶠ n : ℕ in atTop, 2 * c + 1 ≤ logb 2 n := by growth
  filter_upwards [large, eventually_ge_atTop n₀, eventually_gt_atTop 0] with n large late pos
  refine (bound _ (late.trans (Nat.le_add_right ..))).trans (Nat.le_floor ?_)
  have n_eq := two_rpow_logb (Nat.cast_pos.2 pos : (0 : ℝ) < n)
  generalize logb 2 n = L at large n_eq
  have one : 1 ≤ L := le_trans (by linarith [c.cast_nonneg (α := ℝ)]) large
  have below {a : ℕ} (le : a ≤ A + 1) : (2 : ℝ) ^ (L ^ a) ≤ 2 ^ (L ^ (A + 1)) :=
    rpow_le_rpow_of_exponent_le one_le_two (pow_le_pow_right₀ one le)
  have power := one_le_pow₀ (n := A + 1) one
  push_cast
  calc _ ≤ ((2 : ℝ) ^ (L ^ (A + 1)) + 2 ^ (L ^ (A + 1))) ^ c := by
        gcongr
        exacts [by simpa [n_eq] using below (a := 1) (by omega), (Nat.floor_le (by positivity)).trans (below (by omega))]
    _ = 2 ^ ((L ^ (A + 1) + 1) * c) := by rw [rpow_mul two_pos.le, rpow_natCast, rpow_add two_pos, rpow_one, mul_two]
    _ ≤ _ := rpow_le_rpow_of_exponent_le one_le_two (by
        rw [pow_succ L (A + 1)]
        nlinarith [c.cast_nonneg (α := ℝ)])

/-- **A family with the properties of Theorem 1.1 resists gates that count modulo a power of a prime.** -/
theorem prime_powers : Statements.PrimePowers := by
  intro pk sk ct E properties q d A power
  obtain ⟨p, r, prime, -, rfl⟩ := (isPrimePow_nat_iff q).1 power
  have := Fact.mk prime
  let literals (x : ℕ) := (3 * x + 4) * 2 * p ^ r
  filter_upwards [properties.secure p (d * 3) (A + 2) prime,
    room_for_polynomial (f := fun x => x * powerCost p r (literals x)) (by unfold powerCost; fun_prop) A] with n secure room
  have short := (properties.shallow n).short
  exact .mod_pow (N := literals (n + _)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by rw [len_prod]; omega)))
    (secure.mono (le_trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..)) room) le_rfl le_rfl)

end ConstantDepthEncryption
