import LatticeGap.Sampling.Basic
import Shared.Algebra.Fields.Squares
/-!
# Lehmann's primality test

To test `N = 2h + 1`, raise random residues to the power `h`. Modulo a prime, each nonzero residue gives `1` or `-1`,
and half of them give `-1`. Modulo a composite number, either none gives `-1`, or at most half give `1` or `-1`.
-/
noncomputable section
namespace LatticeGap
open Complexity Cryptography

namespace Lehmann

variable {h : ℕ}

/-- The power `x ^ h` is `1` or `-1`. -/
abbrev GivesSign (x : ZMod (2 * h + 1)) : Prop := x ^ h = 1 ∨ x ^ h = -1

/-- The test on the residues `x i`. -/
abbrev Accepts {t : ℕ} (x : Fin t → ZMod (2 * h + 1)) : Prop :=
  0 < h ∧ (∀ i, x i = 0 ∨ GivesSign (x i)) ∧ ∃ i, x i ^ h = -1

private theorem pr_mul_unit {u : ZMod (2 * h + 1)} (hu : IsUnit u) (E : ZMod (2 * h + 1) → Prop) :
    ((unif (ZMod (2 * h + 1))).pr fun x => E (u * x)) = (unif _).pr E :=
  pr_unif_comp (law_bijective (Finite.injective_iff_bijective.1 fun _ _ => hu.mul_left_cancel)) E

private theorem pr_zero_le (pos : 0 < h) : (unif (ZMod (2 * h + 1))).pr (· = 0) ≤ 1 / 3 := by
  rw [pr_unif_eq, ZMod.card]
  exact one_div_le_one_div_of_le three_pos (by exact_mod_cast (by omega : 3 ≤ 2 * h + 1))

private theorem pr_forall_le {E : ZMod (2 * h + 1) → Prop} (le : (unif _).pr E ≤ 5 / 6) (t : ℕ) :
    ((unif (Fin t → ZMod (2 * h + 1))).pr fun x => ∀ i, E (x i)) ≤ (5 / 6) ^ t := by
  rw [pr_unif_forall, Fintype.card_fin]
  exact pow_le_pow_left₀ (Law.pr_nonneg _ _) le t

/-- A prime is rarely rejected. -/
theorem pr_rejects_le (prime : (2 * h + 1).Prime) (t : ℕ) :
    ((unif (Fin t → ZMod (2 * h + 1))).pr fun x => ¬ Accepts x) ≤ (5 / 6) ^ t := by
  have := Fact.mk prime
  have pos : 0 < h := by linarith [prime.two_le]
  have odd : ringChar (ZMod (2 * h + 1)) ≠ 2 := by rw [ringChar.eq (ZMod (2 * h + 1)) (2 * h + 1)]; omega
  have half : Fintype.card (ZMod (2 * h + 1)) / 2 = h := by rw [ZMod.card]; omega
  have fermat (x : ZMod (2 * h + 1)) : x = 0 ∨ GivesSign x :=
    or_iff_not_imp_left.2 fun ne => by simpa only [half] using FiniteField.pow_dichotomy odd ne
  obtain ⟨u, nonsquare⟩ := FiniteField.exists_nonsquare odd
  have ne : u ≠ 0 := fun zero => nonsquare ⟨0, by simp [zero]⟩
  rw [FiniteField.isSquare_iff odd ne, half] at nonsquare
  have balanced := pr_mul_unit (isUnit_iff_ne_zero.2 ne) (· ^ h = 1)
  simp only [mul_pow, ((fermat u).resolve_left ne).resolve_left nonsquare, neg_one_mul, neg_eq_iff_eq_neg] at balanced
  have others := (unif (ZMod (2 * h + 1))).pr_le_add (E := fun x => ¬ x ^ h = -1) (F := (· = 0)) (G := (· ^ h = 1))
    fun x hx => (fermat x).imp_right (·.resolve_right hx)
  have complement := (unif (ZMod (2 * h + 1))).pr_not (· ^ h = -1)
  exact (Law.pr_mono _ fun x rejects i eq => rejects ⟨pos, fun _ => fermat _, i, eq⟩).trans
    (pr_forall_le (E := fun x => ¬ x ^ h = -1) (by linarith [pr_zero_le pos]) t)

/-- Modulo a composite number, if some residue gives `-1`, then some unit gives neither sign. -/
theorem exists_witness (pos : 0 < h) (composite : ¬ (2 * h + 1).Prime) {x : ZMod (2 * h + 1)} (hx : x ^ h = -1) :
    ∃ u : ZMod (2 * h + 1), IsUnit u ∧ ¬ GivesSign u := by
  obtain ⟨p, prime, m, split⟩ := Nat.exists_prime_and_dvd (by omega : 2 * h + 1 ≠ 1)
  have large : 2 ≤ m := by
    rcases m with _ | _ | m
    exacts [by omega, absurd (by rwa [split, zero_add, mul_one]) composite, by omega]
  have nonzero {k : ℕ} (low : 2 ≤ k) (high : 2 * k ≤ p * m) : (k : ZMod (2 * h + 1)) ≠ 0 := fun zero => by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 zero)
    omega
  have hp := nonzero prime.two_le (by rw [mul_comm]; exact Nat.mul_le_mul_left p large)
  have hm := nonzero large (Nat.mul_le_mul_right m prime.two_le)
  have modulus : (2 * h + 1 : ZMod (2 * h + 1)) = 0 := by exact_mod_cast ZMod.natCast_self (2 * h + 1)
  have product : (p * m : ZMod (2 * h + 1)) = 0 := by rw [← Nat.cast_mul, ← split, ZMod.natCast_self]
  by_cases repeated : p ∣ m
  · -- Here `m² = 0`, and `1 + m` is a witness.
    have square : (m * m : ZMod (2 * h + 1)) = 0 := by
      obtain ⟨k, hk⟩ := repeated
      have cast : (m : ZMod (2 * h + 1)) = p * k := by rw [hk, Nat.cast_mul]
      linear_combination (k : ZMod (2 * h + 1)) * product + (m : ZMod (2 * h + 1)) * cast
    generalize (m : ZMod (2 * h + 1)) = d at square hm
    have power (k : ℕ) : (1 + d) ^ k = 1 + k * d := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, Nat.cast_succ]; linear_combination (k : ZMod (2 * h + 1)) * square
    refine ⟨1 + d, isUnit_iff_exists_inv.2 ⟨1 - d, by linear_combination -square⟩, fun sign => hm ?_⟩
    have one : ((1 + d) ^ h) ^ 2 = 1 := by rcases sign with eq | eq <;> simp [eq]
    rw [← pow_mul, power] at one
    push_cast at one
    linear_combination d * modulus - one
  · -- Here the residue that is `x` modulo `m` and `1` modulo `p` is a witness.
    obtain ⟨a, b, bezout⟩ : IsCoprime (p : ZMod (2 * h + 1)) m := by
      simpa using (Nat.isCoprime_iff_coprime.2 (prime.coprime_iff_not_dvd.2 repeated)).map
        (Int.castRingHom (ZMod (2 * h + 1)))
    generalize (p : ZMod (2 * h + 1)) = c at bezout product hp
    generalize (m : ZMod (2 * h + 1)) = d at bezout product hm
    have idempotent : a * c * (a * c) = a * c := by linear_combination a * c * bezout - a * b * product
    have power (k : ℕ) : (1 + a * c * (x - 1)) ^ k = 1 + a * c * (x ^ k - 1) := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, pow_succ]; linear_combination (x ^ k - 1) * (x - 1) * idempotent
    have halve {y : ZMod (2 * h + 1)} (eq : 2 * y = 0) : y = 0 := by
      linear_combination y * modulus - (h : ZMod (2 * h + 1)) * eq
    refine ⟨1 + a * c * (x - 1), (isUnit_pow_iff pos.ne').1 (isUnit_iff_exists_inv.2 ⟨1 - 2 * a * c, ?_⟩), ?_⟩
    · rw [power, hx]
      linear_combination 4 * idempotent
    · rw [GivesSign, power, hx]
      rintro (eq | eq)
      · exact hp (halve (by linear_combination 2 * b * product - 2 * c * bezout - c * eq))
      · exact hm (halve (by linear_combination d * eq + 2 * a * product))

/-- A composite number is rarely accepted. -/
theorem pr_accepts_le (composite : ¬ (2 * h + 1).Prime) (t : ℕ) :
    (unif (Fin t → ZMod (2 * h + 1))).pr Accepts ≤ (5 / 6) ^ t := by
  by_cases possible : ∃ x : Fin t → ZMod (2 * h + 1), Accepts x
  swap
  · rw [Law.pr_eq_zero _ (not_exists.1 possible)]
    positivity
  obtain ⟨_, pos, -, _, minus⟩ := possible
  obtain ⟨u, unit, witness⟩ := exists_witness pos composite minus
  have disjoint (x : ZMod (2 * h + 1)) (sign : GivesSign x) : ¬ GivesSign (u * x) := by
    rcases sign with eq | eq
    · rwa [GivesSign, mul_pow, eq, mul_one]
    · rwa [GivesSign, mul_pow, eq, mul_neg_one, neg_inj, neg_eq_iff_eq_neg, or_comm]
  have total := ((unif _).pr_or_of_disjoint disjoint).ge.trans (Law.pr_le_one _ _)
  rw [pr_mul_unit unit GivesSign] at total
  exact (Law.pr_mono _ fun _ accepts => accepts.2.1).trans (pr_forall_le (E := fun x => x = 0 ∨ GivesSign x)
    ((Law.pr_or_le _ _ _).trans (by linarith [pr_zero_le pos])) t)

theorem close_accepts (h κ : ℕ) : Close (1 / 2 ^ κ)
    (law fun x : Fin (4 * κ) → ZMod (2 * h + 1) => decide (Accepts x)) (.pure (decide (2 * h + 1).Prime)) := by
  have small : (5 / 6 : ℝ) ^ (4 * κ) ≤ 1 / 2 ^ κ := by
    rw [pow_mul, ← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) κ
  rw [← law_const (Ω := Fin (4 * κ) → ZMod (2 * h + 1))]
  refine (close_map_map _ _ _).mono (le_trans ?_ small)
  by_cases prime : (2 * h + 1).Prime
  · simpa only [prime, decide_true, ne_eq, decide_eq_true_eq] using pr_rejects_le prime _
  · simpa only [prime, decide_false, ne_eq, decide_eq_false_iff_not, not_not] using pr_accepts_le prime _

end Lehmann

/-- Primality can be decided in probabilistic polynomial time, with any chosen error. -/
theorem papprox_prime {α : Type} {e : α → Tree} {N : α → ℕ} (hN : BTime e N) :
    PApprox e fun a => Law.pure (decide (N a).Prime) := by
  have odd {h : α → ℕ} (hh : BTime e h) : PApprox e fun a => Law.pure (decide (2 * h a + 1).Prime) := by
    have draw := (papprox_unif_zmod (e := ext e fun _ => ℕ) (q := fun p => 2 * h p.1 + 1) (by polytime)).iid
      (ι := fun p => Fin (4 * p.2)) (by polytime)
    refine papprox_of_limit (fun a κ => law fun x : Fin (4 * κ) → ZMod (2 * h a + 1) => decide (Lehmann.Accepts x)) 1
      ((draw.map (f := fun _ x => decide (Lehmann.Accepts fun i => (x i).val)) (by polytime)).congr fun p => ?_)
      fun a κ => by simpa only [Nat.cast_one] using Lehmann.close_accepts (h a) κ
    rw [Law.iid, Law.pi_map, ← unif_pi]
    rfl
  refine ((odd (h := fun a => N a / 2) (by polytime)).map
    (f := fun a answer => decide (N a = 2 ∨ N a % 2 = 1 ∧ answer = true)) (by polytime)).congr fun a => ?_
  refine congrArg Law.pure (decide_eq_decide.2 ?_)
  rw [decide_eq_true_eq]
  constructor
  · exact fun prime => prime.eq_two_or_odd.imp_right fun odd => ⟨odd, by rwa [show 2 * (N a / 2) + 1 = N a by omega]⟩
  · rintro (two | ⟨odd, prime⟩)
    · exact two ▸ Nat.prime_two
    · rwa [show 2 * (N a / 2) + 1 = N a by omega] at prime

end LatticeGap
