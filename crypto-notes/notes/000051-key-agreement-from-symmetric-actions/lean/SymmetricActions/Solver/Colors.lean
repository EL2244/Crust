import SymmetricActions.Outline
import SymmetricActions.Solver.Rounding
import Shared.Complexity.Bits.Binary
import Shared.Cryptography.OneWay.Losses
import Shared.Probability.Basic
import Shared.Probability.Concentration.Hoeffding

/-! # From tests to colors (Lemma 11.2)

The color of a tuple records, for each test, roughly how often the test accepts when the tuple is painted and the object is
shuffled. The solver estimates these numbers for both objects. If it rounds on a suitably shifted grid, then every solution
preserves the colors exactly, and a partial map that preserves them looks true. -/

noncomputable section
namespace SymmetricActions.Solver
open Equiv Finset Complexity Cryptography

variable {Q : QuantumModel} {A : Action}

/-- Relabeling the object together with the paint changes nothing. -/
theorem acceptance_smul {n k : ℕ} (test : Test A n k) (x y : A.Object n) (u : Fin k → Fin n) (h : Perm (Fin n)) :
    acceptance test x (h • y) (fun i => h (u i)) = acceptance test x y u := by
  rw [acceptance, acceptance, ← ex_unif_equiv (Equiv.mulRight h) fun g => (test (x, g • y, g ∘ u)).pr (· = 1)]
  exact Law.ex_congr _ fun g => by rw [← mul_smul]; rfl

/-- Tests of size `S`, and the gap `γ` that the colors must detect. -/
structure Probes (Q : QuantumModel) (A : Action) where
  (n k : ℕ)
  tests : List (Test A n k)
  (S γ : ℝ)
  one_le : 1 ≤ S
  wide : 1 / 2 ^ n ^ 3 ≤ γ
  le_one : γ ≤ 1
  computes : ∀ test ∈ tests, Q.Computes test S

namespace Probes
variable (P : Probes Q A)

theorem gap_pos : 0 < P.γ := lt_of_lt_of_le (by positivity) P.wide

/-! ## The algorithm -/

/-- A test and a tuple. -/
abbrev Item : Type := Fin P.tests.length × (Fin P.k → Fin P.n)

/-- The number of shifts of the grid, which is one more than the number of items. -/
def shifts : ℕ := P.tests.length * P.n ^ P.k + 1

/-- The number of calls for one estimate. -/
def calls : ℕ := ⌈(8 * P.shifts ^ 2 * (P.n + 1 + 4 * P.shifts) : ℕ) / P.γ ^ 2⌉₊

/-- The cell of a number, in binary. -/
def round (o : ℕ) (z : ℝ) : Str (P.n ^ 3 + 1) := bin _ (cell P.γ P.shifts o z)

variable (shuffle : Law (Perm (Fin P.n))) (o : ℕ)

/-- Paints the tuple on the second object, shuffles, and calls the test. -/
def trial (i : P.Item) (p : A.Object P.n × A.Object P.n) : Law F2 :=
  shuffle.bind fun g => P.tests.get i.1 (p.1, g • p.2, g ∘ i.2)

/-- The rounded frequency of acceptance. -/
def estimate (i : P.Item) (p : A.Object P.n × A.Object P.n) : Law (Str (P.n ^ 3 + 1)) :=
  ((P.trial shuffle i p).iid (Fin P.calls)).map fun z => P.round o ((#{j | z j = 1} : ℕ) / P.calls)

/-- Colors the tuples of both objects and compares the colors. -/
def compare (p : A.Object P.n × A.Object P.n) : Law ((Fin P.k → Fin P.n) → (Fin P.k → Fin P.n) → Bool) :=
  (Law.pi fun i : Bool × P.Item => P.estimate shuffle o i.2 (p.1, if i.1 = true then p.2 else p.1)).map
    fun c u v => decide (∀ t, c (true, t, v) = c (false, t, u))

/-! ## The colors are right -/

variable {shuffle o}

theorem shifts_pos : 0 < P.shifts := Nat.succ_pos _

theorem calls_pos : 0 < P.calls := Nat.ceil_pos.2 (by have := P.gap_pos; have := P.shifts_pos; positivity)

/-- If the true value keeps away from the grid, then its estimate falls in the same cell, by Hoeffding's inequality. -/
theorem pr_estimate_ne (fair : Close (P.γ / (4 * P.shifts)) shuffle (unif _)) (i : P.Item) (x y : A.Object P.n) {v : ℝ}
    (eq : acceptance (P.tests.get i.1) x y i.2 = v)
    (stable : ∀ z, 0 ≤ z → |z - v| < P.γ / (2 * P.shifts) → cell P.γ P.shifts o z = cell P.γ P.shifts o v) :
    (P.estimate shuffle o i (x, y)).pr (· ≠ P.round o v) ≤ 2 * (1 / 2 ^ (P.n + 1 + 4 * P.shifts)) := by
  have := P.gap_pos
  have : (0 : ℝ) < P.shifts := by exact_mod_cast P.shifts_pos
  have bias : |(P.trial shuffle i (x, y)).pr (· = 1) - v| ≤ P.γ / (4 * P.shifts) :=
    eq ▸ fair.bind_left (fun g => P.tests.get i.1 (x, g • y, g ∘ i.2)) (· = 1)
  refine le_trans (Law.pr_mono ((P.trial shuffle i (x, y)).iid (Fin P.calls)) fun z wrong => ?_)
    (((P.trial shuffle i (x, y)).hoeffding_frequency (ι := Fin P.calls) (· = 1)
      (ε := P.γ / (4 * P.shifts)) (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  · rw [Fintype.card_fin]
    refine not_lt.1 fun near => wrong (congrArg (bin _) (stable _ (by positivity) ?_))
    exact ((abs_sub_le _ _ _).trans_lt (add_lt_add_of_lt_of_le near bias)).trans_eq (by field_simp; norm_num)
  · have enough : ((P.n + 1 + 4 * P.shifts : ℕ) : ℝ) ≤ 2 * P.calls * (P.γ / (4 * P.shifts)) ^ 2 := by
      refine le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)) (sq_nonneg _))
      push_cast
      field_simp
      norm_num
    rw [Fintype.card_fin]
    exact exp_neg_le_one_div_two_pow enough

/-- **For some shift, the colors are invariant and separate what the tests separate.** -/
theorem exists_colors (fair : Close (P.γ / (4 * P.shifts)) shuffle (unif _)) (x : A.Object P.n) :
    ∃ (o : Fin P.shifts) (Color : Type) (color : (Fin P.k → Fin P.n) → Color),
      (∀ (F : Finset (Fin P.n)) (σ : Perm (Fin P.n)),
        (∀ u, (∀ i, u i ∈ F) → color (fun i => σ (u i)) = color u) → LooksTrue P.tests P.γ x (agrees σ F)) ∧
      ∀ g : Perm (Fin P.n), 1 - 1 / 2 ^ (P.n + 1) ≤ (P.compare shuffle o (x, g • x)).pr fun same =>
        ∀ h : Perm (Fin P.n), h • x = g • x → ∀ u v, same u (fun i => h (v i)) = true ↔ color v = color u := by
  let value (i : P.Item) := acceptance (P.tests.get i.1) x x i.2
  have nonneg (i) : 0 ≤ value i := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _
  have card : Fintype.card P.Item < P.shifts := by simp [shifts]
  obtain ⟨o, lt, stable⟩ := exists_shift value P.gap_pos card
  have small (i) := cell_lt P.gap_pos P.wide lt (nonneg i) (Law.ex_le_const _ fun _ => Law.pr_le_one _ _)
  refine ⟨⟨o, lt⟩, _, fun u t => P.round o (value (t, u)), fun F σ keeps test mem u v pairs => ?_, fun g => ?_⟩
  · obtain ⟨t, rfl⟩ := List.get_of_mem mem
    obtain rfl : (fun i => σ (u i)) = v := funext fun i => (mem_agrees.1 (pairs i)).2
    exact abs_sub_lt_of_cell_eq P.gap_pos (nonneg (t, _)) (nonneg (t, _))
      (bin_injOn (small (t, _)) (small (t, _)) (congrFun (keeps u fun i => (mem_agrees.1 (pairs i)).1) t).symm)
  let object (side : Bool) := if side = true then g • x else x
  let right (i : Bool × P.Item) := P.round o (acceptance (P.tests.get i.2.1) x (object i.1) i.2.2)
  let μ := Law.pi fun i : Bool × P.Item => P.estimate shuffle o i.2 (x, object i.1)
  have each (i : Bool × P.Item) : μ.pr (fun c => c i ≠ right i) ≤ 2 * (1 / 2 ^ (P.n + 1 + 4 * P.shifts)) := by
    obtain ⟨j, eq⟩ : ∃ j, acceptance (P.tests.get i.2.1) x (object i.1) i.2.2 = value j := by
      obtain ⟨_ | _, t, u⟩ := i
      · exact ⟨(t, u), rfl⟩
      · exact ⟨(t, fun i => g⁻¹ (u i)), by simpa [object, value] using acceptance_smul (P.tests.get t) x x (fun i => g⁻¹ (u i)) g⟩
    refine le_of_eq_of_le ?_ (P.pr_estimate_ne fair i.2 x _ eq fun z => stable j z (nonneg j))
    rw [← eq]
    exact Law.pr_pi_apply (fun i : Bool × P.Item => P.estimate shuffle o i.2 (x, object i.1)) i (· ≠ right i)
  have all : μ.pr (fun c => ∃ i, c i ≠ right i) ≤ 1 / 2 ^ (P.n + 1) := by
    have few : (4 * Fintype.card P.Item : ℝ) ≤ 2 ^ (4 * P.shifts) := by
      exact_mod_cast (Nat.mul_le_mul_left 4 card.le).trans Nat.lt_two_pow_self.le
    refine ((μ.pr_exists_le _).trans (sum_le_sum fun i _ => each i)).trans ?_
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul, pow_add _ _ (4 * _), Nat.cast_mul]
    field_simp
    push_cast
    linarith
  refine le_trans (by rw [μ.pr_not]; linarith) (μ.pr_mono (E := fun c => ¬∃ i, c i ≠ right i) fun c correct h solves u v => ?_)
  obtain rfl : c = right := funext fun i => not_not.1 fun ne => correct ⟨i, ne⟩
  simp only [decide_eq_true_eq, right, object, ← solves, Bool.false_eq_true, ↓reduceIte, acceptance_smul]
  exact funext_iff.symm

end Probes
end SymmetricActions.Solver
