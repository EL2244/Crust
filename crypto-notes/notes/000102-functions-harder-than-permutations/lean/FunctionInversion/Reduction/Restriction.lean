import FunctionInversion.Reduction.Found
import FunctionInversion.Reduction.ShallowSearch
import Shared.Probability.RandomSubsets
import Shared.Probability.Concentration.Chernoff

/-!
# A random restriction

Step 1 of Lemma 5.3. Choose a random set `Y` of `n` values, and fix the function everywhere except on their preimages.
What is not fixed is a smaller random function, and if we count only the queries to it, `N` and `T` have shrunk by the
same factor.

The size of the preimage is bounded by Chernoff's inequality, and the budget is `⌈L / 2⌉` because `L` may be odd.
-/

noncomputable section
namespace FunctionInversion
open Finset Cryptography

/-! ## Fixing a function outside the preimage of `Y` -/

section
variable {X V : Type} [DecidableEq V] (Y : Finset V) (f₀ : X → V)

/-- The function that equals `f` on the preimage of `Y` under `f₀`, and `f₀` elsewhere. -/
def refill (f : {x // f₀ x ∈ Y} → Y) : X → V := fun x => if h : f₀ x ∈ Y then f ⟨x, h⟩ else f₀ x

theorem refill_mem (f : {x // f₀ x ∈ Y} → Y) (x : X) : refill Y f₀ f x ∈ Y ↔ f₀ x ∈ Y := by
  by_cases h : f₀ x ∈ Y <;> simp [refill, h]

/-- Given the preimage of `Y` and the values outside it, a uniform function is a uniform function into `Y`. -/
theorem ex_refill [Finite X] [Finite V] [Nonempty V] [Nonempty Y] (φ : (X → V) → ℝ) :
    𝐄 f₀ : X → V, 𝐄 f : {x // f₀ x ∈ Y} → Y, φ (refill Y f₀ f) = 𝐄 f : X → V, φ f := by
  have exchange := ex_involution
    (fun w : (X → V) × (X → Y) => (refill Y w.1 fun x => w.2 x, fun x => if h : w.1 x ∈ Y then ⟨w.1 x, h⟩ else w.2 x))
    (fun w => by ext x <;> by_cases h : w.1 x ∈ Y <;> simp [refill, h])
    fun w => φ w.1
  simp only [ex_unif_pair, Law.ex_const] at exchange
  refine (Law.ex_congr _ fun f₀ => ?_).trans exchange
  rw [unif_fun, unif_fun, Law.iid, ← Law.pi_map_comp (fun _ : X => unif Y) Subtype.val_injective, Law.ex_map]

/-- Run a search on the restricted function. Queries outside the preimage of `Y` are answered by `f₀` for free, and the
search gives up when it has used its budget of other queries. -/
def confine : QueryAlg X V X → ℕ → QueryAlg {x // f₀ x ∈ Y} Y (Option {x // f₀ x ∈ Y})
  | .ret x, _ => .ret (if h : f₀ x ∈ Y then some ⟨x, h⟩ else none)
  | .ask x next, budget =>
    if h : f₀ x ∈ Y then
      if budget = 0 then .ret none else .ask ⟨x, h⟩ fun v => confine (next v) (budget - 1)
    else confine (next (f₀ x)) budget

theorem atMost_confine (A : QueryAlg X V X) (budget : ℕ) : (confine Y f₀ A budget).AtMost budget := by
  induction A generalizing budget with
  | ret x => simp [confine]
  | ask x next ih => by_cases h : f₀ x ∈ Y <;> cases budget <;> simp [confine, h, ih]

theorem run_confine {A : QueryAlg X V X} {budget : ℕ} {f : {x // f₀ x ∈ Y} → Y} {x : {x // f₀ x ∈ Y}}
    (output : A.run (refill Y f₀ f) = x) (cheap : (A.asked (refill Y f₀ f)).countP (f₀ · ∈ Y) ≤ budget) :
    (confine Y f₀ A budget).run f = some x := by
  induction A generalizing budget with
  | ret z => simp [confine, show z = x from output, x.2]
  | ask z next ih =>
    rw [QueryAlg.asked_ask] at cheap
    by_cases h : f₀ z ∈ Y
    · rw [List.countP_cons_of_pos (by simpa using h)] at cheap
      rw [confine, dite_eq_left h, ite_eq_right (by omega), QueryAlg.run_ask, ← ih _ (budget := budget - 1) output (by omega)]
      simp only [refill, dite_eq_left h]
    · rw [List.countP_cons_of_neg (by simpa using h)] at cheap
      rw [confine, dite_eq_right h, ← ih _ output cheap]
      simp only [refill, dite_eq_right h]

/-! ## Few queries have their values in a random set -/

/-- A uniform set `Y` has density `p`. Given that it contains `y`, it contains on average at most a fraction `p` of the
values in a list that differ from `y`. So by Markov's inequality, it contains few values of the list at least half the
time. -/
theorem pr_few_values_mem [Fintype V] {n budget : ℕ} (h : (univ.powersetCard n : Finset (Finset V)).Nonempty) {y : V}
    {l : List V} (once : l.countP (· = y) ≤ 1) (pos : (0 : ℝ) < budget)
    (short : 2 * l.length * (n / Fintype.card V : ℝ) ≤ budget) :
    (n / Fintype.card V : ℝ) / 2 ≤ Pr[Y ∼ unifOn _ h | y ∈ Y ∧ l.countP (· ∈ Y) ≤ budget] := by
  set p : ℝ := n / Fintype.card V
  let others (l : List V) (Y : Finset V) : ℕ := l.countP fun v => v ≠ y ∧ {y, v} ⊆ Y
  have pair (v : V) : Pr[Y ∼ unifOn _ h | v ≠ y ∧ {y, v} ⊆ Y] ≤ p ^ 2 := by
    by_cases hv : v = y
    · simpa [hv] using sq_nonneg p
    · simpa [hv, card_pair (Ne.symm hv)] using pr_powersetCard_superset_le h (subset_univ {y, v})
  have mean (l : List V) : 𝐄 Y ∼ unifOn _ h, (others l Y : ℝ) ≤ l.length * p ^ 2 := by
    induction l with
    | nil => simp [others]
    | cons v l ih =>
      simp only [others, List.countP_cons, decide_eq_true_eq, List.length_cons, Nat.cast_add, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero, Law.ex_add, ← Law.pr_eq, add_one_mul]
      exact add_le_add ih (pair v)
  have markov : Pr[Y ∼ unifOn _ h | (budget : ℝ) ≤ others l Y] ≤ p / 2 :=
    (Law.pr_ge_le _ (fun _ => Nat.cast_nonneg _) pos).trans <| (div_le_iff₀ pos).2 <| by
      linarith only [mean l, mul_le_mul_of_nonneg_left short (div_nonneg n.cast_nonneg (Nat.cast_nonneg _) : 0 ≤ p)]
  have count (l : List V) {Y : Finset V} (hy : y ∈ Y) : l.countP (· ∈ Y) ≤ l.countP (· = y) + others l Y := by
    simp only [others, insert_subset_iff, singleton_subset_iff]
    induction l <;> grind
  have split := (unifOn _ h).pr_le_add (E := (y ∈ ·)) (F := fun Y => y ∈ Y ∧ l.countP (· ∈ Y) ≤ budget)
    (G := fun Y => (budget : ℝ) ≤ others l Y) fun Y hy => by
      have := count l hy
      simp only [hy, true_and, Nat.cast_le]
      omega
  rw [pr_powersetCard_mem h (mem_univ y), card_univ] at split
  linarith only [split, markov]

end

/-! ## The points that are still found -/

namespace Inverter
variable [Parameters] {M N S T : ℕ} (A : Inverter M N S T)

/-- The points of the preimage of `Y` that are found with at most `⌈L / 2⌉` queries to that preimage. -/
def stillFound (Y : Finset (Fin N)) (f : Fin M → Fin N) : Finset (Fin M) :=
  {x ∈ A.found f | f x ∈ Y ∧ ((A.search (A.advice f) (f x)).asked f).countP (f · ∈ Y) ≤ (L + 1) / 2}

theorem card_stillFound_le (Y : Finset (Fin N)) (f : Fin M → Fin N) : #(A.stillFound Y f) ≤ #Y :=
  (card_le_card fun x hx => mem_image.2 ⟨f x, (mem_filter.1 hx).2.1, (mem_filter.1 (mem_filter.1 hx).1).2⟩).trans
    (card_image_le (f := A.output f))

variable [NeZero N]

/-- Some set of `n` values keeps at least half of its share of the found points. -/
theorem exists_values {n : ℕ} (stops : A.StopsAtPreimage) (le : n ≤ N) (small : 4 * T * n ≤ L * N)
    (finds : 8 * η * N ≤ 𝐄 f : Fin M → Fin N, (#(A.found f) : ℝ)) :
    ∃ Y : Finset (Fin N), #Y = n ∧ 4 * η * n ≤ 𝐄 f : Fin M → Fin N, (#(A.stillFound Y f) : ℝ) := by
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have sets : (univ.powersetCard n : Finset (Finset (Fin N))).Nonempty := powersetCard_nonempty.2 (by simpa using le)
  have half : (L : ℝ) ≤ 2 * ((L + 1) / 2 : ℕ) := by exact_mod_cast (by omega : L ≤ 2 * ((L + 1) / 2))
  have share : 4 * T * (n / N : ℝ) ≤ L := by rw [← mul_div_assoc, div_le_iff₀ N_pos]; exact_mod_cast small
  have keeps (f : Fin M → Fin N) :
      #(A.found f) * (n / N / 2 : ℝ) ≤ 𝐄 Y ∼ unifOn _ sets, (#(A.stillFound Y f) : ℝ) := by
    simp only [stillFound]
    rw [Law.ex_card_filter, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x _ => ?_
    have queries : (((A.search (A.advice f) (f x)).asked f).length : ℝ) * (n / N) ≤ T * (n / N) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((A.queries _ _).length_le f)) (by positivity)
    have h := pr_few_values_mem (budget := (L + 1) / 2) sets (y := f x)
      (l := ((A.search (A.advice f) (f x)).asked f).map f)
    simp only [List.countP_map, List.length_map, Fintype.card_fin] at h
    exact h (stops _ _ f) (by linarith only [half, L_pos]) (by linarith only [half, share, queries])
  obtain ⟨Y, hY, best⟩ := (unifOn _ sets).exists_mem_ex_le fun Y => 𝐄 f : Fin M → Fin N, (#(A.stillFound Y f) : ℝ)
  refine ⟨Y, (mem_powersetCard.1 (support_unifOn _ sets ▸ hY)).2, le_trans ?_ best⟩
  rw [Law.ex_comm]
  calc 4 * η * n = 8 * η * N * (n / N / 2 : ℝ) := by field_simp; ring
    _ ≤ 𝐄 f : Fin M → Fin N, #(A.found f) * (n / N / 2 : ℝ) := by rw [Law.ex_mul_const]; gcongr
    _ ≤ _ := Law.ex_mono _ keeps

/-- With probability at least `η`, many points are still found and the preimage of `Y` is small. -/
theorem pr_stillFound {Y : Finset (Fin N)} (le : M ≤ N) (large : (P : ℝ) ≤ #Y)
    (finds : 4 * η * #Y ≤ 𝐄 f : Fin M → Fin N, (#(A.stillFound Y f) : ℝ)) :
    η ≤ Pr[f : Fin M → Fin N | 2 * η * #Y ≤ #(A.stillFound Y f) ∧ #{x | f x ∈ Y} ≤ 2 * #Y] := by
  have Y_pos : (0 : ℝ) < #Y := P_pos.trans_le large
  have many : 2 * η ≤ Pr[f : Fin M → Fin N | 2 * η * #Y ≤ #(A.stillFound Y f)] := by
    have h := (unif (Fin M → Fin N)).ex_le_add_pr (φ := fun f => #(A.stillFound Y f) / #Y) (c := 2 * η)
      (bad := fun f => 2 * η * #Y ≤ #(A.stillFound Y f)) (by linarith only [η_pos])
      (fun f => (div_le_one Y_pos).2 (Nat.cast_le.2 (A.card_stillFound_le Y f)))
      fun f few => (div_le_iff₀ Y_pos).2 (not_le.1 few).le
    rw [Law.ex_div_const] at h
    linarith only [h, (le_div_iff₀ Y_pos).2 finds]
  have chernoff : Pr[f : Fin M → Fin N | ¬#{x | f x ∈ Y} ≤ 2 * #Y] ≤ Real.exp (-(#Y / 3)) := by
    rw [unif_fun]
    refine (Law.pr_mono _ fun f h => by exact_mod_cast (not_le.1 h).le).trans
      (((unif (Fin N)).subPoisson_count_iid univ (· ∈ Y)).twice ?_ Y_pos.le)
    rw [pr_unif_mem, card_univ, Fintype.card_fin, Fintype.card_fin, ← mul_div_assoc, mul_comm]
    exact div_le_of_le_mul₀ N.cast_nonneg Y_pos.le (mul_le_mul_of_nonneg_left (Nat.cast_le.2 le) Y_pos.le)
  have tiny : Real.exp (-(#Y / 3)) ≤ η := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (#Y / 3)) η_pos.le,
      mul_le_mul_of_nonneg_left large η_pos.le, η_mul_P_large, η_pos]
  rw [Law.pr_not] at chernoff
  exact le_trans (by linarith only [many, chernoff, tiny]) (Law.le_pr_and _ _ _)

/-- Fix the function outside the preimage of `Y`, and then fix the advice. -/
theorem exists_confined {Y : Finset (Fin N)} (many : L ^ 20 ≤ #Y)
    (likely : η ≤ Pr[f : Fin M → Fin N | 2 * η * #Y ≤ #(A.stillFound Y f) ∧ #{x | f x ∈ Y} ≤ 2 * #Y]) :
    ∃ B : ShallowSearch, B.n = #Y ∧ η ≤ 2 ^ S * Pr[f : B.U → B.Y | B.FindsMany f] := by
  have : Nonempty Y := (card_pos.1 ((pow_pos (NeZero.pos L) _).trans_le many)).to_subtype
  rw [← ex_ind, ← ex_refill Y] at likely
  obtain ⟨f₀, best⟩ := (Law.exists_ex_le _ _).imp fun _ => likely.trans
  simp only [ex_ind, refill_mem] at best
  obtain ⟨-, -, small⟩ := Law.exists_of_pr_pos _ (η_pos.trans_le best)
  obtain ⟨a, common⟩ := (exists_likely_value _ (fun f => A.advice (refill Y f₀ f)) univ_nonempty
    fun _ _ => mem_univ _).imp fun _ => best.trans
  let B : ShallowSearch :=
    { U := {x // f₀ x ∈ Y}, Y := Y, search := fun y => confine Y f₀ (A.search a y) ((L + 1) / 2)
      depth := fun _ => atMost_confine _ _ _ _
      many_values := by rwa [Fintype.card_coe]
      few_points := by rwa [Fintype.card_coe, Fintype.card_subtype] }
  have size : B.n = #Y := Fintype.card_coe Y
  have still (f) (advice : A.advice (refill Y f₀ f) = a) : #(A.stillFound Y (refill Y f₀ f)) ≤ #(B.found f) := by
    refine (card_le_card fun x hx => ?_).trans (card_image_le (f := Subtype.val))
    simp only [stillFound, found, output, mem_filter, mem_univ, true_and, refill_mem, advice] at hx
    obtain ⟨output, inside, cheap⟩ := hx
    rw [show refill Y f₀ f x = f ⟨x, inside⟩ from dite_eq_left inside] at output cheap
    exact mem_image.2 ⟨⟨x, inside⟩, B.mem_found.2 (run_confine Y f₀ output cheap), rfl⟩
  refine ⟨B, size,
    common.trans (mul_le_mul (by simp) (Law.pr_mono _ fun f h => ?_) (Law.pr_nonneg _ _) (by positivity))⟩
  rw [ShallowSearch.FindsMany, size]
  exact h.2.1.trans (Nat.cast_le.2 (still f h.1))

/-- **Step 1.** An inverter that finds `8 η N` points on average leaves a shallow search that finds `2 η n` points with
probability at least `η / 2 ^ S`. -/
theorem exists_shallowSearch {n : ℕ} (stops : A.StopsAtPreimage) (le : M ≤ N) (many : L ^ 20 ≤ n) (fits : n ≤ N)
    (small : 4 * T * n ≤ L * N) (finds : 8 * η * N ≤ 𝐄 f : Fin M → Fin N, (#(A.found f) : ℝ)) :
    ∃ B : ShallowSearch, B.n = n ∧ η ≤ 2 ^ S * Pr[f : B.U → B.Y | B.FindsMany f] := by
  obtain ⟨Y, rfl, still⟩ := A.exists_values stops fits small finds
  have large : (P : ℝ) ≤ #Y := P_le_L.trans (Nat.cast_le.2 ((Nat.le_self_pow (by norm_num) L).trans many))
  exact A.exists_confined many (A.pr_stillFound le large still)

end Inverter
end FunctionInversion
