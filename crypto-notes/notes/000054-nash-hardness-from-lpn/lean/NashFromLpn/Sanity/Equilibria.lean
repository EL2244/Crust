import NashFromLpn.Definitions
import NashFromLpn.Sanity.PoincareMiranda

/-!
# Every game has an approximate equilibrium with small denominators

Let the two players play the game twice, once in each role. That game is symmetric, and a strategy for it that is nearly a best
reply to itself gives an equilibrium of the original game. We look for such a strategy among the lists of whole weights, and find
it with the theorem of Poincaré and Miranda.
-/

noncomputable section
namespace NashFromLpn
open Finset Matrix

/-! ## Symmetric games -/

namespace SymmetricGame
variable {ι : Type} [Fintype ι]

/-- In the game in which `s` earns `U s t` against `t`, every strategy that `z` uses is within `ε` of a best reply to `z`. -/
def AnswersItself (U : ι → ι → ℚ) (ε : ℚ) (z : ι → ℚ) : Prop :=
  z ∈ stdSimplex ℚ ι ∧ ∀ s s', z s ≠ 0 → ∑ t, U s' t * z t ≤ ∑ t, U s t * z t + ε

/-- A whole weight for each of `N` strategies, fine enough for the error `1 / (k + 1)`. -/
abbrev Weights (ι : Type) (N k : ℕ) : Type := ι → Fin (3 * N * (3 * k + 4))

/-- The probabilities that are proportional to the weights. -/
def proportions {M : ℕ} (w : ι → Fin M) : ι → ℚ := fun s => (w s).val / ∑ t, ((w t).val : ℚ)

/-- **Every symmetric game has a strategy that nearly answers itself.** -/
theorem exists_answersItself [Nonempty ι] {U : ι → ι → ℚ} (payoffs : ∀ s t, 0 ≤ U s t ∧ U s t ≤ 2) {N : ℕ}
    (card : Fintype.card ι = N) (k : ℕ) : ∃ w : Weights ι N k, AnswersItself U (1 / (k + 1)) (proportions w) := by
  have pos : 0 < N := card ▸ Fintype.card_pos
  -- Turn the payoffs into costs between 1 and 3. The total cost of a strategy then grows with the weights, but slowly.
  let cost (s : ι) (w : ι → ℕ) : ℚ := ∑ t, (3 - U s t) * w t
  have slowly (s : ι) {w y : ι → ℕ} (near : y ∈ Set.Icc w (w + 1)) : cost s w ≤ cost s y ∧ cost s y ≤ cost s w + 3 * N := by
    have term (t : ι) : (3 - U s t) * w t ≤ (3 - U s t) * y t ∧ (3 - U s t) * y t ≤ (3 - U s t) * w t + 3 := by
      have lower : (w t : ℚ) ≤ y t := Nat.cast_le.2 (near.1 t)
      have upper : (y t : ℚ) ≤ w t + 1 := by exact_mod_cast near.2 t
      constructor <;> nlinarith only [lower, upper, payoffs s t]
    exact ⟨sum_le_sum fun t _ => (term t).1, (sum_le_sum fun t _ => (term t).2).trans_eq
      (by simp [cost, sum_add_distrib, card, mul_comm])⟩
  -- A weight is too high if it is not zero and its strategy costs `M` or more.
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * N * (3 * k + 4) := ⟨_, rfl⟩
  obtain ⟨w, cube⟩ := poincare_miranda M (fun s w => w s ≠ 0 ∧ M ≤ cost s w) (fun _ _ zero high => high.1 zero) fun s w full =>
    ⟨by rw [full, hM]; positivity, (le_mul_of_one_le_left (Nat.cast_nonneg M) (by linarith [payoffs s s])).trans <| full ▸
      single_le_sum (f := fun t => (3 - U s t) * w t) (fun t _ => mul_nonneg (by linarith [payoffs s t]) (Nat.cast_nonneg _))
        (mem_univ s)⟩
  have dear (s : ι) : M ≤ cost s w + 3 * N := let ⟨y, near, high⟩ := (cube s).2.1; high.2.trans (slowly s near).2
  have cheap (s : ι) (used : w s ≠ 0) : cost s w < M := let ⟨y, near, low⟩ := (cube s).2.2
    (slowly s near).1.trans_lt (not_le.1 fun h => low ⟨by have : w s ≤ y s := near.1 s; omega, h⟩)
  -- The costs differ by at most `3 N`, which is little beside the total weight `W`.
  obtain ⟨W, hW⟩ : ∃ W : ℚ, ∑ t, (w t : ℚ) = W := ⟨_, rfl⟩
  have payoff (s : ι) : ∑ t, U s t * w t = 3 * W - cost s w := by simp [cost, sub_mul, ← hW, mul_sum]
  have heavy : 3 * N * (k + 1) ≤ W := by
    obtain ⟨s⟩ := ‹Nonempty ι›
    have : 0 ≤ ∑ t, U s t * w t := sum_nonneg fun t _ => mul_nonneg (payoffs s t).1 (Nat.cast_nonneg _)
    have : (M : ℚ) = 3 * N * (3 * k + 4) := by exact_mod_cast hM
    linarith [dear s, payoff s]
  have total : 0 < W := lt_of_lt_of_le (by positivity) heavy
  refine ⟨fun s => ⟨w s, hM ▸ (cube s).1⟩, ?_⟩
  simp only [AnswersItself, stdSimplex, Set.mem_ofPred_eq, proportions, ← mul_div_assoc, ← sum_div, hW, payoff]
  refine ⟨⟨fun s => by positivity, div_self total.ne'⟩, fun s s' used => ?_⟩
  have little : 3 * N / W ≤ 1 / (k + 1) := by rwa [div_le_div_iff₀ total (by positivity), one_mul]
  refine le_trans ?_ (add_le_add le_rfl little)
  rw [← add_div]
  gcongr
  linarith [dear s', cheap s fun zero => used (by simp [zero])]

end SymmetricGame

/-! ## Any game -/

section
variable {m : ℕ} {x x' u : Fin m → ℚ} {c ε : ℚ} (hx : x ∈ stdSimplex ℚ (Fin m))
include hx

/-- A mixture earns no more than the best of the strategies that it uses. -/
theorem mixture_le (le : ∀ i, x i ≠ 0 → u i ≤ c) : x ⬝ᵥ u ≤ c := by
  refine (sum_le_sum fun i _ => ?_).trans_eq (show ∑ i, x i * c = c by rw [← sum_mul, hx.2, one_mul])
  by_cases unused : x i = 0
  exacts [by simp [unused], mul_le_mul_of_nonneg_left (le i unused) (hx.1 i)]

/-- If all the strategies in use are nearly best, then no mixture does much better. -/
theorem nearly_best (hx' : x' ∈ stdSimplex ℚ (Fin m)) (best : ∀ i i', x i ≠ 0 → u i' ≤ u i + ε) : x' ⬝ᵥ u ≤ x ⬝ᵥ u + ε := by
  have := mixture_le (u := -u) (c := ε - x' ⬝ᵥ u) hx fun i used => by
    linarith [Pi.neg_apply u i, mixture_le hx' fun i' _ => best i i' used]
  linarith [dotProduct_neg x u]

end

namespace Game
open SymmetricGame
variable (G : Game)

/-- The payoff from playing both roles. A strategy names a row and a column. -/
def bothRoles (s t : Fin G.m × Fin G.n) : ℚ := G.A s.1 t.2 + G.B t.1 s.2

/-- How a mixed strategy for both roles plays each of them. -/
def marginals (z : Fin G.m × Fin G.n → ℚ) : G.Profile := ⟨fun i => ∑ j, z (i, j), fun j => ∑ i, z (i, j)⟩

/-- A gain from deviating in one role would be a gain in the symmetric game. -/
theorem isEquilibrium_marginals {ε : ℚ} {z : Fin G.m × Fin G.n → ℚ} (h : AnswersItself G.bothRoles ε z) :
    G.IsEquilibrium ε (G.marginals z) := by
  obtain ⟨⟨nonneg, total⟩, best⟩ := h
  rw [Fintype.sum_prod_type] at total
  have hx : (G.marginals z).x ∈ stdSimplex ℚ _ := ⟨fun _ => sum_nonneg fun _ _ => nonneg _, total⟩
  have hy : (G.marginals z).y ∈ stdSimplex ℚ _ := ⟨fun _ => sum_nonneg fun _ _ => nonneg _, sum_comm.trans total⟩
  have payoff (s : Fin G.m × Fin G.n) :
      ∑ t, G.bothRoles s t * z t = (G.A *ᵥ (G.marginals z).y) s.1 + ((G.marginals z).x ᵥ* G.B) s.2 := by
    simp only [bothRoles, marginals, mulVec, vecMul, dotProduct, add_mul, sum_add_distrib, Fintype.sum_prod_type, mul_sum,
      sum_mul]
    exact congrArg₂ _ sum_comm (by simp only [mul_comm])
  simp only [payoff] at best
  refine ⟨⟨hx, hy⟩, fun x mixed => nearly_best hx mixed fun i i' (used : ∑ j, z (i, j) ≠ 0) => ?_, fun y mixed => ?_⟩
  · obtain ⟨j, -, used⟩ := exists_ne_zero_of_sum_ne_zero used
    linarith [best (i, j) (i', j) used]
  · rw [dotProduct_mulVec, dotProduct_mulVec, dotProduct_comm, dotProduct_comm _ (G.marginals z).y]
    refine nearly_best hy mixed fun j j' (used : ∑ i, z (i, j) ≠ 0) => ?_
    obtain ⟨i, -, used⟩ := exists_ne_zero_of_sum_ne_zero used
    linarith [best (i, j) (i, j') used]

theorem exists_weights (k : ℕ) :
    ∃ w : Weights (Fin G.m × Fin G.n) (G.m * G.n) k, AnswersItself G.bothRoles (1 / (k + 1)) (proportions w) :=
  have : Nonempty (Fin G.m × Fin G.n) := ⟨⟨0, G.nonempty.1⟩, ⟨0, G.nonempty.2⟩⟩
  exists_answersItself (fun s t => by
    obtain ⟨⟨_, _⟩, -⟩ := G.payoffs s.1 t.2
    obtain ⟨-, _, _⟩ := G.payoffs t.1 s.2
    constructor <;> unfold bothRoles <;> linarith) (by simp) k

end Game
end NashFromLpn
