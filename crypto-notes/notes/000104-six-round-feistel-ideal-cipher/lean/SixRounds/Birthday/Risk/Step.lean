import SixRounds.Birthday.Risk.Budget
import SixRounds.Birthday.Risk.Accidents

/-!
# The risk of a state

The `risk` of a state bounds the probability that some later move is unlucky or leads to a state that is not good. It is the sum
of what is left of the budget, the chance of too many accidents, and the chance that too many pairs lead to one word. In every
move it does not grow in expectation, if an unlucky outcome is counted as 1.
-/

noncomputable section
namespace SixRounds.Birthday
open Classical Network

variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} {s : State net} {q t : ℕ}

namespace State

/-- What is left of the budget, as a probability. -/
def reserve (s : State net) (q t : ℕ) : ℝ := (net.budget q t - s.spent q t : ℕ) / 2 * chance W

theorem reserve_nonneg (s : State net) (q t : ℕ) : 0 ≤ s.reserve q t := mul_nonneg (by positivity) chance_nonneg

/-- A cost that stays within the budget can be taken out of the reserve. -/
theorem reserve_pays {k : ℕ} (within : s.spent q t + 2 * k ≤ net.budget q t) :
    k * chance W ≤ s.reserve q t ∧
      ∀ s' : State net, s.spent q t + 2 * k ≤ s'.spent q t → s'.reserve q t + k * chance W ≤ s.reserve q t := by
  have pays (x) (h : s.spent q t + 2 * k ≤ x) : (net.budget q t - x : ℕ) / 2 * chance W + k * chance W ≤ s.reserve q t := by
    have : ((net.budget q t - x : ℕ) : ℝ) + 2 * k ≤ (net.budget q t - s.spent q t : ℕ) := by
      exact_mod_cast (by omega : net.budget q t - x + 2 * k ≤ net.budget q t - s.spent q t)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) chance_nonneg
  exact ⟨by simpa using pays _ within, fun s' => pays _⟩

theorem Sparse.randomPoints_le (hs : s.Sparse q t) : s.randomPoints ≤ net.randomBound q := by
  unfold randomPoints randomBound
  split_ifs
  · exact length_le_of_count_le hs.bounded
  · grw [← Finset.coe_filter, Set.ncard_coe_finset, Finset.card_filter_le, hs.links]

/-- Markov's bound on the probability of more than `q` accidents. -/
def accidentRisk (s : State net) (q : ℕ) : ℝ :=
  (s.accidents + (r * net.size q - s.table.length : ℕ) * (8 * net.size q ^ 2 * chance W)) / (q + 1)

theorem accidentRisk_nonneg (s : State net) (q : ℕ) : 0 ≤ s.accidentRisk q := by
  have := chance_nonneg (W := W)
  unfold accidentRisk
  positivity

variable [Fintype W]

/-- A bound on the probability that the game fails from this state on. -/
def risk (s : State net) (q t : ℕ) : ℝ := s.reserve q t + s.accidentRisk q + s.collisionRisk q t

theorem risk_nonneg (s : State net) (q t : ℕ) : 0 ≤ s.risk q t :=
  add_nonneg (add_nonneg (s.reserve_nonneg q t) (s.accidentRisk_nonneg q)) (s.collisionRisk_nonneg q t)

variable [Fintype K] [Fintype X]

/-- A state that is not good has risk at least 1. -/
theorem good_of_risk_lt (h : s.risk q t < 1) : s.Good q t := by
  have := s.reserve_nonneg q t
  have := s.accidentRisk_nonneg q
  have := s.collisionRisk_nonneg q t
  have u := chance_nonneg (W := W)
  unfold risk at h
  refine ⟨ncard_le_of_collisionRisk (q := q) (by linarith), ?_⟩
  have lt : s.accidentRisk q < 1 := by linarith
  rw [accidentRisk, div_lt_one (by positivity)] at lt
  have : s.accidents < q + 1 := by exact_mod_cast (le_add_of_nonneg_right (by positivity)).trans_lt lt
  exact Nat.le_of_lt_succ this

namespace Random
variable [Nonempty W] {Ω : Type} [Finite Ω] [Nonempty Ω] {C : Finset (Point r Tag W)} {J : Finset (Fin r)}
  {B : Ω → List (Entry r Tag W)} (hB : s.Random C J B) (hs : s.Sparse q t) (room : ∀ i ∈ J, count s.table i < net.size q)
include hB hs room

theorem bounded (ω : Ω) (i : Fin r) : count (s.table ++ B ω) i ≤ net.size q := by
  rw [hB.count_eq]
  split_ifs with h
  exacts [room i h, hs.bounded i]

theorem length_le : s.table.length + J.card ≤ r * net.size q := by
  simpa [hB.length_eq] using length_le_of_count_le (hB.bounded hs room (Classical.arbitrary Ω))

variable [Finite Tag]

/-- The accidents that a move causes are, on average, those that the bound had allowed for its entries. -/
theorem ex_accidentRisk :
    ((unif Ω).ex fun ω => if s.Lucky C (B ω) then (s.add C (B ω)).accidentRisk q else 0) ≤ s.accidentRisk q := by
  obtain ⟨more, mean, le⟩ := hB.ex_accidents hs
  have u := chance_nonneg (W := W)
  calc _ ≤ (unif Ω).ex fun ω => ((s.accidents : ℝ) + more ω +
        (r * net.size q - (s.table.length + J.card) : ℕ) * (8 * net.size q ^ 2 * chance W)) / (q + 1) := Law.ex_mono _ fun ω => ?_
    _ ≤ _ := ?_
  · split_ifs with lucky
    · rw [accidentRisk, add_table, List.length_append, hB.length_eq]
      exact div_le_div_of_nonneg_right (add_le_add (by exact_mod_cast le ω lucky) le_rfl) (by positivity)
    · positivity
  rw [Law.ex_div_const, Law.ex_add, Law.ex_add, Law.ex_const, Law.ex_const, accidentRisk,
    show r * net.size q - s.table.length = r * net.size q - (s.table.length + J.card) + J.card by
      have := hB.length_le hs room; omega,
    Nat.cast_add]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **The risk does not grow in expectation.** The move has at most `n` random points, in the slots `R`. -/
theorem risk_le (hN : 1000 * net.size q ^ 2 ≤ Nat.card W) (hC : C.card ≤ 2) {R : Finset (Bool × ℕ)} {n : ℕ} (card : R.card ≤ n)
    (hR : ∀ ω, ∀ z ∈ net.points (B ω), z ∉ C → ∀ d j, net.Slot d j z → (d, j) ∈ R)
    (within : s.randomPoints + n ≤ net.randomBound q)
    (counted : ∀ ω, s.Lucky C (B ω) → s.randomPoints + n ≤ (s.add C (B ω)).randomPoints)
    {φ : Ω → ℝ} (h0 : ∀ ω, 0 ≤ φ ω) (h : ∀ ω, s.Lucky C (B ω) → 1 - (s.add C (B ω)).risk q t ≤ φ ω) :
    1 - s.risk q t ≤ (unif Ω).ex φ := by
  have chosen := (hB.batch (Classical.arbitrary Ω)).chosen
  have budget := hs.spent_le (n := R.card) (k := 0) (fun z h => (chosen z h).2)
    ((thin_points (hB.bounded hs room (Classical.arbitrary Ω))).mono fun z h => by
      simpa using h.imp_right fun h => (chosen z h).1) (by omega) hs.links
  obtain ⟨enough, pays⟩ := reserve_pays (s := s) (q := q) (t := t) (k := s.cost q t C R.card) (by omega)
  have unlucky := hB.pr_not_lucky hs hN hC hR
  have accidents := hB.ex_accidentRisk hs room
  have collisions := hB.ex_collisionRisk hs hN room
  have each (ω) : 1 - (s.reserve q t - s.cost q t C R.card * chance W) ≤ φ ω + (if ¬s.Lucky C (B ω) then 1 else 0) +
      (if s.Lucky C (B ω) then (s.add C (B ω)).accidentRisk q else 0) +
      if s.Lucky C (B ω) then (s.add C (B ω)).collisionRisk q t else 0 := by
    by_cases lucky : s.Lucky C (B ω)
    · have := pays _ ((hB.batch ω).spent_add hs.toSound lucky (by have := counted ω lucky; omega))
      have h := h ω lucky
      rw [ite_eq_right (not_not.2 lucky), ite_eq_left lucky, ite_eq_left lucky]
      unfold risk at h
      linarith
    · rw [ite_eq_left lucky, ite_eq_right lucky, ite_eq_right lucky]
      linarith [h0 ω]
  have mean := (unif Ω).const_le_ex each
  rw [Law.ex_add, Law.ex_add, Law.ex_add, ← Law.pr_eq] at mean
  unfold risk
  linarith

/-- For permutations, each entry has one random point, opposite its chosen one. -/
theorem risk_le_of_permutations (w : net.w = 1) (hN : 1000 * net.size q ^ 2 ≤ Nat.card W) (hC : C.card ≤ 2) (hJ : C.card ≤ J.card)
    {φ : Ω → ℝ} (h0 : ∀ ω, 0 ≤ φ ω) (h : ∀ ω, s.Lucky C (B ω) → 1 - (s.add C (B ω)).risk q t ≤ φ ω) :
    1 - s.risk q t ≤ (unif Ω).ex φ := by
  refine hB.risk_le hs room hN hC (R := C.image fun z => (!net.sign z.2.1, before (!net.sign z.2.1) z.1))
    (Finset.card_image_le.trans hJ) (fun ω z mem random d j slot => ?_) ?_ (fun ω _ => ?_) h0 h
  · refine Finset.mem_image.2 ⟨_, not_not.1 (mt ((hB.batch ω).one_chosen w _ (answer_mem mem)).2 random), ?_⟩
    simp only [net.sign_flip w, Bool.not_not, net.round_flip, slot.2 w, slot.1]
  · simpa [randomPoints, randomBound, w] using hB.length_le hs room
  · simp [randomPoints, w, hB.length_eq]

end Random
end State
end SixRounds.Birthday
