import OneWayToHiding.Segments.Cost
import OneWayToHiding.Segments.Loss

/-! # Three runs and the loss 25 d^(2/3) (Corollary 13.3)

We take M = s + 1 where the paper has s + 2. The constants still hold, and the pass that is saved pays for finding the input. -/

noncomputable section
namespace OneWayToHiding
open Matrix Shared.Quantum
variable {a b : ℕ} {A : Attacker a b}

namespace Segments

theorem flatten_eq {α : Type} (l : List (List α)) (i : ℕ) :
    l.flatten = (l.take i).flatten ++ l.getD i [] ++ (l.drop (i + 1)).flatten := by
  conv_lhs => rw [← List.take_append_drop (i + 1) l, List.take_add_one]
  cases h : l[i]? <;> simp [h]

/-- **The algorithm of Definition 13.1.** It chooses a segment, a direction and a number of passes. -/
theorem exists_extractor (p : Prices) {segments : List (Circuit a b A.Qubit)} {s : ℕ} (pos : 0 < s) (length : segments.length = s)
    (whole : segments.flatten = A.circuit) {B : ℝ} (small : ∀ C ∈ segments, C.cost (watching p) ≤ B) :
    ∃ E : Extractor A, E.Uses p (2 * A.circuit.cost (watching p) + 1 + s * (B + 1)) A.circuit.memory ∧
      ∀ (e : Environment A) goal, e.S ⊆ goal →
        2 * s * E.outputs e goal = total s e segments e.start (signFlip A.output *ᵥ through e A.circuit *ᵥ e.start) := by
  have there (i) : (segments.take i).flatten ++ segments.getD i [] <+: A.thereAndBack := by
    rw [Attacker.thereAndBack, ← whole, flatten_eq segments i]
    simp only [List.append_assoc, List.prefix_append_right_inj, List.prefix_append]
  have back (i) : A.circuit ++ [.gate (gateOf (signFlip A.output))] ++ Circuit.inv (segments.drop (i + 1)).flatten ++
      (segments.getD i []).inv <+: A.thereAndBack := by
    rw [Attacker.thereAndBack, ← whole, flatten_eq segments i]
    simp only [Circuit.inv_append, List.append_assoc, List.prefix_append_right_inj, List.prefix_append]
  choose forward forwardCost forwardMemory forwardOutputs using fun i j => exists_program p (there i) j
  choose backward backwardCost backwardMemory backwardOutputs using fun i j => exists_program p (back i) j
  refine ⟨⟨Wire (Fin A.thereAndBack.length),
    (unifOn (.range s) (by simpa using pos.ne')).bind fun i => (unif Bool).bind fun reversed =>
    (passes s).map (if reversed then backward i else forward i)⟩, fun P hP => ?_, fun e goal sub => ?_⟩
  · simp only [Law.mem_support_bind, Law.mem_support_map, support_unifOn, Finset.mem_range] at hP
    obtain ⟨i, hi, reversed, -, j, hj, eq⟩ := hP
    obtain ⟨cost, memory⟩ : P.cost p ≤ 2 * A.circuit.cost (watching p) + 1 + j * ((segments.getD i []).cost (watching p) + 1) ∧
        P.memory ≤ A.circuit.memory := by
      subst eq
      cases reversed
      · exact ⟨forwardCost i j, forwardMemory i j⟩
      · exact ⟨(backwardCost i j).trans_eq (by rw [Circuit.cost_inv]), backwardMemory i j⟩
    have cheap := small (segments.getD i []) (by simp [length ▸ hi])
    refine ⟨(Nat.cast_le.2 cost).trans ?_, memory⟩
    push_cast
    exact add_le_add le_rfl (mul_le_mul (Nat.cast_le.2 (le_of_mem_passes hj)) (by linarith) (by positivity) (by positivity))
  · have : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 pos.ne'
    have forwards (i j) := forwardOutputs i j e goal sub
    have backwards (i j) := backwardOutputs i j e goal sub
    simp only [Circuit.watched_append, A.watched_turn, ← mulVec_mulVec] at forwards backwards
    simp only [Extractor.outputs_eq, Law.ex_bind, Law.ex_map, ex_unif_bool, ex_unifOn, Finset.card_range,
      ite_true, Bool.false_eq_true, ite_false, forwards, backwards, ← Finset.sum_div, total, length, amplified, through, div_div]
    exact mul_div_cancel₀ _ (mul_ne_zero two_ne_zero this)

/-- The loss Λ with `s` segments. -/
def loss (d s : ℕ) : ℝ := 4 * s * (4 * s + (d + 2 * s) / gain s)

/-- The best number of segments is about (3d/8)^(1/3). -/
theorem exists_count {d : ℕ} (hd : 3 ≤ d) : ∃ s : ℕ, 0 < s ∧ (s : ℝ) ≤ d ^ (1 / 3 : ℝ) ∧ loss d s < 25 * d ^ (2 / 3 : ℝ) ∧
    (2 ^ 14 ≤ d → loss d s * (gain s / (4 * s)) * 8 ≤ 13 * d) := by
  have three : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨ν, ν₀, cube⟩ : ∃ ν : ℝ, 0 ≤ ν ∧ ν ^ 3 = 3 * d / 8 :=
    ⟨_, Real.rpow_nonneg (by positivity) _, Real.rpow_inv_natCast_pow (by positivity) (by norm_num)⟩
  have one : 1 ≤ ν := le_of_pow_le_pow_left₀ (n := 3) (by norm_num) ν₀ (by linarith)
  obtain ⟨s, pos, le, lt⟩ : ∃ s : ℕ, 0 < s ∧ s ≤ ν ∧ ν < s + 1 :=
    ⟨⌊ν⌋₊, Nat.floor_pos.2 one, Nat.floor_le ν₀, Nat.lt_floor_add_one ν⟩
  have s₀ : (0 : ℝ) < s := Nat.cast_pos.2 pos
  have s₃ : (s : ℝ) ^ 3 ≤ 3 * d / 8 := cube ▸ pow_le_pow_left₀ s₀.le le 3
  have root (x : ℝ) : ((d : ℝ) ^ (x / 3)) ^ 3 = (d : ℝ) ^ x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]; congr 1; push_cast; ring
  refine ⟨s, pos, le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) (by rw [root, Real.rpow_one]; linarith),
    ?_, fun large => ?_⟩
  · calc loss d s = 16 * s ^ 2 + 12 * (d + 2 * s) / (s + 2) := by unfold loss gain; field_simp; ring
      _ ≤ 16 * ν ^ 2 + 32 * ν ^ 2 := by
        refine add_le_add (by linarith [pow_le_pow_left₀ s₀.le le 2]) ((div_le_iff₀ (by positivity)).2 ?_)
        linarith [mul_le_mul_of_nonneg_left lt.le (sq_nonneg ν), mul_le_mul_of_nonneg_left one ν₀]
      _ < 25 * d ^ (2 / 3 : ℝ) := by
        refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
        rw [mul_pow, root, Real.rpow_two, show (16 * ν ^ 2 + 32 * ν ^ 2) ^ 3 = 48 ^ 3 * (ν ^ 3) ^ 2 by ring, cube]
        nlinarith only [three]
  · have large : (2 ^ 14 : ℝ) ≤ d := by exact_mod_cast large
    rw [show loss d s * (gain s / (4 * s)) = 4 * s ^ 2 * (s + 2) / 3 + d + 2 * s by unfold loss gain; field_simp; ring]
    rcases le_total (s : ℝ) 10 with h | h
    · linarith [mul_le_mul_of_nonneg_left h s₀.le]
    · linarith [mul_le_mul_of_nonneg_left h s₀.le, mul_le_mul_of_nonneg_left h (sq_nonneg (s : ℝ))]

end Segments

open Segments in
theorem amplified_segment : AmplifiedSegment := by
  intro a b A d p depth hd
  obtain ⟨s, pos, few, small, alarms⟩ := exists_count hd
  have s₀ : (0 : ℝ) < s := Nat.cast_pos.2 pos
  have κ := gain_pos pos
  have Λ : 0 < loss d s := by unfold loss; positivity
  obtain ⟨segments, length, whole, cheap⟩ := exists_segments (watching p) (B := A.circuit.cost (watching p) / s)
    (T₁ := (p.query + p.side + p.test + 5 : ℕ)) (by positivity) (Nat.cast_nonneg _)
    (fun o => Nat.cast_le.2 (by cases o <;> simp only [Operation.cost, watching] <;> omega)) (s - 1) A.circuit
    (by rw [Nat.cast_sub pos, Nat.cast_one, sub_add_cancel, mul_div_cancel₀ _ s₀.ne'])
  rw [Nat.sub_add_cancel pos] at length
  obtain ⟨E, uses, outputs⟩ := exists_extractor p pos length whole cheap
  refine ⟨E, loss d s, fun P hP => ⟨(uses P hP).1.trans ?cost, (uses P hP).2⟩, Λ, small,
    fun large μ q h => ?falseAlarms, fun μ => ?loss⟩
  case cost =>
    rw [add_assoc (_ / _), mul_add, mul_div_cancel₀ _ s₀.ne', Attacker.threeRuns, Attacker.run, one_mul, ← cost_watching]
    have nonneg : (0 : ℝ) ≤ p.query + p.side + p.test + 6 := by positivity
    push_cast
    linarith [mul_le_mul_of_nonneg_right few nonneg, mul_nonneg s₀.le nonneg]
  case falseAlarms =>
    have caught := h.caught_le
    have nonneg := (μ.ex_nonneg _ fun σ => A.thereAndBack.caught_nonneg σ.O σ.side σ.S σ.start).trans caught
    have : E.detects μ ≤ gain s / (4 * s) * (8 * A.circuit.queries * q) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left caught (by positivity))
      rw [← Law.ex_const_mul]
      refine μ.ex_mono fun σ => ?_
      have := total_le s σ.toEnvironment segments σ.start (signFlip A.output *ᵥ through σ.toEnvironment A.circuit *ᵥ σ.start)
      rw [← outputs _ _ (Set.subset_univ _), whole, ← A.caught_thereAndBack] at this
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ Λ]
    linarith [mul_le_mul_of_nonneg_right this Λ.le, mul_le_mul_of_nonneg_right (alarms large) nonneg]
  case loss =>
    rw [Extractor.finds, ← Law.ex_const_mul]
    refine μ.ex_mono fun σ => (gap_le_total segments pos σ whole depth).trans_eq ?_
    rw [← outputs _ _ subset_rfl, length, loss]; ring

end OneWayToHiding
