import ConcreteGap.Halves.FromCircuit
import ConcreteGap.Halves.Forgetful
import ConcreteGap.Halves.Schedule

/-!
# Every small circuit takes turns

This part of the proof knows nothing about the protocol.

1. We draw the circuit with forks, as a graph of degree three (`FromCircuit`), and gather it into about `2 (S - q)` small
   boxes with three links each (`Boxes`). If that fails, the circuit forgets many inputs outright (`Strategies`, `Forgetful`).
2. We color the boxes by the random cut (`Votes`, `RandomColoring`). What a turn reveals is then close to its expected value
   (`Revealed`, `Variances`, `Fluctuations`), and for one coloring it is so in all turns (`Coloring`).
3. The criterion gives intervals that cover the circuit and leave enough hidden (`Times`, `Plan`, `Schedule`).
4. The two colors take turns (`Gift`, `Turns`), since three gates hold only two bits (`Subfunctions`).

The paper pads the circuit and reorders its gates so that its kernel is well behaved. Evaluating one box at a time makes
both steps unnecessary. The paper also prepares several choices of the intervals, for the possible imbalances between the halves.
We move every second boundary after the coloring is known, which cancels more of the fluctuations.
-/

noncomputable section
namespace ConcreteGap
open Complexity Finset Classical

/-- The variance factor may be rounded up. -/
private theorem RandomCuts.enlarge {c Λ Λ' : ℝ} (cuts : RandomCuts c Λ) (h : Λ ≤ Λ') : RandomCuts c Λ' := fun V _ G =>
  (cuts V G).imp fun _ cut =>
    { cut with concentrated := fun F F' l l' m m' r r' => (cut.concentrated F F' l l' m m' r r').trans (by gcongr) }

namespace Boxes
variable {X A T : Type} [Fintype X] {N : Network X} (B : Boxes N) (name : X → A ⊕ T) (color : X → Bool)

/-- Each vertex is evaluated with its box. -/
def clock : N.Clock where
  time v := N.time (B.box v)
  mono v u reads := if same : B.box u = B.box v then by rw [same] else B.valid.forward (u, v) (B.inside v u reads same)

/-- A turn of the boxes of the color `side`. The bits of the seed belong to neither half. -/
def turn (side : Bool) (a b d : ℕ) : Turn B.clock :=
  ⟨fun v => color (B.box v) = side ∧ (v ∈ N.inputs → (name v).isRight), a, b, d⟩

/-- The count in the graph of boxes covers all that a turn reveals, except for the output. -/
theorem le_revealed {δ : ℝ} (hδ : δ ≤ 1) (side : Bool) {a b : ℕ} (hab : a ≤ b) (d : ℕ) {t : Turn B.clock}
    (ht : t = B.turn name color side a b d) :
    (1 - δ) * #{v ∈ t.exposed | (name v).isRight} + #t.exits + 0.667 * #(t.active ∩ N.gates) ≤
      B.graph.revealed δ color side a b d + 1 := by
  have exposed : #{v ∈ t.exposed | (name v).isRight} ≤ ∑ v with color v ≠ side ∧ B.graph.time v < d, B.graph.inputs v := by
    refine le_trans (card_le_card fun v hv => ?_) (sum_card_fiberwise_eq_card_filter N.inputs _ B.box).ge
    obtain ⟨input, waits, early⟩ := ht ▸ Turn.mem_exposed.1 (mem_filter.1 hv).1
    exact mem_filter.2 ⟨input, mem_filter.2 ⟨mem_univ _, fun h => waits ⟨h, fun _ => (mem_filter.1 hv).2⟩, early⟩⟩
  have active : #(t.active ∩ N.gates) ≤
      ∑ v with color v = side ∧ a ≤ B.graph.time v ∧ B.graph.time v < b, B.graph.gates v := by
    refine le_trans (card_le_card fun v hv => ?_) (sum_card_fiberwise_eq_card_filter N.gates _ B.box).ge
    obtain ⟨works, early, late, -⟩ := ht ▸ Turn.mem_active.1 (mem_inter.1 hv).1
    exact mem_filter.2 ⟨(mem_inter.1 hv).2, mem_filter.2 ⟨mem_univ _, works.1, late, early⟩⟩
  have exits : #t.exits ≤ #{e ∈ B.graph.links |
      B.graph.time (B.graph.head e) < b ∧ color (B.graph.tail e) = side ∧ color (B.graph.head e) ≠ side} + 1 := by
    refine le_trans (card_le_card fun u hu => ?_)
      ((card_insert_le N.output _).trans (Nat.succ_le_succ (card_image_le (f := Prod.fst))))
    obtain ⟨works, -, rfl | ⟨v, reads, waits, early⟩⟩ := ht ▸ Turn.mem_exits.1 hu
    · exact mem_insert_self _ _
    have other : color (B.box v) ≠ side := fun h => waits ⟨h, fun input => by simp [N.mem_inputs.1 input] at reads⟩
    exact mem_insert_of_mem <| mem_image.2
      ⟨(u, v), mem_filter.2 ⟨B.inside v u reads fun h => other (h ▸ works.1), early, works.1, other⟩, rfl⟩
  rw [← Nat.cast_le (α := ℝ)] at exposed active exits
  rw [Nat.cast_succ] at exits
  have work : (∑ v with color v = side ∧ a ≤ B.graph.time v ∧ B.graph.time v < b, B.graph.gates v : ℕ) =
      B.graph.work color side a - B.graph.work color side b := by
    simp only [BoxGraph.work, BoxGraph.after, sum_filter, Nat.cast_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun v _ => by push_cast; grind
  unfold BoxGraph.revealed
  linarith [mul_le_mul_of_nonneg_left exposed (sub_nonneg.2 hδ)]

/-- Intervals and a coloring of the boxes give turns. -/
theorem hasTurns_of_schedule [Fintype T] {K : ℕ} (hK : 0 < K) {τ : ℕ → ℕ} (antitone : Antitone τ)
    (stop : N.time (B.box N.output) < τ 0) (start : τ K = 0) {δ E : ℕ → ℝ} (hδ : ∀ j < K, δ j ≤ 1)
    (hidden : ∀ i < K, E (K - 1 - i) + 1 ≤ (1 - δ (K - 1 - i)) * Fintype.card T -
      B.graph.revealed (δ (K - 1 - i)) color (i % 2 = 0) (τ (i + 1)) (τ i) (τ (i - 1))) : N.HasTurns name K δ E := by
  let fromEnd (i : ℕ) := B.turn name color (i % 2 = 0) (τ (i + 1)) (τ i) (τ (i - 1))
  refine N.hasTurns_of_turns name hK (fun j => fromEnd (K - 1 - j)) (fun j => antitone (Nat.sub_le _ _))
    (fun j hj => ⟨fun v this next => ?_, congrArg τ (by omega), congrArg τ (by omega)⟩)
    ((congrArg τ (by omega)).trans start) (fun v input works => works.2 input) (stop.trans_eq (congrArg τ (by omega))) hδ
    fun j hj => ?_
  · have := decide_eq_decide.1 (this.1.symm.trans next.1)
    omega
  · have hidden := hidden (K - 1 - j) (by omega)
    rw [show K - 1 - (K - 1 - j) = j by omega] at hidden
    linarith [B.le_revealed name color (hδ j hj) _ (antitone (Nat.le_add_right _ 1)) _ (t := fromEnd (K - 1 - j)) rfl]

end Boxes

/-- **Every small circuit takes turns,** if cubic graphs have good random cuts and the numbers meet the criterion. -/
theorem Criterion.smallCircuitsTakeTurns {C : Criterion} (holds : C.Holds) {Λ : ℝ} (cuts : RandomCuts C.c Λ) {S ℓ q : ℕ}
    (hΛ : Λ ≤ C.Λ * q) (hS : (S : ℝ) ≤ C.S * q) (hℓ : (ℓ + 100 : ℝ) ≤ C.ε * q) :
    SmallCircuitsTakeTurns S ℓ q C.K (fun j => C.δ j) fun j => C.E j * q := by
  rintro A T P _ _ _ rfl rfl f circuit
  have seed : (0 : ℝ) ≤ Fintype.card A := Nat.cast_nonneg _
  have hq : (0 : ℝ) < Fintype.card T := (Nat.cast_nonneg _).lt_of_ne fun h => by rw [← h] at hℓ; linarith
  have : Nonempty T := Fintype.card_pos_iff.1 (by exact_mod_cast hq)
  obtain ⟨X, _, N, name, gates, injective, computes⟩ := exists_network circuit
  suffices N.HasTurns name C.K (fun j => C.δ j) fun j => C.E j * Fintype.card T by
    obtain ⟨I, g, hidden, turns⟩ := this
    refine ⟨I, g, hidden, fun p => ?_⟩
    obtain ⟨Q, hQ⟩ := computes p
    simpa only [hQ] using turns Q
  obtain ⟨⟨hK, -, -, -, δmax_le, ⟨le_s, s_le⟩, -, fractions, -⟩, last, -⟩ := id holds
  simp only [← Rat.cast_le (K := ℝ)] at δmax_le le_s s_le fractions last
  push_cast at δmax_le le_s s_le fractions last
  have hδ (j) (hj : j < C.K) : (C.δ j : ℝ) ≤ 1 := by linarith only [(fractions j hj).2.1, δmax_le]
  replace le_s := mul_le_mul_of_nonneg_right le_s hq.le
  replace s_le := mul_le_mul_of_nonneg_right s_le hq.le
  obtain ⟨B, lacking⟩ := N.exists_boxes
  rcases lt_or_ge (C.hints.redundancy * Fintype.card T : ℝ) (∑ v, (B.graph.redundancy v : ℝ)) with many | few
  · -- The circuit forgets many inputs.
    obtain ⟨H, r, output, inputs, fifth, r_le, le_r⟩ := B.exists_heavy (by linarith only [le_s, hℓ, seed]) many
    generalize hk : ∑ b ∈ H, B.graph.capacity b = k at inputs fifth
    replace fifth : (k : ℝ) ≤ 4 * r := mod_cast fifth
    refine B.hasTurns_of_heavy injective hK output inputs.symm hk.symm hδ (fun j hj => ?_) ?_ <;> push_cast
    · obtain ⟨-, δ_le, E_le⟩ := fractions j hj
      calc (C.E j * Fintype.card T : ℝ) ≤ 19 / 20 * (3 / 4 * Fintype.card T) := by
            linarith only [mul_le_mul_of_nonneg_right E_le hq.le, hq]
        _ ≤ _ := mul_le_mul (by linarith only [δ_le, δmax_le]) (by linarith only [fifth, r_le, s_le]) (by positivity)
            (sub_nonneg.2 (hδ j hj))
    · obtain ⟨δ_nonneg, δ_le, -⟩ := fractions (C.K - 1) (by omega)
      linarith only [mul_le_mul_of_nonneg_right last hq.le, mul_le_mul_of_nonneg_left fifth δ_nonneg, hℓ, δ_nonneg,
        mul_le_mul_of_nonneg_left le_r (by linarith only [δ_le, δmax_le] : (0 : ℝ) ≤ 1 - 5 * C.δ (C.K - 1)),
        mul_nonneg δ_nonneg seed]
  · -- Nearly all boxes have three links, and we cut the circuit.
    have inputs : #N.inputs ≤ Fintype.card (A ⊕ T) := card_le_card_of_injOn name (fun _ _ => mem_univ _) injective
    rw [Fintype.card_sum] at inputs
    rw [← Nat.cast_le (α := ℝ)] at gates inputs lacking
    push_cast at gates inputs lacking
    have total (s : Finset X) : B.graph.after (fun b => #{v ∈ s | B.box v = b}) 0 = #s := by
      rw [BoxGraph.after_zero, card_eq_sum_card_fiberwise (s := s) (f := B.box) (t := univ) fun _ _ => mem_univ _, Nat.cast_sum]
    have fits : B.graph.Fits C (Fintype.card T) :=
      { holds
        pos := hq
        tidy := ⟨B.valid, (B.graph.after_zero _).trans_le few,
          (B.graph.after_zero B.graph.defect).trans_le (by linarith only [lacking, few, le_s, hℓ, seed])⟩
        gates := (total _).trans_le (by linarith only [gates, hS])
        inputs := (total _).trans_le (by linarith only [inputs, hℓ])
        large := by linarith only [hℓ, seed] }
    obtain ⟨color, τ, antitone, stop, start, hidden⟩ := fits.exists_schedule (cuts.enlarge hΛ) (N.time (B.box N.output) + 1)
    unfold Criterion.allowance at hidden
    exact B.hasTurns_of_schedule name color (by omega) antitone (by omega) start hδ fun i hi => by linarith only [hidden i hi]

end ConcreteGap
