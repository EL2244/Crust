import ShannonKEM.Quantum.Evaluation.Comparison
import ShannonKEM.Quantum.Evaluation.Overhead
import ShannonKEM.Quantum.Games.StepsFromRuns
import ShannonKEM.Quantum.Simulation
/-!
# Where the assumption is used

One run of the attacker takes a share of the assumed product that is proportional to the probability γ
of key search. So the solver can afford a number of runs proportional to 1/γ, and by the square-root
bounds the key steps and the slot steps each move a probability by a multiple of √γ.
-/
namespace ShannonKEM.KEM.QuantumLevel
open Params
open Simulation (CanRun canRun_key canRun_slot sharedGates)
set_option exponentiation.threshold 600
set_option synthInstance.maxSize 1000
variable {L : QuantumLevel} {S most margin bits floor y g d : ℕ} {deep : Bool} {r : Resources} {p : SD}
  {t u v : ℝ}

/-- A run in a batch of `2^ω` has the overhead `E`, if the size `2^μ` of the merges is chosen well. -/
def HasOverhead (L : QuantumLevel) (S y g d : ℕ) (deep : Bool) (ω : ℕ) (E : ℚ) : Prop :=
  if ω = 0 then L.Overhead deep (L.queryGates S : ℚ) (25500 : ℕ) E else ∃ μ ∈ List.range 31,
    let chunks := ((L.workers + 8) * 16384 + 2 * S) / (2 ^ μ - 2 ^ ω) + 1
    let share := sharedGates 43 (1092 + y) ω μ chunks / 2 ^ ω + 1
    L.Shares S (1092 + y) ω μ chunks share ∧
      L.Overhead deep ((share + g + 543000 : ℕ) : ℚ) (d + 11400 : ℕ) E

instance {ω E} : Decidable (L.HasOverhead S y g d deep ω E) := by unfold HasOverhead; infer_instance

/-- If key search is not far beyond certain success, then a run is no deeper than 2^(β + 2). -/
private theorem depth_le {layers : ℝ} (hL : L.IsSpecified) (spends : L.Spends deep r u v) (small : v ≤ 4)
    (range : 0 ≤ layers ∧ layers ≤ 43000) :
    min (r.observed.depth * layers / 194) (r.observed.plainGates + layers * r.observed.queries) ≤
      4 * √(2 ^ L.twoβ) := by
  obtain ⟨⟨plain, queries, -, -⟩, -, depth, spent⟩ := spends
  have sizes : (512 : ℝ) * 2 ^ L.η ≤ 2 ^ L.twoβ ∧ (2 : ℝ) ^ 20 ≤ 2 ^ L.η := by
    rcases hL with rfl | rfl | rfl <;> norm_num [quantumLevel1, quantumLevel3, quantumLevel5]
  generalize hm : min (r.observed.depth * layers / 194) _ = m
  have ⟨d0, l0⟩ : 0 ≤ r.depth ∧ 0 ≤ layers := ⟨by linarith, range.1⟩
  have m0 : 0 ≤ m := by
    rw [← hm, le_min_iff]
    simp only [Resources.observed, Resources.watched, Resources.halted]
    exact ⟨by positivity, by positivity⟩
  have byDepth : m ≤ 250 * r.depth := hm ▸ (min_le_left _ _).trans (by
    simp only [Resources.observed, Resources.watched, Resources.halted]
    linarith [range.2, mul_le_mul_of_nonneg_left range.2 d0])
  have byGates : m ≤ r.gates + 320 := hm ▸ (min_le_right _ _).trans (by
    simp only [Resources.observed, Resources.watched, Resources.halted, Resources.gates]
    linarith [mul_le_mul_of_nonneg_right range.2 queries])
  have g0 : 0 ≤ r.gates := by unfold Resources.gates; positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  rcases le_total r.gates 320 with few | many
  · linarith [pow_le_pow_left₀ m0 (show m ≤ 640 by linarith) 2, sizes.1, sizes.2]
  split_ifs at spent
  · linarith [pow_le_pow_left₀ m0 (show m ≤ 2 * r.gates by linarith) 2,
      mul_le_mul_of_nonneg_left small (show (0 : ℝ) ≤ 2 ^ L.twoβ by positivity)]
  · linarith [mul_le_mul byDepth (show m ≤ 2 * r.gates by linarith) m0 (by linarith), sizes.1, sizes.2,
      mul_le_mul_of_nonneg_left small (show (0 : ℝ) ≤ 2 ^ L.η by positivity)]

/-- If a run has the overhead `E`, then the assumed product `Ξ` pays for `Ξ / (E 4^β γ)` runs. -/
private theorem isHardInBatches {B : Type} {test : Bits B → ℝ} {ν A layers D : ℕ} {E Ξ : ℝ}
    (hL : L.IsSpecified) (spends : L.Spends deep r u v) (shallow : r.depth ≤ 2 * D) (small : v ≤ 4)
    (hard : p.IsQuantumHard Ξ (Ξ / 2 ^ 14) (min (2 ^ 12 * D) (4 * √(2 ^ L.twoβ))))
    (size : 0 < Ξ ∧ Ξ ≤ 2 ^ 473)
    (affordable : Affordable r.observed ν A layers test) (overhead : L.Overhead deep (A : ℝ) layers E) :
    p.IsHardInBatches test ν (Ξ / (E * (2 ^ L.twoβ * (u + v)))) := by
  have product := overhead.product_le hL spends
  have steps := overhead.steps_le hL spends
  have large : 2 ^ 83 ≤ E * (2 ^ L.twoβ * (u + v)) := by
    have := mul_le_mul_of_nonneg_right overhead.2.2.1 spends.pos.le
    rw [pow_add] at this
    linarith [spends.allowance]
  generalize E * (2 ^ L.twoβ * (u + v)) = share at product steps large
  have share0 : 0 < share := by linarith
  have N0 := (div_pos size.1 share0).le
  have cancel : Ξ / share * share = Ξ := div_mul_cancel₀ _ share0.ne'
  refine affordable p _ _ _ _ _ hard ((div_le_iff₀ share0).2 (by linarith [size.2])) le_rfl ?_ ?_ ?_
  · refine le_min ((min_le_left _ _).trans ?_) (depth_le hL spends small ⟨Nat.cast_nonneg _, overhead.1.2.2⟩)
    simp only [Resources.observed, Resources.watched, Resources.halted]
    linarith [spends.depth, overhead.1.2.2,
      mul_le_mul_of_nonneg_left overhead.1.2.2 (show 0 ≤ r.depth by linarith [spends.depth])]
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left product N0).trans_eq cancel
  · exact (mul_le_mul_of_nonneg_left steps N0).trans_eq (by rw [← mul_div_assoc, cancel])

/-- The numbers with which a square-root bound for the budget `2^bits (e t)²` gives steps of the size `δ' t`,
for `t` between `low` and `high`. The cheapest runs have the overhead `e² 2^(bits - margin - 2β)`, and `δ'`
is about `δ e`. -/
def Covers (L : QuantumLevel) (most margin : ℕ) (deep : Bool) (low high : ℚ) (y g d : ℕ)
    (scales : List (ℕ × ℚ)) (bits : ℕ) (limit δ : ℚ) (floor : ℕ) (e δ' : ℚ) : Prop :=
  (0 < e ∧ e * high ≤ limit ∧ 1 / 2 ^ 30 ≤ δ') ∧
    (δ * e) ^ 2 + 1 / 2 ^ floor / max (low ^ 2) (2 ^ 60 / 2 ^ L.lam) ≤ (δ' - 1 / 2 ^ 30) ^ 2 ∧
    ∀ s ∈ scales, L.HasOverhead most y g d deep s.1 (s.2 * e ^ 2 * 2 ^ bits / 2 ^ margin / 2 ^ L.twoβ)

instance {low high scales limit δ e δ'} :
    Decidable (L.Covers most margin deep low high y g d scales bits limit δ floor e δ') := by
  unfold Covers; infer_instance

private theorem Covers.steps {Steps : ℝ → ℝ → Prop} {scales} {low high limit δ e δ' : ℚ} {j D : ℕ}
    (covers : L.Covers most margin deep low high y g d scales bits limit δ floor e δ')
    (bound : p.HasSquareRootBound Steps bits limit δ floor) (hL : L.IsSpecified) (few : S ≤ most)
    (spends : L.Spends deep r u v) (shallow : r.depth ≤ 2 * D)
    (size : 2 ^ 0 ≤ p.quantumBaseline ∧ p.quantumBaseline ≤ 2 * 2 ^ 472)
    (hard : p.IsQuantumHard (p.quantumBaseline / 2 ^ (margin + j))
      (p.quantumBaseline / 2 ^ (margin + j) / 2 ^ 14) (min (2 ^ 12 * D) (4 * √(2 ^ L.twoβ))))
    (total : 2 ^ j * (u + v) = t ^ 2) (low0 : 0 ≤ low) (high2 : high ≤ 2)
    (range : 0 < t ∧ low ≤ t ∧ t ≤ high) :
    ∃ N step, Steps N step ∧ 0 ≤ step ∧ step + (3 * √(r.observed.work / 2 ^ 339) + 1 / 2 ^ 158) ≤ δ' * t ∧
      ∀ {B : Type} {test : Bits B → ℝ}, CanRun L S r.observed y g d test →
        p.IsHardAtScales test scales N := by
  obtain ⟨numbers, resolved, overheads⟩ := covers
  simp only [← Rat.cast_le (K := ℝ), ← Rat.cast_lt (K := ℝ)] at numbers resolved low0 high2
  push_cast at numbers resolved low0 high2
  obtain ⟨⟨e0, limited, δ0⟩, t0, above, below⟩ := And.intro numbers range
  have scaled := spends.mul (one_le_pow₀ (n := j) one_le_two)
  have allowance := scaled.allowance
  have work := (scaled.small_terms hL).1
  rw [← mul_add, total] at allowance work
  have step0 : (0 : ℝ) ≤ (δ' - 1 / 2 ^ 30) * t := mul_nonneg (by linarith) t0.le
  refine ⟨_, _, bound (e * t) _ (by positivity) ((mul_le_mul_of_nonneg_left below e0.le).trans limited)
    step0 ?_, step0, ?_, fun {B test} canRun s hs => ?_⟩
  · -- The floor is small beside `t`.
    have least : max ((low : ℝ) ^ 2) (2 ^ 60 / 2 ^ L.lam) ≤ t ^ 2 :=
      max_le (pow_le_pow_left₀ low0 above 2) ((div_le_iff₀' (by positivity)).2 allowance)
    have pos : 0 < max ((low : ℝ) ^ 2) (2 ^ 60 / 2 ^ L.lam) := lt_max_of_lt_right (by positivity)
    linarith [mul_le_mul_of_nonneg_right resolved (sq_nonneg t), div_mul_cancel₀ (1 / 2 ^ floor : ℝ) pos.ne',
      mul_le_mul_of_nonneg_left least (div_nonneg (show (0 : ℝ) ≤ 1 / 2 ^ floor by positivity) pos.le)]
  · -- So is the change of the tags.
    have tags : √(r.observed.work / 2 ^ 339) ≤ t / 2 ^ 38 :=
      (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq (by positivity))
    have : 1 / 2 ^ 106 ≤ t := le_of_sq_le_sq (by
      clear hard overheads resolved
      rcases hL with rfl | rfl | rfl <;>
        simp only [quantumLevel1, quantumLevel3, quantumLevel5] at allowance <;>
        linarith only [allowance]) t0.le
    linarith
  have overhead := overheads s hs
  have small : v ≤ 4 := by
    linarith [pow_le_pow_left₀ t0.le (below.trans high2) 2, spends.classical_pos,
      le_mul_of_one_le_left spends.pos.le (one_le_pow₀ (n := j) one_le_two)]
  replace size : 0 < p.quantumBaseline ∧ p.quantumBaseline ≤ 2 ^ 473 :=
    ⟨by linarith only [size.1], by linarith only [size.2]⟩
  have paid {ν A layers} := @isHardInBatches L deep r p u v B test ν A layers D
    ((s.2 * e ^ 2 * 2 ^ bits / 2 ^ margin / 2 ^ L.twoβ : ℚ) : ℝ) _ hL spends shallow small hard
    ⟨div_pos size.1 (by positivity), (div_le_self size.1.le (one_le_pow₀ one_le_two)).trans size.2⟩
  rw [show p.quantumBaseline / (2 ^ bits * (e * t) ^ 2) / s.2 = p.quantumBaseline / 2 ^ (margin + j) /
      ((s.2 * e ^ 2 * 2 ^ bits / 2 ^ margin / 2 ^ L.twoβ : ℚ) * (2 ^ L.twoβ * (u + v))) by
    rw [div_div, div_div p.quantumBaseline, mul_pow, ← total, pow_add]
    congr 1; push_cast; field_simp]
  unfold HasOverhead at overhead
  split_ifs at overhead with alone
  · rw [alone]
    exact paid (canRun.alone (by unfold queryGates; omega)) (Overhead.cast overhead)
  · obtain ⟨μ, -, ⟨sizes, room, gates⟩, overhead⟩ := overhead
    exact paid (canRun.together ⟨sizes, lt_of_le_of_lt (by omega) room, gates⟩ le_rfl) (Overhead.cast overhead)

/-- **The solvers and the simulation give the hybrid steps.** -/
theorem hasSteps {pA pB : SD} {wA wB bitsA bitsB floorA floorB : ℕ} {scalesA scalesB}
    {limitA limitB εA εB : ℚ} {low' high' : ℝ} (hL : L.IsSpecified) (facts : L.Facts)
    (sizeA : 2 ^ 0 ≤ pA.quantumBaseline ∧ pA.quantumBaseline ≤ 2 * 2 ^ 472)
    (sizeB : 2 ^ 0 ≤ pB.quantumBaseline ∧ pB.quantumBaseline ≤ 2 * 2 ^ 472)
    (key : pA.HasSquareRootBound (L.params.KeySteps pA wA scalesA) bitsA limitA εA floorA)
    (slots : pB.HasSquareRootBound (L.params.SlotSteps pB wB scalesB) bitsB limitB εB floorB)
    (low high eA eB δA δB : ℚ) (range : low ≤ low' ∧ high' ≤ high)
    (numbers : (most ≤ 2 ^ 20 ∧ wA ≤ 512 ∧ wB ≤ 1088 ∧ 0 ≤ low ∧ high ≤ 2) ∧
      L.Covers most margin deep low high 26 (19000000 + 289000 * wA) 9600
        scalesA bitsA limitA εA floorA eA δA ∧
      L.Covers most margin deep low high (wB + 3) (117 * wB + 10200) 1400
        scalesB bitsB limitB εB floorB eB δB) :
    L.HasSteps pA pB most margin deep low' high' δA δB := by
  obtain ⟨⟨many, shortA, shortB, low0, high2⟩, coversA, coversB⟩ := numbers
  refine ⟨⟨many, Rat.cast_pos.2 (lt_of_lt_of_le (by norm_num) coversA.1.2.2),
    Rat.cast_pos.2 (lt_of_lt_of_le (by norm_num) coversB.1.2.2)⟩, ?_⟩
  intro X S r u v t j D hS spends shallow hard total ⟨t0, above, below⟩
  have few := hS.trans many
  replace range := And.intro t0 (And.intro (range.1.trans above) (below.trans range.2))
  have split : Fin (1088 - L.params.m) ⊕ Fin L.params.m ≃ Fin 1088 :=
    finSumFinEquiv.trans (finCongr (by rcases hL with rfl | rfl | rfl <;> decide))
  refine ⟨fun {f} hf focus real => ?_, fun {f} hf focus real n seed ζ x => ?_⟩
  · obtain ⟨N, step, steps, step0, room, paid⟩ :=
      Covers.steps coversA key hL hS spends shallow sizeA (hard pA (by simp)) total low0 high2 range
    exact key_steps_of_runs hL facts X few hf split focus real step0 room steps fun seed ζ x H₀ =>
      paid (canRun_key hL facts X few hf split focus real seed ζ x H₀ shortA)
  · obtain ⟨N, step, steps, step0, room, paid⟩ :=
      Covers.steps coversB slots hL hS spends shallow sizeB (hard pB (by simp)) total low0 high2 range
    exact slot_steps_of_runs hL facts X few hf split focus real step0 room steps n seed ζ x fun H₀ =>
      paid (canRun_slot hL facts X few hf split focus real seed ζ x H₀ n shortB)

end ShannonKEM.KEM.QuantumLevel
