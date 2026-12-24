import Superlinear.Saving.Covering
import Superlinear.Saving.Rewriting

/-! # One saving step (Proposition 11.2)

Here the six steps are put together. The proposition is stated backwards: if the networks that a saving step produces
are easy where their energy is below `savingFactor * E`, then the given networks are easy where theirs is below `E`.

The given networks have the degree `2 ^ d` and loads up to `y`, and full loads on all wires would have at most the
energy `2 ^ q * E`. So the paper's `D` and `q` are `2 ^ d` and `2 ^ q`. We use `2 ^ (q + 5)` colors, and then
`2 ^ (q + 5 + d)` copies of each node. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations Network

/-- The pairs lower the weighted energy by the energy that they hold. If that is much of all the energy, or if all the
energy is well below `E` anyway, then they promise the saving that `Plan.easy` asks for. -/
theorem promise_of_paired {weighted paired all : ℕ} {E : ℝ} (split : weighted + paired = totalWeight * all)
    (much : all ≤ 4 * paired + E / 8) (low : all ≤ E) : weighted ≤ (totalWeight - 1 / 8) * E := by
  have split : (weighted + paired : ℝ) = totalWeight * all := by exact_mod_cast split
  norm_num [totalWeight, outwardWeight, inwardWeight] at split ⊢
  linarith [Nat.cast_nonneg (α := ℝ) all]

/-- For large loads, the energy that rounding adds is negligible. This is the paper's (Large load). -/
theorem rounding_negligible {q wires y : ℕ} {E : ℝ} (large : 2 ^ q * (32 * 10 ^ 13) ≤ y)
    (largeEnergy : (wires * y ^ 2 : ℕ) ≤ 2 ^ q * E) : 16 * (wires * roundingEnergy y : ℕ) ≤ E := by
  have positive := Nat.two_pow_pos q
  have small : 2 ^ q * (16 * (wires * roundingEnergy y)) ≤ wires * y ^ 2 := by
    unfold roundingEnergy
    linarith [Nat.mul_le_mul_left wires (Nat.mul_le_mul large (by omega : y + 1 ≤ 2 * y))]
  exact le_of_mul_le_mul_left (le_trans (by exact_mod_cast small) largeEnergy) (by positivity)

/-- **Steps 2 to 6**: the saving step for a network whose nodes are already colored well. -/
theorem saving_step_colored (d q c : ℕ) : ∃ c' least, ∃ M > 0, ∀ (f : Frame) (k ports wires y g : ℕ) (E : ℝ),
    f.CanCount k wires least g → 2 ^ f.h ≤ y → (wires * y ^ 2 : ℕ) ≤ 2 ^ q * E →
    f.LowEnergyAreEasy k (2 ^ (2 * d + q + 7)) (4 * ports) wires (3 * y) (savingFactor * E) c' g →
    ∀ (Δ : Type) [Bits Δ] (A : Translations (Word (k + (q + 5 + d))) Δ) (N : Network (Word (k + (q + 5 + d))) Δ)
      (color : N.Node → Word (q + 5)),
      N.Bounded f (2 ^ d) wires y c → 2 ^ d * (Fintype.card N.Node * 2 ^ (k + (q + 5 + d))) ≤ ports →
      32 * 2 ^ q * (N.monochromatic color).card ≤ Fintype.card N.Wire →
      Easy f.budget A (M * g) (fun δ => N.energy A δ ≤ E) (N.contraction A) := by
  -- A host will have at most `b` guests and `b` wire ends.
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * 2 ^ d * 2 ^ (q + 5 + d) := ⟨_, rfl⟩
  have newDegree : 2 ^ (2 * d + q + 7) = 2 * b := by rw [hb]; ring
  have cost_pos : 0 < Plan.cost c b := by unfold Plan.cost; omega
  refine ⟨Plan.rewrittenTame c b, countingCost c + countingCost (Plan.rewrittenTame c b) + 2 ^ q * (32 * 10 ^ 13),
    85 ^ Fintype.card (Word (q + 5) → Bool) * (countingCost c * Plan.cost c b),
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.mul_pos (countingCost_pos c) cost_pos), ?_⟩
  intro f k ports wires y g E counts largeLoad largeEnergy easy Δ _ A N color bounded fewNodes colored
  have large := counts.thick.trans (Nat.lt_two_pow_self.le.trans largeLoad)
  have E_nonneg : 0 ≤ E := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans largeEnergy) (by positivity)
  -- Step 2: pass to a subgroup, and share out the copies of each node.
  let φ := joinSites k (q + 5 + d)
  obtain ⟨I⟩ := Indexing.nonempty N (Word (q + 5 + d))
  -- Step 3: each set `S` of colors gives crossing pairs, and two merges.
  let spread (S : Word (q + 5) → Bool) := N.spread A φ (S ∘ color)
  let plan (S : Word (q + 5) → Bool) : Plan (spread S) (A.restrict (remaining φ)) N.Node b :=
    I.plan A φ (S ∘ color) (Nat.two_pow_pos d) bounded.degree_le (by rw [card_word, hb])
  have shape (S) : (spread S).Bounded f (2 ^ d) wires y c := (bounded.orient A _).restrict A φ
  let Promising (S : Word (q + 5) → Bool) (δ : Δ) : Prop :=
    (spread S).weightedEnergy (A.restrict (remaining φ)) (plan S).pairing.weight δ ≤ (totalWeight - 1 / 8) * E
  -- Step 4: wherever the energy is at most `E`, the pairs of some set of colors promise a saving.
  have covered (δ : Δ) (low : N.energy A δ ≤ E) : ∃ S, Promising S δ := by
    obtain ⟨S, much⟩ := I.exists_good_colors A φ color (E := E) (Nat.two_pow_pos q) bounded.degree_le bounded.load_le
      colored (copies := le_of_eq (by rw [card_word]; ring)) (δ := δ) (largeEnergy := by
        rw [card_word, Nat.cast_pow 2]
        exact le_trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ bounded.wires_le)) largeEnergy)
    have split := (I.pairing A φ (S ∘ color)).weightedEnergy_add_energy (A.restrict (remaining φ)) δ
    rw [energy_restrict, energy_orient] at split
    exact ⟨S, promise_of_paired split much low⟩
  -- Step 5, and half of Step 6: where they do, rewrite the pairs and take a merge with low energy.
  have rewritten (S) :
      Easy f.budget (A.restrict (remaining φ)) (Plan.cost c b * g) (Promising S) (N.contraction A) := by
    have hosts : 2 * b * (Fintype.card N.Node * 2 ^ k) ≤ 4 * ports :=
      le_of_eq_of_le (by rw [hb]; ring) (Nat.mul_le_mul_left 4 fewNodes)
    have positive := Nat.two_pow_pos q
    have easy := (plan S).easy (shape S) (b_pos := by rw [hb]; positivity) counts.mono (large := by omega)
      (rounding_negligible (by omega) largeEnergy) hosts (newDegree ▸ easy)
    exact easy.weaken le_rfl fun δ promising => ⟨promising, by rw [contraction_restrict, contraction_orient]⟩
  -- The rest of Step 6: counters find such a set of colors.
  have chosen := Easy.of_some_low_energy spread (fun S => (plan S).pairing.weight)
    (counts.mono (cost := Nat.le_mul_of_pos_left g cost_pos)) shape (fun S => (plan S).pairing.weight_le)
    (mul_nonneg (by norm_num [totalWeight, outwardWeight, inwardWeight]) E_nonneg) rewritten
  exact (chosen.of_restrict (remaining_injective φ)).weaken (by simp only [Nat.mul_assoc, le_rfl])
    fun δ low => ⟨covered δ low, rfl⟩

/-- **Proposition 11.2.** A saving step lowers the energy by a fixed fraction, and adds no wires. It about squares the
degree, and triples the largest load. The bound `ports` grows by the factor 4, where the paper has 2.

The sites lose `a` dimensions, the tameness rises from `c` to `c'`, and the cost by the factor `M`. These constants, and
the `least` thickness of the wires, depend only on `d`, `q` and `c`. The three hypotheses on the numbers stand for the
paper's (Short numbers), (Large load) and (Large energy). -/
theorem saving_step (d q c : ℕ) : ∃ a c' least, ∃ M > 0, ∀ (f : Frame) (k ports wires y g : ℕ) (E : ℝ),
    f.CanCount k wires least g → 2 ^ f.h ≤ y → (wires * y ^ 2 : ℕ) ≤ 2 ^ q * E →
    f.LowEnergyAreEasy (dim := k) (degree := 2 ^ (2 * d + q + 7)) (ports := 4 * ports) (wires := wires)
      (load := 3 * y) (energy := savingFactor * E) (tame := c') (cost := g) →
    f.LowEnergyAreEasy (dim := k + a) (degree := 2 ^ d) (ports := ports) (wires := wires)
      (load := y) (energy := E) (tame := c) (cost := M * g) := by
  obtain ⟨c', least, M, M_pos, rest⟩ := saving_step_colored d q (c + c * c)
  refine ⟨(q + 5 + d) + (q + 5), c', least, M, M_pos, fun f k ports wires y g E counts largeLoad largeEnergy easy => ?_⟩
  rw [← Nat.add_assoc k]
  intro Δ _ A N bounded fewNodes
  -- Step 1: remove the loops, and color the nodes over a subgroup.
  obtain ⟨φ, color, colored⟩ := (N.withoutLoops A).exists_coloring A fun e => e.2
  have easy := rest f k ports wires y g E counts largeLoad largeEnergy easy Δ (A.restrict (remaining φ))
    ((N.withoutLoops A).restrict A φ) color ((bounded.withoutLoops A).restrict A φ) ?nodes ?colors
  case nodes =>
    refine le_of_eq_of_le ?_ fewNodes
    rw [Fintype.card_prod N.Node, card_word]
    ring
  case colors =>
    refine (Nat.mul_le_mul_left _ colored).trans (le_of_eq ?_)
    rw [Fintype.card_prod (N.withoutLoops A).Wire, card_word]
    ring
  -- The colored network has the same value, and no more energy.
  refine (easy.of_restrict (remaining_injective φ)).weaken le_rfl fun δ low => ⟨?_, ?_⟩
  · rw [energy_restrict]
    exact le_trans (Nat.cast_le.2 (N.energy_withoutLoops_le A δ)) low
  · rw [contraction_restrict, contraction_withoutLoops]

end Superlinear
