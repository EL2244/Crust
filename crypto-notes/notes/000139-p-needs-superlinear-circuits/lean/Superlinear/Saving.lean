import Superlinear.Saving.Step

/-! # Saving bits on the wires (Section 11)

Two crossing wires are a sum of two terms, each of which needs fewer bits if the nodes at the four ends are merged in
the right way. A network with many sites has many crossings, and all of them can be merged in either way at once. So one
*saving step* lowers the energy, the sum of the squares of the loads, by a fixed fraction. It adds no wires, and so
enough steps divide the number of bits by any given factor. No assumption is used.

| File in `Saving/` | What it does | In the paper |
|-|-|-|
| `Interpolation`, `Expansion`, `Identity` | two crossing wires are a sum of two terms | Lemma 11.1 |
| `Gadgets`, `Pair` | on average over the two merges, both terms save energy | Lemma 11.3 |
| `Coloring` | almost all wires join two colors | Step 1 of Proposition 11.2 |
| `Indexing`, `Plan` | a set of colors gives crossing pairs and their two merges | Steps 2 and 3 |
| `Covering` | for some set of colors the pairs hold much of the energy | Step 4 |
| `Pairing`, `Rewiring`, `Rewriting` | gadgets take the place of the pairs | Step 5 |
| `Choosing` | counters choose the set of colors and the merge | Step 6 |
| `Bounds`, `Step` | one saving step | Definition 10.5, Proposition 11.2 |

This file repeats the step, as in Step 1 of Lemma 15.1. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations Network

/-- In `j` steps the loads grow by `3 ^ j`, and the bound on the energy at most halves each time. So `saving_step` can
be applied next with `q = 5 * j`, as `18 ≤ 2 ^ 5`. -/
theorem energy_stays_large (j wires h : ℕ) :
    (wires * (3 ^ j * 2 ^ h) ^ 2 : ℕ) ≤ 2 ^ (5 * j) * (savingFactor ^ j * (wires * (2 ^ h) ^ 2)) :=
  calc _ = ((3 : ℝ) ^ 2) ^ j * (wires * (2 ^ h) ^ 2) := by rw [← pow_mul 3]; push_cast; ring
    _ ≤ (2 ^ 5 * savingFactor) ^ j * (wires * (2 ^ h) ^ 2) := by gcongr; linarith [savingFactor_bounds.1]
    _ = _ := by rw [mul_pow, ← pow_mul, mul_assoc]

/-- **`j` saving steps**, from the degree 128 and full wires of `2 ^ f.h` bits. The energy falls exponentially. The
logarithm `d` of the degree about doubles in each step, as in Lemma 12.2(a). -/
theorem saving_steps (j : ℕ) : ∃ a c d least M, d + 5 * j + 12 ≤ 19 * 2 ^ j ∧
    ∀ (f : Frame) (k ports wires g : ℕ), f.CanCount (k + a) wires least g →
    f.LowEnergyAreEasy (dim := k) (degree := 2 ^ d) (ports := 4 ^ j * ports) (wires := wires)
      (load := 3 ^ j * 2 ^ f.h) (energy := savingFactor ^ j * (wires * (2 ^ f.h) ^ 2)) (tame := c) (cost := g) →
    f.LowEnergyAreEasy (dim := k + a) (degree := 128) (ports := ports) (wires := wires)
      (load := 2 ^ f.h) (energy := wires * (2 ^ f.h) ^ 2) (tame := 128) (cost := M * g) := by
  induction j with
  | zero =>
    refine ⟨0, 128, 7, 0, 1, by omega, fun f k ports wires g _ easy => ?_⟩
    simp only [pow_zero, one_mul] at easy ⊢
    exact easy
  | succ j ih =>
    obtain ⟨a, c, d, least, M, degree, earlier⟩ := ih
    obtain ⟨a', c', least', M', M'_pos, last⟩ := saving_step d (5 * j) c
    refine ⟨a' + a, c', 2 * d + 5 * j + 7, least + least', M * M', by omega, fun f k ports wires g counts easy => ?_⟩
    rw [pow_succ' 4, pow_succ' 3, pow_succ' savingFactor, mul_assoc 4, mul_assoc 3, mul_assoc savingFactor] at easy
    rw [← Nat.add_assoc k, Nat.mul_assoc M]
    refine earlier f (k + a') ports wires (M' * g) (counts.mono (cost := Nat.le_mul_of_pos_left g M'_pos)) ?_
    have largeLoad : 2 ^ f.h ≤ 3 ^ j * 2 ^ f.h := Nat.le_mul_of_pos_left _ (by positivity)
    exact last f k _ wires _ g _ counts.mono largeLoad (energy_stays_large j wires f.h) easy

variable {f : Frame} {k n D ports wires y y' c c' g s room bits : ℕ} {E : ℝ}

/-- **Before the steps.** A static network of degree 128 has at most 64 wires for each node, and they are all full. -/
theorem Frame.LowEnergyAreEasy.static
    (easy : f.LowEnergyAreEasy k 128 (128 * (n * 2 ^ k)) (64 * (n * 2 ^ k)) (2 ^ f.h)
      ((64 * (n * 2 ^ k) : ℕ) * (2 ^ f.h) ^ 2) 128 g) :
    f.StaticAreEasy k n 128 (2 ^ f.h) 128 g := by
  intro Δ _ A N fewNodes degree static tame
  have fewWires : Fintype.card N.Wire * 2 ^ k ≤ 64 * (n * 2 ^ k) := by
    linarith [Nat.mul_le_mul_right (2 ^ k) (degree.card_wire.trans (Nat.mul_le_mul_right 128 fewNodes))]
  have bounded : N.Bounded f 128 (64 * (n * 2 ^ k)) (2 ^ f.h) 128 :=
    ⟨degree, fewWires, fun e δ => (static e δ).le, by omega, tame⟩
  have full (δ : Δ) : N.energy A δ ≤ 64 * (n * 2 ^ k) * (2 ^ f.h) ^ 2 := by
    simp only [energy, static _ _, sum_const, card_univ, card_word, smul_eq_mul]
    linarith [Nat.mul_le_mul_right ((2 ^ f.h) ^ 2) fewWires]
  exact (easy Δ A N bounded (by gcongr)).weaken le_rfl fun δ _ => ⟨by exact_mod_cast full δ, rfl⟩

/-- **After the steps.** By the inequality of Cauchy and Schwarz, a low energy on few wires is a small total load. -/
theorem Frame.LightAreEasy.lowEnergy (easy : f.LightAreEasy k (room / D) D y' (bits / 2 ^ s) c' g) (D_pos : 0 < D)
    (nodes : ports ≤ room * 2 ^ k) (loads : y ≤ y') (tame : c ≤ c') (light : (2 ^ s) ^ 2 * (wires * E) ≤ bits ^ 2) :
    f.LowEnergyAreEasy k D ports wires y E c g := by
  intro Δ _ A N bounded fewNodes
  have fewNodes : Fintype.card N.Node ≤ room / D :=
    (Nat.le_div_iff_mul_le D_pos).2 (Nat.le_of_mul_le_mul_right (by linarith) (Nat.two_pow_pos k))
  refine (easy Δ A N fewNodes bounded.degree_le (fun e δ => (bounded.load_le e δ).trans loads)
    (bounded.isTame.mono tame)).weaken le_rfl fun δ low => ⟨?_, rfl⟩
  have schwarz : N.totalLoad A δ ^ 2 ≤ wires * N.energy A δ :=
    (N.totalLoad_sq_le A δ).trans (Nat.mul_le_mul_right _ (by simpa only [card_word] using bounded.wires_le))
  have schwarz : (N.totalLoad A δ : ℝ) ^ 2 ≤ wires * E :=
    le_trans (by exact_mod_cast schwarz) (mul_le_mul_of_nonneg_left low wires.cast_nonneg)
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos s), ← Nat.pow_le_pow_iff_left two_ne_zero, Nat.mul_comm, mul_pow]
  exact_mod_cast (mul_le_mul_of_nonneg_left schwarz (by positivity)).trans light

/-- If `m` steps divide the energy by `2 ^ 14`, then `m * s` steps divide the bits by `2 ^ s`, and also make up for the
64 wires at each node. -/
theorem enough_steps {m s : ℕ} (small : savingFactor ^ m < 1 / 2 ^ 14) (s_pos : 0 < s) :
    (2 ^ s) ^ 2 * 64 ^ 2 * savingFactor ^ (m * s) ≤ 1 :=
  have nonneg : 0 ≤ savingFactor := by linarith [savingFactor_bounds.1]
  calc _ = ((2 : ℝ) ^ 2) ^ s * 64 ^ 2 * (savingFactor ^ m) ^ s := by rw [pow_mul, pow_right_comm 2 s]
    _ ≤ (2 ^ 2) ^ s * (64 ^ 2) ^ s * (1 / 2 ^ 14) ^ s := by
        gcongr _ * ?_ * ?_ ^ s
        exact le_self_pow₀ (by norm_num) s_pos.ne'
    _ = 1 := by rw [← mul_pow, ← mul_pow]; norm_num

/-- **Section 11.** Rewriting crossings divides the number of bits on the wires by any given factor. -/
theorem crossings_save_bits : CrossingsSaveBits := by
  obtain ⟨m, small⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2 ^ 14) savingFactor_bounds.2
  refine ⟨2 * m + 7, fun s s_pos => ?_⟩
  -- Take `j = m * s` steps. One bound covers `4 ^ j * 128` ports for each old node, the factor `3 ^ j` in the loads,
  -- and `d ≤ 19 * 2 ^ j`.
  obtain ⟨a, c, d, least, M, degree, steps⟩ := saving_steps (m * s)
  have growth : 4 ^ (m * s) * 128 ≤ 2 ^ ((2 * m + 7) * s) := by
    rw [Nat.add_mul, pow_add, Nat.mul_assoc, pow_mul 2 2]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega : 7 ≤ 7 * s))
  have slower := And.intro (Nat.pow_le_pow_left (by omega : 2 ≤ 4) (m * s))
    (Nat.pow_le_pow_left (by omega : 3 ≤ 4) (m * s))
  refine ⟨a, c + least + M, d, by omega, fun f k n g thick affords light => ?_⟩
  have counts : f.CanCount (k + a) (64 * (n * 2 ^ (k + a))) least (g + f.h) :=
    ⟨affords.sites, Nat.mul_le_mul_left 64 affords.nodes, by omega, by omega⟩
  -- Backwards: from light networks to those of low energy, through the steps, to static networks.
  have light := light.mono le_rfl le_rfl (Nat.le_add_right g f.h)
  have static := (steps f k _ _ _ counts (light.lowEnergy (Nat.two_pow_pos d) ?nodes ?loads (by omega) ?bits)).static
  · exact fun Δ _ A N few degree full tame => (static Δ A N few degree full tame).mono (by gcongr; omega)
  case nodes =>
    rw [pow_add 2 k]
    linarith [Nat.mul_le_mul_right (2 ^ a * n * 2 ^ k) growth]
  case loads => exact Nat.mul_le_mul_right _ (by omega)
  case bits =>
    generalize n * 2 ^ (k + a) = nodes
    push_cast
    linarith [mul_le_mul_of_nonneg_right (enough_steps small s_pos) (sq_nonneg (nodes * 2 ^ f.h : ℝ))]

end Superlinear
