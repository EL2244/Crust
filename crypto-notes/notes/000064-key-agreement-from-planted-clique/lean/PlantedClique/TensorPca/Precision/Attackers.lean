import PlantedClique.TensorPca.Precision.AllNodes
import PlantedClique.TensorPca.Security
import CliqueToHypergraph.Tensor.Digits

/-!
# Eve can round the messages herself

A circuit that reads a rounded transcript gives a test on the exact transcript, to which Proposition 14.14 applies. This
is the step in the proof of Proposition 14.17 where the paper notes that such a test is robust.

Our tests have to be efficient whenever their real inputs are affine functions of some signs (see `TensorPca/Tests`).
Such inputs are *easy* (`EasyReal`): they are real linear combinations of a few bits that have small circuits. So the
point is that a small circuit can round an easy number at random. The tactic `easy` finds the exponents of the sizes.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Complexity Finset Rounded

/-- The fractional part of an easy number is easy. Once its coefficients are reduced modulo 2, it has only few possible
integer parts. -/
theorem easyReal_fract : ∃ K : ℕ, ∀ (X : Type) [Bits X] (Z : ℕ) (y : X → ℝ), 2 ≤ Z → EasyReal Z y →
    EasyReal (Z ^ K) fun x => Int.fract (y x) := by
  apply Exists.intro
  intro X _ Z y hZ hy
  obtain ⟨g, hg, reduced⟩ := hy.exists_mod_two
  refine EasyReal.congr (f := fun x => ∑ j : Fin (2 * Z + 1),
    if ((j.val : ℤ) : ℝ) ≤ g x ∧ g x < (j.val : ℤ) + 1 then g x - (j.val : ℤ) else 0) ?_ fun x => ?_
  · easy
  -- Only the term with `j = ⌊g x⌋` contributes to this sum.
  obtain ⟨low, high, k, eq⟩ := reduced x
  have low := Int.floor_nonneg.2 low
  have high : ⌊g x⌋ ≤ 2 * Z := by exact_mod_cast (Int.floor_le (g x)).trans high
  obtain ⟨j, floor⟩ : ∃ j : Fin (2 * Z + 1), ⌊g x⌋ = j.val := ⟨⟨⌊g x⌋.toNat, by omega⟩, by dsimp only; omega⟩
  rw [eq, Int.fract_add_intCast]
  simp only [← Int.floor_eq_iff, Int.fract, floor, Nat.cast_inj, Fin.val_inj, sum_ite_eq, mem_univ, ite_true]

/-- A small circuit can round an easy number at random, to any number of places. It tosses a coin whose bias is the
fractional part, and then each digit is the parity of the integer part of an easy number. -/
theorem randomCirc_roundEntry : ∃ K : ℕ, ∀ (X : Type) [Bits X] (Z S : ℕ) (y : X → ℝ), 2 ≤ Z → EasyReal Z y →
    RandomCirc (Z ^ K) fun x => roundEntry S (y x) := by
  obtain ⟨K, fract⟩ := easyReal_fract
  apply Exists.intro
  intro X _ Z S y hZ hy
  have digit (u : ℝ) (up : Bool) (j : ℕ) :
      (⌊u⌋ + if up then 1 else 0) / 2 ^ j = ⌊(u + if up then 1 else 0) / (2 ^ j : ℕ)⌋ := by
    rw [Int.floor_div_natCast]
    cases up <;> simp
  have toss := fract X (Z + 1) _ (by omega) ((hy.add (.const (2 ^ S))).const_mul (2 ^ S))
  simp only [roundEntry, roundRandomly, Law.map_map, digit]
  easy [EasyReal.odd_floor, hy.call]

/-- Two random circuits side by side. -/
private theorem randomCirc_prod {X Y Y' : Type} [Bits X] [Bits Y] [Bits Y'] {s t : ℕ} {K : X → Law Y} {L : X → Law Y'}
    (hK : RandomCirc s K) (hL : RandomCirc t L) : RandomCirc (s + t) fun x => (K x).prod (L x) := by
  obtain ⟨first, small, tosses⟩ := hK
  obtain ⟨second, small', tosses'⟩ := hL
  refine (RandomCirc.mix_support first fun f hf => .mix_support second fun g hg =>
    .pure (((small f hf).mono (s.le_add_right t)).prodMk ((small' g hg).mono (t.le_add_left s)))).congr fun x => ?_
  rw [tosses, tosses']
  rfl

/-- A test on the rounded transcript is a test on the exact one, of polynomially larger size. -/
theorem runTest_roundView (C : ℕ) : ∃ C' : ℕ, ∀ (k n : ℕ) (f : View k n → ℝ), Tossable (side k n ^ C) f →
    RunTest C' fun o => (roundView o).ex f := by
  obtain ⟨K, round⟩ := randomCirc_roundEntry
  apply Exists.intro
  intro k n f test
  apply RunTest.mk (measurable_law_iff.1 (by unfold roundView; fun_prop) f)
  intro Us α β
  apply RealTest.of_easy C (measurable_law_iff.1 (by unfold roundView; fun_prop) f)
  intro X _ Z y hZ size forms
  -- The entries of the first two messages are easy. The later messages are fixed, so their roundings are coins.
  have first (S u i j) := round X Z S (fun x => (y x).1 u i j) hZ (forms (·.1 u i j) (by fun_prop))
  have second (S u i j) := round X Z S (fun x => (y x).2 u i j) hZ (forms (·.2 u i j) (by fun_prop))
  simp only [roundView, roundMessages, roundedMatrix, rounded]
  easy [(test.mono size).call, randomCirc_prod, first, second]

end PlantedClique.Pca
