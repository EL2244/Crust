import Superlinear.Levels.Bilinear
import Superlinear.Routing.ThreeHops

/-! # The generators of one level (from the proof of Lemma 18.10)

One level uses the bilinear generator of Lemma 18.2 three times: for the masks of a layer, for the directions of the
three hops, and for their sampler. The directions are the reason for wanting a bilinear generator, since bilinearity
gives them the cocycle identity (17.1).

A generator with blocks of `q` bits and bias `1 / 2 ^ x` stretches `2 L q x` bits to `q² x` bits. The level has cells
with addresses of `L¹⁵ x` bits and arrays with addresses of `L¹⁶ x` bits, and it uses these sizes.

| generator  | block | exponent of the bias | seed      | output, at most |
|------------|-------|----------------------|-----------|-----------------|
| masks      | `L⁹`  | `x`                  | `2 L¹⁰ x` | `L¹⁸ x`         |
| directions | `L⁸`  | `x`                  | `2 L⁹ x`  | `L¹⁶ x`         |
| sampler    | `L³`  | `L¹⁰ x`              | `2 L¹⁴ x` | `L¹⁶ x`         |

So all seeds are much shorter than an address in a cell, and the error of the sampler is small even when it is added up
over all directions. The last two rows are the paper's. The first is `Sizes.exists_mask_generator`. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
variable {L x : ℕ}

/-- For every `x` there is a linear code of length `L * x` whose dimension and distance are `x`, such that multiplying a
string of that length by the generator matrix `V` takes one gate for each bit. `Codes.lean` proves this for large
`L`. -/
def GoodCodes (L : ℕ) : Prop := ∀ x > 0, ∃ V : Matrix (Fin x) (Fin (L * x)) F2,
  HasCirc (fun y => V.mulVec y) (L * x) ∧ ∀ y, y ≠ 0 → x ≤ hammingNorm (Matrix.vecMul y V)

theorem exists_output_names {q : ℕ} (Y : Type) [Strings Y] (fits : len Y ≤ q * q * x) :
    Nonempty (Idx Y ↪ (Fin q × Fin q) × Fin x) :=
  Function.Embedding.nonempty_of_card_le (by simpa [card_idx] using fits)

/-- **Lemma 18.2**, with its sizes. Any string `Y` of at most `q² x` bits has a generator `G` of bias `1 / 2 ^ x`, with
seeds `S` of `2 L q x` bits and a circuit of `2 L q² x` gates. -/
theorem GoodCodes.generator (codes : GoodCodes L) (pos : 0 < x) (q : ℕ) (Y : Type) [Strings Y] [Fintype Y]
    [AddCommGroup Y] [LinearBits Y] (fits : len Y ≤ q * q * x) :
    ∃ (S : Type) (_ : Strings S) (_ : Fintype S) (G : S → Y),
      len S = 2 * (L * x * q) ∧ HasCirc G (q * q * (L * x + L * x)) ∧ SmallBias G (1 / 2 ^ x) := by
  obtain ⟨V, circuit, distance⟩ := codes x pos
  obtain ⟨name⟩ := exists_output_names Y fits
  exact ⟨BilinearSeed (L * x) q, inferInstance, inferInstance, _, by lengths; omega, hasCirc_bilinear V name circuit,
    (smallBias_bilinear V name distance).snd⟩

/-- The directions of a bilinear map `β`. The step in the direction `(a, b)` is `(a, b, β(a, b))`. The step in a sum of
two directions has two cross terms, which are linear in each direction, and the twist supplies them. Any generator of
bias `ε` serves as the sampler. -/
def Directions.ofBilinear {Y Υ : Type} [Strings Y] [Fintype Y] [AddCommGroup Y] [LinearBits Y] [Strings Υ] [Fintype Υ]
    {n q : ℕ} {ε : ℝ} (V : Matrix (Fin x) (Fin n) F2) (name : Idx Y ↪ (Fin q × Fin q) × Fin x)
    (sample : Υ → BilinearSeed n q × Y) (bias : SmallBias sample ε) :
    Directions (BilinearSeed n q × Y) (BilinearSeed n q) Υ ε where
  step ξ := (ξ, bilinear V name ξ.1 ξ.2)
  twist ζ :=
    { toFun u := (u.1, u.2 + (bilinear V name u.1.1 ζ.2 + bilinear V name ζ.1 u.1.2))
      invFun u := (u.1, u.2 - (bilinear V name u.1.1 ζ.2 + bilinear V name ζ.1 u.1.2))
      left_inv u := Prod.ext rfl (add_sub_cancel_right _ _)
      right_inv u := Prod.ext rfl (sub_add_cancel _ _)
      map_add' u u' := Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add, add_bilinear, bilinear_add]; abel) }
  sample := sample
  cocycle ξ ζ := by
    refine Prod.ext rfl ?_
    show bilinear V name (ξ.1 + ζ.1) (ξ.2 + ζ.2) =
      bilinear V name ξ.1 ξ.2 + (bilinear V name ξ.1 ζ.2 + bilinear V name ζ.1 ξ.2) + bilinear V name ζ.1 ζ.2
    simp only [add_bilinear, bilinear_add]
    abel
  sampler := bias.sampler

/-- The last two rows of the table. The cells `Γ` of an array have names of `g` bits, `Ξ` is the set of directions, and
`Υ` is the set of seeds of the sampler. -/
theorem GoodCodes.directions (codes : GoodCodes L) (base : 0 < L) (pos : 0 < x) {g : ℕ} (low : 2 * (L ^ 9 * x) ≤ g)
    (high : g ≤ L ^ 16 * x) :
    ∃ (Γ Ξ Υ : Type) (_ : AddCommGroup Γ) (_ : AddCommGroup Ξ) (_ : Strings Γ) (_ : Strings Ξ) (_ : Strings Υ)
      (_ : LinearBits Γ) (_ : LinearBits Ξ) (_ : Fintype Γ) (_ : Fintype Ξ) (_ : Fintype Υ)
      (D : Directions Γ Ξ Υ (1 / 2 ^ (L ^ 10 * x))),
      len Γ = g ∧ len Ξ = 2 * (L ^ 9 * x) ∧ len Υ = 2 * (L ^ 14 * x) ∧
        HasCirc D.step (2 * (L ^ 17 * x)) ∧ SmallBias D.step (1 / 2 ^ x) := by
  -- The name of a cell consists of a seed and `k` further bits, which the bilinear map fills.
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le low
  obtain ⟨V, circuit, distance⟩ := codes x pos
  obtain ⟨name⟩ := exists_output_names (q := L ^ 8) (x := x) (Word k)
    (by lengths; linarith [Nat.zero_le (L ^ 9 * x)])
  obtain ⟨Υ, _, _, sample, length, -, bias⟩ := codes.generator (x := L ^ 10 * x) (by positivity) (L ^ 3)
    (BilinearSeed (L * x) (L ^ 8) × Word k) (by lengths; linarith)
  have step := (IsProj.id.hasCirc (s := 0)).prodMk (hasCirc_bilinear V name circuit)
  refine ⟨BilinearSeed (L * x) (L ^ 8) × Word k, BilinearSeed (L * x) (L ^ 8), Υ, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, .ofBilinear V name sample bias, ?_, ?_, length.trans ?_, step.mono (le_of_eq ?_),
    smallBias_bilinear V name distance⟩
  all_goals lengths; ring

end Superlinear.Recursion
