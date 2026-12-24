import CliqueToHypergraph.Circuits.Tactic

/-!
# Tests

A *test* of size `Z` is a real function `f` with `Tossable Z f`: on the input `y`, a random circuit of that size outputs
a sign of mean `f y`. As in the paper, the coins cost nothing, so a mixture of tests is a test of the same size.

What Part II of the paper calls a test is a probability of acceptance. That is a special case of a nonnegative test in
our sense: output +1 on acceptance, and a fair sign otherwise.

The basic rules for building tests are the companion's (note 000188). Here are a few more.
-/

noncomputable section

open Complexity

namespace CliqueToHypergraph.Tossable

variable {X Y : Type} [Bits X] [Bits Y] {s : ℕ} {f g : X → ℝ} {c : ℝ}

/-- A sign that does not depend on the input costs nothing. -/
protected theorem const (hc : |c| ≤ 1) : Tossable 0 fun _ : X => c := ⟨fun _ => hc, .const _⟩

/-- To multiply a test by a constant, multiply its output by an independent sign. -/
protected theorem const_mul (h : Tossable s f) (hc : |c| ≤ 1) : Tossable (s + 1) fun x => c * f x :=
  ((Tossable.const hc).mul h).mono (by omega)

/-- Toss one sign or the other, according to a fair coin. -/
protected theorem midpoint (hf : Tossable s f) (hg : Tossable s g) : Tossable s fun x => (f x + g x) / 2 :=
  (mix (unif Bool) (f := fun b => if b then g else f) (by rintro (_ | _) <;> assumption)).congr fun x => by
    simp [ex_unif_bool]

/-- Rewiring the inputs is free. -/
protected theorem rewire {g : Y → ℝ} (h : Tossable s g) {wires : X → Y} (free : IsProj wires) :
    Tossable s fun x => g (wires x) :=
  let ⟨C, small, tosses⟩ := h.toss
  ⟨fun _ => h.bounded _,
    (RandomCirc.mix_support C fun c hc => .pure ((small c hc).comp_proj free)).congr fun _ => tosses _⟩

end CliqueToHypergraph.Tossable

/-! ## Multiplying independent signs -/

namespace PlantedClique

open CliqueToHypergraph

variable {I J : Type} [Fintype I] [Fintype J] {Z : ℕ} {μ : I → ℝ}

/-- Multiplying independent signs by given signs `b` multiplies their means. -/
theorem signs_mul_sgn (μ : I → ℝ) (b : I → Bool) :
    (signs fun i => μ i * sgn (b i)) = (signs μ).map fun y i => y i == b i := by
  rw [signs, signs, ← Law.pi_map _ fun i y => y == b i]
  refine congrArg _ (funext fun i => ?_)
  rw [← randomSign_ex_sgn (Law.map _ _), ← randomSign_clip]
  cases b i <;> simp [Law.ex_neg]

/-- Signs whose means are multiples of other independent signs are independent signs. -/
theorem signs_bind_signs {a : I → ℝ} (ha : ∀ i, |a i| ≤ 1) (hμ : ∀ i, |μ i| ≤ 1) :
    ((signs μ).bind fun y => signs fun i => a i * sgn (y i)) = signs fun i => a i * μ i := by
  rw [signs, pi_bind_signs _ (m := fun i b => a i * sgn b) fun i b _ => by simpa [abs_mul] using ha i]
  simp only [Law.ex_const_mul, ex_randomSign_sgn, clip_of_abs_le (hμ _)]

/-- The same, if distinct signs are read in any order. -/
theorem signs_bind_signs_comp {a : J → ℝ} (ha : ∀ j, |a j| ≤ 1) (hμ : ∀ i, |μ i| ≤ 1) {source : J → I}
    (distinct : Function.Injective source) :
    ((signs μ).bind fun y => signs fun j => a j * sgn (y (source j))) = signs fun j => a j * μ (source j) := by
  rw [← signs_bind_signs ha fun _ => hμ _, ← signs_map_comp μ distinct, Law.map_bind]

/-- Multiplying by given signs takes one gate for each sign. -/
theorem localCirc_mul_signs (b : J → Bool) (source : J → I) :
    LocalCirc (fun (y : I → Bool) j => y (source j) == b j) 1 := .pi fun j =>
  (localCirc_op (· == ·) (localCirc_wires (.apply (source j))) (localCirc_wires (.const (b j)))).mono le_rfl

/-- So running a test on signs whose means are multiples of the input costs only a constant factor in size. -/
theorem tossable_ex_signs {f : (J → Bool) → ℝ} (test : Tossable Z f) (a : J → ℝ) (source : J → I) :
    Tossable (4 * Z + 2) fun y : I → Bool => (signs fun j => a j * sgn (y (source j))).ex f := by
  -- Draw signs `b` with the means `a`, and multiply the input by them.
  have mixture := Tossable.mix (signs a) fun b => test.call (localCirc_mul_signs b source)
  refine (mixture.congr fun y => ?_).mono (by omega)
  simp only [signs_mul_sgn, Law.ex_map, Bool.beq_comm (a := y _)]

end PlantedClique
