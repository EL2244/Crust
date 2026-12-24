import BlackBoxHypothesis.ImpagliazzoWigderson.Designs
import BlackBoxHypothesis.ImpagliazzoWigderson.Shifts
import Shared.Cryptography.Definitions.Pseudorandomness

/-!
# A generator from a mildly hard function

Each output bit is the XOR of `2 ^ κ` calls to a mildly hard function `g`. The inputs of all the calls come from one design, and
the `j`-th call for each bit has its input moved by the `j`-th of some pairwise independent shifts.

Because of the design, no small circuit notices if `g` is blurred in all the calls. Because of the shifts, every output bit is then
likely to have a call in the hard core, which makes it a fair coin. So one hybrid argument does the work both of the derandomized
XOR lemma and of the Nisan-Wigderson generator. No expanders are needed, since there is room for exponentially many calls.
-/

noncomputable section

namespace BlackBoxHypothesis.ImpagliazzoWigderson

open Complexity Cryptography Finset
open WeakDesign (Choice)
open NisanWigderson (Seed)

variable {l q M κ T : ℕ} (g : Str l → F2) (D : Fin M × Str κ → Choice l q)

/-- The generator, with `M` output bits. -/
def generator (seed : ShiftKey l κ × Seed l q) : Str M :=
  fun i => ∑ j, g (input D (fun a => shiftOf seed.1 a.2) seed.2 (i, j))

/-- Its output if each call goes to a function that is drawn afresh from `F`. -/
def outputWith (F : Law (Str l → F2)) : Law (Str M) :=
  (unif (ShiftKey l κ)).bind fun key => (calls D (fun a => shiftOf key a.2) fun _ => F).map fun v i => ∑ j, v (i, j)

theorem law_generator : law (generator g D) = outputWith D (.pure g) := by
  simp only [outputWith, calls, Law.pi_pure]
  exact law_prod _

/-- Functions that look alike on one input give outputs that look alike. -/
theorem indist_outputWith {D : Fin M × Str κ → Choice l q} (design : IsDesign D T) {μ ν : Law (Str l → F2)} {S s : ℕ} {γ : ℝ}
    (alike : labelled μ ≈[S, γ] labelled ν) (room : s + M * 2 ^ κ + M * 2 ^ κ * (T * (l + 2)) ≤ S) :
    outputWith D μ ≈[s, (M * 2 ^ κ : ℕ) * γ] outputWith D ν := by
  have count : Fintype.card (Fin M × Str κ) = M * 2 ^ κ := by simp
  have xors : HasCirc (fun (v : Fin M × Str κ → F2) i => ∑ j, v (i, j)) (M * 2 ^ κ) :=
    (HasCirc.pi_const fun i => HasCirc.sum (s := 0) univ fun j _ => (IsProj.apply (i, j)).hasCirc).mono (by simp)
  rw [← count] at room xors ⊢
  exact Indist.bind _ fun key => (indist_calls _ design alike room).map xors le_rfl

/-- With a blurred function, the output is close to uniform. -/
theorem close_outputWith_blur (H : Core l) {δ : ℝ} (pos : 0 < δ) (dense : δ ≤ H.density) :
    Close (M * (6 / (2 ^ κ * δ))) (outputWith D (H.blur g)) (unif (Str M)) := by
  -- For a fixed seed, the output bits are independent.
  have independent : outputWith D (H.blur g) = (unif (Seed l q)).bind fun z => (unif (ShiftKey l κ)).bind fun key =>
      Law.pi fun i => ((H.blur g).iid (Str κ)).map fun f => ∑ j, f j (input D (fun a => shiftOf key a.2) z (i, j)) := by
    rw [Law.bind_comm]
    refine Law.bind_congr _ fun key => Law.ext' fun φ => ?_
    simp only [calls, Law.pi_map, Law.pi_uncurry fun _ : Fin M × Str κ => H.blur g, Law.ex_bind, Law.ex_map, ex_law]
    exact Law.ex_comm ..
  have uniform : unif (Str M) = (unif (Seed l q)).bind fun _ => (unif (ShiftKey l κ)).bind fun _ => Law.pi fun _ => unif F2 := by
    rw [Law.bind_const, Law.bind_const, unif_fun]
  rw [independent, uniform]
  refine Close.bind _ fun z => (Close.bind_ex _ fun key => Close.pi fun i => H.close_xor g _).mono ?_
  rw [Law.ex_sum]
  exact (sum_le_sum fun i _ => ex_miss_le (fun x => ⟨H.nonneg x, H.le_one x⟩) pos dense fun j t => z (t, D (i, j) t)).trans
    (by simp)

/-- **The generator is pseudorandom.** The exponents are generous; what matters is that they are absolute constants. -/
theorem pseudorandom_generator {g : Str l → F2} {D : Fin M × Str κ → Choice l q} (hard : MildlyHard g (M ^ 46) (1 / (4 * M)))
    (design : IsDesign D (M ^ 6)) (width : 2 ^ κ = M ^ 4) (short : l + 2 ≤ M) (large : 32 ≤ M) :
    Pseudorandom (law (generator g D)) M (1 / M) := by
  have large' : (32 : ℝ) ≤ M := by exact_mod_cast large
  have pos : (0 : ℝ) < M := by linarith
  have lower (a b : ℕ) (lt : a < b := by norm_num) : M ^ a * 32 ≤ M ^ b :=
    (Nat.mul_le_mul_left _ large).trans (Nat.pow_le_pow_right (by omega) lt)
  have boosting : M ^ 15 * (M ^ 13 + 1) + (M ^ 15 + 2) ^ 3 ≤ M ^ 46 := by
    linarith [lower 0 46, lower 15 46, lower 28 46, lower 30 46, lower 45 46]
  have tables : M + M * 2 ^ κ + M * 2 ^ κ * (M ^ 6 * (l + 2)) ≤ M ^ 13 :=
    calc _ ≤ M + M * M ^ 4 + M * M ^ 4 * (M ^ 6 * M) := by rw [width]; gcongr
      _ ≤ _ := by linarith [lower 1 13, lower 5 13, lower 12 13]
  obtain ⟨H, dense, alike⟩ := MildlyHard.exists_core (γ := 1 / M ^ 7) (fun C hC => hard C (hC.mono boosting)) (by positivity) <|
    calc (1 : ℝ) < M := by linarith
      _ = _ := by push_cast; field_simp
  rw [Pseudorandom, law_generator]
  refine ((indist_outputWith design alike tables).trans (close_outputWith_blur g D H (by positivity) dense).indist).mono
    le_rfl ?_
  have width' : (2 : ℝ) ^ κ = M ^ 4 := by exact_mod_cast width
  calc _ = (25 / M / M : ℝ) := by push_cast; rw [width']; field_simp; norm_num
    _ ≤ 1 / M := by gcongr; exact (div_le_one pos).2 (by linarith)

/-- The generator takes polynomial time, given the truth table of `g` and the design. -/
theorem ptime_generator {α : Type} {e : α → Tree} {l q M κ : α → ℕ} {g : ∀ a, Str (l a) → F2}
    {D : ∀ a, Fin (M a) × Str (κ a) → Choice (l a) (q a)} {seed : ∀ a, ShiftKey (l a) (κ a) × Seed (l a) (q a)} (hl : PTime e l)
    (hM : PTime e M) (hκ : PTime e κ) (columns : Listed e fun a => Str (κ a)) (hg : PTime e g) (hD : PTime e D)
    (hseed : PTime e seed) : PTime e fun a => generator (g a) (D a) (seed a) := by
  unfold generator input shiftOf hankel
  polytime

end BlackBoxHypothesis.ImpagliazzoWigderson
