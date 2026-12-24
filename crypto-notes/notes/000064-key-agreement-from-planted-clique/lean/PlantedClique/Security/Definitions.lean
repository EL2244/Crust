import PlantedClique.Basic
import PlantedClique.Contiguity.Definitions
import Shared.LinearAlgebra.Estimates

/-!
# The two security properties of a run

An efficient statistic that is small on null runs is small on real runs (`StaysSmall`), and in a null run no efficient
statistic is correlated with Bob's sign (`SignIsHidden`). We define these properties for any laws, and show that they
pass to mixtures and to nearby laws.

A *test* of size `S` is a function `f` with `Tossable S f`: a random circuit of that size outputs a sign of mean `f x`.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Complexity

variable {X Y Ω : Type} [Bits X] [Bits Y] {S S' T : ℕ} {c c' δ δ' ε ε' : ℝ} {P P' Q Q' : Law X}

/-- Of a transcript, Alice's sign and Bob's sign, keep the first and the last. -/
def withBobsSign {V : Type} (μ : Law (V × Bool × Bool)) : Law (V × Bool) := μ.map fun r => (r.1, r.2.2)

/-- Under `P`, no test of size `S` is much larger than its root mean square under `Q`. -/
def StaysSmall (S : ℕ) (c δ : ℝ) (P Q : Law X) : Prop :=
  ∀ f : X → ℝ, Tossable S f → (P.ex fun x => |f x|) ≤ c * √(Q.ex fun x => f x ^ 2) + δ

/-- A transcript and a sign are drawn from `μ`. No test of size `S` on the transcript has a correlation above `ε` with
the sign. -/
def SignIsHidden (S : ℕ) (ε : ℝ) (μ : Law (X × Bool)) : Prop :=
  ∀ f : X → ℝ, Tossable S f → |μ.ex fun r => sgn r.2 * f r.1| ≤ ε

/-- A test is an average of circuits without coins. -/
theorem exists_circuits_of_tossable {f : X → ℝ} (test : Tossable S f) :
    ∃ circuits : Law (X → Bool), (∀ g ∈ circuits.support, HasCirc g S) ∧ f = fun x => circuits.ex fun g => sgn (g x) :=
  let ⟨circuits, small, tosses⟩ := test.toss
  ⟨circuits, fun g mem => localCirc_bool.1 (small g mem),
    funext fun x => (test.ex_sgn x).symm.trans (congrArg (Law.ex · sgn) (tosses x))⟩

theorem SignIsHidden.mono {μ : Law (X × Bool)} (h : SignIsHidden S ε μ) (size : S' ≤ S) (le : ε ≤ ε') :
    SignIsHidden S' ε' μ :=
  fun f test => (h f (test.mono size)).trans le

/-- A sign that is hidden in every part of a mixture is hidden in the whole. -/
theorem SignIsHidden.mix (π : Law Ω) {μ : Ω → Law (X × Bool)} (h : ∀ ω, SignIsHidden S ε (μ ω)) :
    SignIsHidden S ε (π.bind μ) :=
  fun f test => π.abs_ex_le_const fun ω => h ω f test

/-- A hidden sign is nearly as well hidden in a nearby law. -/
theorem SignIsHidden.of_close {μ ν : Law (X × Bool)} (h : SignIsHidden S ε μ) (close : Close δ ν μ) :
    SignIsHidden S (ε + 2 * δ) ν := fun f test => by
  have bounded (r : X × Bool) : |sgn r.2 * f r.1| ≤ 1 := by simpa [abs_mul] using test.bounded r.1
  have alike := close.abs_ex_sub_le_mul (fun r => neg_le_of_abs_le (bounded r)) fun r => le_of_abs_le (bounded r)
  linarith [h f test, (abs_sub_abs_le_abs_sub _ _).trans alike]

/-- A faint law is one on which tests stay as small as they are on uniform signs. -/
theorem Faint.staysSmall {I : Type} [Fintype I] {P : Law (I → Bool)} (h : Faint S P) :
    StaysSmall S 3 (1 / S) P (unif _) := h

namespace StaysSmall

theorem mono (h : StaysSmall S c δ P Q) (size : S' ≤ S) (cost : c ≤ c') (error : δ ≤ δ') : StaysSmall S' c' δ' P Q :=
  fun f test => (h f (test.mono size)).trans (by gcongr)

/-- The same mixture on both sides, by Jensen's inequality. -/
theorem mix (π : Law Ω) {P Q : Ω → Law X} (hc : 0 ≤ c) (h : ∀ ω ∈ π.support, StaysSmall S c δ (P ω) (Q ω)) :
    StaysSmall S c δ (π.bind P) (π.bind Q) := fun f test => by
  refine (π.ex_mono_support fun ω mem => h ω mem f test).trans ?_
  rw [π.ex_add, π.ex_const, π.ex_const_mul]
  gcongr
  exact π.jensen_sqrt fun ω _ => Law.ex_nonneg _ _ fun _ => sq_nonneg _

/-- The same random circuit is applied on both sides. -/
theorem bind (h : StaysSmall ((2 * S + 1) * (T + 1)) c δ P Q) (hc : 0 ≤ c) {K : X → Law Y} (hK : RandomCirc T K) :
    StaysSmall S c δ (P.bind K) (Q.bind K) := by
  obtain ⟨circuits, small, runs⟩ := hK
  have coins_first (P : Law X) : P.bind K = circuits.bind P.map := (P.bind_congr runs).trans (P.bind_comm _ _)
  rw [coins_first, coins_first]
  exact mix circuits hc fun g mem f test => h _ (test.call (small g mem))

/-- The first law may be replaced by one that lies below it. -/
theorem of_below (h : StaysSmall S c δ P Q) (below : Below c' δ' P' P) (hc : 0 ≤ c') :
    StaysSmall S (c' * c) (c' * δ + δ') P' Q := fun f test => by
  grw [below (|f ·|) (fun _ => abs_nonneg _) test.bounded, h f test]
  linarith

/-- The second law may be replaced by one that is close to it. -/
theorem of_close (h : StaysSmall S c δ P Q) (close : Close (ε ^ 2) Q Q') (hc : 0 ≤ c) (hε : 0 ≤ ε) :
    StaysSmall S c (δ + c * ε) P Q' := fun f test => by
  have squares := Below.of_close close (f · ^ 2) (fun _ => sq_nonneg _) fun x =>
    (sq_le_one_iff_abs_le_one _).2 (test.bounded x)
  grw [h f test, squares, one_mul, Real.sqrt_add_le, Real.sqrt_sq hε]
  linarith

end StaysSmall

end PlantedClique
