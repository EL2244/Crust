import EKEM.ChosenCiphertexts.Trees.OneWayToHiding
import EKEM.ChosenCiphertexts.Trees.Search

/-! # Comparing games (Lemma 13.1)

Two games are close if they differ only on questions that the attacker cannot predict. -/

noncomputable section
namespace EKEM
open Shared.Quantum

/-- A tree with at most `Q` queries on each branch, and its initial state. -/
structure Attacker (Q : ℕ) : Type 1 where
  Basis : Type
  [fintype : Fintype Basis]
  [decidableEq : DecidableEq Basis]
  tree : Process Basis
  start : Ket Basis
  normSq_start : normSq start = 1
  asks : tree.Asks 1 Q

attribute [instance] Attacker.fintype Attacker.decidableEq

theorem Process.Asks.superposed {ι : Type} [Fintype ι] {P : Process ι} {Q q : ℕ} (h : P.Asks 1 Q) (le : Q ≤ q) :
    P.Asks 0 q := by
  induction P generalizing Q q with
  | halt b => trivial
  | branch K _ next ih => exact fun b => ih b (h b) le
  | ask kind x next ih => obtain ⟨Q, rfl, h⟩ := h; exact ⟨q, by omega, fun y => ih y (h y) (by omega)⟩
  | superposed p next ih => obtain ⟨Q, rfl, h⟩ := h; exact ⟨q - 1, by omega, ih h (by omega)⟩

namespace Attacker
variable {Q : ℕ} (A : Attacker Q) {W W' : World} {Z Z' Y : Marks} {Ω : Type} {ε l : ℝ}

/-- The probability of the output 1. -/
def prob (W : World) : ℝ := A.tree.accepts W noMarks [] A.start

/-- The query weight of `Y` in the run with the marks `Z`. -/
def weight (W : World) (Z Y : Marks) : ℝ := A.tree.weight W Z Y [] A.start

theorem prob_mem (W : World) : A.prob W ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨A.tree.accepts_nonneg .., (A.tree.accepts_le ..).trans_eq A.normSq_start⟩

theorem weight_mono (sub : ∀ s k x, Y s k x → Z' s k x) : A.weight W Z Y ≤ A.weight W Z Z' := by
  simpa [weight] using A.tree.weight_le_sum (W := W) (Z := Z) [] A.start (Ys := fun _ : Unit => Z')
    fun s k x h => ⟨(), sub s k x h⟩

theorem weight_mem (sub : ∀ s k x, Y s k x → Z s k x) : A.weight W Z Y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨A.tree.weight_nonneg .., (A.weight_mono sub).trans <| (le_add_of_nonneg_left (A.tree.accepts_nonneg ..)).trans <|
    (A.tree.accepts_add_weight_le ..).trans_eq A.normSq_start⟩

theorem weight_congr (agree : W.AgreeOff W' Z) : A.weight W Z Y = A.weight W' Z Y := by
  rw [weight, (A.tree.run_congr agree).2, weight]

theorem weight_le_four_mul (union : ∀ s k x, Z' s k x ↔ Z s k x ∨ Y s k x) : A.weight W Z' Y ≤ 4 * A.weight W Z Y := by
  simpa [weight] using A.tree.weight_le_dist_add (W := W) [] union A.start A.start

/-- A set that is independent of the world has little weight. -/
theorem ex_weight_le (μ : Law Ω) {Y : Ω → Marks} (rare : ∀ s k x, μ.pr (Y · s k x) ≤ ε) :
    μ.ex (fun ω => A.weight W Z (Y ω)) ≤ Q * ε := by
  obtain ⟨ω⟩ := μ.nonempty
  simpa only [A.normSq_start, mul_one, weight] using A.tree.ex_weight_le (Z := Z) [] (fun _ _ => μ) (W := fun _ => W)
    ((Law.pr_nonneg ..).trans (rare [] none [])) (fun _ _ _ _ => μ.bind_const μ) (fun _ _ _ _ _ _ => rfl)
    (fun s k x _ => rare s k x) A.asks ω A.start

/-- One-way to hiding, for two worlds that both agree with a third. -/
theorem oneWayToHiding {W₀ W₁ : World} (h₀ : W₀.AgreeOff W Z) (h₁ : W₁.AgreeOff W Z) {q : ℕ} (asks : A.tree.Asks 0 q)
    (hl : 0 < l) : |A.prob W₀ - A.prob W₁| ≤ A.weight W Z Z + q * l + A.weight W Z Z / l := by
  rw [← A.weight_congr h₀]
  simpa only [A.normSq_start, mul_one, weight, prob] using
    A.tree.oneWayToHiding [] (fun s k x h => (h₁ s k x h).trans (h₀ s k x h).symm) hl asks A.start

/-- **Lemma 13.1.** The best `l` gives about `4 Q √ε`. -/
theorem close (μ : Law Ω) {W₀ W₁ : Ω → World} (W : Ω → World) (Z : Ω → Marks)
    (agree : ∀ ω ∈ μ.support, (W₀ ω).AgreeOff (W ω) (Z ω) ∧ (W₁ ω).AgreeOff (W ω) (Z ω))
    (light : μ.ex (fun ω => A.weight (W ω) noMarks (Z ω)) ≤ Q * ε) (hl : 0 < l) :
    |μ.ex (fun ω => A.prob (W₀ ω)) - μ.ex fun ω => A.prob (W₁ ω)| ≤ Q * (l + 4 * (1 + 1 / l) * ε) := by
  rw [← Law.ex_sub]
  calc _ ≤ μ.ex fun ω => Q * l + (1 + 1 / l) * (4 * A.weight (W ω) noMarks (Z ω)) := by
        refine (Law.abs_ex_le ..).trans (Law.ex_mono_support _ fun ω h => ?_)
        calc _ ≤ _ := A.oneWayToHiding (agree ω h).1 (agree ω h).2 (A.asks.superposed le_rfl) hl
          _ = Q * l + (1 + 1 / l) * A.weight (W ω) (Z ω) (Z ω) := by ring
          _ ≤ _ := by gcongr; exact A.weight_le_four_mul (by simp [noMarks])
    _ ≤ Q * l + (1 + 1 / l) * (4 * (Q * ε)) := by
        rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_const_mul]
        gcongr
    _ = _ := by ring

end Attacker

end EKEM
