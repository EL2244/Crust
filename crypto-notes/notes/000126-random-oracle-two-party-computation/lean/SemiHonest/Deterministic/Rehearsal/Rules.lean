import SemiHonest.Deterministic.Tests
import Shared.Probability.Concentration.Hoeffding

/-!
# Building tests from tests

Tests can be negated, mixed, and run one after another. Many runs of one test estimate its acceptance probability.
-/

noncomputable section
namespace SemiHonest.Deterministic
open Finset

variable {Z V M α : Type} {t t' s s' : ℕ}

/-- Within the event that `F` accepts, no test with `t` messages and `s` queries tells `μ` from `ν` with advantage above `η`. -/
def AlikeOn (F : Run Z V M → ℝ) (t s : ℕ) (η : ℝ) (μ ν : Law (Run Z V M)) : Prop :=
  ∀ h, Test t s h → |(μ.ex fun ω => F ω * h ω) - ν.ex fun ω => F ω * h ω| ≤ η

theorem AlikeOn.refl {F : Run Z V M → ℝ} {η : ℝ} {μ : Law (Run Z V M)} (h : 0 ≤ η) : AlikeOn F t s η μ μ :=
  fun _ _ => by simpa

namespace Test
variable {g g' : Run Z V M → ℝ}

theorem nonneg (h : Test t s g) (ω : Run Z V M) : 0 ≤ g ω := by
  obtain ⟨_, cheap, e⟩ := h
  exact e ω ▸ (cheap _).nonneg _

theorem le_one (h : Test t s g) (ω : Run Z V M) : g ω ≤ 1 := by
  obtain ⟨_, cheap, e⟩ := h
  exact e ω ▸ (cheap _).le_one _

theorem mono (h : Test t s g) (ht : t ≤ t') (hs : s ≤ s') : Test t' s' g := by
  obtain ⟨g₀, cheap, e⟩ := h
  exact ⟨fun l => g₀ (l.take t), fun _ => (cheap _).mono hs, fun ω => by simp [e, List.take_take, ht]⟩

theorem congr (h : Test t s g) (e : ∀ ω, g ω = g' ω) : Test t s g' := funext e ▸ h

theorem const {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : Test t s fun _ : Run Z V M => c :=
  ⟨_, fun _ => .const h0 h1, fun _ => rfl⟩

theorem mix (μ : Law α) {g : α → Run Z V M → ℝ} (h : ∀ a, Test t s (g a)) : Test t s fun ω => μ.ex (g · ω) := by
  choose g₀ cheap e using h
  exact ⟨_, fun l => .mix μ (cheap · l), by simp [e]⟩

variable [Finite V]

theorem mul (h : Test t s g) (h' : Test t s' g') : Test t (s + s') fun ω => g ω * g' ω := by
  obtain ⟨_, cheap, e⟩ := h
  obtain ⟨_, cheap', e'⟩ := h'
  exact ⟨_, fun l => (cheap l).mul (cheap' l), by simp [e, e']⟩

theorem one_sub (h : Test t s g) : Test t s fun ω => 1 - g ω := by
  obtain ⟨_, cheap, e⟩ := h
  exact ⟨_, fun l => (cheap l).one_sub, by simp [e]⟩

private theorem cheap_iid {F : (Z → V) → Law α} (h : Cheap s F) (N : ℕ) : Cheap (N * s) fun H => (F H).iid (Fin N) := by
  induction N with
  | zero => exact (Cheap.const (.pure Fin.elim0)).congr fun H => (Law.pi_of_isEmpty _ _).symm
  | succ N ih =>
    exact ((h.bind fun a => ih.map (Fin.cons (α := fun _ => α) a)).mono (by rw [Nat.succ_mul]; omega)).congr
      fun H => (Law.pi_finCons fun _ => F H).symm

/-- With `N` runs of a test, one can tell whether its acceptance probability is below or above `c`, unless it is within `gap`
of `c`. -/
theorem estimate (h : Test t s g) (c : ℝ) {gap ζ : ℝ} {N : ℕ} (hgap : 0 < gap) (hζ : 0 < ζ) (many : 1 ≤ N * gap ^ 2 * ζ) :
    ∃ L, Test t (N * s) L ∧ ∀ ω, (g ω ≤ c - gap → 1 - ζ ≤ L ω) ∧ (c + gap ≤ g ω → L ω ≤ ζ) := by
  obtain ⟨g₀, cheap, e⟩ := h
  choose F cheap eF using cheap
  let frequency (x : Fin N → Bool) : ℝ := #{i | x i = true} / N
  have rarely (μ : Law Bool) : ((μ.iid (Fin N)).pr fun x => gap ≤ |frequency x - μ.pr (· = true)|) ≤ ζ := by
    have := Law.hoeffding_frequency (ι := Fin N) (μ := μ) (· = true) hgap.le
    simp only [Fintype.card_fin] at this
    refine this.trans ?_
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    nlinarith [Real.add_one_le_exp (2 * N * gap ^ 2)]
  refine ⟨fun ω => ((F (ω.1.take t) ω.2).iid (Fin N)).pr (frequency · < c),
    ⟨fun l H => ((F l H).iid (Fin N)).pr (frequency · < c),
      fun l => ⟨_, (cheap_iid (cheap l) N).map fun x => decide (frequency x < c), by simp⟩, fun _ => rfl⟩, fun ω => ?_⟩
  rw [e, eF]
  refine ⟨fun low => ?_, fun high => (Law.pr_mono _ fun x hx => ?_).trans (rarely _)⟩
  · rw [sub_le_comm, ← Law.pr_not]
    exact (Law.pr_mono _ fun x hx => le_abs.2 (.inl (by linarith [not_lt.1 hx]))).trans (rarely _)
  · exact le_abs.2 (.inr (by linarith))

end Test

theorem AlikeOn.mono {F : Run Z V M → ℝ} {η : ℝ} {μ ν : Law (Run Z V M)} (h : AlikeOn F t' s' η μ ν) (ht : t ≤ t')
    (hs : s ≤ s') : AlikeOn F t s η μ ν := fun g hg => h g (hg.mono ht hs)

end SemiHonest.Deterministic
