import PlantedXor.Hybrids.Basic

/-!
# From a sequence of hybrids to a reduction (rule (Advantage) and Lemma 16.2)

If two laws are connected by a sequence of hybrids, then *any* test that tells them apart also tells a planted instance
from a uniform one, after an efficient map has been applied to the instance. The test is run once, as a black box.

The reason is that the difference of the two laws telescopes into a sum of polynomially many steps.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter Finset

variable {D : ℕ} {α : Type} [Setting D α] {X Y Z : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] [∀ a, Coded (Z a)]

/-- How much larger the mean of `φ` is on a planted instance than on a uniform one, for strings of `q ^ w` bits. -/
def gap (w : ℕ) (a : α) (φ : Instance (q a ^ w) (strings w a) → ℝ) : ℝ :=
  (planted (q a ^ w) (strings w a) (summands w a)).ex φ - (unif _).ex φ

/-- `Δ a x φ`, as a function of the input `x` and the test `φ`, is a sum of hybrid steps. -/
inductive SumOfSteps : (∀ a, X a → (Y a → ℝ) → ℝ) → Prop
  | statistical {Δ : ∀ a, X a → (Y a → ℝ) → ℝ} {N : α → ℕ} : PBound code N →
    (∀ a x φ, (∀ y, 0 ≤ φ y) → (∀ y, φ y ≤ 1) → |Δ a x φ| ≤ N a / 2 ^ q a) → SumOfSteps Δ
  | computational {w : ℕ} {I : α → Type} [∀ a, Coded (I a)] [∀ a, Fintype (I a)]
    (f : ∀ a, X a → I a → Instance (q a ^ w) (strings w a) → Law (Y a)) :
    Admissible α w → Listed code I → Sampled₃ f → SumOfSteps fun a x φ => ∑ i, gap w a fun H => (f a x i H).ex φ
  | neg {Δ} : SumOfSteps Δ → SumOfSteps fun a x φ => -Δ a x φ
  | add {Δ Δ'} : SumOfSteps Δ → SumOfSteps Δ' → SumOfSteps fun a x φ => Δ a x φ + Δ' a x φ

namespace SumOfSteps
variable {Δ Δ' : ∀ a, X a → (Y a → ℝ) → ℝ}

theorem congr (h : SumOfSteps Δ) (eq : ∀ a x φ, Δ' a x φ = Δ a x φ) : SumOfSteps Δ' :=
  (funext fun a => funext fun x => funext (eq a x) : Δ' = Δ) ▸ h

theorem sum {n : α → ℕ} {Δ : ∀ a, X a × Fin (n a) → (Y a → ℝ) → ℝ} (h : SumOfSteps Δ) (hn : PTime code n) :
    SumOfSteps fun a x φ => ∑ k, Δ a (x, k) φ := by
  induction h with
  | statistical hN small =>
    refine statistical (hn.pbound.mul hN) fun a x φ h0 h1 =>
      (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => small a (x, k) φ h0 h1).trans_eq ?_)
    simp [mul_div_assoc]
  | @computational w I _ _ f hw hI hf =>
    exact (computational (I := fun a => Fin (n a) × I a) (fun a x i H => f a (x, i.1) i.2 H) hw (by fast) (by fast)).congr
      fun a x φ => by rw [Fintype.sum_prod_type]
  | neg _ ih => exact ih.neg.congr fun _ _ _ => sum_neg_distrib ..
  | add _ _ ih ih' => exact (ih.add ih').congr fun _ _ _ => sum_add_distrib

theorem average (h : SumOfSteps Δ) {ρ : ∀ a, Z a → Law (X a)} (hρ : Sampled ρ) :
    SumOfSteps fun a z φ => (ρ a z).ex fun x => Δ a x φ := by
  induction h with
  | statistical hN small => exact statistical hN fun a z φ h0 h1 => Law.abs_ex_le_const _ fun x => small a x φ h0 h1
  | computational f hw hI hf =>
    refine (computational (fun a z i H => (ρ a z).bind fun x => f a x i H) hw hI (by fast)).congr fun a z φ => ?_
    simp only [gap, Law.ex_sum, Law.ex_sub, Law.ex_bind]
    exact sum_congr rfl fun i _ => congrArg₂ _ (Law.ex_comm ..) (Law.ex_comm ..)
  | neg _ ih => exact ih.neg.congr fun _ _ _ => Law.ex_neg ..
  | add _ _ ih ih' => exact (ih.add ih').congr fun _ _ _ => Law.ex_add ..

theorem process (h : SumOfSteps Δ) {F : ∀ a, X a → Y a → Law (Z a)} (hF : Sampled₂ F) :
    SumOfSteps fun a x φ => Δ a x fun y => (F a x y).ex φ := by
  induction h with
  | statistical hN small =>
    exact statistical hN fun a x φ h0 h1 => small a x _ (fun _ => Law.ex_nonneg _ _ h0) fun _ => Law.ex_le_const _ h1
  | computational f hw hI hf => exact computational (fun a x i H => (f a x i H).bind fun y => F a x y) hw hI (by fast)
  | neg _ ih => exact ih.neg
  | add _ _ ih ih' => exact ih.add ih'

end SumOfSteps

/-- The difference between the two ends of a sequence of hybrids is the sum of its steps. -/
theorem Hybrid.sumOfSteps {K K' : ∀ a, X a → Law (Y a)} (h : Hybrid K K') :
    SumOfSteps fun a x φ => (K a x).ex φ - (K' a x).ex φ := by
  induction h with
  | @computational w hw =>
    exact (SumOfSteps.computational (w := w) (I := fun _ : α => Unit) (fun _ (_ _ : Unit) H => .pure H) hw (.const _)
      (by fast)).congr fun _ _ _ => by simp [gap]
  | @statistical X Y _ _ K K' N hN close =>
    obtain ⟨c, close⟩ := eventually_large.1 close
    refine .statistical (hN.add (.const (2 ^ 2 ^ c))) fun a x φ h0 h1 => Close.abs_ex_sub_le ?_ h0 h1
    rcases le_total c (u a) with le | le
    · exact (close a le x).mono (by gcongr; exact le_self_add)
    · refine (close_one _ _).mono ((one_le_div (by positivity)).2 ?_)
      have : 2 ^ q a ≤ N a + 2 ^ 2 ^ c := le_add_left (by unfold q; gcongr <;> norm_num)
      exact_mod_cast this
  | symm _ ih => exact ih.neg.congr fun _ _ _ => (neg_sub _ _).symm
  | trans _ _ ih ih' => exact (ih.add ih').congr fun _ _ _ => (sub_add_sub_cancel _ _ _).symm
  | chain H hn _ ih =>
    exact (ih.sum hn).congr fun a x φ =>
      ((Fin.sum_univ_eq_sum_range (fun i => (H a x i).ex φ - (H a x (i + 1)).ex φ) _).trans (sum_range_sub' _ _)).symm
  | average _ ρ hρ ih => exact (ih.average hρ).congr fun _ _ _ => by simp only [Law.ex_sub, Law.ex_bind]
  | process _ F hF ih => exact ih.process hF

/-- Polynomially many efficient maps, each of which turns an instance of planted XOR into an element of `Y`. -/
structure Reduction (Y : α → Type) [∀ a, Coded (Y a)] where
  /-- The strings have `q ^ w` bits. -/
  w : ℕ
  count : α → ℕ
  run : ∀ a, Fin (count a) → Instance (q a ^ w) (strings w a) → Law (Y a)
  admissible : Admissible α w
  ptime_count : PTime code count
  sampled : Sampled₂ run

/-- After none of the maps does the test `φ` have an advantage above `ε` for planted XOR. -/
def Reduction.Fails (R : Reduction Y) (a : α) (φ : Y a → ℝ) (ε : ℝ) : Prop :=
  ∀ i, |gap R.w a fun H => (R.run a i H).ex φ| ≤ ε

theorem SumOfSteps.exists_reductions {Δ : ∀ a, Unit → (Y a → ℝ) → ℝ} (h : SumOfSteps Δ) :
    ∃ (Rs : List (Reduction Y)) (N : α → ℕ), PBound code N ∧ ∀ a φ ε, (∀ y, 0 ≤ φ y) → (∀ y, φ y ≤ 1) → 1 / 2 ^ q a ≤ ε →
      (∀ R ∈ Rs, R.Fails a φ ε) → |Δ a () φ| ≤ N a * ε := by
  induction h with
  | @statistical Δ N hN small =>
    exact ⟨[], N, hN, fun a φ ε h0 h1 le _ => by grw [small a () φ h0 h1, div_eq_mul_one_div, le]⟩
  | @computational w I _ _ f hw hI hf =>
    obtain ⟨number, -, element⟩ := hI.exists_equivFin
    have element := element.unlam
    have count : PTime code fun a => Fintype.card (I a) := by fast
    refine ⟨[⟨w, _, fun a i H => f a () ((number a).symm i) H, hw, count, by fast⟩], _, count.pbound,
      fun a φ ε _ _ _ fails =>
        (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => ε) fun i _ => ?_).trans_eq (by simp))⟩
    simpa using fails _ (List.mem_singleton_self _) (number a i)
  | neg _ ih => simpa only [abs_neg] using ih
  | add _ _ ih ih' =>
    obtain ⟨Rs, N, hN, le⟩ := ih
    obtain ⟨Rs', N', hN', le'⟩ := ih'
    refine ⟨Rs ++ Rs', _, hN.add hN', fun a φ ε h0 h1 floor fails => ?_⟩
    obtain ⟨fails, fails'⟩ := List.forall_mem_append.1 fails
    grw [abs_add_le, le a φ ε h0 h1 floor fails, le' a φ ε h0 h1 floor fails', Nat.cast_add, add_mul]

/-- **(Advantage)** A test with values in `[0, 1]` has an advantage for `μ` and `ν` that is at most polynomially larger than
its best advantage for planted XOR after one of the reductions. -/
theorem Hybrid.exists_reductions {μ ν : ∀ a, Law (Y a)} (h : μ ≈ₕ ν) :
    ∃ (Rs : List (Reduction Y)) (N : α → ℕ), PBound code N ∧ ∀ a φ ε, (∀ y, 0 ≤ φ y) → (∀ y, φ y ≤ 1) → 1 / 2 ^ q a ≤ ε →
      (∀ R ∈ Rs, R.Fails a φ ε) → |(μ a).ex φ - (ν a).ex φ| ≤ N a * ε :=
  (Hybrid.sumOfSteps h).exists_reductions

end PlantedXor
