import LearningDnf.Definitions
import Shared.Complexity.Circuit.Bool
import Shared.Probability.Basic

/-! # A learner must read the point

A circuit with s gates reads at most 2s + 1 bits of the new point. If the function is one of the other bits, it can
only guess. -/

noncomputable section
namespace LearningDnf.FewInputs
open Complexity Finset
open BlockCiphers.Standard (predictionError)

variable {α β : Type} {N s : ℕ} {R R' : Finset (Fin N)}

/-- Of the point, w reads only the bits in R. -/
def Reads (R : Finset (Fin N)) (w : α × Point N → β) : Prop := ∀ a, DependsOn (fun x => w (a, x)) R

theorem Reads.mono {w : α × Point N → β} (h : Reads R w) (sub : R ⊆ R') : Reads R' w :=
  fun a => (h a).mono (coe_subset.2 sub)

theorem reads_one_more [Bits α] {w : α × Point N → F2} :
    w ∈ inputs (α × Point N) ∨ Reads R w → ∃ R', R ⊆ R' ∧ #R' ≤ #R + 1 ∧ Reads R' w := by
  rintro ((⟨_ | ⟨i, j⟩, rfl⟩ | ⟨c, rfl⟩) | reads)
  · exact ⟨R, subset_rfl, Nat.le_succ _, fun _ _ _ _ => rfl⟩
  · exact ⟨insert i R, subset_insert _ _, card_insert_le _ _,
      fun _ _ _ same => congrArg (bit j) (same i (mem_insert_self i R))⟩
  · exact ⟨R, subset_rfl, Nat.le_succ _, fun _ _ _ _ => rfl⟩
  · exact ⟨R, subset_rfl, Nat.le_succ _, reads⟩

theorem reads_few [Bits α] {P : α × Point N → Bool} (small : HasCirc P s) : ∃ R, #R ≤ 2 * s + 1 ∧ Reads R P := by
  have gates {n : ℕ} {S : Set (α × Point N → F2)} (h : AddGates (inputs (α × Point N)) n S) :
      ∃ R, #R ≤ 2 * n ∧ ∀ w ∈ S, w ∈ inputs (α × Point N) ∨ Reads R w := by
    induction h with
    | start => exact ⟨∅, by simp, fun _ => .inl⟩
    | gate op _ left right ih =>
      obtain ⟨R, few, wires⟩ := ih
      obtain ⟨R₁, sub₁, few₁, left⟩ := reads_one_more (wires _ left)
      obtain ⟨R₂, sub₂, few₂, right⟩ := reads_one_more ((wires _ right).imp_right (·.mono sub₁))
      refine ⟨R₂, by omega, ?_⟩
      rintro w (rfl | old)
      · exact .inr fun a x x' same => congrArg₂ op (left.mono sub₂ a same) (right a same)
      · exact (wires w old).imp_right fun h => (h.mono sub₁).mono sub₂
  obtain ⟨n, le, S, circuit, mem⟩ := hasCirc_F2.1 small.ofBool
  obtain ⟨R, few, wires⟩ := gates circuit
  obtain ⟨R', -, few', reads⟩ := reads_one_more (wires _ mem)
  exact ⟨R', by omega, fun a x x' same => by simpa using congrArg F2.toBool (reads a same)⟩

/-- A function that does not read bit i gets it wrong half of the time, as one sees by flipping that bit. -/
theorem pr_wrong_of_unread {g : Point N → Bool} (reads : DependsOn g R) {i : Fin N} (unread : i ∉ R) :
    ((unif (Point N)).pr fun x => g x ≠ x i) = 1 / 2 := by
  have flip : Function.Involutive fun x : Point N => Function.update x i (!x i) := fun x => by simp
  have same (x : Point N) : g (Function.update x i (!x i)) = g x :=
    reads fun j mem => Function.update_of_ne (ne_of_mem_of_not_mem mem unread) ..
  have flipped : ((unif (Point N)).pr fun x => ¬g x ≠ x i) = (unif (Point N)).pr fun x => g x ≠ x i := by
    rw [← pr_unif_comp (law_bijective flip.bijective) fun x => g x ≠ x i]
    simp [same]
  rw [Law.pr_not] at flipped
  linarith

/-- On the N functions x ↦ x i, a small circuit has a total error of nearly N/2. -/
theorem le_sum_errors {P : BlockCiphers.Standard.Learner (Point N) Bool s} (small : HasCirc P s) :
    ((N : ℝ) - (2 * s + 1)) / 2 ≤ ∑ i, predictionError P (· i) (unif (Point N)) := by
  obtain ⟨R, few, reads⟩ := reads_few small
  have guesses (i : Fin N) (unread : i ∈ Rᶜ) : 1 / 2 ≤ predictionError P (· i) (unif (Point N)) :=
    Law.const_le_ex ((unif (Point N)).iid (Fin s)) fun X => (pr_wrong_of_unread (reads _) (mem_compl.1 unread)).ge
  have many : (N : ℝ) ≤ #Rᶜ + (2 * s + 1) := mod_cast show N ≤ #Rᶜ + (2 * s + 1) by rw [card_compl, Fintype.card_fin]; omega
  calc ((N : ℝ) - (2 * s + 1)) / 2 ≤ ∑ _i ∈ Rᶜ, 1 / 2 := by rw [sum_const, nsmul_eq_mul]; linarith
    _ ≤ _ := (sum_le_sum guesses).trans (sum_le_univ_sum_of_nonneg fun _ => Law.pr_nonneg _ _)

/-- To learn all functions of one variable takes about N/2 gates. -/
theorem size_of_learner (h : Learnable (juntas 1 N) (uniformOnly N) s) : N ≤ 2 * s + 3 := by
  obtain ⟨r, A, small, learns⟩ := h
  have each (i : Fin N) := learns (· i) _ ⟨⟨{i}, le_rfl, fun _ _ same => same i (by simp)⟩, rfl⟩
  have total := ((unif (Fin (r + 1))).const_le_ex fun j => le_sum_errors (small j)).trans
    ((Law.ex_sum _ _ _).trans_le (sum_le_sum fun i _ => each i))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div] at total
  have : (N : ℝ) ≤ 2 * s + 3 := by linarith [div_self_le_one (N : ℝ)]
  exact_mod_cast this

end LearningDnf.FewInputs
