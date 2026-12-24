import SymmetricActions.Outline
import SymmetricActions.Clusters
import Shared.Complexity.PolyTime.Calculus.MoreLists

/-! # Keeping the usable layouts

The parties list candidates without any care, and throw away those that are not layouts of the right size. -/

noncomputable section
namespace SymmetricActions.Layouts
open Complexity

/-- From any explicit candidates one gets a usable list, which has all the valid ones with at most `w n` points. -/
theorem exists_usable {d w : ℕ → ℕ} {candidates : ∀ n, List (Layout n)} (hd : PTime enc d) (hw : PTime (clock d) w)
    (listed : PTime (clock d) candidates) (ζ r : ℕ) :
    ∃ layouts, Usable d layouts ∧ (∀ n, ∀ L ∈ layouts n, L.points.card ≤ w n) ∧
      ∀ n, ∀ L ∈ candidates n, L.Valid → L.ζ ≤ ζ → n ≤ L.cells.length ^ r → (L.points ∪ L.rest)ᶜ.card ≤ d n →
        L.points.card ≤ w n → L ∈ layouts n := by
  classical
  have hn := ptime_degree (d := d)
  have slack : PTime (clock d) d := hd.pull (fun n => n) hn
  have valid : PDec (ext (clock d) Layout) fun p => p.2.Valid :=
    PDec.congr (p := fun p => (∀ i j k l, p.2.anchor i k = p.2.anchor j l → i = j ∧ k = l) ∧ p.2.cells.Pairwise Disjoint ∧
      (∀ V ∈ p.2.cells, ∀ i k, p.2.anchor i k ∉ V) ∧ p.2.rest.Nonempty) (by ptime)
      fun _ => ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩
  refine ⟨fun n => (candidates n).filter fun L => L.Valid ∧ L.ζ ≤ ζ ∧ n ≤ L.cells.length ^ r ∧
    (L.points ∪ L.rest)ᶜ.card ≤ d n ∧ L.points.card ≤ w n, ⟨hd, by ptime, ⟨ζ, r, ?_⟩, ?_⟩, ?_, ?_⟩
  all_goals
    simp only [List.mem_filter, decide_eq_true_eq]
    intro n L
    tauto

end SymmetricActions.Layouts
