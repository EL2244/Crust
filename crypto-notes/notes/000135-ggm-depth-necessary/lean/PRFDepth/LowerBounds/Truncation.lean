import PRFDepth.Background.Reductions
import Shared.Probability.Part
/-! # A generator stays fully black-box when its output is cut short -/
namespace PRFDepth
open Cryptography Filter

variable {m r M : ℕ → ℕ} {G : Construction m}

/-- Only the first `M n` bits of the output are kept. -/
abbrev Construction.truncate (G : Construction m) (le : ∀ n, M n ≤ G.outputLength n) : Construction m :=
  { G with outputLength := M, eval n f seed c := Fin.take (M n) (le n) (G.eval n f seed c) }

theorem Construction.IsPRGFrom.truncate {H : Game m} (secure : G.IsPRGFrom H) (le : ∀ n, M n ≤ G.outputLength n) :
    (G.truncate le).IsPRGFrom H := by
  intro c
  obtain ⟨R, polynomial, wins⟩ := secure c
  obtain ⟨R', polynomial', same⟩ := polynomial.imitate (G' := (G.truncate le).prgGame)
    (fun n u => (u.1, Fin.take (M n) (le n) u.2)) fun _ _ b => b
  refine ⟨R', polynomial', fun f A breaks => ?_⟩
  rw [Reduction.Wins, same]
  refine wins f _ (Frequently.mono breaks fun n large => large.trans_eq (congrArg₂ (· - ·) rfl ?_))
  refine (pr_unif_prod _).trans (.trans (Law.ex_congr _ fun c => ?_) (pr_unif_prod _).symm)
  exact (pr_unif_comp (law_restrict (Fin.castLE_injective (le n))) fun y : Str (M n) => A n (c, y) = true).symm

/-- The output is kept at some parameters, and is empty at the others. -/
abbrev Construction.onlyAt (G : Construction m) (kept : ℕ → Prop) [DecidablePred kept] : Construction m :=
  G.truncate (M := fun n => if kept n then G.outputLength n else 0) fun n => by split_ifs <;> simp

/-- An empty output takes no rounds. -/
theorem Construction.HasRounds.onlyAt (rounds : G.HasRounds r) (kept : ℕ → Prop) [DecidablePred kept] :
    (G.onlyAt kept).HasRounds fun n => if kept n then r n else 0 := by
  obtain ⟨w, l, hw, hl, within⟩ := rounds
  refine ⟨w, l, hw, hl, fun n seed c => ?_⟩
  by_cases h : kept n
  · exact ((within n seed c).map fun y (i : Fin ((G.onlyAt kept).outputLength n)) => y (i.castLE (by simp [h]))).of_le
      (by simp [h])
  · exact (InRounds.const 0).congr fun _ => funext fun i => absurd i.2 (by simp [h])

end PRFDepth
