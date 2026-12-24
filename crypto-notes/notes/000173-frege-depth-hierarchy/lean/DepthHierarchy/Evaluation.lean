import DepthHierarchy.Trees
import DepthHierarchy.Formulas.Lift
/-!
# One level for each lift (Section 15.1)

All the lower bounds use this file. Each of them regards the formulas of a proof as the gates of a circuit. Undoing one lift
replaces one more level of these gates by shallow decision trees.
-/
namespace DepthHierarchy
open ProofSystems Complexity
variable {U V W G : Type}

/-- The gates of level 0 are decision trees. Every other gate is a DNF in gates of lower levels: `Fires g L` says that the
values of gates listed in `L` make `g` true. -/
structure Layers (U G : Type) where
  level : G → ℕ
  input : G → DecisionTree U Bool
  Fires : G → Set (Literal G) → Prop
  layered : ∀ g L L', 0 < level g → (∀ l : Literal G, level l.1 < level g → l ∈ L → l ∈ L') → Fires g L → Fires g L'
  /-- The gates that have to be evaluated. -/
  gates : Finset G

/-- A `D`-evaluation of the first `j` levels over `τ` (Definition 15.1), together with the projection that led to `τ` from the
original CNF `Φ`. -/
structure Evaluation (C : Layers U G) (Φ : CNF U) (τ : CNF V) (j D : ℕ) where
  σ : Projection U V
  preserves : σ.Preserves Φ τ
  tree : G → DecisionTree V Bool
  shallow : ∀ g, (tree g).depth ≤ D
  inputs : ∀ g, C.level g = 0 → ∀ π b, Reaches (tree g) π b ↔ Reaches (C.input g) (σ.pull π) b
  decides : ∀ g ∈ C.gates, 0 < C.level g → C.level g ≤ j → LocallyDecides τ (tree g) fun π => C.Fires g (known tree π)

namespace Evaluation
variable {C : Layers U G} {Φ : CNF U} {j k w D S : ℕ}

/-- Level 0 is already made of trees. -/
def initial {τ : CNF V} (σ : Projection U V) (hσ : σ.Preserves Φ τ) (hk : ∀ g, (C.input g).depth ≤ k) :
    Evaluation C Φ τ 0 k where
  σ := σ
  preserves := hσ
  tree g := σ.tree (C.input g)
  shallow g := (σ.depth_tree _).trans (hk g)
  inputs _ _ := σ.reaches_tree _
  decides _ _ h h' := by omega

/-- **Lemma 15.2.** The gates of the next level are narrow DNFs, so one projection turns them all into trees. -/
theorem extend {τ' : CNF W} {τ : CNF V} (E : Evaluation C Φ τ' j k) (few : C.gates.card ≤ S)
    (narrow : ∀ g ∈ C.gates, Narrow w (C.Fires g)) (switch : Switches τ' τ S (w * k) D) (hk : k ≤ D) :
    Nonempty (Evaluation C Φ τ (j + 1) D) := by
  classical
  obtain ⟨ρ, hρ, collapse⟩ := switch G C.gates (fun g π => C.Fires g (known E.tree π)) few
    fun g hg => (narrow g hg).comp_known E.shallow
  choose new new_shallow new_decides using collapse
  let T g := if h : g ∈ C.gates ∧ C.level g = j + 1 then new g h.1 else ρ.tree (E.tree g)
  have old : ∀ g, C.level g ≤ j → ∀ π b, Reaches (T g) π b ↔ Reaches (E.tree g) (ρ.pull π) b := fun g hg π b => by
    rw [show T g = _ from dite_eq_right (by omega), ρ.reaches_tree]
  refine ⟨E.σ.andThen ρ, fun π hπ => ?_, T, fun g => ?_, fun g hg π b => ?_, fun g hg pos low π hπ b hb => ?_⟩
  · simpa using E.preserves _ (hρ π hπ)
  · simp only [T]
    split
    · exact new_shallow _ _
    · exact (ρ.depth_tree _).trans ((E.shallow g).trans hk)
  · rw [old g (by omega), E.inputs g hg, Projection.pull_andThen]
  · have same : C.Fires g (known E.tree (ρ.pull π)) ↔ C.Fires g (known T π) :=
      ⟨C.layered g _ _ pos fun l hl => (old l.1 (by omega) π l.2).2,
        C.layered g _ _ pos fun l hl => (old l.1 (by omega) π l.2).1⟩
    refine Iff.trans ?_ same
    by_cases top : C.level g = j + 1
    · rw [show T g = _ from dite_eq_left ⟨hg, top⟩] at hb
      exact new_decides g hg π hπ b hb
    · exact E.decides g hg pos (by omega) _ (hρ π hπ) b ((old g (by omega) π b).1 hb)

/-- Undoing `d` lifts evaluates `d` more levels, and the trees keep their height. -/
theorem descend {q M : ℕ} {τ : ThreeCNF} (few : C.gates.card ≤ S) (narrow : ∀ g ∈ C.gates, Narrow w (C.Fires g))
    (switch : ∀ τ : ThreeCNF, Switches (lift q M τ).toCNF τ.toCNF S (w * D) D) (d : ℕ)
    (E : Evaluation C Φ (liftTimes q M τ d).toCNF j D) : Nonempty (Evaluation C Φ τ.toCNF (j + d) D) := by
  induction d generalizing j with
  | zero => exact ⟨E⟩
  | succ d ih =>
    obtain ⟨E'⟩ := E.extend few narrow (switch (liftTimes q M τ d)) le_rfl
    rw [← Nat.add_assoc, Nat.add_right_comm]
    exact ih E'

end Evaluation
end DepthHierarchy
