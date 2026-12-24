import WorstCaseEquivalence.Scheme.Lossy
import WorstCaseEquivalence.Background.PolyTime
import Shared.Cryptography.Approximate.Permutations

/-! Randomized algorithms that run a test on a batch of matrices. -/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography

variable {α : Type} (e : α → Tree) {n : α → ℕ} (ι : α → Type) [∀ a, Fintype (ι a)] [∀ a, Coded (ι a)] {X Y Z : α → Type}
  [∀ a, Coded (X a)] [∀ a, Coded (Y a)] [∀ a, Coded (Z a)]

/-- `f a T` is the output of an algorithm that draws a plan, runs the test `T` on one matrix for each `i : ι a`, and draws a
conclusion. Apart from the test, all this takes polynomial time. -/
def PQueries (f : ∀ a, Test (n a) → Law (Y a)) : Prop :=
  ∃ (Plan : α → Type) (_ : ∀ a, Coded (Plan a)) (plan : ∀ a, Law (Plan a)) (ask : ∀ a, Plan a → ι a → KeyMatrix (n a))
    (conclude : ∀ a, Plan a → (ι a → F2) → Y a),
    PApprox e plan ∧ (PTime (ext e Plan) fun p => ask p.1 p.2) ∧
    (PTime (ext (ext e Plan) fun p => ι p.1 → F2) fun p => conclude p.1.1 p.1.2 p.2) ∧
    ∀ a T, f a T = (plan a).bind fun p => (Law.pi fun i => T (ask a p i)).map (conclude a p)

variable {e ι}

/-- A randomized step before the algorithm. -/
theorem PQueries.bind {μ : ∀ a, Law (X a)} {f : ∀ p : Σ a, X a, Test (n p.1) → Law (Y p.1)} (hμ : PApprox e μ)
    (hf : PQueries (ext e X) (fun p => ι p.1) f) : PQueries e ι fun a T => (μ a).bind fun x => f ⟨a, x⟩ T := by
  obtain ⟨Plan, _, plan, ask, conclude, hplan, hask, hconclude, eq⟩ := hf
  have regroup := ptree_ext_sigma (e := e) (δ := fun a x => Plan ⟨a, x⟩)
  refine ⟨fun a => Σ x, Plan ⟨a, x⟩, inferInstance, fun a => (μ a).bind fun x => (plan ⟨a, x⟩).map fun p => ⟨x, p⟩,
    fun a p => ask ⟨a, p.1⟩ p.2, fun a p => conclude ⟨a, p.1⟩ p.2, hμ.bind (hplan.map (by ptime)), ?_, ?_,
    fun a T => by simp only [eq]; rfl⟩
  · exact hask.pull (fun p : Σ a, Σ x, Plan ⟨a, x⟩ => ⟨⟨p.1, p.2.1⟩, p.2.2⟩) regroup
  · exact hconclude.pull (fun p : Σ p : Σ a, Σ x, Plan ⟨a, x⟩, ι p.1 → F2 => ⟨⟨⟨p.1.1, p.1.2.1⟩, p.1.2.2⟩, p.2⟩)
      (.node (regroup.pull Sigma.fst ptree_ext) PTime.var)

/-- A deterministic step after the algorithm. -/
theorem PQueries.map {f : ∀ a, Test (n a) → Law (Y a)} (hf : PQueries e ι f) (g : ∀ a, Y a → Z a)
    (hg : PTime (ext e Y) fun p => g p.1 p.2) : PQueries e ι fun a T => (f a T).map (g a) := by
  obtain ⟨Plan, _, plan, ask, conclude, hplan, hask, hconclude, eq⟩ := hf
  exact ⟨Plan, inferInstance, plan, ask, fun a p b => g a (conclude a p b), hplan, hask, by ptime,
    fun a T => by simp only [eq]; rfl⟩

/-- With a test that takes polynomial time, the whole algorithm does. -/
theorem PQueries.approx {f : ∀ a, Test (n a) → Law (Y a)} {T : ∀ a, Test (n a)} (hf : PQueries e ι f) (hι : Listed e ι)
    (hT : PApprox (ext e fun a => KeyMatrix (n a)) fun p => T p.1 p.2) : PApprox e fun a => f a (T a) := by
  obtain ⟨Plan, _, plan, ask, conclude, hplan, hask, hconclude, eq⟩ := hf
  simp only [eq]
  refine hplan.bind (.map (.pi (by ptime) ?_) hconclude)
  exact hT.pull (fun p : Σ p : Σ a, Plan a, ι p.1 => ⟨p.1.1, ask p.1.1 p.1.2 p.2⟩)
    (.node (ptree_ext.pull Sigma.fst ptree_ext) hask.unlam)

end WorstCaseEquivalence
