import QuantumOracleQueries.Fakes.Fakeable

/-!
# The thrifty Eve on a quantum computer

A circuit of standard gates cannot choose a round or a query exactly uniformly, nor apply every algebraic gate exactly. But in
polynomial time it can do both so accurately that the errors of all rounds together stay below any inverse polynomial.
-/

noncomputable section
namespace QuantumOracleQueries
open Complexity

/-- Errors in the steps of an algorithm add up. -/
theorem ClassicalQueryAlgorithm.close_run {X Y Out : Type} {B B' : ClassicalQueryAlgorithm X Y Out} {δ : ℝ}
    (queries : B'.queries = B.queries) (next : ∀ ρ, Close δ (B'.next ρ) (B.next ρ))
    (output : ∀ ρ, Close δ (B'.output ρ) (B.output ρ)) (H : X → Y) : Close ((B.queries + 1) * δ) (B'.run H) (B.run H) := by
  have views (j : ℕ) : Close (j * δ) (B'.view H j) (B.view H j) := by
    induction j with
    | zero => exact .of_eq rfl (by simp)
    | succ j ih => exact (ih.bind_bind fun ρ => (next ρ).map _).mono (by push_cast; linarith)
  rw [run, queries, add_one_mul]
  exact (views _).bind_bind output

variable {α Out : Type} [Coded α] [Coded Out] {n m Q D : α → ℕ} {A : ∀ a, Attack (BitString (n a)) (BitString (m a)) Out}

/-- In quantum polynomial time, the thrifty Eve with `Q` queries can be carried out up to an error `1 / (D + 1)`. -/
theorem Fakeable.exists_thrifty_eve (hA : Fakeable A) (hQ : PTime enc Q) (hD : PTime enc D) :
    ∃ B : ∀ a, ClassicalQueryAlgorithm (BitString (n a)) (BitString (m a)) Out, InQuantumPolyTime B ∧ ∀ a, (B a).queries = Q a ∧
      ∀ H, Close (1 / (D a + 1)) ((B a).run H) ((thriftyEve (A a).look (A a).run (Q a + 1)).run H) := by
  have ⟨hn, hm, _, run, look⟩ := hA
  have stopped := QApprox.mixture (e := ext enc fun a => List (BitString (n a) × BitString (m a))) (n := fun p => Q p.1 + 1)
    (μ := fun p j => (A p.1).fakeRun (p.2.take j)) (by ptime) run⟪fun p => ⟨p.1.1, p.1.2.take p.2⟩⟫
  -- Each of her `Q + 1` steps gets an equal share of the error.
  obtain ⟨next, hnext, closeNext⟩ := look.exists_sample (D := fun p => (Q p.1 + 1) * D p.1 + Q p.1) (by ptime)
  obtain ⟨output, houtput, closeOutput⟩ := stopped.exists_sample (D := fun p => (Q p.1 + 1) * D p.1 + Q p.1) (by ptime)
  let B (a : α) : ClassicalQueryAlgorithm _ _ Out := ⟨Q a, fun ρ => next ⟨a, ρ⟩, fun ρ => output ⟨a, ρ⟩⟩
  refine ⟨B, ⟨(hn.pair (hm.pair hQ)).polyTime, qSample_iff.1 hnext, qSample_iff.1 houtput⟩, fun a => ⟨rfl, fun H => ?_⟩⟩
  refine (ClassicalQueryAlgorithm.close_run (B := thriftyEve (A a).look (A a).run (Q a + 1)) (B' := B a)
    (δ := 1 / (((Q a + 1) * D a + Q a : ℕ) + 1)) rfl (fun ρ => closeNext ⟨a, ρ⟩) (fun ρ => closeOutput ⟨a, ρ⟩) H).mono
    (le_of_eq ?_)
  simp only [thriftyEve, Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

end QuantumOracleQueries
