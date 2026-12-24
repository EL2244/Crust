import Shared.Probability.Part
import ShannonKEM.Quantum.Simulation.Labels
import ShannonKEM.Quantum.Simulation.Sequence
import ShannonKEM.Quantum.Solver.Batches
/-!
# The solver as one quantum program

The solver is a classical circuit that calls for batches of runs. If a quantum program performs a batch,
then circuit and batches together are one quantum program. It restarts after each batch, so it is no deeper
than a batch. Every run gets a new label.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function
variable {B ι κ Z A : Type} {ν : ℕ} {test : Bits B → ℝ}

/-- Given `ν` labels, the program `batch` performs the test once with each of these parts of the random
function. -/
def PerformsBatch (batch : QuantumProgram solverQueries (Fin ν × Fin 396 ⊕ B) (Fin ν))
    (test : Bits B → ℝ) : Prop :=
  ∃ F : RunFunction → Bits B → Bit → ℝ,
    (∀ x b, (unif RunFunction).ex (F · x b) = if b = 1 then test x else 1 - test x) ∧
    ∀ (ω : Batch ν B) y, batch.prob (fun _ => ω.1) ω.2 y = ∏ i, F (ownFunction i ω) (commonInput ω) (y i)

/-- The program `M` has the output distribution `p`, and uses only the given labels. -/
def Realizes (M : QuantumProgram solverQueries ι κ) (labels : Finset Label)
    (p : Bits ι → Bits κ → ℝ) : Prop :=
  ∃ G : (Label → RunFunction) → Bits ι → Bits κ → ℝ, (∀ x y, (unif _).ex (G · x y) = p x y) ∧
    (∀ (R : RandomFunction) x y, M.prob (fun _ => R) x y = G (runFunction R) x y) ∧
    ∀ ρ ρ', (∀ z ∈ labels, ρ z = ρ' z) → G ρ = G ρ'

/-- A program that consists of one classical gate. -/
def oneGate (op : Bit → Bit → Bit) : QuantumProgram solverQueries Bool Unit :=
  { Wire := Unit, Qubit := Unit, output := fun _ => inr ()
    instructions := [.classical (.gate op (inl true) (inl false) (inr ()))] }

theorem oneGate_prob [Fintype (Bits Unit)] (op O x) (F : Bits Unit → ℝ) :
    ∑ m, (oneGate op).prob O x m * F m = F fun _ => op (x true) (x false) := by
  rw [← mean_output]
  refine (congrArg₂ (· * F ·) normSq_zeroState (funext fun _ => ?_)).trans (one_mul _)
  exact write_at (.start x) (w := fun _ : Unit => (inr () : Bool ⊕ Unit)) (fun _ _ _ => rfl)
    (fun _ => op (x true) (x false)) ()

/-- A value of a random function is independent of whatever does not read it. -/
theorem ex_fresh [Finite Z] [Finite A] [Nonempty A] (z : Z) (F : A → ℝ) (G : (Z → A) → ℝ)
    (unread : ∀ ρ ρ', (∀ z', z' ≠ z → ρ z' = ρ' z') → G ρ = G ρ') :
    (unif (Z → A)).ex (fun ρ => F (ρ z) * G ρ) = (unif A).ex F * (unif (Z → A)).ex G := by
  refine (congrArg (·.ex fun ρ => F (ρ z) * G ρ) ((isPart_update (K := fun _ => A) z).law_eq id)).trans ?_
  show (unif (Z → A)).ex (fun ρ => (unif A).ex fun a => F (update ρ z a z) * G (update ρ z a)) = _
  have same (ρ a) : G (update ρ z a) = G ρ := unread _ _ fun _ h => update_of_ne h ..
  simp only [same, update_self, Law.ex_mul_const, Law.ex_const_mul]

/-- So are several values, and they are independent of each other. -/
theorem ex_fresh_prod [Finite Z] [Finite A] [Nonempty A] (z : Fin ν ↪ Z) (F : Fin ν → A → ℝ)
    (G : (Z → A) → ℝ) (unread : ∀ ρ ρ', (∀ z', (∀ i, z i ≠ z') → ρ z' = ρ' z') → G ρ = G ρ')
    (s : Finset (Fin ν)) : (unif (Z → A)).ex (fun ρ => (∏ i ∈ s, F i (ρ (z i))) * G ρ) =
      (∏ i ∈ s, (unif A).ex (F i)) * (unif (Z → A)).ex G := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_mul]
  | insert i s new ih =>
    simp only [Finset.prod_insert new, mul_assoc]
    rw [← ih]
    exact ex_fresh (z i) (F i) _ fun ρ ρ' same => congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun j hj => by rw [same _ fun h => new (z.injective h ▸ hj)])
      (unread ρ ρ' fun _ other => same _ (other i).symm)

theorem exists_labels {labels : Finset Z} (enough : ν ≤ labels.card) : ∃ (z : Fin ν ↪ Z) (rest : Finset Z),
    rest ⊆ labels ∧ labels.card = rest.card + ν ∧ ∀ i, z i ∈ labels ∧ z i ∉ rest := by
  obtain ⟨e⟩ : Nonempty (Fin ν ↪ {z // z ∈ labels}) := Embedding.nonempty_of_card_le (by simpa using enough)
  let z := e.trans (Embedding.subtype _)
  have used : Finset.univ.map z ⊆ labels := fun _ h => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 h
    exact (e i).2
  exact ⟨z, labels \ Finset.univ.map z, Finset.sdiff_subset,
    by simpa using (Finset.card_sdiff_add_card_eq_card used).symm, fun i => ⟨(e i).2, by simp⟩⟩

/-- A circuit that calls for `k` batches is a program that performs `k` batches. -/
theorem PerformsBatch.solver [Fintype B] (small : Fintype.card B ≤ 2 ^ 60) (positive : 0 < ν)
    {batch : QuantumProgram solverQueries (Fin ν × Fin 396 ⊕ B) (Fin ν)} (h : PerformsBatch batch test)
    (C : BatchCircuit B κ ν ι) (labels : Finset Label) (enough : C.cost ≤ 2 ^ 66 * labels.card) :
    ∃ (M : QuantumProgram solverQueries ι κ) (k : ℕ), 2 ^ 66 * (k * ν) ≤ C.cost ∧
      M.gates ≤ k * batch.gates ∧ M.depth ≤ batch.depth ∧
      M.classicalCost ≤ k * batch.classicalCost + 5 * C.cost ∧
      Realizes M labels fun x y => C.outputs test y x := by
  induction C generalizing labels with
  | out σ =>
    refine ⟨{ Wire := Unit, Qubit := Unit, instructions := [], output := inl ∘ σ }, 0, by simp,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      fun _ x y => (BatchCircuit.out (ν := ν) σ).outputs test y x,
      fun _ _ => Law.ex_const .., fun _ x y => ?_, fun _ _ _ => rfl⟩
    rw [QuantumProgram.prob, mean_nil, normSq_zeroState, one_mul]
    exact if_congr Iff.rfl rfl rfl
  | gate op a b C ih =>
    rw [BatchCircuit.cost] at enough ⊢
    obtain ⟨rest, k, few, gates, depth, steps, G, mean, spec, reads⟩ := ih labels (by omega)
    obtain ⟨M, gates', steps', depth', spec'⟩ :=
      exists_sequence (oneGate op) (fun i => inl (cond i a b)) rest
      ⟨(·.elim (inr ()) inl), by rintro (_ | _) (_ | _) <;> simp⟩
    have tiny : (oneGate op).gates = 0 ∧ (oneGate op).depth = 0 ∧ (oneGate op).classicalCost = 1 :=
      ⟨rfl, rfl, rfl⟩
    rw [Fintype.card_bool, Fintype.card_unit] at steps'
    refine ⟨M, k, by omega, by omega, by omega, by omega,
      fun ρ x => G ρ fun o => o.elim (op (x a) (x b)) x, fun _ _ => mean _ _, fun R x y => ?_,
      fun ρ ρ' same => by simp only [reads ρ ρ' same]⟩
    rw [spec', oneGate_prob, spec]
    exact congrArg (G _ · y) (funext fun o => by cases o <;> rfl)
  | call σ C ih =>
    rw [BatchCircuit.cost] at enough ⊢
    obtain ⟨z, others, sub, count, new⟩ := exists_labels (ν := ν) (labels := labels) (by omega)
    obtain ⟨rest, k, few, gates, depth, steps, G, mean, spec, reads⟩ := ih others (by omega)
    obtain ⟨M, gates', steps', depth', spec'⟩ :=
      exists_sequence batch ((fun p => inr (z p.1 p.2)) ⧺ inl ∘ σ) rest (.refl _)
    obtain ⟨F, rate, runs⟩ := h
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at steps'
    refine ⟨M, k + 1, by rw [Nat.succ_mul k]; omega, by rw [Nat.succ_mul]; omega, by omega,
      by rw [Nat.succ_mul k]; omega,
      fun ρ x y => ∑ outcomes : Bits (Fin ν),
        (∏ i, F (ρ (z i)) (x ∘ σ) (outcomes i)) * G ρ (x ⧺ outcomes) y,
      fun x y => ?_, fun R x y => ?_, fun ρ ρ' same => by
        simp only [fun i => same _ (new i).1, reads ρ ρ' fun _ hz => same _ (sub hz)]⟩
    · rw [Law.ex_sum]
      refine Finset.sum_congr rfl fun outcomes _ => ?_
      rw [ex_fresh_prod z (fun i f => F f (x ∘ σ) (outcomes i)) (G · (x ⧺ outcomes) y) fun ρ ρ' same => by
        rw [reads ρ ρ' fun _ hz => same _ fun i h => (new i).2 (h ▸ hz)]]
      simp only [rate, mean]
    · rw [spec']
      exact Finset.sum_congr rfl fun _ _ => congrArg₂ (· * ·) (runs (R, _) _) (spec ..)

end ShannonKEM.KEM.Simulation
