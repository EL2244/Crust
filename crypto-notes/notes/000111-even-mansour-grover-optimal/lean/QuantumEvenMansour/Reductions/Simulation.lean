import QuantumEvenMansour.Reductions.Prepared
import QuantumEvenMansour.Reductions.ClassicalStep
import QuantumEvenMansour.Reductions.Cut

/-! # Simulating an attacker with three queries for each of its own

The attacker's oracles are now functions of other permutations `ω`, and each of their values takes two lookups in `ω`.
A classical query is simulated in superposition, on a copy of the question that is never touched again. -/

noncomputable section
namespace QuantumEvenMansour.Reduction
open Equiv Matrix Finset Shared.Quantum
variable {n r q t : ℕ} {ρ ι κ Key : Type} [Fintype ι] [Fintype κ] {model : Model}
  {P : (ρ → Perm (Block n)) → Fin r → Perm (Block n)} {E : (ρ → Perm (Block n)) → Perm (Block n)}

theorem prepared_state (hP : ∀ i, Simulable (P · i)) (A : QueryAlgorithm (QueryRegister n r) Unit) (t : ℕ) :
    Prepared (3 * t) fun ω => A.state (oracle (P ω)) t := by
  induction t with
  | zero => simpa only [A.state_zero] using Prepared.start A.start_isState
  | succ t ih =>
    have queried := (ih.reorder.shift_twoLookups (a := fun ω (i : Point (Fin r) (Block n) × A.Work) => answer (P ω) i.1)
      fun i => hP i.1.1 i.1.2).reorder
    refine (queried.map (contracts_unitary (A.step_isUnitary t))).congr fun ω b => ?_
    rw [A.state_succ, oracle_mulVec]
    rfl

/-- The mixed state of an algorithm with classical queries has a purification that can be prepared. -/
theorem prepared_mixture (hP : ∀ i, Simulable (P · i)) (hE : Simulable E)
    (A : Q1Algorithm (QueryRegister n r) (Bool × Block n) (Block n)) (t : ℕ) :
    ∃ (γ : Type) (_ : Fintype γ) (ψ : (ρ → Perm (Block n)) → Ket (γ × QueryRegister n r × A.Work)), Prepared (3 * t) ψ ∧
      ∀ ω F, F 0 = 0 → mixture A (oracle (P ω)) (bothWays (E ω)) t F = ∑ g, F fun b => ψ ω (g, b) := by
  induction t with
  | zero =>
    exact ⟨Unit, inferInstance, _, (Prepared.start A.start_isState).comp Prod.snd (fun b => ((), b)) fun _ => rfl,
      fun ω F _ => by simp [mixture_zero]⟩
  | succ t ih =>
    obtain ⟨γ, _, ψ, prepared, purifies⟩ := ih
    have queried := (prepared.map (contracts_select (Copied A) unasked (Copied.once A))).shift_or_record
      (a := fun ω (i : Asked n r γ A.Work) => i.1.2.elim (answer (P ω) i.2.1) (bothWays (E ω)))
      (fun ⟨⟨_, a⟩, x, _⟩ => by cases a; exacts [hP x.1 x.2, hE _]) (·.1.2 = none)
    have regrouped : Prepared (3 * t + 3) fun ω (p : ((γ × Question n) × Block n) × QueryRegister n r × A.Work) =>
        if p.1.2 = p.1.1.2.elim 0 (bothWays (E ω)) then
          shift (response (P ω)) (fun z => if Copied A z then ψ ω (unasked z) else 0) (regroup p).1 else 0 := by
      refine (queried.comp regroup _ regroup.symm_apply_apply).congr fun ω p => ?_
      obtain ⟨⟨⟨g, _ | x⟩, y⟩, b⟩ := p <;>
        simp only [regroup, Equiv.coe_fn_mk, shift, response, Option.elim, ite_true, reduceCtorEq, ite_false]
    refine ⟨(γ × Question n) × Block n, inferInstance, _, regrouped.map
      (contracts_blocks fun h => contracts_unitary (A.step_isUnitary t (h.1.2.map fun _ => h.2))), fun ω F zero => ?_⟩
    rw [mixture_succ, purifies ω _ (by simp only [next_zero, zero, sum_const_zero])]
    simp only [fun h => deferred_step A (P ω) t (ψ ω) h (h.2 = h.1.2.elim 0 (bothWays (E ω))) fun _ => rfl]
    simp only [Fintype.sum_prod_type, apply_ite F, zero, sum_ite_eq', mem_univ, ite_true]

theorem Prepared.accepts {ψ : (ρ → Perm (Block n)) → Ket ι} (h : Prepared t ψ) {L : Key → Ket ι → Ket κ}
    (hL : ∀ K, Contracts (L K)) {p : Key → (ρ → Perm (Block n)) → ℝ} (eq : ∀ K ω, p K ω = normSq (L K (ψ ω))) :
    Accepts t p := by
  choose M contraction acts using fun K => (hL K).exists_matrix
  exact ⟨_, _, inferInstance, inferInstance, _, M, h, contraction, fun K ω => by rw [eq, ← sqLen_toReal, acts]⟩

theorem accepts_queryAlgorithm (hP : ∀ i, Simulable (P · i)) (A : QueryAlgorithm (QueryRegister n r) Unit)
    (few : A.queries ≤ q) (M : FinalMeasurement (QueryRegister n r × A.Work) Key Bool) :
    Accepts (3 * q) fun K ω => M.prob (A.state (oracle (P ω)) A.queries) K true := by
  choose L contracts born using fun K => exists_contracts_of_isEffect ((M.isPOVM K).isEffect true)
  exact ((prepared_state hP A A.queries).mono (by omega)).accepts contracts fun K _ => born K _

/-- An attacker can be simulated, provided that a table that it receives for free is fixed. -/
theorem accepts_attacker (A : Attacker n r q Key Bool model) (hP : ∀ i, Simulable (P · i)) (hE : Simulable E)
    (fixed : model = .fullCodebook → ∃ table, E = fun _ => table) :
    Accepts (3 * q) fun K ω => A.prob (P ω) (E ω) K true := by
  cases A with
  | q1 A few M =>
    obtain ⟨γ, _, ψ, prepared, purifies⟩ := prepared_mixture hP hE A A.queries
    choose L contracts born using fun K => exists_contracts_of_isEffect ((M.isPOVM K).isEffect true)
    refine (prepared.mono (by omega)).accepts (fun K => contracts_blocks fun _ : γ => contracts K) fun K ω => ?_
    rw [normSq_eq_sum_fst]
    exact (purifies ω (M.prob · K true) (measured_zero M K true)).trans (sum_congr rfl fun g _ => born K _)
  | q2 A few M =>
    exact accepts_queryAlgorithm (P := fun ω => Fin.cons (E ω) (P ω)) (Fin.cases hE hP) A few M
  | fullCodebook A few M =>
    obtain ⟨table, rfl⟩ := fixed rfl
    exact accepts_queryAlgorithm hP (A table) (few table) (M table)

end QuantumEvenMansour.Reduction
