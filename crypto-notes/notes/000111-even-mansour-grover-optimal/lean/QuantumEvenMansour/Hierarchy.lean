import Shared.Quantum.Algorithms.Oracles
import Shared.Quantum.Algorithms.Realization
import QuantumEvenMansour.Reductions.Outcomes

/-! # Each model is at least as strong as the one before

This is a test of the definitions, and the security theorems do not use it. In particular, a `Q1Algorithm` can do nothing
that a standard query algorithm cannot do with as many queries. -/

noncomputable section
namespace QuantumEvenMansour
open Equiv Matrix Finset Shared.Quantum Reduction
open scoped Kronecker ComplexOrder
variable {n r q : ℕ} {Hint Out : Type} [Fintype Out]

namespace Hierarchy
variable {γ ι κ K Q : Type} [Fintype γ] [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype Q] [DecidableEq Q]

theorem braket_eq_sum_proj (f : κ → γ) (u v : Ket κ) :
    braket u v = ∑ a, braket (proj (f · = a) *ᵥ u) (proj (f · = a) *ᵥ v) := by
  classical
  simp only [braket_def, proj_mulVec]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp

/-- The measurement `M`, beside a register `γ` that it ignores. -/
def ignoring (γ : Type) [Fintype γ] [DecidableEq γ] (M : FinalMeasurement κ Hint Out) :
    FinalMeasurement (γ × κ) Hint Out where
  effect hint out := (1 : Op γ) ⊗ₖ M.effect hint out
  isPOVM hint := by
    refine ⟨fun out => (isEffect_one.kronecker ((M.isPOVM hint).isEffect out)).posSemidef,
      Eq.trans ?_ ((congrArg ((1 : Op γ) ⊗ₖ ·) (M.isPOVM hint).sum_eq_one).trans one_kronecker_one)⟩
    ext ⟨g, i⟩ ⟨g', i'⟩
    simp only [Matrix.sum_apply, kronecker_apply, mul_sum]

theorem exists_ignoring (γ : Type) [Fintype γ] [DecidableEq γ] (M : FinalMeasurement κ Hint Out) :
    ∃ M' : FinalMeasurement (γ × κ) Hint Out, ∀ v hint out, M'.prob v hint out = ∑ g, M.prob (fun i => v (g, i)) hint out :=
  ⟨ignoring γ M, fun v hint out => by
    simp only [ignoring, FinalMeasurement.prob, expectation_ketbra, braket_eq_sum_fst, one_kronecker_mulVec, Complex.re_sum]⟩

/-- Any state that `t` queries can reach is reached by an algorithm, as far as measurements can tell. -/
theorem exists_algorithm [Nonempty Q] [Nonempty κ] {O : K → Op Q} {t : ℕ} {φ : Ket ι} {ψ : K → Ket κ}
    (h : Converts O t (fun _ => φ) ψ) (state : IsState φ) (M : FinalMeasurement κ Hint Out) :
    ∃ (A : QueryAlgorithm Q Unit) (M' : FinalMeasurement (Q × A.Work) Hint Out), A.queries = t ∧
      ∀ k hint out, M'.prob (A.state (O k) A.queries) hint out = M.prob (ψ k) hint out := by
  obtain ⟨size, run⟩ := QuerySteps.exists_run h
  obtain ⟨b⟩ : Nonempty (Q × Fin (size + 1) × κ) := inferInstance
  obtain ⟨V, step, hV, hstep, reaches⟩ := run (Fin (size + 1) × κ)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact size.le_succ.trans (Nat.le_mul_of_pos_right _ Fintype.card_pos))
    (fun _ => ket b) (fun k => tensor (ket b.1) (tensor (ket 0) (ψ k)))
    (funext₂ fun _ _ => (isState_ket b).braket_self.trans state.braket_self.symm)
    (funext₂ fun _ _ => by simp only [Shared.Quantum.gram, braket_tensor, (isState_ket _).braket_self, one_mul])
  obtain ⟨M₁, first⟩ := exists_ignoring (Fin (size + 1)) M
  obtain ⟨M₂, second⟩ := exists_ignoring Q M₁
  have single {γ ι : Type} [Fintype γ] [DecidableEq γ] [Fintype ι] [DecidableEq ι] (M : FinalMeasurement ι Hint Out) (g₀ : γ)
      (v : Ket ι) (hint out) : ∑ g, M.prob (fun i => tensor (ket g₀) v (g, i)) hint out = M.prob v hint out := by
    rw [Fintype.sum_eq_single g₀ fun g ne => by simp only [tensor_apply, ket_of_ne ne, zero_mul]; exact measured_zero M _ _]
    simp only [tensor_apply, ket_self, one_mul]
  refine ⟨⟨Fin (size + 1) × κ, t, V *ᵥ ket b, hV.isState_mulVec (isState_ket b), step, hstep, fun _ => ()⟩, M₂, rfl,
    fun k hint out => (congrArg (M₂.prob · hint out) (reaches k)).trans ?_⟩
  exact (second _ hint out).trans ((single M₁ _ _ hint out).trans ((first _ hint out).trans (single M _ _ hint out)))

/-- The rounds and the cipher. -/
abbrev World (n r : ℕ) : Type := (Fin r → Perm (Block n)) × Perm (Block n)

variable (A : Q1Algorithm (QueryRegister n r) (Bool × Block n) (Block n))

/-- Whatever the outcome of the measurement, the rest of the step takes one superposition query. -/
theorem converts_next (t : ℕ) (a : Option (Bool × Block n)) (ψ : World n r → Ket (QueryRegister n r × A.Work)) :
    Converts (fun w : World n r => oracle (Fin.cons w.2 w.1)) 1 (fun w => proj (A.ask · = a) *ᵥ ψ w) fun w =>
      tensor (ket (a.elim 0 (bothWays w.2))) (next A (oracle w.1) t a (a.elim 0 (bothWays w.2)) (ψ w)) := by
  cases a with
  | none =>
    have rounds : QueryImplements (fun w : World n r => oracle (Fin.cons w.2 w.1)) (fun w => oracle w.1) 1 :=
      QueryImplements.restrict (fun (w : World n r) (x : Fin (r + 1) × Bool × Block n) =>
        bothWays ((Fin.cons w.2 w.1 : Fin (r + 1) → Perm (Block n)) x.1) x.2)
        fun x : Fin r × Bool × Block n => (x.1.succ, x.2)
    refine ((rounds.kronecker_one A.Work).converts fun w => proj (A.ask · = none) *ᵥ ψ w).congr
      (fun _ _ => rfl) fun w w' => ?_
    simp only [braket_tensor, Option.elim, (isState_ket _).braket_self, one_mul, next,
      IsIsometry.braket_mulVec (A.step_isUnitary _ _)]
  | some x =>
    refine ((Converts.query (fun w : World n r => oracle (Fin.cons w.2 w.1)) fun _ => ket ((0, x), 0)).tensor_left
      fun w => proj (A.ask · = some x) *ᵥ ψ w).congr (fun _ _ => ?_) fun w w' => ?_
    · rw [braket_tensor, (isState_ket _).braket_self, mul_one]
    have asked (w : World n r) : oracle (Fin.cons w.2 w.1) *ᵥ ket ((0, x), 0) = ket ((0, x), bothWays w.2 x) :=
      (basisMap_mulVec_ket _ _).trans (by simp only [zero_add, Fin.cons_zero])
    simp only [asked, braket_tensor, braket_ket_left, ket_apply, Prod.mk.injEq, true_and, Option.elim, next]
    split_ifs with same
    · rw [same, IsIsometry.braket_mulVec (A.step_isUnitary _ _), one_mul, mul_one]
    · rw [zero_mul, mul_zero]

/-- Superposition queries reach a purification of the algorithm's mixed state. -/
theorem converts_mixture (t : ℕ) :
    ∃ (γ : Type) (_ : Fintype γ) (_ : Nonempty γ) (ψ : World n r → Ket (γ × QueryRegister n r × A.Work)),
      Converts (fun w : World n r => oracle (Fin.cons w.2 w.1)) t (fun _ => A.start) ψ ∧
      ∀ w F, F 0 = 0 → mixture A (oracle w.1) (bothWays w.2) t F = ∑ g, F fun b => ψ w (g, b) := by
  induction t with
  | zero =>
    exact ⟨Unit, inferInstance, inferInstance, fun _ p => A.start p.2,
      .of_braket_eq fun _ _ => by rw [braket_eq_sum_fst (ι := Unit), Fintype.sum_unique],
      fun w F _ => by simp [mixture_zero]⟩
  | succ t ih =>
    obtain ⟨γ, _, _, ψ, converts, purifies⟩ := ih
    refine ⟨(γ × Option (Bool × Block n)) × Block n, inferInstance, inferInstance,
      fun w p => (if p.1.2 = p.1.1.2.elim 0 (bothWays w.2) then
        next A (oracle w.1) t p.1.1.2 (p.1.1.2.elim 0 (bothWays w.2)) (fun b => ψ w (p.1.1.1, b)) else 0) p.2,
      converts.trans (.of_parts (fun h : γ × Option (Bool × Block n) => converts_next A t h.2 fun w b => ψ w (h.1, b))
        (fun w w' => ?_) fun w w' => ?_), fun w F zero => ?_⟩
    · rw [braket_eq_sum_fst (ι := γ), Fintype.sum_prod_type]
      exact sum_congr rfl fun g _ => braket_eq_sum_proj A.ask _ _
    · rw [braket_eq_sum_fst (ι := (γ × Option (Bool × Block n)) × Block n), Fintype.sum_prod_type]
      refine sum_congr rfl fun h _ => ?_
      rw [braket_eq_sum_fst (ι := Block n)]
      simp only [tensor_apply, ket_apply, ite_mul, one_mul, zero_mul, ite_apply, Pi.zero_apply]
    · rw [mixture_succ, purifies w _ (by simp only [next_zero, zero, sum_const_zero])]
      simp only [Fintype.sum_prod_type, apply_ite F, zero, sum_ite_eq', mem_univ, ite_true]

end Hierarchy
open Hierarchy

/-- An attacker in the Q1 model is matched by one in the Q2 model, with as many queries. -/
theorem q1_le_q2 (attacker : Attacker n r q Hint Out .Q1) : ∃ B : Attacker n r q Hint Out .Q2, B.prob = attacker.prob := by
  obtain ⟨A, few, M⟩ := attacker
  obtain ⟨γ, _, _, ψ, converts, purifies⟩ := converts_mixture A A.queries
  have := Classical.decEq γ
  have := A.start_isState.nonempty
  obtain ⟨M₁, ignores⟩ := exists_ignoring γ M
  obtain ⟨B, M₂, queries, same⟩ := exists_algorithm converts A.start_isState M₁
  refine ⟨.q2 B (queries.trans_le few) M₂, ?_⟩
  funext P E hint out
  exact ((same (P, E) hint out).trans (ignores _ hint out)).trans
    (purifies (P, E) (M.prob · hint out) (measured_zero M hint out)).symm

/-- An attacker in the Q2 model is matched by one that has the full codebook, with as many queries. -/
theorem q2_le_fullCodebook (hr : 1 ≤ r) (attacker : Attacker n r q Hint Out .Q2) :
    ∃ B : Attacker n r q Hint Out .fullCodebook, B.prob = attacker.prob := by
  obtain _ | ⟨A, few, M⟩ := attacker
  have simulated (E : Perm (Block n)) :
      QueryImplements (fun P : Fin r → Perm (Block n) => oracle P) (fun P => oracle (Fin.cons E P)) 1 := by
    refine (QueryImplements.affine (fun (P : Fin r → Perm (Block n)) (x : Fin r × Bool × Block n) => bothWays (P x.1) x.2)
      (fun x : Fin (r + 1) × Bool × Block n => (Fin.cases ⟨0, hr⟩ id x.1, x.2)) (fun x y => if x.1 = 0 then 0 else y)
      (fun x y z => by split_ifs <;> simp) fun x => if x.1 = 0 then bothWays E x.2 else 0).congr fun P => ?_
    refine congrArg standardOracle (funext fun ⟨i, x⟩ => ?_)
    cases i using Fin.cases <;> simp [Fin.succ_ne_zero]
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have := A.start_isState.nonempty
  choose B M' queries same using fun E => exists_algorithm
    ((A.converts (fun P : Fin r → Perm (Block n) => oracle (Fin.cons E P)) A.queries).substitute (simulated E).converts)
    A.start_isState M
  refine ⟨.fullCodebook B (fun E => by rwa [queries, one_mul]) M', ?_⟩
  funext P E hint out
  exact same E P hint out

/-- So what can be done in the Q1 model can be done in every model. -/
theorem q1_le (hr : 1 ≤ r) (model : Model) (attacker : Attacker n r q Hint Out .Q1) :
    ∃ B : Attacker n r q Hint Out model, B.prob = attacker.prob := by
  obtain ⟨B, same⟩ := q1_le_q2 attacker
  cases model
  exacts [⟨attacker, rfl⟩, ⟨B, same⟩, same ▸ q2_le_fullCodebook hr B]

end QuantumEvenMansour
