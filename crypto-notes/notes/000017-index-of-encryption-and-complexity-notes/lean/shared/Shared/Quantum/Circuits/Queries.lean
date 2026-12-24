import Shared.Quantum.Circuits.Oracles
import Shared.Quantum.Algorithms.Realization

/-! # A circuit with oracle gates is a query algorithm

So every lower bound on queries holds for circuits, whatever their advice. -/

noncomputable section
namespace Shared.Quantum
open Matrix Function
variable {G : Set QGate} {N K R ι κ : Type} {Q : N → Type} [Fintype R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [∀ n, Fintype (Q n)] [∀ n, DecidableEq (Q n)] {P : K → Op R} {O : K → ∀ n, Op (Q n → Bool)} {c : ℕ}

protected theorem QueryImplements.onWires {U : K → Op (κ → Bool)} (h : QueryImplements P U c) (w : κ ↪ ι) :
    QueryImplements P (fun k => Quantum.onWires w (U k)) c := by
  have : Fintype {i // i ∉ Set.range w} := Fintype.ofFinite _
  let split (y : ι → Bool) : (κ → Bool) × ({i // i ∉ Set.range w} → Bool) := (y ∘ w, fun i => y i)
  have bijective : split.Bijective := by
    refine ⟨fun y x e => ?_, fun p => ⟨overwrite w p.1 (overwrite (Embedding.subtype _) p.2 fun _ => false), ?_⟩⟩
    · exact ((eq_overwrite_iff w _ y x).2 ⟨fun i hi => congrFun (congrArg Prod.snd e) ⟨i, hi⟩, congrArg Prod.fst e⟩).trans
        (overwrite_self w x)
    · exact Prod.ext (overwrite_comp ..)
        (funext fun i => (overwrite_of_notMem _ _ _ i.2).trans (overwrite_apply (Embedding.subtype _) _ _ i))
  refine ((h.kronecker_one _).submatrix (.ofBijective split bijective) (.ofBijective split bijective)).congr fun k => ?_
  ext y x
  change U k (y ∘ w) (x ∘ w) * (1 : Op _) (split y).2 (split x).2 = _
  by_cases agree : ∀ i, i ∉ Set.range w → y i = x i
  · rw [onWires_of_agree w _ agree, show (split y).2 = (split x).2 from funext fun i => agree i i.2, one_apply_eq, mul_one]
  · rw [onWires_of_not_agree w _ agree, one_apply_ne fun e => agree fun i hi => congrFun e ⟨i, hi⟩, mul_zero]

/-- If each oracle gate takes `c` queries to `P`, then the circuit takes `c` for each of its oracle gates. -/
theorem QOracleCircuit.queryImplements (hG : UnitaryGates G) (hO : ∀ n, QueryImplements P (O · n) c) (C : QOracleCircuit G Q ι) :
    QueryImplements P (fun k => C.op (O k)) (C.queries * c) := by
  induction C with
  | nil => exact (QueryImplements.const isUnitary_one).cast (by simp)
  | cons g C ih =>
    cases g with
    | gate g => exact (ih.mul_const (IsIsometry.onWires (hG _ g.mem) g.wires)).cast (by simp)
    | query n w => exact (ih.mul ((hO n).onWires w)).cast (by simp [Nat.succ_mul])

theorem OracleCircuitAlgorithm.exists_queryAlgorithm [DecidableEq R] [Nonempty R] {Out : Type}
    (A : OracleCircuitAlgorithm G Q ι Out) (hG : UnitaryGates G) (hO : ∀ n, QueryImplements P (O · n) c)
    {σ : Ket (Fin A.ancillas → Bool)} (hσ : IsState σ) (x : ι → Bool) :
    ∃ B : QueryAlgorithm R (Out → Bool), B.queries = A.circuit.queries * c ∧
      ∀ k E, B.prob (P k) E = A.probWithAdvice σ (O k) x E :=
  (A.circuit.queryImplements hG hO).exists_algorithm ((isState_ket x).sideBySide hσ) (· ∘ A.output)

end Shared.Quantum
