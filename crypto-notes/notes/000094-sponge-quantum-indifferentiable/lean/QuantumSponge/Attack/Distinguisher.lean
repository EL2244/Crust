import QuantumSponge.Parties.Inlining
import QuantumSponge.Definitions.Constructions
import Shared.Cryptography.Definitions.Queries

/-! # Search, then test

The distinguisher runs a query algorithm against the party that it can call, measures the result, and tests it by classical hash
queries. -/

noncomputable section
namespace QuantumSponge.Attack
open Matrix Finset Shared.Quantum Distinguisher
open scoped Kronecker
variable {K F Kind W Out : Type} {R : Kind → Type} [Fintype F] [∀ κ, Fintype (R κ)] [Fintype W] {S : Party K F} {k : K}
  {O : ∀ κ, Op (R κ)} {t : ℕ}

theorem isIsometry_replicateCol {χ : Ket W} (hχ : IsState χ) : IsIsometry (replicateCol Unit fun x : W × Unit => χ x.1) := by
  ext
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, braket_def] using hχ.braket_self

/-- Starts with the state `χ`. -/
def startWith (χ : Ket W) (hχ : IsState χ) (next : Distinguisher F R (W × Unit)) : Distinguisher F R Unit :=
  isometry _ (isIsometry_replicateCol hχ) next

theorem probFrom_startWith (χ : Ket W) (hχ) (next : Distinguisher F R (W × Unit)) (ψ : Ket (Unit × S.Memory t)) :
    (startWith χ hχ next).probFrom S k O true t ψ = next.probFrom S k O true t fun x => χ x.1.1 * ψ ((), x.2) := by
  simp [startWith, probFrom_isometry, mulVec, dotProduct]

/-- With the hash queries `O`, the output is certain to be `b`. -/
def Decides (D : Distinguisher F R Unit) (O : ∀ κ, Op (R κ)) (b : Bool) : Prop :=
  ∀ (K : Type) (S : Party K F) k t ψ, D.probFrom S k O true t ψ = if b then normSq ψ else 0

theorem probFrom_observe_decides [DecidableEq W] {next : W → Distinguisher F R Unit} {b : W → Bool}
    (h : ∀ w, Decides (next w) O (b w)) (ψ : Ket ((W × Unit) × S.Memory t)) :
    (observe fun x : W × Unit => next x.1).probFrom S k O true t ψ =
      outcomeProb (fun x : W × S.Memory t => ψ ((x.1, ()), x.2)) fun x => b x.1 := by
  rw [probFrom_observe, outcomeProb_eq_sum_fst, Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  simp only [h w K S k t]
  cases b w <;> simp [normSq, Fintype.sum_prod_type]

/-- A classical test on the first bits of the hashes of the messages `msg i`. -/
theorem exists_test {Φ Msg I : Type} [DecidableEq Msg] (F : Type) [Fintype F] (C : Mode Φ Msg) (msg : I → Msg) {L : ℕ}
    (long : ∀ i, 0 < C.length (msg i)) (cheap : ∀ i, C.evaluations (msg i, 1) ≤ L) (T : Cryptography.QueryAlg I Bit Bool) :
    ∀ n, T.AtMost n → ∃ D : HashDistinguisher F Msg, D.cost 1 C.cost ≤ n * L ∧
      ∀ H, Decides D (hashQuery C.length H) (T.run fun i => H (msg i, 0)) := by
  induction T with
  | ret b => exact fun _ _ => ⟨.output b, Nat.zero_le _, fun _ _ _ _ _ _ => rfl⟩
  | ask i rest ih =>
    rintro (_ | n) short
    · exact short.elim
    choose next cost decides using fun y => ih y n (short y)
    let request : HashRegister {(msg i, 1)} := (⟨_, mem_singleton_self _⟩, 0)
    refine ⟨startWith (ket request) (isState_ket _) (.hash {(msg i, 1)} (observe fun x => next (x.1.2.bit 0))), ?_,
      fun H K S k t ψ => ?_⟩
    · rw [startWith, cost_isometry, Nat.succ_mul, add_comm]
      exact Nat.add_le_add (sup_singleton.trans_le (cheap i)) (Finset.sup_le fun _ _ => cost _)
    obtain ⟨reply, answered, bit⟩ : ∃ reply : HashRegister {(msg i, 1)},
        hashQuery C.length H _ *ᵥ ket request = ket reply ∧ reply.2.bit 0 = H (msg i, 0) :=
      ⟨_, basisMap_mulVec_ket _ _, by simp [Word.bit, request, long i]⟩
    have state (x : HashRegister {(msg i, 1)} × S.Memory t) : applyOuter (hashQuery C.length H _ ⊗ₖ (1 : Op (S.Memory t)))
        (fun y : (_ × Unit) × _ => ket request y.1.1 * ψ ((), y.2)) ((x.1, ()), x.2) = tensor (ket reply) (fun m => ψ ((), m)) x := by
      rw [← answered, ← one_mulVec fun m => ψ ((), m), ← kronecker_mulVec_tensor]
      rfl
    rw [probFrom_startWith]
    refine (probFrom_observe_decides (fun w : HashRegister {(msg i, 1)} => decides (w.2.bit 0) H) _).trans ?_
    have product := outcomeProb_tensor (ket reply) (fun m => ψ ((), m))
      (fun w => (rest (w.2.bit 0)).run (fun i => H (msg i, 0)) = true) fun _ => True
    simp only [and_true, outcomeProb_true] at product
    rw [funext state, product, outcomeProb_ket, bit, normSq_eq_sum_fst ψ, Fintype.sum_unique, ite_mul, one_mul, zero_mul]
    rfl

variable [DecidableEq F]

/-- The queries and unitaries of `A`, as a script. -/
def scriptOf (A : QueryAlgorithm F Out) : Script F (F × A.Work) := .alternate (.refl _) A.queries A.step A.step_isUnitary

theorem queries_scriptOf (A : QueryAlgorithm F Out) : (scriptOf A).queries = A.queries := Script.queries_alternate _ _ _ _

/-- The probability that the output of `A` lies in `E` when the party `S` answers its queries. -/
def probWith (A : QueryAlgorithm F Out) (S : Party K F) (k : K) (E : Out → Prop) : ℝ :=
  outcomeProb ((scriptOf A).run S k 0 *ᵥ tensor A.start (ket S.start)) fun x => E (A.output x.1)

theorem probWith_memoryless (A : QueryAlgorithm F Out) (P : K → Op F) (k : K) (E : Out → Prop) :
    probWith A (.fixed () fun k _ => P k ⊗ₖ (1 : Op Unit)) k E = A.prob (P k) E := by
  refine (congrArg (fun U : Op ((F × A.Work) × Unit) => outcomeProb (U *ᵥ tensor A.start (ket ())) fun x => E (A.output x.1))
    ((scriptOf A).run_memoryless P k 0)).trans ?_
  have product := outcomeProb_tensor (A.state (P k) A.queries) (ket ()) (fun x => E (A.output x)) fun _ => True
  simp only [and_true, outcomeProb_true, normSq_ket, mul_one] at product
  simp only [kronecker_mulVec_tensor, one_mulVec, scriptOf, Script.op_alternate]
  exact product

/-- Runs `A`, and then the test for its output. -/
def searchThen (A : QueryAlgorithm F Out) (test : Out → Distinguisher F R Unit) : Distinguisher F R Unit :=
  startWith A.start A.start_isState ((scriptOf A).andThen (observe fun x => test (A.output x.1)))

theorem cost_searchThen (A : QueryAlgorithm F Out) (test : Out → Distinguisher F R Unit) (price : Kind → ℕ) :
    (searchThen A test).cost 1 price = A.queries + univ.sup fun x : (F × A.Work) × Unit => (test (A.output x.1)).cost 1 price := by
  rw [searchThen, startWith, cost_isometry, Script.cost_andThen, queries_scriptOf]
  rfl

theorem acceptance_searchThen (A : QueryAlgorithm F Out) {test : Out → Distinguisher F R Unit} {b : Out → Bool}
    (h : ∀ o, Decides (test o) O (b o)) : (searchThen A test).acceptance S k O = probWith A S k (b · = true) := by
  rw [acceptance, searchThen, probFrom_startWith, Script.probFrom_andThen, probFrom_observe_decides fun w => h (A.output w)]
  simp only [← tensor_ket, tensor_apply, ket_self, one_mul]
  rfl

end QuantumSponge.Attack
