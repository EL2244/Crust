import Shared.Quantum.Mixed.Channels
import Shared.Quantum.Queries.Basic
import Shared.Probability.Basic
import OneQuantumParty.Definitions.Protocols

/-!
# Writing Merkle's puzzles as a protocol

Bob announces the values at `n` random points. Alice then runs a quantum query algorithm that depends on these values,
and which gives her a key and a reply. We check that every such scheme is a protocol in the sense of Definition 7.1.
-/

noncomputable section
namespace OneQuantumParty.Puzzles
open Finset Matrix Shared.Quantum
open scoped Kronecker
variable {X Y W R B M K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype W] [DecidableEq W] [Fintype M] [Fintype K]

/-- Alice measures her reply and her key in the computational basis. -/
theorem exists_reply (output : Memory X Y W → K × M) (bobKey : M → B → K) :
    ∃ S : Steps X Y (Memory X Y W) B M K, (∀ q, S.AtMost q) ∧ ∀ H ψ b E, S.prob H (ketbra ψ ψ) b E =
      outcomeProb ψ fun z => E [(output z).2] (output z).1 (bobKey (output z).2 b) := by
  classical
  refine ⟨.aliceSends _ (isInstrument_kraus (K := fun m => proj fun z => (output z).2 = m)
      (by simpa [proj_mul_proj] using (isPOVM_proj fun z => (output z).2).sum_eq_one))
    fun m => .finish _ (isPOVM_proj fun z => (output z).1) (bobKey m), fun _ _ => trivial, fun H ψ b E => ?_⟩
  rw [outcomeProb_comp ψ output fun o => E [o.2] o.1 (bobKey o.2 b), Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun a _ => if_congr Iff.rfl ?_ rfl
  simp only [conj_ketbra, expectation_proj_ketbra, outcomeProb_eq, proj_mulVec, Prod.ext_iff]
  exact sum_congr rfl fun z _ => by split_ifs <;> simp_all

/-- Alice can run a query algorithm in one part of her workspace. -/
theorem exists_run [Fintype R] [Nonempty R] (A : QueryAlgorithm (X × Y) (K × M)) (split : W ≃ A.Work × R)
    (bobKey : M → B → K) :
    ∃ S : Steps X Y (Memory X Y W) B M K, (∀ q, A.queries ≤ q → S.AtMost q) ∧ ∀ H ρ b E, IsDensity ρ →
      S.prob H ρ b E = A.prob (standardOracle H) fun o => E [o.2] o.1 (bobKey o.2 b) := by
  classical
  let e : Memory X Y W ≃ ((X × Y) × A.Work) × R := ((Equiv.refl _).prodCongr split).trans (Equiv.prodAssoc ..).symm
  let embed (ψ : Ket ((X × Y) × A.Work)) : Ket (Memory X Y W) := tensor ψ (uniformKet R) ∘ e
  let state (ψ) := ketbra (embed ψ) (embed ψ)
  have query (H ψ) : quantumQuery H (state ψ) = state (standardOracle H ⊗ₖ (1 : Op A.Work) *ᵥ ψ) := by
    have acts : standardOracle H ⊗ₖ (1 : Op W) *ᵥ embed ψ = embed (standardOracle H ⊗ₖ (1 : Op A.Work) *ᵥ ψ) := by
      funext z
      simp only [embed, Function.comp, tensor_apply, kronecker_one_mulVec, standardOracle_mulVec]
      rfl
    rw [quantumQuery, conj_ketbra, acts]
  have compute (t : ℕ) : ∃ Φ : Op (Memory X Y W) → Op (Memory X Y W), IsChannel Φ ∧
      ∀ ψ, Φ (state ψ) = state (A.step t *ᵥ ψ) := by
    refine ⟨_, (isChannel_submatrix e).comp
      (((A.step_isUnitary t).kronecker isUnitary_one).isChannel.comp (isChannel_submatrix e.symm)), fun ψ => ?_⟩
    have back : (state ψ).submatrix e.symm e.symm = ketbra (tensor ψ (uniformKet R)) (tensor ψ (uniformKet R)) := by
      ext i j
      simp [state, embed, ketbra_apply]
    simp only [back, conj_ketbra, kronecker_mulVec_tensor, one_mulVec]
    rfl
  -- The `r` queries that follow the first `t`.
  have rest (r t : ℕ) : ∃ S : Steps X Y (Memory X Y W) B M K, (∀ q, r ≤ q → S.AtMost q) ∧
      ∀ H b E, S.prob H (state (A.state (standardOracle H) t)) b E = outcomeProb (A.state (standardOracle H) (t + r))
        fun z => E [(A.output z).2] (A.output z).1 (bobKey (A.output z).2 b) := by
    induction r generalizing t with
    | zero =>
      obtain ⟨S, free, prob⟩ := exists_reply (fun z => A.output (e z).1) bobKey
      refine ⟨S, fun q _ => free q, fun H b E => (prob ..).trans ?_⟩
      have product := outcomeProb_tensor (A.state (standardOracle H) t) (uniformKet R)
        (fun z => E [(A.output z).2] (A.output z).1 (bobKey (A.output z).2 b)) fun _ => True
      simp only [and_true, outcomeProb_true, isState_uniformKet.normSq_eq, mul_one] at product
      exact (outcomeProb_comp_equiv _ _ e).trans product
    | succ r ih =>
      obtain ⟨S, few, prob⟩ := ih (t + 1)
      obtain ⟨Φ, valid, acts⟩ := compute t
      refine ⟨.aliceQueries (.aliceComputes Φ valid S), fun q hq => ⟨by omega, few _ (by omega)⟩, fun H b E => ?_⟩
      rw [Steps.prob, Steps.prob, query, acts, ← A.state_succ, prob, add_assoc, add_comm 1]
  obtain ⟨S, few, prob⟩ := rest A.queries 0
  have start : IsDensity (state A.start) :=
    IsState.isDensity ((normSq_comp_equiv _ e).trans (A.start_isState.tensor isState_uniformKet))
  refine ⟨.aliceComputes _ (isChannel_traceLeft.comp start.isChannel_kronecker) S, few, fun H ρ b E hρ => ?_⟩
  simpa only [Steps.prob, hρ.traceLeft_kronecker, A.state_zero, zero_add, QueryAlgorithm.prob] using prob H b E

/-- Bob queries `n` points and announces their values. His memory holds his coins and the last answer. -/
def announce : (n : ℕ) → (Fin n → B → X) → ((Fin n → Y) → Steps X Y (Memory X Y W) (B × Y) Y K) →
    Steps X Y (Memory X Y W) (B × Y) Y K
  | 0, _, next => next Fin.elim0
  | n + 1, point, next => .bobQueries (point 0 ·.1) (fun b y => (b.1, y)) <| .bobSends Prod.snd fun y =>
    announce n (fun i => point i.succ) fun ys => next (Fin.cons y ys)

section
variable {n q : ℕ} (point : Fin n → B → X) {next : (Fin n → Y) → Steps X Y (Memory X Y W) (B × Y) Y K}

theorem atMost_announce (few : ∀ ys, (next ys).AtMost q) : (announce n point next).AtMost (q + n) := by
  induction n with
  | zero => exact few _
  | succ n ih => exact ⟨by omega, fun y => ih _ fun _ => few _⟩

theorem prob_announce (H : X → Y) (ρ : Op (Memory X Y W)) (b : B) (y : Y) (E : Event Y K) :
    ∃ y', (announce n point next).prob H ρ (b, y) E =
      (next fun i => H (point i b)).prob H ρ (b, y') fun t => E (List.ofFn (fun i => H (point i b)) ++ t) := by
  induction n generalizing y E with
  | zero => exact ⟨y, by simp [announce, Subsingleton.elim (Fin.elim0 : Fin 0 → Y) fun i => H (point i b)]⟩
  | succ n ih =>
    obtain ⟨y', rest⟩ := ih (fun i => point i.succ) (next := fun ys => next (Fin.cons (H (point 0 b)) ys))
      (H (point 0 b)) fun t => E (H (point 0 b) :: t)
    refine ⟨y', rest.trans ?_⟩
    rw [List.ofFn_succ]
    exact congrArg (fun ys => (next ys).prob H ρ (b, y') _) (Fin.cons_self_tail fun i => H (point i b))

end

/-- Bob draws the points `xs` and announces their values `ys`. Alice runs `A ys` and replies with `y`. Bob's key is
`bobKey xs ys y`. -/
theorem exists_protocol [Nonempty X] {n q : ℕ} (A : (Fin n → Y) → QueryAlgorithm (X × Y) (K × Y))
    (few : ∀ ys, (A ys).queries ≤ q) (bobKey : (Fin n → X) → (Fin n → Y) → Y → K) :
    ∃ P : Protocol X Y Y K, P.steps.AtMost (q + n) ∧ ∀ H E, P.prob H E = (unif (Fin n → X)).ex fun xs =>
      (A (H ∘ xs)).prob (standardOracle H) fun o => E (List.ofFn (H ∘ xs) ++ [o.2]) o.1 (bobKey xs (H ∘ xs) o.2) := by
  have : ∀ ys, Nonempty (A ys).Work := fun ys => (A ys).start_isState.nonempty.map Prod.snd
  choose S atMost prob using fun ys => exists_run (A ys) (Equiv.piSplitAt ys fun ys => (A ys).Work)
    fun y (b : (Fin n → X) × Y) => bobKey b.1 ys y
  refine ⟨{ AliceWork := ∀ ys, (A ys).Work
            BobMemory := (Fin n → X) × Y
            aliceStart := _
            aliceStart_isDensity := isDensity_maximallyMixed
            bobStart := Classical.arbitrary _
            steps := .bobComputes (fun _ => law fun xs => (xs, 0)) (announce n (fun i xs => xs i) S) },
    atMost_announce _ fun ys => atMost ys q (few ys), fun H E => Law.ex_congr (unif _) fun xs => ?_⟩
  obtain ⟨y, announced⟩ := prob_announce (next := S) (fun i (xs : Fin n → X) => xs i) H _ xs 0 E
  exact announced.trans (prob _ _ _ _ _ isDensity_maximallyMixed)

end OneQuantumParty.Puzzles
