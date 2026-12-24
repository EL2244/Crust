import NoQuantumKEM.Definitions.KEM
import Shared.Quantum.Algorithms.Classical
import Shared.Quantum.Algorithms.QueryChannels
import Shared.Quantum.Mixed.Laws

/-!
# Building quantum algorithms

We describe an algorithm by the channel that it applies for each oracle. The rules in this file show that an actual
`QueryChannel` applies these channels, and count its queries.
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Finset Shared.Quantum
open Cryptography (QueryAlg)
open scoped Kronecker ComplexOrder

variable {X Y : Register} [AddCommGroup Y] {In Mid Out α : Type} [Fintype In] [DecidableEq In] [Fintype Mid]
  [DecidableEq Mid] [Fintype Out] {q r : ℕ}

/-- One algorithm with at most `q` queries applies the channel `Φ H` when its oracle is `H`. -/
def Costs (Φ : (X → Y) → Op In → Op Out) (q : ℕ) : Prop := HasQueryChannel standardOracle Φ q

/-- One algorithm with at most `q` queries prepares the state `ρ H` when its oracle is `H`. -/
def StateCosts (ρ : (X → Y) → Op Out) (q : ℕ) : Prop :=
  ∃ Φ : (X → Y) → Op Unit → Op Out, Costs Φ q ∧ ∀ H, Φ H 1 = ρ H

/-- `f` is the acceptance probability of an algorithm with at most `q` queries. -/
def IsAcceptance (f : (X → Y) → ℝ) (q : ℕ) : Prop :=
  ∃ A : QueryAlgorithm (X × Y) Bool, A.queries ≤ q ∧ ∀ H, A.acceptance (standardOracle H) = f H

theorem costs_run (A : QueryChannel (X × Y) In Out) : Costs (fun H => A.run (standardOracle H)) A.queries :=
  A.hasQueryChannel _

theorem stateCosts_run (A : QueryChannel (X × Y) Unit Out) :
    StateCosts (fun H => A.run (standardOracle H) 1) A.queries :=
  ⟨_, costs_run A, fun _ => rfl⟩

theorem isDensity_unit : IsDensity (1 : Op Unit) := ⟨PosSemidef.one, by simp⟩

/-! ## One algorithm after another -/

namespace Costs
variable {Φ Φ' : (X → Y) → Op In → Op Out}

theorem isChannel (h : Costs Φ q) (H : X → Y) : IsChannel (Φ H) :=
  h.elim fun A hA => (A.isChannel_run (isUnitary_standardOracle H)).congr (hA.2 H)

theorem mono (h : Costs Φ q) (le : q ≤ r) : Costs Φ r := HasQueryChannel.mono h le

theorem congr (h : Costs Φ q) (e : ∀ H ρ, Φ H ρ = Φ' H ρ) : Costs Φ' q := HasQueryChannel.congr h e

variable [Nonempty In]

theorem const {Ψ : Op In → Op Out} (h : IsChannel Ψ) : Costs (fun _ : X → Y => Ψ) 0 := HasQueryChannel.const h

theorem andThen {Φ : (X → Y) → Op In → Op Mid} {Ψ : (X → Y) → Op Mid → Op Out} (h : Costs Φ q) (h' : Costs Ψ r) :
    Costs (fun H ρ => Ψ H (Φ H ρ)) (q + r) :=
  HasQueryChannel.trans h h'

/-- Processing the output is free. -/
theorem map {Φ : (X → Y) → Op In → Op Mid} {Ψ : Op Mid → Op Out} (h : Costs Φ q) (hΨ : IsChannel Ψ) :
    Costs (fun H ρ => Ψ (Φ H ρ)) q :=
  have := h.choose.nonempty.2.1
  h.andThen (const hΨ)

/-- Processing the input is free. -/
theorem comap {Φ : (X → Y) → Op Mid → Op Out} {Ψ : Op In → Op Mid} (h : Costs Φ q) (hΨ : IsChannel Ψ) :
    Costs (fun H ρ => Φ H (Ψ ρ)) q :=
  ((const hΨ).andThen h).mono (zero_add q).le

protected theorem onLeft (h : Costs Φ q) (R : Type) [Fintype R] [DecidableEq R] [Nonempty R] :
    Costs (fun H => onLeft (R := R) (Φ H)) q :=
  HasQueryChannel.onLeft h R

protected theorem onRight (h : Costs Φ q) (R : Type) [Fintype R] [DecidableEq R] [Nonempty R] :
    Costs (fun H => onRight (R := R) (Φ H)) q :=
  HasQueryChannel.onRight h R

/-- An algorithm can be run with known values `G` in place of the oracle's on a known set `B`, however large. -/
theorem splice (h : Costs Φ q) (B : X → Prop) [DecidablePred B] (G : X → Y) :
    Costs (fun H => Φ fun x => if B x then G x else H x) q :=
  ((HasQueryChannel.comp h fun (H : X → Y) x => if B x then G x else H x).substitute
    (QueryImplements.reprogram (fun H => H) B G)).mono (one_mul q).le

end Costs

/-! ## Preparing states -/

namespace StateCosts
variable {ρ ρ' : (X → Y) → Op Out}

theorem isDensity (h : StateCosts ρ q) (H : X → Y) : IsDensity (ρ H) :=
  h.elim fun _ hΦ => hΦ.2 H ▸ (hΦ.1.isChannel H).isDensity isDensity_unit

theorem mono (h : StateCosts ρ q) (le : q ≤ r) : StateCosts ρ r := h.imp fun _ hΦ => ⟨hΦ.1.mono le, hΦ.2⟩

theorem congr (h : StateCosts ρ q) (e : ∀ H, ρ H = ρ' H) : StateCosts ρ' q := funext e ▸ h

theorem const {σ : Op Out} (h : IsDensity σ) : StateCosts (fun _ : X → Y => σ) 0 := by
  classical
  exact ⟨_, Costs.const (isChannel_traceLeft.comp h.isChannel_kronecker), fun _ => isDensity_unit.traceLeft_kronecker σ⟩

theorem andThen {ρ : (X → Y) → Op Mid} {Φ : (X → Y) → Op Mid → Op Out} (h : StateCosts ρ q) (h' : Costs Φ r) :
    StateCosts (fun H => Φ H (ρ H)) (q + r) :=
  h.elim fun _ hΨ => ⟨_, hΨ.1.andThen h', fun H => congrArg (Φ H) (hΨ.2 H)⟩

theorem map {ρ : (X → Y) → Op Mid} {Ψ : Op Mid → Op Out} (h : StateCosts ρ q) (hΨ : IsChannel Ψ) :
    StateCosts (fun H => Ψ (ρ H)) q :=
  have := (h.isDensity 0).nonempty
  h.andThen (Costs.const hΨ)

theorem splice (h : StateCosts ρ q) (B : X → Prop) [DecidablePred B] (G : X → Y) :
    StateCosts (fun H => ρ fun x => if B x then G x else H x) q :=
  h.elim fun _ hΦ => ⟨_, hΦ.1.splice B G, fun _ => hΦ.2 _⟩

variable [Nonempty In]

/-- Prepare the state to the right of the input. -/
theorem append (h : StateCosts ρ q) : Costs (fun H (σ : Op In) => σ ⊗ₖ ρ H) q := by
  obtain ⟨Φ, costs, e⟩ := h
  exact ((costs.onRight In).comap isDensity_unit.isChannel_kronecker).congr fun H σ => by
    rw [(costs.isChannel H).hasKraus.onRight_kronecker, e]

/-- Prepare the state to the left of the input. -/
theorem prepend (h : StateCosts ρ q) : Costs (fun H (σ : Op In) => ρ H ⊗ₖ σ) q := by
  classical
  exact ((h.append (In := In)).map (isChannel_submatrix (Equiv.prodComm Out In))).congr fun _ _ =>
    Matrix.ext fun _ _ => mul_comm _ _

/-- Discard the input, and prepare the state. -/
theorem replace (h : StateCosts ρ q) : Costs (fun H (σ : Op In) => σ.trace • ρ H) q := by
  classical
  exact ((h.append (In := In)).map isChannel_traceLeft).congr fun _ _ => traceLeft_kronecker _ _

end StateCosts

/-! ## Classical control -/

namespace Costs
variable [Nonempty In]

/-- Measure the first register, and run on the second an algorithm that depends on the outcome. -/
theorem cases [Fintype α] [DecidableEq α] [Nonempty α] {Φ : α → (X → Y) → Op In → Op Out} (h : ∀ a, Costs (Φ a) q) :
    Costs (fun H (ρ : Op (α × In)) => ∑ a, Φ a H (branch ρ a)) q := by
  choose A queries run using h
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨-, _, ⟨d⟩⟩ := (A a₀).nonempty
  have : Nonempty (Σ a, (A a).Discarded) := ⟨⟨a₀, d⟩⟩
  let V (H : X → Y) : Matrix (Out × Σ a, (A a).Discarded) (α × In) ℂ :=
    of fun z p => ket z.2.1 p.1 * (A z.2.1).isometry (standardOracle H) (z.1, z.2.2) p.2
  have row (H z) (f : α × In → ℂ) :
      ∑ p, V H z p * f p = ∑ i, (A z.2.1).isometry (standardOracle H) (z.1, z.2.2) i * f (z.2.1, i) := by
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single z.2.1 fun a ne => by simp [V, ket_of_ne ne]]
    simp [V]
  have column (H z) (f : α × In → ℂ) : ∑ p, f p * star (V H z p) =
      ∑ i, f (z.2.1, i) * star ((A z.2.1).isometry (standardOracle H) (z.1, z.2.2) i) := by
    simpa only [star_sum, star_mul, star_star] using congrArg star (row H z fun p => star (f p))
  have implements : QueryImplements standardOracle V q := fun J f φ =>
    .of_parts (fun a => ((A a).queryImplements _).mono (H := fun H => H) (queries a) J f fun j i => φ j (a, i))
      (fun _ _ => braket_eq_sum_fst _ _) fun _ _ => by
        rw [braket_eq_sum_snd, Fintype.sum_sigma]
        refine sum_congr rfl fun a _ => ?_
        rw [braket_eq_sum_snd]
        simp only [mulVec, dotProduct, row]
  refine implements.hasQueryChannel_traceRight.congr fun H ρ => Matrix.ext fun o o' => ?_
  simp only [← run, QueryChannel.run, Matrix.sum_apply, traceRight_apply, Fintype.sum_sigma, Matrix.mul_apply,
    conjTranspose_apply, row, column, branch_apply]

/-- Run an algorithm, measure a part of its output, and go on according to the outcome. -/
theorem bind [Fintype α] [DecidableEq α] [Nonempty α] [Nonempty Mid] {Φ : (X → Y) → Op In → Op (α × Mid)}
    {Ψ : α → (X → Y) → Op Mid → Op Out} (h : Costs Φ q) (h' : ∀ a, Costs (Ψ a) r) :
    Costs (fun H ρ => ∑ a, Ψ a H (branch (Φ H ρ) a)) (q + r) :=
  h.andThen (cases h')

variable {Φ : α → (X → Y) → Op In → Op Out}

/-- Choose the algorithm by the classical output of another. -/
theorem afterSampling {μ : (X → Y) → Law α} (sample : HasQueryAlgorithm standardOracle μ r) (h : ∀ a, Costs (Φ a) q) :
    Costs (fun H ρ => averageState (μ H) fun a => Φ a H ρ) (r + q) := by
  obtain ⟨A, queries, prob⟩ := sample
  have := A.start_isState.nonempty
  have runs : Costs (fun H : X → Y => _) _ :=
    (QueryImplements.evolve (U := fun (H : X → Y) s => A.step s * standardOracle H ⊗ₖ (1 : Op A.Work))
      (fun s => ((QueryImplements.oracle _).kronecker_one A.Work).const_mul (A.step_isUnitary s))
      A.queries).hasQueryChannel
  have prepared := ((StateCosts.const A.start_isState.isDensity).andThen runs).congr fun H => conj_ketbra _ _ _
  refine ((prepared.prepend.bind fun z => h (A.output z)).mono (by simpa using queries)).congr fun H ρ => ?_
  rw [show μ H = A.law _ (isUnitary_standardOracle H) from Law.ext_pr fun _ => by rw [A.pr_law, prob],
    QueryAlgorithm.law, averageState_map, averageState_eq_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [branch_kronecker, ← ((h _).isChannel H).hasKraus.map_real_smul, Law.mass_def, IsState.pr_law, outcomeProb_single]
  refine congrArg _ (Matrix.ext fun i j => ?_)
  simp [ketbra_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, QueryAlgorithm.state]

/-- Choose the algorithm at random. -/
theorem mix (μ : Law α) (h : ∀ a, Costs (Φ a) q) : Costs (fun H ρ => averageState μ fun a => Φ a H ρ) q :=
  (afterSampling (r := 0) (.const μ) h).mono (zero_add q).le

/-- Choose the algorithm by classical queries. -/
theorem afterReading {T : QueryAlg X Y α} (depth : T.AtMost r) (h : ∀ a, Costs (Φ a) q) :
    Costs (fun H => Φ (T.run H) H) (r + q) :=
  (afterSampling (.of_queryAlg (fun H => H) depth) h).congr fun _ _ => averageState_pure _ _

end Costs

/-! ## Acceptance probabilities -/

theorem StateCosts.isAcceptance [DecidableEq Out] {ρ : (X → Y) → Op Out} (h : StateCosts ρ q) (E : Out → Prop) :
    IsAcceptance (fun H => expectation (proj E) (ρ H)) q := by
  classical
  obtain ⟨Φ, costs, e⟩ := h
  obtain ⟨A, queries, prob⟩ := HasQueryChannel.exists_algorithm costs isDensity_unit
  refine ⟨{ A with output := fun z => decide (E (A.output z)) }, queries, fun H => ?_⟩
  exact (prob H fun o => decide (E o) = true).trans (by simp only [decide_eq_true_eq, e])

namespace IsAcceptance
variable {f f' : (X → Y) → ℝ}

theorem mono (h : IsAcceptance f q) (le : q ≤ r) : IsAcceptance f r := h.imp fun _ hA => ⟨hA.1.trans le, hA.2⟩

theorem congr (h : IsAcceptance f q) (e : ∀ H, f H = f' H) : IsAcceptance f' q := funext e ▸ h

theorem splice (h : IsAcceptance f q) (B : X → Prop) [DecidablePred B] (G : X → Y) :
    IsAcceptance (fun H => f fun x => if B x then G x else H x) q := by
  obtain ⟨A, queries, accepts⟩ := h
  obtain ⟨A', same, prob⟩ := A.exists_substitute (QueryImplements.reprogram (fun H : X → Y => H) B G)
  exact ⟨A', by omega, fun H => (prob H _).trans (accepts _)⟩

theorem mem_Icc (h : IsAcceptance f q) (H : X → Y) : f H ∈ Set.Icc 0 1 :=
  h.elim fun A hA => hA.2 H ▸ ⟨A.prob_nonneg _ _, A.prob_le_one (isUnitary_standardOracle H) _⟩

end IsAcceptance

end NoQuantumKEM
