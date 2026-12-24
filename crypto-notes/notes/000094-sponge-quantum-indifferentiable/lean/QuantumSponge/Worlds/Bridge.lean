import QuantumSponge.Worlds.Tracking
import Shared.LinearAlgebra.OperatorNorm

/-! # From a map between the worlds to the two bounds

The hybrid argument is run twice, with `Γ` from the real world to the ideal one and with `Γ†` back. -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Shared.Quantum Reading

/-- A contraction from the memory `Φ` of the real world to the memory `K` of the ideal world. -/
structure Bridge (Φ K : Type) [Fintype Φ] [Fintype K] : Type where
  Γ : Matrix K Φ ℂ
  contraction : ∀ ψ, ‖Γ *ᵥ ψ‖₂ ≤ ‖ψ‖₂
  /-- The states that the real world can reach at the cost `t`. -/
  degree : ℕ → Submodule ℂ (Ket Φ)
  /-- The states that the ideal world can reach at the cost `t`. -/
  size : ℕ → Submodule ℂ (Ket K)
  degree_mono : Monotone degree
  adjoint_mem : ∀ t, ∀ χ ∈ size t, Γᴴ *ᵥ χ ∈ degree t
  /-- The initial states. -/
  (real : Ket Φ) (ideal : Ket K)
  real_mem : real ∈ degree 0
  ideal_mem : ideal ∈ size 0
  real_isState : IsState real
  ideal_isState : IsState ideal
  initial : Γ *ᵥ real = ideal

variable {Φ K A Z Kind : Type} {U B : Kind → Type} [Fintype Φ] [DecidableEq Φ] [Fintype K] [DecidableEq K]

/-- A query of cost `ℓ` reads `v` in the real world and `r` in the ideal world, and `Γ` nearly matches the two in a run of cost `n`.
The unit `σ` of the errors will be √τₙ. -/
structure Bridge.Matches (b : Bridge Φ K) (n : ℕ) (σ : ℝ) (ℓ : ℕ) (v : Φ → A) (r : Reading K A) : Prop where
  degree : (plain v).Raises b.degree ℓ
  size : r.Raises b.size ℓ
  within : ∀ t, t + ℓ ≤ n → r.Tracks b.Γ v (b.degree t) (5 * ℓ * σ)
  /-- For the adjoint, the query is applied to a state that already has the degree `n`. -/
  beyond : r.Tracks b.Γ v (b.degree n) (5.66 * ℓ * σ)

namespace Bridge
variable (b : Bridge Φ K)

omit [DecidableEq Φ] [DecidableEq K] in
theorem contraction_adjoint (χ : Ket K) : ‖b.Γᴴ *ᵥ χ‖₂ ≤ ‖χ‖₂ :=
  opNorm_le_one_iff.1 ((opNorm_conjTranspose _).trans_le (opNorm_le_one_iff.2 b.contraction)) χ

omit [DecidableEq Φ] [DecidableEq K] in
theorem initial_adjoint : b.Γᴴ *ᵥ b.ideal = b.real := by
  have short := norm₂_le_norm₂.1 (b.contraction_adjoint b.ideal)
  rw [b.ideal_isState.normSq_eq] at short
  refine sub_eq_zero.1 (normSq_eq_zero.1 (le_antisymm ?_ (normSq_nonneg _)))
  rw [normSq_sub, ← braket_mulVec_right, b.initial, b.ideal_isState.braket_self, b.real_isState.normSq_eq, Complex.one_re]
  linarith

variable {b} [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A] [AddCommGroup A] {n ℓ : ℕ} {σ : ℝ}
  {v : Z → Φ → A} {r : Z → Reading K A}

theorem carries (xor : ∀ a : A, a + a = 0) (hr : ∀ z, IsReflection (r z).unpack) (hσ : 0 ≤ σ)
    (h : ℓ ≤ n → ∀ z, b.Matches n σ ℓ (v z) (r z)) :
    Carries b.Γ b.degree n (10 * σ) ℓ (query fun z => plain (v z)) (query r) := by
  intro t ht ψ hψ
  replace h := h (by omega)
  refine ⟨fun q => ?_, (norm_commutator_le xor hr (by positivity) (fun z => (h z).within t ht) hψ).trans_eq (by ring)⟩
  rw [memoryAt_query]
  exact (h q.1).degree t _ fun _ => hψ _

theorem carries_adjoint (xor : ∀ a : A, a + a = 0) (hr : ∀ z, IsReflection (r z).unpack) (hσ : 0 ≤ σ)
    (h : ℓ ≤ n → ∀ z, b.Matches n σ ℓ (v z) (r z)) :
    Carries b.Γᴴ b.size n (11.32 * σ) ℓ (query r) (query fun z => plain (v z)) := by
  intro t ht χ hχ
  replace h := h (by omega)
  have after : MemoryIn (b.size (t + ℓ)) (query r *ᵥ χ) := fun q => by
    rw [memoryAt_query]
    exact (h q.1).size t _ fun _ => hχ _
  refine ⟨after, (norm_adjoint_commutator_le (V := b.degree n) (ε := 2 * (5.66 * ℓ * σ))
    (isReflection_query (r := fun z => plain (v z)) xor fun _ => isReflection_one).hermitian (isReflection_query xor hr).hermitian
    (by positivity) (fun ψ => norm_commutator_le xor hr (by positivity) fun z => (h z).beyond) fun q => ?_).trans_eq (by ring)⟩
  refine b.degree_mono ht (Submodule.sub_mem _ (x := memoryAt (query (fun z => plain (v z)) *ᵥ onMemory b.Γᴴ χ) q) ?_
    (b.adjoint_mem _ _ (after q)))
  rw [memoryAt_query]
  exact (h q.1).degree t _ fun _ => b.adjoint_mem _ _ (hχ _)

end Bridge

/-- Bounds on the amplitudes of both outputs give a bound on the advantage. -/
theorem advantage_le {x y x' y' θ : ℝ} (hθ : 0 ≤ θ) (pos : 0 ≤ x + y) (pos' : 0 ≤ x' + y') (hx : x ^ 2 + x' ^ 2 = 1)
    (hy : y ^ 2 + y' ^ 2 = 1) (h : x ≤ y + 11.32 * θ) (h' : y' ≤ x' + 10 * θ) : x ^ 2 - y ^ 2 ≤ 15 * θ := by
  have circle {x x' : ℝ} (h : x ^ 2 + x' ^ 2 = 1) : θ * (4.9808 * x + 5.6 * x') ≤ θ * 7.5 :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (7.5 * x - 4.9808), sq_nonneg (7.5 * x' - 5.6)]) hθ
  linarith [circle hx, circle hy, mul_le_mul_of_nonneg_left h pos, mul_le_mul_of_nonneg_left h' pos']

theorem bounds_of_amplitudes {p p' : Bool → ℝ} {θ : ℝ} (hθ : 0 ≤ θ) (pos : ∀ o, 0 ≤ p o) (pos' : ∀ o, 0 ≤ p' o)
    (total : p true + p false = 1) (total' : p' true + p' false = 1)
    (there : 12 * θ < 1 → ∀ o, √(p' o) ≤ √(p o) + 10 * θ) (back : 12 * θ < 1 → ∀ o, √(p o) ≤ √(p' o) + 11.32 * θ) :
    |√(p true) - √(p' true)| ≤ 12 * θ ∧ |p true - p' true| ≤ 15 * θ := by
  by_cases small : 12 * θ < 1
  · have up := advantage_le hθ (by positivity) (by positivity) (by simpa only [Real.sq_sqrt (pos _)] using total)
      (by simpa only [Real.sq_sqrt (pos' _)] using total') (back small true) (there small false)
    have down := advantage_le hθ (by positivity) (by positivity) (by simpa only [Real.sq_sqrt (pos _), add_comm] using total)
      (by simpa only [Real.sq_sqrt (pos' _), add_comm] using total') (back small false) (there small true)
    simp only [Real.sq_sqrt (pos _), Real.sq_sqrt (pos' _)] at up down
    exact ⟨abs_le.2 ⟨by linarith [there small true], by linarith [back small true]⟩, abs_le.2 ⟨by linarith, up⟩⟩
  · have le : p true ≤ 1 := by linarith [pos false]
    have le' : p' true ≤ 1 := by linarith [pos' false]
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨by linarith [pos true], by linarith [pos' true]⟩⟩
    · linarith [Real.sqrt_le_one.2 le', Real.sqrt_nonneg (p true)]
    · linarith [Real.sqrt_le_one.2 le, Real.sqrt_nonneg (p' true)]

omit [DecidableEq K] in
theorem isState_beside_unit {ψ : Ket K} (h : IsState ψ) : IsState fun x : Unit × K => ψ x.2 :=
  ((normSq_eq_sum_fst _).trans (Fintype.sum_unique _)).trans h

/-- The hybrid argument for a whole run. -/
theorem World.amplitude_le {Q : Type} {R : Kind → Type} [Fintype Q] [∀ κ, Fintype (R κ)] {w : World Q R Φ} {w' : World Q R K}
    {Θ : Matrix K Φ ℂ} {V : ℕ → Submodule ℂ (Ket Φ)} {n : ℕ} {k σ : ℝ} {price : Kind → ℕ} (hΘ : ∀ ψ, ‖Θ *ᵥ ψ‖₂ ≤ ‖ψ‖₂)
    {ψ : Ket Φ} {χ : Ket K} (hψ : IsState ψ) (mem : ψ ∈ V 0) (initial : Θ *ᵥ ψ = χ) {D : Distinguisher Q R Unit}
    (cost : D.cost 1 price ≤ n) (pos : 0 ≤ k * σ) (call : Carries Θ V n (k * σ) 1 w.call w'.call)
    (hash : ∀ κ, Carries Θ V n (k * σ) (price κ) (w.hash κ) (w'.hash κ)) (o : Bool) :
    √(w'.prob o D fun x => χ x.2) ≤ √(w.prob o D fun x => ψ x.2) + k * (n * σ) := by
  subst initial
  refine (World.hybrid hΘ pos call hash o D 0 n (fun x => ψ x.2) cost (by omega) fun _ => mem).trans_eq ?_
  rw [(isState_beside_unit hψ).norm₂_eq]
  ring

variable [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A] [AddCommGroup A]
  [∀ κ, Fintype (U κ)] [∀ κ, DecidableEq (U κ)] [∀ κ, Fintype (B κ)] [∀ κ, DecidableEq (B κ)] [∀ κ, AddCommGroup (B κ)]
  (xorA : ∀ a : A, a + a = 0) (xorB : ∀ κ (b : B κ), b + b = 0)

/-- The world in which calls are answered by the readings `r`, and hash queries by the values `h`. -/
def World.ofReadings (r : Z → Reading K A) (hr : ∀ z, IsReflection (r z).unpack) (h : ∀ κ, U κ → K → B κ) :
    World (Z × A) (fun κ => U κ × B κ) K where
  call := query r
  hash κ := query fun u => plain (h κ u)
  normSq_call := (isReflection_query xorA hr).isUnitary.normSq_mulVec
  normSq_hash κ := (isReflection_query (r := fun u => plain (h κ u)) (xorB κ) fun _ => isReflection_one).isUnitary.normSq_mulVec

/-- If `Γ` matches every query, the two worlds accept with nearly the same probability. -/
theorem Bridge.bounds (b : Bridge Φ K) {n : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) {v : Z → Φ → A} {r : Z → Reading K A}
    (hr : ∀ z, IsReflection (r z).unpack) {h : ∀ κ, U κ → Φ → B κ} {h' : ∀ κ, U κ → K → B κ} {price : Kind → ℕ}
    (call : 12 * (n * σ) < 1 → 1 ≤ n → ∀ z, b.Matches n σ 1 (v z) (r z))
    (hash : 12 * (n * σ) < 1 → ∀ κ, price κ ≤ n → ∀ u, b.Matches n σ (price κ) (h κ u) (plain (h' κ u)))
    (D : Distinguisher (Z × A) (fun κ => U κ × B κ) Unit) (cost : D.cost 1 price ≤ n) {p p' : ℝ}
    (real : (World.ofReadings xorA xorB (fun z => plain (v z)) (fun _ => isReflection_one) h).prob true D (fun x => b.real x.2) = p)
    (ideal : (World.ofReadings xorA xorB r hr h').prob true D (fun x => b.ideal x.2) = p') :
    |√p - √p'| ≤ 12 * (n * σ) ∧ |p - p'| ≤ 15 * (n * σ) := by
  subst real ideal
  let w := World.ofReadings xorA xorB (fun z => plain (v z)) (fun _ => isReflection_one) h
  let w' := World.ofReadings xorA xorB r hr h'
  have there (small : 12 * (n * σ) < 1) :=
    World.amplitude_le (w := w) (w' := w') (k := 10) (σ := σ) b.contraction b.real_isState b.real_mem b.initial cost (by positivity)
      (Bridge.carries xorA hr hσ (call small))
      fun κ => Bridge.carries (v := h κ) (r := fun u => plain (h' κ u)) (xorB κ) (fun _ => isReflection_one) hσ (hash small κ)
  have back (small : 12 * (n * σ) < 1) :=
    World.amplitude_le (w := w') (w' := w) (k := 11.32) (σ := σ) b.contraction_adjoint b.ideal_isState b.ideal_mem b.initial_adjoint cost
      (by positivity) (Bridge.carries_adjoint xorA hr hσ (call small))
      fun κ => Bridge.carries_adjoint (v := h κ) (r := fun u => plain (h' κ u)) (xorB κ) (fun _ => isReflection_one) hσ (hash small κ)
  exact bounds_of_amplitudes (p := fun o => w.prob o D fun x => b.real x.2) (p' := fun o => w'.prob o D fun x => b.ideal x.2)
    (by positivity) (fun o => w.prob_nonneg o D _) (fun o => w'.prob_nonneg o D _)
    ((w.prob_true_add_false D _).trans (isState_beside_unit b.real_isState))
    ((w'.prob_true_add_false D _).trans (isState_beside_unit b.ideal_isState)) there back

end QuantumSponge
