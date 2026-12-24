import EkexMemory.Fingerprint.Search
import EkexMemory.Fingerprint.SwapTest

/-! # Finding an order from copies of two states

A state inverter finds `h` from copies of a state and copies of its image under `h`. It never calls on Eve. There are two ways to
build one: search through the cosets of a subgroup, checking each guess by a swap test; or, for a direct product, erase the first
factor, find the second on the coarser fingerprints, and then find the first. In a search the costs multiply. In a product they add. -/

noncomputable section
namespace EkexMemory
open Matrix Complexity Shared.Quantum Assertion
open Equiv (Perm)
variable [Model] {Γ Γ₁ Γ₂ β : Type} [Group Γ] [Group Γ₁] [Group Γ₂] [Register Γ] [Register Γ₁] [Register Γ₂] [Register β]
  {ρ : Γ →* Perm β} {k r k₁ r₁ k₂ r₂ s : ℕ} {P R ε P₁ R₁ ε₁ P₂ R₂ ε₂ A a I : ℝ}

/-- **A state inverter.** A circuit of `P` gates turns `r` copies of `φ` into a stored state. From that and `k` copies of the image of
`φ` under `h`, a circuit of `R` gates finds `h`, except with probability `ε²`. -/
def HasStateInverter (ρ : Γ →* Perm β) (k r : ℕ) (P R ε : ℝ) : Prop :=
  ∃ (S : Type) (_ : Register S) (pre : Program (Fin r → β) S) (run : Program (S × (Fin k → β)) Γ), pre.cost ≤ P ∧ run.cost ≤ R ∧
    ∀ H φ, IsFree ρ φ → ∃ ψ, IsState ψ ∧ pre.Sends H 0 (copies r (state φ)) (state ψ) ∧
      ∀ h, run.Sends H ε (state ψ ⊠ copies k (state (moved (ρ h) φ))) (value h)

/-- A swap test checks a guess `g'` for the secret `g`, once the guess has been undone on the targets. -/
theorem swap_test_guess (ρ : Γ →* Perm β) (pos : 0 < s) (w : ℕ) : ∃ p : Program ((Fin s → β) × (Fin (s * w) → β)) Bool,
    p.cost ≤ testCost s w (len β) ∧ ∀ H φ g g', IsFree ρ φ →
      p.Sends H (testError s w) (copies s (state (moved (ρ (g'⁻¹ * g)) φ)) ⊠ copies (s * w) (state φ)) (value (decide (g' = g))) := by
  obtain ⟨test, cost, tests⟩ := swap_test β pos w
  refine ⟨test, cost, fun H φ g g' free => ?_⟩
  by_cases right : g' = g
  · rw [decide_eq_true right, right, inv_mul_cancel, map_one]
    exact ((tests H).1 φ).weaken (by unfold testError; positivity)
  · have apart := free (g'⁻¹ * g) 1
    rw [map_one, moved_one, ite_eq_right (mt inv_mul_eq_one.1 right)] at apart
    rw [decide_eq_false right]
    exact (tests H).2 _ _ (state_mul_state apart)

namespace HasStateInverter

/-- The preprocessing may err too. -/
theorem of_stages {S : Type} {_ : Register S} {pre : Program (Fin r → β) S} {run : Program (S × (Fin k → β)) Γ}
    (correct : ∀ H φ, IsFree ρ φ → ∃ Q, pre.Sends H ε₁ (copies r (state φ)) Q ∧
      ∀ h, run.Sends H ε₂ (Q ⊠ copies k (state (moved (ρ h) φ))) (value h))
    (gates : pre.cost ≤ P ∧ run.cost ≤ R) : HasStateInverter ρ k r P R (ε₁ + ε₂) := by
  obtain ⟨S, _, store, load, same, free, pure⟩ := purify pre
  refine ⟨S, _, store, (load.frame _).andThen run, same.trans_le gates.1, by simpa [free] using gates.2, fun H φ hφ => ?_⟩
  obtain ⟨Q, first, second⟩ := correct H φ hφ
  obtain ⟨ψ, unit, stores, loads⟩ := pure H _ (isState_product fun _ => hφ.isState)
  rw [state_product] at stores loads
  exact ⟨ψ, unit, stores, fun h => ((loads first).frame _).andThen (second h)⟩

theorem mono : HasStateInverter ρ k r P₁ R₁ ε₁ → P₁ ≤ P → R₁ ≤ R → ε₁ ≤ ε → HasStateInverter ρ k r P R ε
  | ⟨S, _, pre, run, hP, hR, h⟩, leP, leR, le => ⟨S, _, pre, run, hP.trans leP, hR.trans leR, fun H φ free =>
      (h H φ free).imp fun _ ⟨unit, stores, finds⟩ => ⟨unit, stores, fun g => (finds g).weaken le⟩⟩

/-- The trivial group. -/
theorem trivial [Subsingleton Γ] (ρ : Γ →* Perm β) : HasStateInverter ρ 0 0 0 (len Γ) 0 := by
  refine ⟨_, _, .keep .whole, (Program.of ((creates_ket (1 : Γ)).append _)).andThen (.keep .second), by simp, by simp, fun H φ free =>
    ⟨_, isState_product fun _ => free.isState, state_product (fun _ : Fin 0 => φ) ▸ .keep Split.takes_whole, fun h => ?_⟩⟩
  rw [copies, ← state_product, ← state_tensor]
  refine ((Program.sends_of_state _ (append_mulVec _ _)).andThen ?_).weaken (add_zero _).le
  rw [state_tensor _ (ket 1), state_ket, Subsingleton.elim h 1]
  exact .keep Split.takes_second

/-- **Search over cosets,** with `s` swap tests against `w` references each. -/
theorem cosets {f : Γ₁ →* Γ} (inner : HasStateInverter (ρ.comp f) k r P R ε) (nonneg : 0 ≤ ε) (injective : Function.Injective f)
    (index : Fintype.card Γ = I * Fintype.card Γ₁) (large : 1 ≤ I) (ops : GroupOps A Γ)
    (propose : Computes A fun y : Γ × Γ₁ => y.1 * f y.2) (acts : Acts a ρ) (pos : 0 < s) (w : ℕ) :
    HasStateInverter ρ (k + s) (r + s * w) P (trials I * (R + (k + s) * a + testCost s w (len β) + 2 ^ 6 * A))
      (√(ε ^ 2 + 4 / I) + trials I * testError s w) := by
  obtain ⟨S, _, pre, run, hP, hR, inner⟩ := inner
  obtain ⟨test, testCost_le, tests⟩ := swap_test_guess ρ pos w
  obtain ⟨trial, trialCost, tries⟩ : ∃ p : Program (Γ × S × (Fin k → β)) Γ₁, p.cost ≤ k * a + R ∧ ∀ H φ ψ g o,
      run.Sends H ε (state ψ ⊠ copies k (state (moved (ρ (f o)) φ))) (value o) →
        p.Sends H ε (value (g * (f o)⁻¹) ⊠ state ψ ⊠ copies k (state (moved (ρ g) φ))) (value o) := by
    apply Program.exists_of
    · intro H φ ψ g o finds
      have shift := acts.sends_undo (H := H) k (g * (f o)⁻¹) (φ := moved (ρ g) φ) (ψ := moved (ρ (f o)) φ) (by rw [moved_moved]; simp)
      steps [shift, finds]
      simp
    · count_gates; linarith
  obtain ⟨check, checkCost, checks⟩ : ∃ p : Program (Γ × (Fin s → β) × (Fin (s * w) → β)) Bool,
      p.cost ≤ s * a + testCost s w (len β) ∧ ∀ H φ g g', IsFree ρ φ →
        p.Sends H (testError s w) (value g' ⊠ copies s (state (moved (ρ g) φ)) ⊠ copies (s * w) (state φ)) (value (decide (g' = g))) := by
    apply Program.exists_of
    · intro H φ g g' free
      steps [acts.sends_undo (H := H) s g' (moved_moved ρ g'⁻¹ g φ), tests H φ g g' free]
      simp
    · count_gates; linarith
  obtain ⟨find, findCost, finds⟩ := search ops propose index large trial check
  refine mono ?_ le_rfl le_rfl (zero_add _).le
  apply of_stages (S := S × (Fin (s * w) → β))
  · intro H φ free
    obtain ⟨ψ, unit, stores, solves⟩ := inner H φ (free.restrict injective)
    refine ⟨state ψ ⊠ copies (s * w) (state φ), ?_, fun g => ?_⟩
    · steps [sends_cut r (s * w) (state φ), stores]
      simp
    · have many (l : ℕ) := isState_product fun _ : Fin l => (free.moved g).isState
      have found := finds H g _ _ (fun _ => ε) (testError s w) (unit.tensor (many k)) ((many s).tensor (isState_product fun _ => free.isState))
      simp only [state_tensor, state_product] at found
      steps [sends_cut k s (state (moved (ρ g) φ)), found (fun o => tries H φ ψ g o (solves o)) fun g' => checks H φ g g' free]
      simp
  · count_gates
    exact ⟨by linarith, by simpa using findCost.trans (mul_le_mul_of_nonneg_left (by linarith) (trials_nonneg I))⟩

/-- **Fingerprints of a state.** Each takes `k + 1` copies: `k` for the state inverter, and one that it leaves alone. -/
theorem fingerprints (inverter : HasStateInverter ρ k r P R ε) (ops : GroupOps A Γ) (acts : Acts a ρ) (l : ℕ) :
    ∃ (S : Type) (_ : Register S) (run : Program (S × (Fin k → β)) Γ), run.cost ≤ R ∧
    ∃ make : Program (Fin (r + l * (k + 1)) → β) (S × (Fin l → Fin (k + 1) → β)), make.cost ≤ P + l * (2 * R + (k + 1) * a + 2 * A) ∧
      ∀ H φ, IsFree ρ φ → ∃ ψ, (∀ h, run.Sends H ε (state ψ ⊠ copies k (state (moved (ρ h) φ))) (value h)) ∧
        make.Sends H (2 * √l * ε) (copies (r + l * (k + 1)) (state φ))
          (state ψ ⊠ copies l (state (fingerprint (onEach (k + 1) ρ) (product fun _ => φ)))) := by
  obtain ⟨S, _, pre, run, hP, hR, inverter⟩ := inverter
  obtain ⟨erase, cost, erases⟩ := run.erase (γ := β) ops.divide l
  have arrange := Runs.andThen (acts.onEach (k + 1)) (((IsWiring.refl.prod .uncons).trans IsWiring.assoc.symm).trans .comm).runs
  have join := (IsWiring.comm.trans (IsWiring.uncons (n := k) (α := β)).symm).runs
  refine ⟨S, _, run, hR, ?_⟩
  apply Program.exists_of
  · intro H φ free
    obtain ⟨ψ, unit, stores, finds⟩ := inverter H φ free
    have spread := sends_spread (H := H) ops.uniform arrange (φ := product fun _ => φ)
      (ψ := fun h => tensor (product fun _ => moved (ρ h) φ) (tensor (ket h) (moved (ρ h) φ))) fun h => by
        rw [← mulVec_mulVec, basisMap_equiv_mulVec, controlled_ket, basisMap_equiv_mulVec]
        ext y
        exact (congrArg (ket h y.2.1 * ·) (Fin.prod_univ_succ _)).trans ((mul_assoc _ _ _).symm.trans (mul_comm _ _))
    have erased := (erases H (fun h => product fun _ => moved (ρ h) φ) fun h => moved (ρ h) φ).1 ψ ε unit
      (fun h => isState_product fun _ => (free.moved h).isState) free fun h => by rw [state_product]; exact finds h
    have joined := Program.sends_of_state (H := H) join (φ := superposition fun h => tensor (product fun _ => moved (ρ h) φ) (moved (ρ h) φ))
      (ψ := fingerprint (onEach (k + 1) ρ) (product fun _ => φ)) (by
        simp only [fingerprint, superposition, mulVec_smul, mulVec_sum]
        refine congrArg _ (Finset.sum_congr rfl fun h _ => (basisMap_equiv_mulVec _ _).trans (funext fun y => ?_))
        exact (mul_comm _ _).trans (Fin.prod_univ_succ fun i => moved (ρ h) φ (y i)).symm)
    rw [state_product] at spread
    refine ⟨ψ, finds, ?_⟩
    steps [sends_cut r (l * (k + 1)) (state φ), stores, sends_group l (k + 1) (state φ), Program.Sends.each fun _ : Fin l => spread, erased,
      Program.Sends.each fun _ : Fin l => joined]
    simp
  · count_gates
    simp only [Program.cost_each, Fintype.card_fin]; push_cast
    linarith [mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg l)]

/-- **Direct products.** -/
theorem prod {ρ : Γ₁ × Γ₂ →* Perm β} (first : HasStateInverter (firstFactor ρ) k₁ r₁ P₁ R₁ ε₁)
    (second : HasStateInverter (secondFactor (onEach (k₁ + 1) ρ)) k₂ r₂ P₂ R₂ ε₂) (ops : GroupOps A Γ₁) (acts₁ : Acts a (firstFactor ρ))
    (acts₂ : Acts a (secondFactor ρ)) :
    HasStateInverter ρ (r₁ + k₂ * (k₁ + 1) + k₁) (r₁ + r₂ * (k₁ + 1)) (P₁ + r₂ * (2 * R₁ + (k₁ + 1) * a + 2 * A) + P₂)
      (P₁ + k₂ * (2 * R₁ + (k₁ + 1) * a + 2 * A) + R₂ + k₁ * a + R₁) (2 * √r₂ * ε₁ + (2 * √k₂ * ε₁ + ε₂ + ε₁)) := by
  obtain ⟨S, _, run₁, hR₁, makeReferences, referencesCost, references⟩ := first.fingerprints ops acts₁ r₂
  obtain ⟨_, _, _, -, makeTargets, targetsCost, targets⟩ := first.fingerprints ops acts₁ k₂
  obtain ⟨S₂, _, pre₂, run₂, hP₂, hR₂, second⟩ := second
  apply of_stages (S := S × S₂)
  · intro H φ free
    obtain ⟨ψ, findsFirst, references⟩ := references H φ free.first
    obtain ⟨ψ₂, -, stores, findsSecond⟩ := second H (fingerprint (onEach (k₁ + 1) (firstFactor ρ)) (product fun _ => φ)) (free.power k₁).fingerprint
    refine ⟨state ψ ⊠ state ψ₂, ?_, fun (h₁, h₂) => ?_⟩
    · steps [references, stores]
      simp
    · obtain ⟨_, -, targets⟩ := targets H _ (free.moved (h₁, h₂)).first
      rw [show fingerprint (onEach (k₁ + 1) (firstFactor ρ)) (product fun _ => moved (ρ (h₁, h₂)) φ) =
        moved (secondFactor (onEach (k₁ + 1) ρ) h₂) (fingerprint (onEach (k₁ + 1) (firstFactor ρ)) (product fun _ => φ)) from
        fingerprint_moved (onEach (k₁ + 1) ρ) (h₁, h₂) (product fun _ => φ)] at targets
      have undo := acts₂.sends_undo (H := H) k₁ h₂ (φ := moved (ρ (h₁, h₂)) φ) (ψ := moved (firstFactor ρ h₁) φ)
        ((moved_moved ρ (1, h₂⁻¹) _ φ).trans (by simp))
      rw [value_pair]
      steps [sends_cut (r₁ + k₂ * (k₁ + 1)) k₁ (state (moved (ρ (h₁, h₂)) φ)), targets, findsSecond h₂, undo, findsFirst h₁]
      linarith
  · count_gates; constructor <;> linarith

end HasStateInverter
end EkexMemory
