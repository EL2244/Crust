import EkexMemory.Fingerprint.Order

/-! # From an inverter to fingerprints

An inverter finds `h` from a code `Y` and its image under `h`. Whatever can be found can be erased, so an inverter prepares the
uniform superposition over the orbit of `Y`. Nothing here is special to codes: `X` is any register on which the group acts freely. -/

noncomputable section
namespace EkexMemory
open Matrix Complexity Shared.Quantum Assertion
open Equiv (Perm)
variable [Model] {Γ Γ₁ Γ₂ X : Type} [Group Γ] [Group Γ₁] [Group Γ₂] [Register Γ] [Register Γ₁] [Register Γ₂] [Register X]
  {ρ : Γ →* Perm X} {k r : ℕ} {P R ε P₁ R₁ ε₁ P₂ R₂ ε₂ A : ℝ} {error error' : Oracle → X → ℝ} {good : Oracle → X → Prop}

/-- **An inverter.** A circuit of `P` gates turns `Y` into a stored state. From that and the image of `Y` under any `h`, a circuit of `R`
gates finds `h`, except with probability `(error H Y)²`. -/
def HasInverter (ρ : Γ →* Perm X) (P R : ℝ) (error : Oracle → X → ℝ) : Prop :=
  ∃ (S : Type) (_ : Register S) (pre : Program X S) (run : Program (S × X) Γ), pre.cost ≤ P ∧ run.cost ≤ R ∧
    ∀ H Y, ∃ ψ, IsState ψ ∧ pre.Sends H 0 (value Y) (state ψ) ∧ ∀ h, run.Sends H (error H Y) (state ψ ⊠ value (ρ h Y)) (value h)

open Classical in
/-- The error `ε` at the good codes, and no promise at the others. -/
def errorOn (good : Oracle → X → Prop) (ε : ℝ) (H : Oracle) (Y : X) : ℝ := if good H Y then ε else 1

/-- The group acts freely, and its operations and its action take at most `A` gates each. -/
structure FreeAction (A : ℝ) (ρ : Γ →* Perm X) : Prop extends GroupOps A Γ where
  free : ∀ Y, Function.Injective (ρ · Y)
  act : Computes A fun x : Γ × X => ρ x.1 x.2

omit [Model] in
theorem act_act (ρ : Γ →* Perm X) (g h : Γ) (Y : X) : ρ g (ρ h Y) = ρ (g * h) Y := by rw [map_mul]; rfl

omit [Model] in
theorem superposition_tensor {α β : Type} (φ : Γ → Ket α) (ψ : Ket β) : (superposition fun h => tensor (φ h) ψ) = tensor (superposition φ) ψ := by
  ext y; simp [superposition, Finset.sum_mul, mul_assoc]

/-- A code is classical, so it can be copied. -/
theorem sends_fanOut {H : Oracle} (l : ℕ) (Y : X) : (Program.of (Runs.rewire ((Reads.pi fun _ : Fin l => reads_copy (X := X)).rewire .refl
    (IsWiring.units (ι := Fin l))) .refl .withUnit)).Sends H 0 (value Y) (value Y ⊠ copies l (value Y)) := by
  rw [copies, all_value, ← state_ket, ← state_ket, ← state_tensor, ← product_ket]
  refine Program.sends_of_state _ (funext fun y => ?_)
  by_cases e : y.1 = Y <;> simp [controlled_apply, tensorPi_apply, basisMap_apply, product, ket_apply, e]

namespace HasInverter

/-- The preprocessing may err too. -/
theorem of_stages {S : Type} {_ : Register S} {pre : Program X S} {run : Program (S × X) Γ}
    (correct : ∀ H Y, good H Y → ∃ Q, pre.Sends H ε₁ (value Y) Q ∧ ∀ h, run.Sends H ε₂ (Q ⊠ value (ρ h Y)) (value h))
    (gates : pre.cost ≤ P ∧ run.cost ≤ R) : HasInverter ρ P R (errorOn good (ε₁ + ε₂)) := by
  obtain ⟨S, _, store, load, same, free, pure⟩ := purify pre
  refine ⟨S, _, store, (load.frame _).andThen run, same.trans_le gates.1, by simpa [free] using gates.2, fun H Y => ?_⟩
  obtain ⟨ψ, unit, stores, loads⟩ := pure H _ (isState_ket Y)
  rw [state_ket] at stores loads
  refine ⟨ψ, unit, stores, fun h => ?_⟩
  unfold errorOn
  split_ifs with hY
  · obtain ⟨Q, first, second⟩ := correct H Y hY
    exact ((loads first).frame _).andThen (second h)
  · exact Program.sends_one _

theorem mono : HasInverter ρ P₁ R₁ error → P₁ ≤ P → R₁ ≤ R → (∀ H Y, min (error H Y) 1 ≤ error' H Y) → HasInverter ρ P R error'
  | ⟨S, _, pre, run, hP, hR, h⟩, leP, leR, le => ⟨S, _, pre, run, hP.trans leP, hR.trans leR, fun H Y =>
      (h H Y).imp fun _ ⟨unit, stores, finds⟩ =>
        ⟨unit, stores, fun g => (min_le_iff.1 (le H Y)).elim (finds g).weaken run.sends_one.weaken⟩⟩

/-- **Fingerprints of a code.** Whether or not the inverter succeeds at `Y`, they hold only codes of its orbit. -/
theorem fingerprints (inverter : HasInverter ρ P R error) (action : FreeAction A ρ) (l : ℕ) :
    ∃ (S : Type) (_ : Register S) (run : Program (S × X) Γ), run.cost ≤ R ∧
    ∃ make : Program X (S × (Fin l → X)), make.cost ≤ P + l * (2 * R + 5 * A) ∧ ∀ H Y,
      (∃ ψ, (∀ h, run.Sends H (error H Y) (state ψ ⊠ value (ρ h Y)) (value h)) ∧
        make.Sends H (2 * √l * error H Y) (value Y) (state ψ ⊠ copies l (state (fingerprint ρ (ket Y))))) ∧
      make.Sends H 0 (value Y) (anything ⊠ copies l (among fun Z => ∃ h, ρ h Y = Z)) := by
  obtain ⟨S, _, pre, run, hP, hR, inverter⟩ := inverter
  obtain ⟨erase, cost, erases⟩ := run.erase (γ := X) action.divide l
  -- Draw `h` in superposition, and write the image of `Y` twice.
  obtain ⟨shuffle, shuffleCost, shuffles⟩ : ∃ p : Program X (X × Γ × X), p.cost ≤ 3 * A ∧ ∀ H Y,
      p.Sends H 0 (value Y) (state (superposition fun h => tensor (ket (ρ h Y)) (tensor (ket h) (ket (ρ h Y))))) := by
    have write := (action.act.runs.andThen (runs_one.kronecker runs_copy)).andThen
      ((IsWiring.exchange.trans (IsWiring.refl.prod .comm)).trans (IsWiring.assoc.symm.trans (IsWiring.comm.prod .refl))).runs
    apply Program.exists_of
    · intro H Y
      have spread := sends_spread (H := H) action.uniform write (φ := ket Y)
        (ψ := fun h => tensor (tensor (ket (ρ h Y)) (tensor (ket h) (ket (ρ h Y)))) (ket Y)) fun h => by
          simp only [← mulVec_mulVec, tensor_ket, basisMap_mulVec_ket]
          rw [← tensor_ket (h, Y), kronecker_mulVec_tensor, one_mulVec, basisMap_mulVec_ket, tensor_ket, basisMap_mulVec_ket]
          rfl
      rw [superposition_tensor, state_tensor, state_ket] at spread
      steps [spread]
      simp
    · count_gates; linarith [action.act.len_value_le]
  -- Afterwards, remove one of the two copies.
  obtain ⟨Y₀⟩ := (inferInstance : Nonempty X)
  have uncopy := IsWiring.comm.runs.andThen
    (Runs.congr (reads_swap (IsProj.id.hasCirc (s := 0)) Y₀) fun _ => controlled_basisMap fun Y => Equiv.swap Y₀ Y)
  simp only [basisMap_mul_basisMap] at uncopy
  refine ⟨S, _, run, hR, ?_⟩
  apply Program.exists_of
  · intro H Y
    obtain ⟨ψ, unit, stores, finds⟩ := inverter H Y
    obtain ⟨erased, stays⟩ := erases H (fun h => ket (ρ h Y)) fun h => ket (ρ h Y)
    refine ⟨⟨ψ, finds, ?_⟩, ?_⟩
    · have erased := erased ψ (error H Y) unit (fun _ => isState_ket _) (by simpa only [IsFree, moved_ket] using isFree_ket (action.free Y))
        (by simpa only [state_ket] using finds)
      have single := Program.sends_of_state (H := H) uncopy (φ := superposition fun h => tensor (ket (ρ h Y)) (ket (ρ h Y)))
        (ψ := tensor (fingerprint ρ (ket Y)) (ket Y₀)) (by
          rw [fingerprint, ← superposition_tensor]
          simp only [superposition, mulVec_smul, mulVec_sum, moved_ket, tensor_ket, basisMap_mulVec_ket]
          simp)
      rw [state_tensor] at single
      steps [sends_fanOut l Y, stores, Program.Sends.each fun _ : Fin l => shuffles H Y, erased,
        Program.Sends.each fun _ : Fin l => (single.andThen (Program.sends_fst _ _)).weaken (add_zero 0).le]
      simp
    · have stays := (stays (fun Z => ∃ h, ρ h Y = Z) fun h Z outside => ket_of_ne fun e => outside ⟨h, e.symm⟩).pre
        (and_mono (le_anything (state ψ)) le_rfl)
      have single := Program.sends_among (H := H) uncopy (E := fun y => ∃ h, ρ h Y = y.2) (F := fun y => (∃ h, ρ h Y = y.1) ∧ True)
        fun _ inside => ⟨inside, trivial⟩
      rw [← among_and (fun Z => ∃ h, ρ h Y = Z) fun _ => True] at single
      steps [sends_fanOut l Y, stores, Program.Sends.each fun _ : Fin l => shuffles H Y, stays,
        Program.Sends.each fun _ : Fin l => (single.andThen (Program.sends_fst _ _)).weaken (add_zero 0).le]
      simp
  · count_gates
    simp only [Program.cost_each, Program.cost_andThen, Program.cost_fst, Fintype.card_fin, Nat.cast_zero]
    have l0 := Nat.cast_nonneg (α := ℝ) l
    have short : 300 * len X ≤ 2 * A - A := by
      have := action.act.len_le
      rw [len_prod] at this; push_cast at this
      linarith [Nat.cast_nonneg (α := ℝ) (len X), Nat.cast_nonneg (α := ℝ) (len Γ)]
    linarith [mul_le_mul_of_nonneg_left shuffleCost l0, mul_le_mul_of_nonneg_left short l0, mul_le_mul_of_nonneg_left hR l0]

/-- **Direct products.** An inverter for the first factor prepares fingerprints, on which a state inverter finds the second. -/
theorem prod {ρ : Γ₁ × Γ₂ →* Perm X} (first : HasInverter (firstFactor ρ) P₁ R₁ (errorOn good ε₁))
    (second : HasStateInverter (secondFactor ρ) k r P₂ R₂ ε₂) (invariant : ∀ H Y h, good H Y → good H (ρ h Y))
    (free : ∀ Y, Function.Injective (ρ · Y)) (action : FreeAction A (firstFactor ρ))
    (undo : Computes A fun x : Γ₂ × X => secondFactor ρ x.1⁻¹ x.2) :
    HasInverter ρ (P₁ + r * (2 * R₁ + 5 * A) + P₂) (P₁ + k * (2 * R₁ + 5 * A) + R₂ + R₁ + 2 * A)
      (errorOn good (2 * √r * ε₁ + (2 * √k * ε₁ + ε₂ + ε₁))) := by
  obtain ⟨S, _, run₁, hR₁, makeReferences, referencesCost, references⟩ := first.fingerprints action r
  obtain ⟨_, _, _, -, makeTargets, targetsCost, targets⟩ := first.fingerprints action k
  obtain ⟨S₂, _, pre₂, run₂, hP₂, hR₂, second⟩ := second
  apply of_stages (S := S × S₂)
  · intro H Y hY
    obtain ⟨⟨ψ, findsFirst, references⟩, -⟩ := references H Y
    rw [errorOn, ite_eq_left hY] at findsFirst references
    obtain ⟨ψ₂, -, stores, findsSecond⟩ := second H _ (isFree_ket (free Y)).fingerprint
    refine ⟨state ψ ⊠ state ψ₂, ?_, fun (h₁, h₂) => ?_⟩
    · steps [references, stores]
      simp
    · obtain ⟨⟨_, -, targets⟩, -⟩ := targets H (ρ (h₁, h₂) Y)
      rw [errorOn, ite_eq_left (invariant H Y _ hY), ← moved_ket, fingerprint_moved] at targets
      have undo := undo.sends₂ (H := H) (f := fun g Y => secondFactor ρ g⁻¹ Y) h₂ (ρ (h₁, h₂) Y)
      rw [show secondFactor ρ h₂⁻¹ (ρ (h₁, h₂) Y) = firstFactor ρ h₁ Y from (act_act ρ (1, h₂⁻¹) _ Y).trans (by simp)] at undo
      rw [value_pair]
      steps [Program.sends_copy (ρ (h₁, h₂) Y), targets, findsSecond h₂, undo, findsFirst h₁]
      linarith
  · count_gates; constructor <;> linarith [undo.len_value_le]

end HasInverter
end EkexMemory
