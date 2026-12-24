import RigidMatrices.Hadamard
import RigidMatrices.Halving.Equations
import RigidMatrices.System.Recursion

/-!
# Entrywise products in an invariant system

`Hadamard.lean` writes the entrywise product as a formula in sums, ordinary products, and known matrices with one
entry in each row and column. Here that formula becomes a term of an invariant system. Its length is polynomial in
`log N` and in the number of colors, so both must be among the ignored factors.
-/

noncomputable section

namespace RigidMatrices

open Finset Matrix

namespace IsTerm

variable {Γ K : Type} [Context Γ] [Field K] [Finite K] {φ : Format} {n j W V slack : Γ → ℕ}
  {T : ∀ γ, Tables K φ (2 ^ logOrder γ) (n γ)}
  {t t' : ∀ γ, (ℕ → Family K (logOrder γ) (n γ) (j γ)) → Family K (logOrder γ) (n γ) (j γ)}
  {f : ∀ γ : Γ, Fin (2 ^ logOrder γ) → Fin (2 ^ logOrder γ)}
  (hW : Accessible W) (hn : Accessible n) (few : Polylog n) (hj : Accessible j) (short : Polylog j)
include hW hn few hj short

local notation "𝓛" => fun γ => System.language (T γ) (j γ) (W γ) (V γ) (slack γ)

/-! ## The known matrices -/

theorem diagonal (d : ∀ γ, Fin (2 ^ logOrder γ) → Fin (n γ) → K) (hd : Accessible d := by checkable) :
    IsTerm 𝓛 fun γ _ _ => Matrix.diagonal (d γ) :=
  sparse (G := fun γ _ => Matrix.diagonal (d γ)) hW fun _ _ => (Sparse.diagonal _).mono Nat.one_le_two_pow

theorem permMatrix (π : ∀ γ : Γ, Equiv.Perm (Fin (2 ^ logOrder γ))) (hπ : Accessible fun γ u => π γ u) :
    IsTerm 𝓛 fun γ _ _ => (π γ).permMatrix (Fin (n γ) → K) := by
  have listed : Listed (fun _ => 0) fun γ => (π γ).permMatrix (Fin (n γ) → K) :=
    (Listed.single (d := fun _ _ => 1) hπ (by checkable) (by checkable) hn few).congr
      fun _ => Matrix.ext fun _ _ => by simp [eq_comm]
  exact sparse (G := fun γ _ => (π γ).permMatrix _) hW (fun _ _ => (Sparse.permMatrix _).mono Nat.one_le_two_pow)
    ((listed.comp Sigma.fst (by checkable)).mono fun _ => Nat.zero_le _)

theorem keep {c : ∀ γ : Γ, Fin (2 ^ logOrder γ) → ℕ} {a : Γ → ℕ} (hc : Accessible c) (ha : Accessible a) :
    IsTerm 𝓛 fun γ _ _ => RigidMatrices.keep fun u => c γ u = a γ :=
  diagonal hW hn few hj short fun γ u => if c γ u = a γ then 1 else 0

theorem rotation {a : ∀ γ : Γ, Fin (2 ^ logOrder γ)} (ha : Accessible a) :
    IsTerm 𝓛 fun γ _ _ => RigidMatrices.rotation (a γ) :=
  (permMatrix hW hn few hj short (fun γ => Equiv.addRight (a γ)) (by simp only [Equiv.coe_addRight]; checkable)).congr
    fun _ _ => funext fun _ => Matrix.ext fun _ _ => by simp [RigidMatrices.rotation]

macro_rules | `(tactic| expressible_step) => `(tactic| with_reducible_and_instances first
  | apply IsTerm.keep
  | apply IsTerm.rotation)

/-! ## Shears, one bit of the shift at a time -/

variable (wide : ∀ γ, logOrder γ ≤ slack γ)
include wide

theorem shearColumns (hf : Accessible f) (ht : IsTerm 𝓛 t) :
    IsTerm 𝓛 fun γ y ℓ => RigidMatrices.shearColumns (f γ) (t γ y ℓ) := by
  refine (recursion (n := logOrder) (fun γ y i ℓ => RigidMatrices.shearColumns (lowBits i (f γ)) (t γ y ℓ))
    (fun γ i _ z ℓ => shearStep (f γ) i (z ℓ)) .logOrder (.of_le wide)
    (fun _ _ _ => funext fun _ => shearStep_shearColumns ..)
    (ht.congr fun _ _ => funext fun _ => shearColumns_lowBits_zero ..) ?_).congr fun _ _ => by rw [lowBits_eq le_rfl]
  unfold shearStep
  expressible <;> checkable

theorem shearRows (hf : Accessible f) (ht : IsTerm 𝓛 t) :
    IsTerm 𝓛 fun γ y ℓ => RigidMatrices.shearRows (f γ) (t γ y ℓ) := by
  refine (recursion (n := logOrder) (fun γ y i ℓ => RigidMatrices.shearRows (lowBits i (f γ)) (t γ y ℓ))
    (fun γ i _ z ℓ => rowStep (f γ) i (z ℓ)) .logOrder (.of_le wide)
    (fun _ _ _ => funext fun _ => rowStep_shearRows ..)
    (ht.congr fun _ _ => funext fun _ => shearRows_lowBits_zero ..) ?_).congr fun _ _ => by rw [lowBits_eq le_rfl]
  unfold rowStep
  expressible <;> checkable

macro_rules | `(tactic| expressible_step) => `(tactic| with_reducible_and_instances first
  | apply IsTerm.shearColumns
  | apply IsTerm.shearRows)

/-! ## The sum over the colors -/

theorem hadamardByColors {color : ∀ γ : Γ, Fin (2 ^ logOrder γ) → ℕ} (hcolor : Accessible color)
    (hslack : Accessible slack) (ht : IsTerm 𝓛 t) (ht' : IsTerm 𝓛 t') :
    IsTerm 𝓛 fun γ y ℓ => RigidMatrices.hadamardByColors (color γ) (slack γ) (t γ y ℓ) (t' γ y ℓ) := by
  have total (a b : ℕ) :
      IsTerm 𝓛 fun γ y => ∑ c ∈ range (slack γ), fun ℓ => hadamardOfColor (color γ) c (y a ℓ) (y b ℓ) := by
    refine sum_range hslack (.of_le fun _ => le_rfl) (zero hW) ?_
    unfold hadamardOfColor
    expressible <;> checkable
  refine operation (fun γ x x' ℓ => RigidMatrices.hadamardByColors (color γ) (slack γ) (x ℓ) (x' ℓ)) ht ht'
    fun a b c => .eq (unknown (a := fun _ => c) .const) ((total a b).congr fun _ _ => funext fun _ => ?_)
  rw [Finset.sum_apply, RigidMatrices.hadamardByColors]

end IsTerm

end RigidMatrices
