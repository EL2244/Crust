import RigidMatrices.Round.Enforceable
import RigidMatrices.Round.ResetCost
import RigidMatrices.Round.ResetProver

/-!
# The gadget that does all the arithmetic

Whatever we compute from decomposed families is a sum of a few known sparse matrices and a few products of thin factors.
Lowering the rank and the sparsity turns any such sum into one decomposed family again. This one gadget stands in for
the paper's lemmas "Thin operations" and "Operations on decomposed families".
-/

noncomputable section

set_option synthInstance.maxSize 2000

namespace RigidMatrices.Round

open Finset

/-- The fixed matrices that we multiply by. -/
inductive Coefficient (φ : Format)
  | one
  | minusOne
  | const (c : Fin φ.constants)

/-- The terms of our sums, for registers indexed by `V`. -/
inductive Summand (φ : Format) (V : Type)
  /-- A register, multiplied on both sides by fixed matrices. -/
  | scaled (a : Coefficient φ) (i : V) (b : Coefficient φ)
  /-- The sparse part of a register. -/
  | sparsePart (i : V)
  /-- The product of the sparse parts of two registers. -/
  | sparseProduct (i j : V)
  /-- The left factor of one register times the right factor of another. -/
  | factors (i j : V)

variable {K V : Type} [Field K] {φ : Format} {ν : ℕ} {S : Stage K φ ν}

variable (S) in
/-- The matrix that a coefficient stands for. -/
def Coefficient.value : Coefficient φ → S.Matrix
  | one => 1
  | minusOne => -1
  | const c => (S.const c).toMatrix

theorem Coefficient.sparse {a : ℕ} (h : ∀ c, Sparse (2 ^ a) (S.const c).toMatrix) :
    ∀ c : Coefficient φ, Sparse (2 ^ a) (c.value S)
  | one => (Sparse.diagonal _).mono Nat.one_le_two_pow
  | minusOne => (Sparse.diagonal _).neg.mono Nat.one_le_two_pow
  | const c => h c

namespace Summand

variable (H : V → Register S)

/-- The family that a term stands for. -/
def value (σ : BitVec S.κ) (ℓ : BitVec S.j) : Summand φ V → S.Matrix
  | scaled a i b => a.value S * (H i).value σ ℓ * b.value S
  | sparsePart i => ((H i).sparse σ ℓ).toMatrix
  | sparseProduct i j => ((H i).sparse σ ℓ).toMatrix * ((H j).sparse σ ℓ).toMatrix
  | factors i j => (H i).left ℓ * Δ σ * (H j).right ℓ

/-- Its sparse part, which the verifier computes from the sparse parts `G` of the registers. -/
def known (G : V → S.SparsePart) (σ : BitVec S.κ) (ℓ : BitVec S.j) : Summand φ V → S.Matrix
  | scaled a i b => a.value S * (G i σ ℓ).toMatrix * b.value S
  | sparsePart i => (G i σ ℓ).toMatrix
  | sparseProduct i j => (G i σ ℓ).toMatrix * (G j σ ℓ).toMatrix
  | factors _ _ => 0

/-- Its left factors. -/
def left : Summand φ V → S.NewFamily
  | scaled a i _ => fun ℓ => a.value S * (H i).left ℓ
  | factors i _ => (H i).left
  | sparsePart _ | sparseProduct _ _ => 0

/-- Its right factors. -/
def right : Summand φ V → S.NewFamily
  | scaled _ i b => fun ℓ => (H i).right ℓ * b.value S
  | factors _ j => (H j).right
  | sparsePart _ | sparseProduct _ _ => 0

theorem value_eq (σ ℓ) (s : Summand φ V) :
    s.value H σ ℓ = s.known (H · |>.sparse) σ ℓ + s.left H ℓ * Δ σ * s.right H ℓ := by
  cases s <;> simp [value, known, left, right, Register.value, mul_add, add_mul, mul_assoc]

end Summand

/-- The sum of a list of terms. -/
def sumOf (terms : List (Summand φ V)) (H : V → Register S) : S.OldFamily :=
  fun σ ℓ => (terms.map (Summand.value H σ ℓ)).sum

/-- The sum of their sparse parts. -/
def knownSum (terms : List (Summand φ V)) (G : V → S.SparsePart) : S.OldFamily :=
  fun σ ℓ => (terms.map (Summand.known G σ ℓ)).sum

/-- `Z` is shown to hold the sum of the terms, in each batch. -/
def HoldsSum (terms : List (Summand φ V)) (H : V → S.Registers) (Z : S.Registers) : Prop :=
  Resets (fun w => knownSum terms (H · w |>.sparse)) (fun t w => (terms.get t).left (H · w))
    (fun t w => (terms.get t).right (H · w)) Z

theorem HoldsSum.value {terms : List (Summand φ V)} {H Z} (h : HoldsSum (S := S) terms H Z) (w) :
    (Z w).value = sumOf terms (H · w) := by
  funext σ ℓ
  rw [Resets.sound h]
  simp only [sumOf, knownSum, ← Fin.sum_univ_fun_getElem, Summand.value_eq, sum_add_distrib, List.get_eq_getElem]

variable [Fintype K] {Γ : Type} [Context Γ] {S : Stages K φ Γ} (terms : List (Summand φ V))

/-! ## The verifier -/

@[checkable] theorem Coefficient.listed (hS : Accessible S) (c : Coefficient φ) :
    Listed (fun γ => logOrder γ / 16) fun γ => c.value (S γ) := by
  cases c <;> simp only [value] <;> checkable

@[checkable] theorem listed_knownSum {G : V → ∀ γ, (S γ).SparsePart} {σ : ∀ γ, BitVec (S γ).κ} {ℓ : ∀ γ, BitVec (S γ).j}
    (hS : Accessible S) (hG : ∀ v, Accessible (G v)) (hσ : Accessible σ) (hℓ : Accessible ℓ) :
    Listed (fun γ => logOrder γ / 4) fun γ => knownSum terms (G · γ) (σ γ) (ℓ γ) := by
  induction terms with
  | nil => simp only [knownSum, List.map_nil, List.sum_nil]; checkable
  | cons s terms ih =>
    refine (Listed.add (a := fun γ => logOrder γ / 4) ?_ ih).mono (by simp)
    cases s <;> simp only [Summand.known] <;> checkable

theorem cheap_holdsSum {H : V → _} {Z} (hS : Accessible S) (hH : ∀ v, IsArray S (H v)) (hZ : IsArray S Z) :
    Cheap S fun γ y => HoldsSum terms (H · γ y) (Z γ y) := by
  choose G a b hG ha hb same using hH
  obtain rfl := funext same
  have hW : Accessible fun x : Σ γ, Fin (S γ).batches => (S x.1).W := by checkable
  have fixed (c : Coefficient φ) : IsBatchTerm S fun γ _ _ _ => c.value (S γ) :=
    .sparse hW fun _ _ => c.sparse fun _ => KnownMatrix.sparse _
  refine cheap_resets (G := fun γ w => knownSum terms (G · γ w))
    (X := fun t γ w y => (terms.get t).left fun v => ⟨G v γ w, y (a v γ w), y (b v γ w)⟩)
    (Y := fun t γ w y => (terms.get t).right fun v => ⟨G v γ w, y (a v γ w), y (b v γ w)⟩)
    hS (by checkable) (fun t => ?_) (fun t => ?_) hZ
  · cases terms.get t <;> simp only [Summand.left]
    exacts [.mul_apply hW (fixed _) (.unknown (by checkable)), .zero hW, .zero hW, .unknown (by checkable)]
  · cases terms.get t <;> simp only [Summand.right]
    exacts [.mul_apply hW (.unknown (by checkable)) (fixed _), .zero hW, .zero hW, .unknown (by checkable)]

/-! ## The prover -/

section
variable {H : V → ∀ γ, (S γ).Registers} (hS : PolyAccessible S) (hH : ∀ v, PolyAccessible (H v))
include hS hH

theorem reads_knownSum : PolyAccessible fun γ w => knownSum terms (H · γ w |>.sparse) := by
  induction terms with
  | nil => unfold knownSum; simp only [List.map_nil, List.sum_nil]; checkable
  | cons s terms ih =>
    have first : PolyAccessible fun γ w σ ℓ => s.known (H · γ w |>.sparse) σ ℓ := by
      cases s <;> simp only [Summand.known] <;> checkable
    have add {A B : ∀ γ, Fin (S γ).batches → (S γ).OldFamily} (hA : PolyAccessible A) (hB : PolyAccessible B) :
        PolyAccessible fun γ w σ ℓ => A γ w σ ℓ + B γ w σ ℓ := by checkable
    exact add first ih

theorem reads_left : PolyAccessible fun γ t w => (terms.get t).left (H · γ w) :=
  .of_forall fun t => by cases terms.get t <;> simp only [Summand.left] <;> checkable

theorem reads_right : PolyAccessible fun γ t w => (terms.get t).right (H · γ w) :=
  .of_forall fun t => by cases terms.get t <;> simp only [Summand.right] <;> checkable

theorem holdsSum_inNP {Z : ∀ γ, (S γ).Registers} (hZ : PolyAccessible Z) : InNP fun γ => HoldsSum terms (H · γ) (Z γ) :=
  resets_inNP hS (reads_knownSum terms hS hH) (reads_left terms hS hH) (reads_right terms hS hH) hZ

theorem attains_holdsSum : Attains S fun γ =>
    (∀ w σ ℓ, Sparse (2 ^ (logOrder γ / 8)) (knownSum terms (H · γ w |>.sparse) σ ℓ)) → ∃ Z, HoldsSum terms (H · γ) Z :=
  attains_resets _ _ _ hS (reads_knownSum terms hS hH) (reads_left terms hS hH) (reads_right terms hS hH)

end

/-- **Sums can be put into new registers,** as long as their known parts are `N ^ (1/8)`-sparse. -/
theorem Enforceable.sums {C m : ℕ} {pre post : Property K φ (V ⊕ Fin m)} (h : Enforceable C pre post)
    (terms : Fin m → List (Summand φ V)) :
    Enforceable C
      (fun ν S H => (∀ k σ ℓ, Sparse (2 ^ (ν / 8)) (knownSum (terms k) (H · |>.sparse) σ ℓ)) ∧
        ∀ Z : Fin m → Register S, (∀ k, (Z k).value = sumOf (terms k) H) → pre S (Sum.elim H Z))
      fun _ S H => ∃ Z : Fin m → Register S, (∀ k, (Z k).value = sumOf (terms k) H) ∧ post S (Sum.elim H Z) :=
  let Sums : JointProperty K φ (V ⊕ Fin m) := fun _ _ H => ∀ k, HoldsSum (terms k) (fun v => H (.inl v)) (H (.inr k))
  h.step (Gadget := Sums) (Honest := Sums)
    (cheap := fun _ _ _ _ hS hH => .of_cheap (.finite fun k => cheap_holdsSum (terms k) hS (fun _ => hH _) (hH _)))
    (inNP := fun _ _ _ _ hS hH => .forall_finite fun k => holdsSum_inNP (terms k) hS (fun _ => hH _) (hH _))
    (found := fun _ _ _ _ hS hH => (Attains.finite fun k => attains_holdsSum (terms k) hS hH).mono
      fun _ found pre => Classical.skolem.1 fun k => found k fun w => (pre w).1 k)
    (sound := fun _ _ _ _ holds w post => ⟨_, fun k => (holds k).value w, post⟩)
    (complete := fun _ _ _ _ pre holds => ⟨holds, fun w => (pre w).2 _ fun k => (holds k).value w⟩)

end RigidMatrices.Round
