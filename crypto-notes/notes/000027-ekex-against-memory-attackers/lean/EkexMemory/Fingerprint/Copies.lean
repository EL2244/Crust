import Shared.Quantum.Programs.Gentle

/-! # Copies of a state, and a group that acts on them

A group acts on the values of a register, and so on its states. The fingerprint of a state is the uniform superposition of its
images. This file has the algebra of fingerprints, and the small programs that regroup and move copies. -/

noncomputable section
namespace EkexMemory
open Matrix Complexity Shared.Quantum Assertion
open Equiv (Perm)
variable {Γ Γ₁ Γ₂ α β : Type} [Group Γ] [Group Γ₁] [Group Γ₂] [Register Γ] [Register Γ₁] [Register Γ₂] [Register α] [Register β]
  {φ : Ket β}

/-! ## Fingerprints -/

/-- The state after a permutation of the values. -/
def moved (σ : Perm β) (φ : Ket β) : Ket β := fun b => φ (σ.symm b)

theorem moved_moved (ρ : Γ →* Perm β) (g h : Γ) (φ : Ket β) : moved (ρ g) (moved (ρ h) φ) = moved (ρ (g * h)) φ := by
  rw [map_mul]; rfl

theorem moved_one (φ : Ket β) : moved 1 φ = φ := rfl

theorem moved_ket (σ : Perm β) (b : β) : moved σ (ket b) = ket (σ b) :=
  (basisMap_equiv_mulVec σ _).symm.trans (basisMap_mulVec_ket _ _)

/-- **The fingerprint** of `φ`. For a code `Y` the paper writes it |YΓ⟩. -/
def fingerprint (ρ : Γ →* Perm β) (φ : Ket β) : Ket β := superposition fun g => moved (ρ g) φ

/-- The images of `φ` are orthonormal. They are then what the paper calls an equivariant family. -/
def IsFree (ρ : Γ →* Perm β) (φ : Ket β) : Prop := ∀ g h, braket (moved (ρ g) φ) (moved (ρ h) φ) = if g = h then 1 else 0

/-- The action on each register of an array. -/
def onEach (l : ℕ) (ρ : Γ →* Perm β) : Γ →* Perm (Fin l → β) where
  toFun g := .piCongrRight fun _ => ρ g
  map_one' := by ext x i; exact congrArg (fun σ : Perm β => σ (x i)) (map_one ρ)
  map_mul' g h := by ext x i; exact congrArg (fun σ : Perm β => σ (x i)) (map_mul ρ g h)

/-- The actions of the two factors of a product. -/
abbrev firstFactor (ρ : Γ₁ × Γ₂ →* Perm β) : Γ₁ →* Perm β := ρ.comp (.inl Γ₁ Γ₂)
@[inherit_doc firstFactor] abbrev secondFactor (ρ : Γ₁ × Γ₂ →* Perm β) : Γ₂ →* Perm β := ρ.comp (.inr Γ₁ Γ₂)

/-- A fingerprint for the first factor forgets that factor, and the second still acts on it. -/
theorem fingerprint_moved (ρ : Γ₁ × Γ₂ →* Perm β) (h : Γ₁ × Γ₂) (φ : Ket β) :
    fingerprint (firstFactor ρ) (moved (ρ h) φ) = moved (secondFactor ρ h.2) (fingerprint (firstFactor ρ) φ) := by
  ext b
  simp only [fingerprint, superposition, moved, Pi.smul_apply, Finset.sum_apply]
  refine congrArg _ (Fintype.sum_equiv (Equiv.mulRight h.1) _ _ fun g => ?_)
  exact congrFun ((moved_moved ρ (g, 1) h φ).trans (Eq.trans (by simp [Prod.mul_def]) (moved_moved ρ (1, h.2) (g * h.1, 1) φ).symm)) b

namespace IsFree
variable {ρ : Γ →* Perm β} (free : IsFree ρ φ)
include free

theorem isState : IsState φ := by
  have := free 1 1
  rw [map_one, moved_one, ite_eq_left rfl] at this
  rw [IsState, normSq_eq_re, this, Complex.one_re]

theorem moved (g : Γ) : IsFree ρ (moved (ρ g) φ) := fun h h' => by simp [moved_moved, -map_mul, free _ _]

theorem restrict {f : Γ₁ →* Γ} (hf : Function.Injective f) : IsFree (ρ.comp f) φ :=
  fun g h => (free (f g) (f h)).trans (by simp only [hf.eq_iff])

theorem power (k : ℕ) : IsFree (onEach (k + 1) ρ) (product fun _ => φ) := fun g h =>
  (braket_product (fun _ : Fin (k + 1) => EkexMemory.moved (ρ g) φ) fun _ => EkexMemory.moved (ρ h) φ).trans (by
    rw [free]; split_ifs <;> simp)

end IsFree

theorem IsFree.first {ρ : Γ₁ × Γ₂ →* Perm β} (free : IsFree ρ φ) : IsFree (firstFactor ρ) φ :=
  free.restrict fun _ _ => congrArg Prod.fst

theorem IsFree.fingerprint {ρ : Γ₁ × Γ₂ →* Perm β} (free : IsFree ρ φ) : IsFree (secondFactor ρ) (fingerprint (firstFactor ρ) φ) := by
  intro g h
  rw [← fingerprint_moved ρ (1, g), ← fingerprint_moved ρ (1, h), EkexMemory.fingerprint, EkexMemory.fingerprint, braket_superposition]
  by_cases e : g = h <;> simp [moved_moved, -map_mul, free _ _, e]

theorem isFree_ket {ρ : Γ →* Perm β} {b : β} (free : Function.Injective (ρ · b)) : IsFree ρ (ket b) := fun g h => by
  simp only [moved_ket, braket_ket_left, ket_apply, free.eq_iff]

/-! ## Copies -/

/-- `l` registers that each satisfy `P`. -/
abbrev copies (l : ℕ) (P : Assertion β) : Assertion (Fin l → β) := all fun _ => P

variable [Model] {H : Oracle} {a c : ℝ}

abbrev cutCopies (β : Type) [Register β] (k l : ℕ) : Program (Fin (k + l) → β) ((Fin k → β) × (Fin l → β)) :=
  .wire ((IsWiring.renumber finSumFinEquiv).trans .cut)

theorem sends_cut (k l : ℕ) (P : Assertion β) : (cutCopies β k l).Sends H 0 (copies (k + l) P) (copies k P ⊠ copies l P) :=
  Program.sends_wire _ fun x y => (Fintype.prod_sum_type fun i => P.op (x (finSumFinEquiv i)) (y (finSumFinEquiv i))).symm.trans
    (finSumFinEquiv.prod_comp fun i => P.op (x i) (y i))

abbrev groupCopies (β : Type) [Register β] (k l : ℕ) : Program (Fin (k * l) → β) (Fin k → Fin l → β) :=
  .wire ((IsWiring.renumber finProdFinEquiv).trans .rows)

theorem sends_group (k l : ℕ) (P : Assertion β) : (groupCopies β k l).Sends H 0 (copies (k * l) P) (copies k (copies l P)) :=
  Program.sends_wire _ fun x y => (Fintype.prod_prod_type fun i => P.op (x (finProdFinEquiv i)) (y (finProdFinEquiv i))).symm.trans
    (finProdFinEquiv.prod_comp fun i => P.op (x i) (y i))

theorem sends_zip (l : ℕ) (P : Assertion α) (Q : Assertion β) :
    (Program.wire (IsWiring.unzip (ι := Fin l)).symm).Sends H 0 (copies l P ⊠ copies l Q) (copies l (P ⊠ Q)) :=
  Program.sends_wire _ fun x y => by simp [all, Assertion.and, tensorPi_apply, Finset.prod_mul_distrib]

/-- A group element acts on a register in place, at `a` gates. -/
def Acts (a : ℝ) (ρ : Γ →* Perm β) : Prop := Reads a fun _ g => basisMap (ρ g)

omit [Model] in
theorem tensorPi_basisMap (l : ℕ) (f : β → β) : (tensorPi fun _ : Fin l => basisMap f) = basisMap fun x i => f (x i) :=
  Matrix.ext fun y x => by simp [tensorPi_apply, basisMap_apply, Fintype.prod_boole, funext_iff]

omit [Model] in
theorem controlled_basisMap (f : α → β → β) : (controlled fun x => basisMap (f x)) = basisMap fun y : α × β => (y.1, f y.1 y.2) := by
  ext y x
  by_cases e : y.1 = x.1 <;> simp [controlled_apply, basisMap_apply, Prod.ext_iff, e]

omit [Model] in
theorem controlled_ket {γ : Type} (V : α → Matrix γ β ℂ) (x : α) (φ : Ket β) :
    controlled V *ᵥ tensor (ket x) φ = tensor (ket x) (V x *ᵥ φ) := by
  ext y
  rw [controlled_mulVec]
  by_cases e : y.1 = x <;> simp [ket_apply, e, mulVec, dotProduct]

namespace Acts
variable {ρ : Γ →* Perm β}

theorem onEach (h : Acts a ρ) (l : ℕ) : Acts (l * a) (onEach l ρ) :=
  ((Reads.pi fun _ : Fin l => h).mono (by simp)).congr fun _ _ => tensorPi_basisMap l _

theorem inverse (h : Acts a ρ) : Reads a fun _ g => basisMap (ρ g⁻¹) :=
  (Reads.conjTranspose h).congr fun _ g => by rw [map_inv]; exact conjTranspose_basisMap _

/-- Applies the inverse of `g` to `l` copies. -/
theorem sends_undo (h : Acts a ρ) (l : ℕ) (g : Γ) {φ ψ : Ket β} (e : moved (ρ g⁻¹) φ = ψ) :
    (Program.of (h.onEach l).inverse).Sends H 0 (value g ⊠ copies l (state φ)) (value g ⊠ copies l (state ψ)) := by
  simp only [copies, ← state_product, ← e]
  refine Reads.sends _ g fun χ hχ => ?_
  obtain ⟨z, rfl⟩ := holds_state.1 hχ
  exact holds_state.2 ⟨z, by rw [mulVec_smul, basisMap_equiv_mulVec]; rfl⟩

end Acts

/-- A permutation of the basis, applied beside a uniform group element. -/
theorem sends_spread {γ : Type} [Register γ] (uniform : Creates a (uniformKet Γ)) {V : Matrix γ (Γ × α) ℂ} (runs : Runs c fun _ => V)
    {φ : Ket α} {ψ : Γ → Ket γ} (h : ∀ g, V *ᵥ tensor (ket g) φ = ψ g) :
    (Program.of (((uniform.append α).andThen IsWiring.comm.runs).andThen runs)).Sends H 0 (state φ) (state (superposition ψ)) := by
  refine Program.sends_of_state _ ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, append_mulVec, basisMap_equiv_mulVec, superposition, ← funext h, ← mulVec_sum, ← mulVec_smul]
  congr 1; ext y
  simp [uniformKet, ket_apply, mul_comm]

/-- Keeping the junk makes the result of a program a pure state. -/
theorem purify (p : Program α β) : ∃ (S : Type) (_ : Register S) (store : Program α S) (load : Program S β),
    store.cost = p.cost ∧ load.cost = 0 ∧ ∀ H φ, IsState φ → ∃ ψ, IsState ψ ∧ store.Sends H 0 (state φ) (state ψ) ∧
      ∀ {ε Q}, p.Sends H ε (state φ) Q → load.Sends H ε (state ψ) Q :=
  ⟨_, _, .of p.runs, .fst, rfl, rfl, fun H _ unit =>
    ⟨_, (p.runs.isIsometry H).isState_mulVec unit, Program.sends_of_state _ rfl, Program.Sends.discard⟩⟩

end EkexMemory
