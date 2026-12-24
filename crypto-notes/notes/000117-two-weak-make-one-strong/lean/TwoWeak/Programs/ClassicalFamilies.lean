import TwoWeak.Programs.Efficient
import TwoWeak.Statements.Amplification

/-!
# Classical algorithms give efficient families

The definition of an efficient family asks for quantum circuits. A keyed function or cipher that an ordinary machine evaluates in
polynomial time has them, with no error. The permutation matrices of such a cipher are an efficient family of unitaries, for all
eight oracles.
-/

noncomputable section
namespace TwoWeak
open Complexity Cryptography Equiv Function Matrix Programs Shared.Quantum
variable {n ℓ : ℕ → ℕ}

theorem isEfficient_of_classical_function {F : Family fun κ => Block (n κ) → Block (ℓ κ)} (hn : PolyTime n) (hℓ : PolyTime ℓ)
    (keys : Samplable fun κ => unif (F.Key κ)) (evaluate : Efficient fun κ => uncurry (F.member κ)) :
    F.IsEfficient (functions n ℓ) := by
  refine (isEfficient_iff (isUniformAccess_function hn hℓ)).2 ⟨keys, _, .zero, fun hκ hK _ => ?_⟩
  exact (simulates_function_iff (hn.call hκ) (hℓ.call hκ)).2 <|
    .of_ptime (evaluate.call₂ hκ.weaken hK.weaken .var) (.fin (hn.call hκ)) (.fin (hℓ.call hκ))

/-- A cipher whose keys can be drawn, and which can be evaluated in both directions, in classical polynomial time. -/
structure Family.IsClassicalCipher (F : Family fun κ => Perm (Block (n κ))) : Prop where
  blockLength : PolyTime n
  keys : Samplable fun κ => unif (F.Key κ)
  encrypt : Efficient fun κ => uncurry fun K x => F.member κ K x
  decrypt : Efficient fun κ => uncurry fun K y => (F.member κ K).symm y

variable {F : Family fun κ => Perm (Block (n κ))}

theorem Family.IsClassicalCipher.isEfficient (h : F.IsClassicalCipher) (sides : Sides) : F.IsEfficient (ciphers sides n) := by
  refine (isEfficient_iff (isUniformAccess_permutation sides h.blockLength)).2 ⟨h.keys, _, .zero, fun hκ hK _ => ?_⟩
  have length := h.blockLength.call hκ
  exact (simulates_permutation_iff length).2 ⟨.of_ptime (h.encrypt.call₂ hκ.weaken hK.weaken .var) (.fin length) (.fin length),
    fun _ => .of_ptime (h.decrypt.call₂ hκ.weaken hK.weaken .var) (.fin length) (.fin length)⟩

/-! ## Permutation matrices -/

namespace Programs
variable {ι κ : Type} [Fintype κ]

/-- Applies `f` to the second register if all the bits of the first are 1. -/
def underControl (f : (ι → Bool) → ι → Bool) (z : κ ⊕ ι → Bool) : κ ⊕ ι → Bool :=
  Sum.elim (fun k => z (.inl k)) (if ∀ k, z (.inl k) = true then f fun i => z (.inr i) else fun i => z (.inr i))

theorem underControl_inverse {f g : (ι → Bool) → ι → Bool} (inverse : LeftInverse g f) :
    LeftInverse (underControl (κ := κ) g) (underControl f) := fun z => by
  by_cases active : ∀ k, z (.inl k) = true <;> ext (_ | _) <;> simp [underControl, active, inverse _]

theorem selectedBy_basisMap [Fintype ι] (f : (ι → Bool) → ι → Bool) :
    (selectedBy fun c : κ → Bool => if ∀ k, c k then basisMap f else 1) = basisMap (underControl f) := by
  ext y x
  have split (c : κ → Bool) (v : ι → Bool) : y = Sum.elim c v ↔ y ∘ Sum.inl = c ∧ y ∘ Sum.inr = v := by simp [funext_iff]
  simp only [selectedBy, of_apply, controlled_apply, basisMap_apply, underControl, split, ite_and, comp_def]
  refine ite_congr rfl (fun same => ?_) fun _ => rfl
  by_cases active : ∀ k, x (.inl k) = true <;> simp [funext_iff.1 same, active, basisMap_apply, Matrix.one_apply]

variable {α Name : Type} [Coded Name] {e : α → Tree} {E : α → Env Name} {n : α → ℕ}

theorem runs_controlled_permutation (controls : ℕ) (π : ∀ a, Perm (Block (n a))) (hn : PTime e n)
    (forward : PTime (ext e fun a => Block (n a)) fun p => π p.1 p.2)
    (backward : PTime (ext e fun a => Block (n a)) fun p => (π p.1).symm p.2) :
    Runs e E fun a => onQubits (controlled fun c : Block controls => if ∀ i, c i then basisMap (π a) else 1) := by
  have computed {f : ∀ a, Block (n a) → Block (n a)} (hf : PTime (ext e fun a => Block (n a)) fun p => f p.1 p.2) :
      Computes e E fun a => underControl (κ := Fin controls) (f a) :=
    .of_ptime (by unfold underControl; ptime) (by ptime) (by ptime)
  have inPlace := (computed (f := fun a => π a) forward).inPlace (computed (f := fun a => (π a).symm) backward)
    fun a => underControl_inverse (π a).symm_apply_apply
  refine (inPlace.onWires (fun _ => finSumFinEquiv.toEmbedding) (.finSumFinEquiv (.const _) .var) (by ptime)).congr fun a => ?_
  rw [onQubits_controlled, ← selectedBy_basisMap]
  congr!

end Programs

/-- A cipher as a family of unitaries, |x⟩ ↦ |π x⟩. -/
@[reducible] def Family.inPlace (F : Family fun κ => Perm (Block (n κ))) : Family fun κ => Unitary (n κ) where
  Key := F.Key
  member κ K := ⟨inPlaceOracle (F.member κ K), isUnitary_iff_mem.1 (isUnitary_inPlaceOracle _)⟩

theorem Family.IsClassicalCipher.isEfficient_inPlace (h : F.IsClassicalCipher) (S : Set UnitaryOracle) :
    F.inPlace.IsEfficient (unitaries S n) := by
  refine (isEfficient_iff (isUniformAccess_unitary S h.blockLength)).2 ⟨h.keys, _, .zero, ?_⟩
  rintro α _ _ e E κ K hκ hK - ⟨⟨form, controls⟩, _⟩
  have encrypt := h.encrypt.call₂ hκ.weaken hK.weaken (PTime.var (ι := fun a => Block (n (κ a))))
  have decrypt := h.decrypt.call₂ hκ.weaken hK.weaken (PTime.var (ι := fun a => Block (n (κ a))))
  have length := h.blockLength.call hκ
  have forward := runs_controlled_permutation (E := E) controls (fun a => F.member (κ a) (K a)) length encrypt decrypt
  have backward := runs_controlled_permutation (E := E) controls (fun a => (F.member (κ a) (K a)).symm) length decrypt encrypt
  have real {n : ℕ} (π : Perm (Block n)) : (basisMap π).map star = basisMap π := by ext; simp [basisMap_apply, apply_ite star]
  have transposed {n : ℕ} (π : Perm (Block n)) : (basisMap π)ᵀ = basisMap π.symm :=
    (congrArg transpose (real π)).symm.trans (conjTranspose_basisMap π)
  cases form <;> simp only [Form.of, inPlaceOracle, conjTranspose_basisMap, real, transposed]
  exacts [forward, backward, forward, backward]

end TwoWeak
