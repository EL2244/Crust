import WordEquations.Background.Substitution
import Shared.Complexity.Computability.PartrecTypes

/-!
# Computing with word equations

Functions are shown to be computable by the tactic `computable` of the shared library. It builds Turing machines, which
work on codes (`Coded`) and not on numbers. The library proves that they compute exactly Mathlib's computable functions,
as long as codes can be computed from numbers (`ComputablyCoded`).
-/

noncomputable section

namespace WordEquations

open Complexity

/-- A reduction that keeps a promise turns an algorithm that relies on the promise into one that always answers. -/
theorem computablePred_of_promise {β γ : Type} [Primcodable β] [Primcodable γ] {S : Set γ} {p : γ → Prop} {f : β → γ}
    (h : ComputablePredOn S p) (hf : Computable f) (keeps : ∀ b, f b ∈ S) : ComputablePred fun b => p (f b) :=
  ⟨_, computableFrom_id.1 ((hf.computableFrom id).trans (ComputableFrom.comp h fun b => ⟨f b, keeps b⟩))⟩

/-! ## Codes -/

/-- A letter can be coded by its number. -/
theorem exists_computablyCoded (α : Type) [Primcodable α] : ∃ _ : Coded α, ComputablyCoded α :=
  let code : Coded α := .comap Encodable.encode Encodable.encode_injective
  ⟨code, .comap Encodable.encode⟩

section
variable {α ι : Type} [Coded α] [Coded ι]

instance : Coded (WordEquation α) :=
  .comap (fun E => (E.left, E.right)) fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

instance : Coded (AffineForm ι) :=
  .comap (fun f => (f.terms, f.const)) fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

instance : Coded (ConstrainedEquation α) :=
  .comap (fun I => (I.equation, I.constraints)) fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

instance : Coded (EqualLengthSystem α) :=
  .comap (fun I => (I.equations, I.equalLengths)) fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

variable [Primcodable α] [ComputablyCoded α]

instance : ComputablyCoded (WordEquation α) := .comap fun E => (E.left, E.right)
instance : ComputablyCoded (AffineForm ℕ) := .comap fun f => (f.terms, f.const)
instance : ComputablyCoded (ConstrainedEquation α) := .comap fun I => (I.equation, I.constraints)
instance : ComputablyCoded (EqualLengthSystem α) := .comap fun I => (I.equations, I.equalLengths)

end

/-! ## Rules for the tactic

`CTime e f` says that `f p` can be computed from the code `e p` of the parameters. The tactic proves such a goal from
the shape of `f`, with one rule for each operation. -/

namespace Computes

variable {Ω α : Type} [Coded α] {e : Ω → Complexity.Tree} {ι κ : Ω → Type} [∀ p, Coded (ι p)] [∀ p, Coded (κ p)]

/-! ### Affine forms -/

section
variable {f g : ∀ p, AffineForm (ι p)}

@[computable] theorem terms (hf : CTime e f) : CTime e fun p => (f p).terms := CTree.fst hf
@[computable] theorem const (hf : CTime e f) : CTime e fun p => (f p).const := CTree.snd hf
@[computable] theorem form {l : ∀ p, List (ℤ × ι p)} {c : Ω → ℤ} (hl : CTime e l) (hc : CTime e c) :
    CTime e fun p => AffineForm.mk (l p) (c p) := CTree.node hl hc

@[computable] theorem sub (hf : CTime e f) (hg : CTime e g) : CTime e fun p => (f p).sub (g p) := by
  unfold AffineForm.sub; computable

@[computable] theorem renameForm {φ : ∀ p, ι p → κ p} (hf : CTime e f) (hφ : CTime (ext e ι) fun q => φ q.1 q.2) :
    CTime e fun p => (f p).rename (φ p) := by
  unfold AffineForm.rename; computable

end

/-! ### Word equations -/

section
variable {s t : Ω → Pattern α} {E : Ω → WordEquation α} {ρ : Ω → ℕ → ℕ}

@[computable] theorem left (hE : CTime e E) : CTime e fun p => (E p).left := CTree.fst hE
@[computable] theorem right (hE : CTime e E) : CTime e fun p => (E p).right := CTree.snd hE
@[computable] theorem wordEquation (hs : CTime e s) (ht : CTime e t) :
    CTime e fun p => WordEquation.mk (s p) (t p) := CTree.node hs ht

@[computable] theorem lengthForm (hs : CTime e s) : CTime e fun p => lengthForm (s p) := by
  unfold WordEquations.lengthForm occurrences; computable

@[computable] theorem renameEquation (hE : CTime e E) (hρ : CTime (ext e fun _ => ℕ) fun q => ρ q.1 q.2) :
    CTime e fun p => (E p).rename (ρ p) := by
  unfold WordEquation.rename renameVars letter var; computable

variable {I : Ω → ConstrainedEquation α}

@[computable] theorem equation (hI : CTime e I) : CTime e fun p => (I p).equation := CTree.fst hI
@[computable] theorem constraints (hI : CTime e I) : CTime e fun p => (I p).constraints := CTree.snd hI
@[computable] theorem constrainedEquation {l : Ω → List (AffineForm ℕ)} (hE : CTime e E) (hl : CTime e l) :
    CTime e fun p => ConstrainedEquation.mk (E p) (l p) := CTree.node hE hl

@[computable] theorem pad (hI : CTime e I) : CTime e fun p => (I p).pad := by
  unfold ConstrainedEquation.pad WordEquation.variables occurrences var; computable

variable {J : Ω → EqualLengthSystem α}

@[computable] theorem equations (hJ : CTime e J) : CTime e fun p => (J p).equations := CTree.fst hJ
@[computable] theorem equalLengths (hJ : CTime e J) : CTime e fun p => (J p).equalLengths := CTree.snd hJ

end

end Computes

end WordEquations
