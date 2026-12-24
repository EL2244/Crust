import Shared.Quantum.Definitions.Queries

/-! # Databases for a random permutation

Carolan's compressed permutation oracle, and the properties of Kim's embedding, which writes the state of a purified
random permutation exactly as a superposition of small databases. The definitions are made once for a random permutation,
a random function and a family of either.

A database is a finite set of entries. The database register has a basis vector for every finite set of entries; the sets
that no oracle contains are never used, and compression leaves them alone. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped Kronecker

/-! ## Compression

`forget` is an idempotent map that removes one entry from a database, if it is there. -/

section Compression
variable {D : Type} [Fintype D] [DecidableEq D]

/-- The uniform superposition of the elements of `s`. -/
def uniformOver (s : Finset D) : Ket D := fun I => if I ∈ s then (((Real.sqrt #s)⁻¹ : ℝ) : ℂ) else 0

/-- The ways to put the forgotten entry back into `J`. -/
def extensions (forget : D → D) (J : D) : Finset D := {I | forget I = J ∧ I ≠ J}

/-- The reflection that exchanges each `|J⟩` with the uniform superposition of its extensions. -/
def compressAlong (forget : D → D) : Op D :=
  1 - ∑ J with (extensions forget J).Nonempty,
    ketbra (ket J - uniformOver (extensions forget J)) (ket J - uniformOver (extensions forget J))

/-- A vector is valid if it is orthogonal to all these uniform superpositions. -/
def ValidAlong (forget : D → D) (h : Ket D) : Prop := ∀ J, ∑ I ∈ extensions forget J, h I = 0

end Compression

/-! ## Oracles as sets of entries -/

/-- An oracle `φ`, to be drawn uniformly from `Φ`, with query points `Z`, answers `A` and entries `E`.
An entry can answer several query points, as `(x, w)` answers both `φ(x)` and `φ⁻¹(w)`. -/
structure IdealOracle (Φ Z A E : Type) : Type where
  answer : Φ → Z → A
  /-- The entry that gives the answer `a` at `z`. -/
  entry : Z → A → E
  /-- `φ` contains the entry. -/
  Has : Φ → E → Prop
  has_entry : ∀ φ z a, Has φ (entry z a) ↔ answer φ z = a
  entry_injective : ∀ z, (entry z).Injective

namespace IdealOracle
variable {Φ Z A E : Type}

/-- A permutation of `X`. The query point `(false, x)` is forward and `(true, w)` is inverse. -/
def permutation (X : Type) : IdealOracle (Equiv.Perm X) (Bool × X) X (X × X) where
  answer := bothWays
  entry z a := if z.1 then (a, z.2) else (z.2, a)
  Has φ e := φ e.1 = e.2
  has_entry := by
    rintro φ ⟨_ | _, x⟩ a
    · exact Iff.rfl
    · exact ⟨fun h => φ.symm_apply_eq.2 h.symm, fun h => (φ.symm_apply_eq.1 h).symm⟩
  entry_injective := by rintro ⟨_ | _, x⟩ a b h <;> simpa using h

/-- A function from `X` to `Y`. -/
def function (X Y : Type) : IdealOracle (X → Y) X Y (X × Y) where
  answer φ := φ
  entry x y := (x, y)
  Has φ e := φ e.1 = e.2
  has_entry _ _ _ := Iff.rfl
  entry_injective _ _ _ h := congrArg Prod.snd h

/-- Independent copies of an oracle, one for each `m : M`. An ideal cipher is `(permutation X).family Key`. -/
def family (O : IdealOracle Φ Z A E) (M : Type) : IdealOracle (M → Φ) (M × Z) A (M × E) where
  answer φ z := O.answer (φ z.1) z.2
  entry z a := (z.1, O.entry z.2 a)
  Has φ e := O.Has (φ e.1) e.2
  has_entry _ _ _ := O.has_entry _ _ _
  entry_injective z _ _ h := O.entry_injective z.2 (congrArg Prod.snd h)

variable (O : IdealOracle Φ Z A E)

/-- φ ⊇ I. -/
def Contains (φ : Φ) (I : Finset E) : Prop := ∀ e ∈ I, O.Has φ e

/-- Some oracle contains `I`. For a permutation this says that `I` is a partial injection. -/
def IsDatabase (I : Finset E) : Prop := ∃ φ, O.Contains φ I

open Classical in
/-- The sum of `|φ⟩` over all φ ⊇ I. It is Rosmanis's vector `|v_I⟩` without its normalization. -/
def completions (I : Finset E) : Ket Φ := fun φ => if O.Contains φ I then 1 else 0

/-- The vectors of degree at most `t`. -/
def degreeLE (t : ℕ) : Submodule ℂ (Ket Φ) := Submodule.span ℂ {v | ∃ I, #I ≤ t ∧ v = O.completions I}

open Classical in
/-- The answer that `I` holds for `z`, if any. -/
def lookup (z : Z) (I : Finset E) : Option A := if h : ∃ a, O.entry z a ∈ I then some h.choose else none

open Classical in
/-- Removes the entry at `z` from a database. -/
def forget (z : Z) (I : Finset E) : Finset E := if O.IsDatabase I then {e ∈ I | ∀ a, e ≠ O.entry z a} else I

variable [Fintype E] [DecidableEq E]

/-- The compression operator at `z`, written pC_z. -/
def compress (z : Z) : Op (Finset E) := compressAlong (O.forget z)

/-! ## Queries

The answer `a` is returned by applying `U a` to a register `R`. Usually `U a` adds `a` to it. -/

variable {R : Type} [Fintype R] [DecidableEq R] [Fintype Φ] [DecidableEq Φ]

/-- The query at `z` to the purified oracle. -/
def purifiedQuery (U : A → Op R) (z : Z) : Op (R × Φ) := blockDiagonal fun φ => U (O.answer φ z)

/-- The query at `z` to the compressed oracle: decompress, read the answer, and compress again. -/
def compressedQuery (U : A → Op R) (z : Z) : Op (R × Finset E) :=
  (1 : Op R) ⊗ₖ O.compress z * blockDiagonal (fun I => (O.lookup z I).elim 1 U) * (1 : Op R) ⊗ₖ O.compress z

/-! ## Embeddings -/

/-- `W` compresses a state of the oracle's register, and `Wz z` compresses it everywhere except at `z`. -/
structure Embedding : Type where
  W : Matrix (Finset E) Φ ℂ
  Wz : Z → Matrix (Finset E) Φ ℂ
  isIsometry : IsIsometry W
  isIsometry_at : ∀ z, IsIsometry (Wz z)
  isDatabase : ∀ I φ, W I φ ≠ 0 → O.IsDatabase I
  isDatabase_at : ∀ z I φ, Wz z I φ ≠ 0 → O.IsDatabase I
  /-- The uniform superposition becomes the empty database. -/
  uniform : W *ᵥ uniformKet Φ = ket ∅
  /-- Degree at most `t` becomes size at most `t`. -/
  size : ∀ t, ∀ ψ ∈ O.degreeLE t, ∀ I, (W *ᵥ ψ) I ≠ 0 → #I ≤ t
  /-- Size at most `t` comes only from degree at most `t`. -/
  degree : ∀ I, Wᴴ *ᵥ ket I ∈ O.degreeLE #I
  size_at : ∀ z t, ∀ ψ ∈ O.degreeLE t, ∀ I, (Wz z *ᵥ ψ) I ≠ 0 → #I ≤ t + 1
  /-- The range of `W` is valid at every query point. -/
  valid : ∀ z ψ, ValidAlong (O.forget z) (W *ᵥ ψ)
  /-- After `Wz z`, the database holds the true answer at `z`. -/
  read : ∀ z I φ, Wz z I φ ≠ 0 → O.entry z (O.answer φ z) ∈ I

variable {O}

/-- On vectors of degree at most `t`, decompressing `W` at `z` gives `Wz z` up to the error `ε`. -/
def Embedding.Close (e : O.Embedding) (t : ℕ) (ε : ℝ) : Prop :=
  ∀ z, ∀ ψ ∈ O.degreeLE t, ‖O.compress z *ᵥ e.W *ᵥ ψ - e.Wz z *ᵥ ψ‖₂ ≤ ε * ‖ψ‖₂

end IdealOracle

/-- Renames the inputs of a database by `σ` and its outputs by `τ`. -/
def relabelEntries {X : Type} (σ τ : Equiv.Perm X) (I : Finset (X × X)) : Finset (X × X) :=
  I.map (Equiv.prodCongr σ τ).toEmbedding

end Shared.Quantum
