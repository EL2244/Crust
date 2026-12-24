import Vrf.Symmetric.Statement.Frame
/-! # A row of the table: a key, a function, and a circuit on ℓ wires

designs/d-symmetric/README.md, sections 3 to 5. The circuits are those of lean.py and ref.py, with wire n for bit n of the witness. -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Common Vrf.Core Vole Polynomial
variable {G Z K S : Type} {RG : G → Type} {ℓ : ℕ}

abbrev Blk := Bits (Fin 128)
/-- φ has degree at most d: on wires of degree e in t it has degree at most d e. -/
def Deg [Field K] {ι : Type} (d : ℕ) (φ : (ι → K) → K) : Prop := ∀ (e : ℕ) (p : ι → K[X]), (∀ i, (p i).natDegree ≤ e) →
  ∃ r : K[X], r.natDegree ≤ d * e ∧ ∀ t, φ (fun i => (p i).eval t) = r.eval t
/-- Constraints of degree at most 2, and the others. -/
structure Circuit (K S : Type) (ℓ : ℕ) where
  (NQ NH : Type) [finQ : Fintype NQ] [finH : Fintype NH]
  (quad : S → NQ → (Fin ℓ → K) → K) (high : S → NH → (Fin ℓ → K) → K)
attribute [instance] Circuit.finQ Circuit.finH
namespace Circuit
variable [Field K] [Algebra F2 K] (C : Circuit K S ℓ)
def Graded (d : ℕ) : Prop := (∀ s n, Deg 2 (C.quad s n)) ∧ ∀ s n, Deg d (C.high s n)
/-- The bits w meet all constraints. -/
def Meets (s : S) (w : Bits (Fin ℓ)) : Prop :=
  (∀ n, C.quad s n (algebraMap F2 K ∘ w) = 0) ∧ ∀ n, C.high s n (algebraMap F2 K ∘ w) = 0
end Circuit
/-- The first 128 wires are the head. -/
def wires {t : ℕ} {A : Type} (x : Fin 128 ⊕ Fin t → A) : Fin (128 + t) → A := x ∘ finSumFinEquiv.symm
/-- The relation that is proved: the circuit, and w² + w for each wire. -/
@[reducible] def Circuit.rel [Field K] {t : ℕ} (C : Circuit K S (128 + t)) : Rel K (Fin 128 ⊕ Fin t) Empty :=
  plain (NQ := C.NQ ⊕ (Fin 128 ⊕ Fin t)) (fun s n x => n.elim (fun n => C.quad s n (wires x)) fun i => x i * x i + x i)
    fun s n x => C.high s n (wires x)

/-- The key's hashes are in G. D is read for a public key and H for an input. -/
structure Row {G : Type} (RG : G → Type) (ℓ : ℕ) where
  (PK Key In Val D H : Type) [neD : Nonempty D] [neH : Nonempty H] (keygen : Prog G RG (PK × Key))
  (read : PK → Prog G RG D) (point : PK → In → Prog G RG H) (plain : (∀ pk, NoDraw (read pk)) ∧ ∀ pk x, NoDraw (point pk x))
  (opens : PK → D → Key → Prop) (fn : Key → H → Val) (witness : Stmt PK In Val D H Unit → Key → Bits (Fin ℓ))
attribute [instance] Row.neD Row.neH
namespace Row
variable (R : Row RG ℓ)
abbrev St := Stmt R.PK R.In R.Val R.D R.H Unit
/-- k opens pk, and y = F(k, h). -/
def Valid (s : R.St) (k : R.Key) : Prop := R.opens s.pk s.d k ∧ s.y = R.fn k s.h
/-- **The circuit has degree d, holds for the honest witness, and forces a key that opens pk and gives y.** -/
structure Exact [Field K] [Algebra F2 K] (C : Circuit K R.St ℓ) (d : ℕ) : Prop where
  (graded : C.Graded d) (honest : ∀ s k, R.Valid s k → C.Meets s (R.witness s k)) (forces : ∀ s w, C.Meets s w → ∃ k, R.Valid s k)
/-- On all tables, a new key opens its public key. -/
def Opens : Prop := ∀ g, ∀ y ∈ (fixed g R.keygen).support, R.opens y.1 (val g (R.read y.1)) y.2
/-- The frame, for witnesses in W. What a proof hides up to a guess is offset k. -/
@[reducible] def frame (V : Z → Type) {W O : Type} (offset : R.Key → O) (wit : R.St → R.Key → W) : Frame RG V W O :=
  { R with
    X := Unit, keygen := left R.keygen, offset, read := fun pk => left (R.read pk), extra := fun _ _ _ => pure (),
    witness := fun s k => pure (wit s k)
    plain := ⟨fun pk => Hop.noDraw_via (R.plain.1 pk) fun _ _ => trivial, R.plain.2, fun _ _ _ => trivial, fun _ _ => trivial⟩ }
end Row
/-- A row whose first 128 wires depend on the key alone. They are the offset. -/
structure Direct {G : Type} (RG : G → Type) (t : ℕ) extends Row RG (128 + t) where
  (offset : Key → Bits (Fin 128)) (head : ∀ s k i, witness s k (.castAdd t i) = offset k i)
abbrev Direct.frame {t : ℕ} (R : Direct RG t) (V : Z → Type) := R.toRow.frame V R.offset fun s k => R.witness s k ∘ finSumFinEquiv
/-- The function under its key, with values alone. -/
@[reducible] def Row.keyed (R : Row RG ℓ) {O : Type} (offset : R.Key → O) : Keyed G RG O :=
  ⟨R.PK, R.Key, R.In, R.Val, R.keygen, fun pk k x => R.fn k <$> R.point pk x, offset⟩
end Vrf.Symmetric.Rows
