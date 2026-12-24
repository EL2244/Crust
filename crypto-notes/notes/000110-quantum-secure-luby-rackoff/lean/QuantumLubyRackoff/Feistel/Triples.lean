import QuantumLubyRackoff.Method.Hybrid
import QuantumLubyRackoff.Feistel.Cells

/-! # The real world of a Feistel network (Section 10.3)

The outer round functions are the key. The three inner ones, f₂, f₃ and f₄, are kept as databases, and a query decompresses
the three cells that it reads, in the order in which it reads them. This description of the network is exact. -/

noncomputable section
namespace QuantumLubyRackoff
open Matrix Finset Function Shared.Quantum

/-- The inner functions f₂, f₃, f₄ are `side false`, `middle`, `side true`. A query in the direction `s`, where `true` means
inverse, meets `side s` first. -/
inductive InnerRound
  | side (s : Bool)
  | middle
  deriving DecidableEq, Fintype

export InnerRound (side middle)

/-- A database for each of the three inner functions. -/
abbrev Triple (G : Type) : Type := Database (InnerRound × G) G

variable {G : Type} [AddCommGroup G]

/-- The three inner rounds take (a, r) to (c, d). -/
def innerRounds (f : InnerRound × G → G) : Bool × G × G → G × G := fun (s, a, r) =>
  let b := r + f (side s, a)
  let c := a + f (middle, b)
  (c, b + f (side !s, c))

/-- The same computation with the values in a triple. It fails if one of them is missing. -/
def lookupInner (D : Triple G) : Bool × G × G → Option (G × G) := fun (s, a, r) =>
  (D (side s, a)).bind fun u => (D (middle, r + u)).bind fun v => (D (side !s, a + v)).map fun w => (a + v, r + u + w)

variable [DecidableEq G] (s : Bool) (a r : G)

/-- The cell D₂(a). -/
abbrev cell₂ : Address (InnerRound × G) (Option G) := .fixed (side s, a)

/-- The cell D₃(b). -/
def cell₃ : Address (InnerRound × G) (Option G) where
  find D := (D (side s, a)).map fun u => (middle, r + u)
  stable {D c} v h := by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [hu]

/-- The cell D₄(c). -/
def cell₄ : Address (InnerRound × G) (Option G) where
  find D := (D (side s, a)).bind fun u => (D (middle, r + u)).map fun v => (side !s, a + v)
  stable {D c} w h := by
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, v, hv, rfl⟩ := h
    simp [hu, hv]

variable [Fintype G]

/-- The decompression operator G_x = C₄ C₃ C₂. -/
def decompressInner : Op (Triple G) := (cell₄ s a r).compress * ((cell₃ s a r).compress * (cell₂ s a).compress)

theorem decompressInner_mulVec (χ : Ket (Triple G)) :
    decompressInner s a r *ᵥ χ = (cell₄ s a r).compress *ᵥ (cell₃ s a r).compress *ᵥ (cell₂ s a).compress *ᵥ χ := by
  rw [decompressInner, ← mulVec_mulVec, ← mulVec_mulVec]

/-- Equation (10.3): the three cells can be treated one at a time. -/
theorem norm_decompressInner_sub_le (χ ξ : Ket (Triple G)) : ‖decompressInner s a r *ᵥ χ - ξ‖₂ ≤
    ‖(cell₂ s a).compress *ᵥ χ - χ‖₂ + ‖(cell₃ s a r).compress *ᵥ χ - χ‖₂ + ‖(cell₄ s a r).compress *ᵥ χ - ξ‖₂ := by
  have step (α : Address (InnerRound × G) (Option G)) (φ ξ : Ket (Triple G)) :
      ‖α.compress *ᵥ φ - ξ‖₂ ≤ ‖φ - χ‖₂ + ‖α.compress *ᵥ χ - ξ‖₂ := by
    rw [← α.isUnitary_compress.norm₂_mulVec (φ - χ), mulVec_sub]
    exact norm₂_triangle _ _ _
  rw [decompressInner_mulVec]
  exact (step _ _ _).trans (add_le_add (step _ _ _) le_rfl)

/-- **Lemma 10.1.** No other cell needs to be decompressed: after G_x, the triple holds the true answer. -/
theorem lookupInner_decompressed {D : Triple G} {f : InnerRound × G → G}
    (h : (decompressInner s a r *ᵥ compressTable _ G *ᵥ ket f) D ≠ 0) :
    lookupInner D (s, a, r) = some (innerRounds f (s, a, r)) := by
  rw [decompressInner_mulVec, compressTable_mulVec_ket,
    (cell₂ s a).compress_compressedOutside (c := (side s, a)) (by simp) (by simp),
    (cell₃ s a r).compress_compressedOutside (c := (middle, r + f (side s, a))) (by simp) (by simp +contextual [cell₃]),
    (cell₄ s a r).compress_compressedOutside (c := (side !s, a + f (middle, r + f (side s, a)))) (by simp)
      (by simp +contextual [cell₄])] at h
  have agree := eq_of_compressedOutside_ne_zero h
  simp only [forall_mem_insert] at agree
  simp [lookupInner, innerRounds, agree.1, agree.2.1, agree.2.2.1]

variable (G)

def innerOracle : DatabaseOracle (Bool × G × G) (G × G) (Triple G) where
  empty := Database.empty
  decompress z := decompressInner z.1 z.2.1 z.2.2
  isUnitary _ := (Address.isUnitary_compress _).mul ((Address.isUnitary_compress _).mul (Address.isUnitary_compress _))
  lookup := lookupInner

/-- Compresses every cell of the three inner functions. -/
def innerEmbedding : Translation innerRounds (innerOracle G) where
  map := compressTable _ G
  mapAt z := (innerOracle G).decompress z * compressTable _ G
  map_start := compressTable_mulVec_uniformKet
  lookup_mapAt z _ _ h := lookupInner_decompressed z.1 z.2.1 z.2.2 (by rwa [mulVec_mulVec, mulVec_ket])

theorem innerEmbedding_exact (q : ℕ) : (innerEmbedding G).IsEmbedding q 0 where
  isIsometry := isIsometry_compressTable
  nonneg := le_rfl
  error_le _ _ _ := by simp [Translation.error, innerEmbedding]

end QuantumLubyRackoff
