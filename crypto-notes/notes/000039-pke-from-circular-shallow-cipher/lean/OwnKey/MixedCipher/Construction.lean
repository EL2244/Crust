import OwnKey.MixedCipher.Garbling
import OwnKey.MixedCipher.SearchToDecision

/-! # A scheme that can encrypt the bits of its key (Construction 9.3)

We choose the noise G of the scheme in `SearchToDecision`. Let f_z(u) be a keyed function. The key X is a list of blocks
K₀, K₁, …, Kₗ, which serve as the masks of the bits z₀ = 1, z₁, …, zₗ of a seed. From them the garbler computes masks
for the products f_z(u) zᵢ, and the noise is an XOR of bits of these masks.

The scheme is made of calls to P and its inverse. Neither the seed z nor the second key k' occurs in it. They exist only
in the proof of security, which is in `Reduction`. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography Function

variable {n l d T Z : ℕ} {P : Equiv.Perm (Str n)} {f : Str l → Str d → F2}

/-- The positions (i, j) of the bits of the key. The block K₀ has the index `none`. -/
abbrev Position (l n : ℕ) : Type := Option (Fin l) × Fin n

/-- The bits z₀ = 1, z₁, …, zₗ of the seed. -/
def seedBit (z : Str l) (i : Option (Fin l)) : F2 := i.elim 1 z

/-- The inputs of the circuits are the seed z, a point u and the two constants. -/
def inputBits (z : Str l) (u : Str d) : Fin l ⊕ Fin d ⊕ F2 → F2 := Sum.elim z (Sum.elim u id)

/-- The input zₕ has the mask Kₕ. A public input with the value b has the mask bK₀. -/
def inputMasks (K : Option (Fin l) → Str n) (u : Str d) : Fin l ⊕ Fin d ⊕ F2 → Str n :=
  Sum.elim (fun h => K (some h)) fun j => Sum.elim u id j • K none

/-- The ingredients, all of size about T: the permutation P, and a circuit gᵢ for each product f_z(u) zᵢ. -/
structure Construction (P : Equiv.Perm (Str n)) (f : Str l → Str d → F2) (T : ℕ) where
  g : Option (Fin l) → GateList (Fin l ⊕ Fin d ⊕ F2) (T + 1)
  computes : ∀ i z u, (g i).eval (inputBits z u) = f z u * seedBit z i
  size : HasSize P T
  short_seed : l ≤ T
  short_points : d ≤ T

/-- The public strings of all the gates, in one circuit for each position of the key. -/
abbrev PublicStrings (n l T : ℕ) : Type := Position l n → Fin (T + 1) → Fin 4 → Str n

namespace Construction

/-- Such circuits exist if f has size T. -/
theorem nonempty (size : HasSize P T) (short_seed : l ≤ T) (short_points : d ≤ T) (f_size : HasCirc (uncurry f) T) :
    Nonempty (Construction P f T) := by
  have covers : ∀ w ∈ inputs (Str l × Str d), ∃ j, w = (uncurry inputBits · j) := by
    rintro _ (⟨h | j, rfl⟩ | ⟨b, rfl⟩)
    exacts [⟨.inl h.1, rfl⟩, ⟨.inr (.inl j.1), rfl⟩, ⟨.inr (.inr b), rfl⟩]
  choose g computes using fun i : Option (Fin l) =>
    exists_gateList (f_size.mul ((IsProj.const 1).elim i IsProj.id.fst).wiring) _ covers
  exact ⟨g, fun i z u => computes i (z, u), size, short_seed, short_points⟩

variable (C : Construction P f T)

/-- The mask of the output of gᵢ. -/
def mask (X : Position l n → F2) (i : Option (Fin l)) (u : Str d) (ρ : Fin (T + 1) → Fin 4 → Str n) : Str n :=
  (C.g i).mask P (curry X none) (inputMasks (curry X) u) ρ

/-- **The noise G(X, v).** For each position (i, j), the string v has a point u and a public string ρ. They determine a
mask for gᵢ, and we take the XOR of the j-th bits of these masks. -/
def noise (X : Position l n → F2) (v : (Position l n → Str d) × PublicStrings n l T) : F2 :=
  ∑ q : Position l n, C.mask X q.1 (v.1 q) (v.2 q) q.2

/-! ## Its size -/

theorem bounds (C : Construction P f T) (le : T ≤ Z) : 2 ≤ Z ∧ n ≤ Z ∧ l ≤ Z ∧ d ≤ Z :=
  ⟨C.size.two_le.trans le, C.size.length_le.trans le, C.short_seed.trans le, C.short_points.trans le⟩

theorem hasCirc_inputMasks {α : Type} [Bits α] {K : α → Option (Fin l) → Str n} {u : α → Str d} (hK : IsProj K)
    (hu : IsProj u) : HasCirc (fun a => inputMasks (K a) (u a)) ((l + (d + 2)) * n) := by
  refine (HasCirc.pi_const (s := n) ?_).mono (by simp)
  rintro (h | j)
  · exact ((IsProj.apply (some h)).comp hK).hasCirc
  · have value := (IsProj.apply j).comp (hu.sumElim (.const (id : F2 → F2)))
    exact (value.wiring.smul ((IsProj.apply none).comp hK).wiring).mono (by simp)

theorem hasCirc_noise : HasCirc (uncurry C.noise) (T ^ 12) := by
  have input := IsProj.id (α := (Position l n → F2) × (Position l n → Str d) × PublicStrings n l T)
  have K := IsProj.pi fun i : Option (Fin l) => .pi fun j : Fin n => (IsProj.apply (i, j)).comp input.fst
  have u (q : Position l n) := (IsProj.apply q).comp input.snd.fst
  have ρ (q : Position l n) := ((IsProj.apply q).comp input.snd.snd).wiring
  have mask (q : Position l n) := ((C.g q.1).hasCirc_mask C.size).comp <|
    ((IsProj.apply none).comp K).wiring.prodMk ((hasCirc_inputMasks K (u q)).prodMk (ρ q))
  refine (HasCirc.sum .univ fun (q : Position l n) _ => (IsProj.apply q.2).comp_circ (mask q)).mono ?_
  obtain ⟨two_le, _, _, _⟩ := C.bounds le_rfl
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, len_F2]
  monomial_bound two_le

/-- **Construction 9.3.** -/
def scheme : SecretKeyScheme (T ^ 20) := parityScheme C.hasCirc_noise <| by
  obtain ⟨two_le, _, _, _⟩ := C.bounds le_rfl
  simp only [len_prod, len_fun, len_F2, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  monomial_bound two_le

end Construction
end OwnKey
