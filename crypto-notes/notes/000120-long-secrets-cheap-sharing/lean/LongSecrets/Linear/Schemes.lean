import Mathlib
/-!
# Multilinear schemes in terms of linear algebra

For a multilinear scheme, reconstruction and privacy are conditions on a kernel. All constructions are carried out in these terms,
and `Linear.Equivalence` shows that they agree with the definitions of Section 5.

The paper's schemes are built from a few simple ones with one operation, `compose`: split the secret into pieces with one scheme,
and share each piece independently with another.
-/
noncomputable section
namespace LongSecrets
open Finset Module Function LinearMap

section Pad
variable (F V W : Type) [Field F] [AddCommGroup V] [Module F V] [Finite V] [AddCommGroup W] [Module F W] [Finite W]

/-- Some linear map that is injective if there is room. In suitable bases, it pads with zeros. -/
def pad : V →ₗ[F] W := if h : finrank F V ≤ finrank F W then (finrank_le_iff_exists_linearMap.1 h).choose else 0

variable {F V W}

theorem pad_injective (h : finrank F V ≤ finrank F W) : Injective (pad F V W) := by
  rw [pad, dite_eq_left h]
  exact (finrank_le_iff_exists_linearMap.1 h).choose_spec

end Pad

/-- A multilinear scheme with secret length `L` for the parties `ι`. -/
structure LinearScheme (F : Type) [Field F] (L : ℕ) (ι : Type) where
  Coins : Type
  Share : ι → Type
  [groupCoins : AddCommGroup Coins] [moduleCoins : Module F Coins] [finiteCoins : Finite Coins]
  [groupShare : ∀ i, AddCommGroup (Share i)] [moduleShare : ∀ i, Module F (Share i)] [finiteShare : ∀ i, Finite (Share i)]
  share : ∀ i, (Fin L → F) × Coins →ₗ[F] Share i

namespace LinearScheme
attribute [instance] groupCoins moduleCoins finiteCoins groupShare moduleShare finiteShare
variable {F ι κ : Type} [Field F] {L ℓ : ℕ}

/-- The number of field elements in a party's share. -/
def size (σ : LinearScheme F L ι) (i : ι) : ℕ := finrank F (σ.Share i)

/-- If the shares of `A` are zero, so is the secret. -/
def Reveals (σ : LinearScheme F L ι) (A : Finset ι) : Prop := ∀ s r, (∀ i ∈ A, σ.share i (s, r) = 0) → s = 0

/-- Every secret is consistent with the shares of `B` being zero. -/
def Hides (σ : LinearScheme F L ι) (B : Finset ι) : Prop := ∀ s, ∃ r, ∀ i ∈ B, σ.share i (s, r) = 0

/-! ## Composition -/

variable [Finite F]

section Compose
variable [Fintype κ]

/-- Split the secret into pieces with `σ`. Pad piece `j` to length `ℓ`, and share it with `τ j`. -/
def compose (σ : LinearScheme F L κ) (τ : κ → LinearScheme F ℓ ι) : LinearScheme F L ι where
  Coins := σ.Coins × ∀ j, (τ j).Coins
  Share i := ∀ j, (τ j).Share i
  share i := pi fun j => (τ j).share i ∘ₗ
    (pad F _ _ ∘ₗ σ.share j ∘ₗ (fst F _ _).prod (fst F _ _ ∘ₗ snd F _ _)).prod (proj j ∘ₗ snd F _ _ ∘ₗ snd F _ _)

variable {σ : LinearScheme F L κ} {τ : κ → LinearScheme F ℓ ι} {I : Finset κ} {A : Finset ι}

theorem size_compose (i : ι) : (σ.compose τ).size i = ∑ j, (τ j).size i := finrank_pi_fintype F (M := fun j => (τ j).Share i)

/-- A set that recovers enough pieces recovers the secret. -/
theorem Reveals.compose (hσ : σ.Reveals I) (fits : ∀ j, σ.size j ≤ ℓ) (hτ : ∀ j ∈ I, (τ j).Reveals A) :
    (σ.compose τ).Reveals A := fun s r h =>
  hσ s r.1 fun j hj => pad_injective (F := F) (W := Fin ℓ → F) (by simpa using! fits j) <|
    (hτ j hj _ (r.2 j) fun i hi => congrFun (h i hi) j).trans (map_zero _).symm

/-- A set learns nothing if the pieces `I` that it might learn are too few, and all the other pieces are hidden from it. -/
theorem Hides.compose (hσ : σ.Hides I) (hτ : ∀ j ∉ I, (τ j).Hides A) : (σ.compose τ).Hides A := by
  intro s
  obtain ⟨r, hr⟩ := hσ s
  have piece (j) : ∃ ρ, ∀ i ∈ A, (τ j).share i (pad F _ _ (σ.share j (s, r)), ρ) = 0 := by
    by_cases hj : j ∈ I
    · exact ⟨0, fun i _ => by rw [hr j hj, _root_.map_zero]; exact _root_.map_zero _⟩
    · exact hτ j hj _
  choose ρ hρ using piece
  exact ⟨(r, ρ), fun i hi => funext fun j => hρ j i hi⟩

end Compose

/-! ## Three simple ways to make pieces -/

variable (F L)

/-- Every piece is a copy of the secret. -/
def copies (κ : Type) : LinearScheme F L κ where
  Coins := Fin 0 → F
  Share _ := Fin L → F
  share _ := fst F _ _

/-- The piece `true` is a uniform `s'`, and the piece `false` is `s - s'`. -/
def mask : LinearScheme F L Bool where
  Coins := Fin L → F
  Share _ := Fin L → F
  share | true => snd F _ _ | false => fst F _ _ - snd F _ _

/-- The secret is padded and cut into `t` blocks of length `ℓ`. -/
def blocks (t ℓ : ℕ) : LinearScheme F L (Fin t) where
  Coins := Fin 0 → F
  Share _ := Fin ℓ → F
  share j := proj j ∘ₗ pad F _ (Fin t → Fin ℓ → F) ∘ₗ fst F _ _

variable {F L} {t : ℕ}

theorem size_copies (j : κ) : (copies F L κ).size j ≤ L := (finrank_fin_fun F).le

theorem reveals_copies (j : κ) : (copies F L κ).Reveals {j} := fun _ _ h => h j (mem_singleton_self j)

omit [Finite F] in
theorem hides_empty (σ : LinearScheme F L κ) : σ.Hides ∅ := fun _ => ⟨0, by simp⟩

theorem size_mask (b : Bool) : (mask F L).size b ≤ L := (finrank_fin_fun F).le

theorem reveals_mask : (mask F L).Reveals univ := fun s (r : Fin L → F) h =>
  (sub_eq_zero.1 (h false (mem_univ _) : s - r = 0)).trans (h true (mem_univ _))

theorem hides_mask : ∀ b, (mask F L).Hides {b}
  | true => fun _ => ⟨0, fun _ hi => mem_singleton.1 hi ▸ rfl⟩
  | false => fun s => ⟨s, fun _ hi => mem_singleton.1 hi ▸ sub_self s⟩

theorem size_blocks (j : Fin t) : (blocks F L t ℓ).size j ≤ ℓ := (finrank_fin_fun F).le

theorem reveals_blocks (h : L ≤ t * ℓ) : (blocks F L t ℓ).Reveals univ := fun _ _ zero =>
  pad_injective (F := F) (W := Fin t → Fin ℓ → F) (by simpa [finrank_pi_fintype] using h) <|
    (funext fun j => zero j (mem_univ j)).trans (_root_.map_zero _).symm

end LinearScheme
end LongSecrets
