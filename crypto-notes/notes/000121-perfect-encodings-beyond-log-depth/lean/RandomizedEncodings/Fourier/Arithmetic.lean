import RandomizedEncodings.Calls.Depth

/-! # The depth of arithmetic in a small ring

In a ring of `2 ^ w` elements we add by looking the sum up, in depth `w + 1`. -/

noncomputable section

namespace RandomizedEncodings.Fourier

open Complexity Finset Matrix

variable {X R ι : Type} {S : Set (X → F2)} {d e k w : ℕ}

/-- Every Boolean function of the value `g` has depth at most `d`. -/
def ValueDepth (S : Set (X → F2)) (d : ℕ) (g : X → R) : Prop := ∀ χ : R → F2, HasDepth S d fun x => χ (g x)

namespace ValueDepth

theorem mono {g : X → R} (h : ValueDepth S d g) (hde : d ≤ e) : ValueDepth S e g := fun χ => (h χ).mono hde

theorem of_bit {b : X → F2} (h : HasDepth S d b) (value : F2 → R) : ValueDepth S (d + 2) fun x => value (b x) :=
  fun χ => h.select_bit fun c => .const (χ (value c))

theorem of_bits {b : X → Fin w → F2} (h : ∀ i, HasDepth S d fun x => b x i) (value : (Fin w → F2) → R) :
    ValueDepth S (d + 2 * w) fun x => value (b x) :=
  fun χ => HasDepth.select (Nat.card_fin w).le h fun c => .const (χ (value c))

variable [CommRing R] [Fintype R]

theorem add (hR : Fintype.card R ≤ 2 ^ w) {f g : X → R} (hf : ValueDepth S d f) (hg : ValueDepth S d g) :
    ValueDepth S (d + (w + 1)) fun x => f x + g x := fun χ => by
  classical
  have cases := HasDepth.sum_univ hR fun r : R => (hf fun u => if u = r then 1 else 0).mul (hg fun v => χ (r + v))
  exact (cases.congr fun x => by simp).mono (by omega)

theorem sum (hR : Fintype.card R ≤ 2 ^ w) {s : Finset ι} {g : ι → X → R} (hs : #s ≤ 2 ^ k)
    (h : ∀ i, ValueDepth S d (g i)) : ValueDepth S (d + k * (w + 1)) fun x => ∑ i ∈ s, g i x := by
  classical
  induction k generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact fun χ => .const (χ 0)
    · obtain ⟨i, rfl⟩ := card_eq_one.1 (le_antisymm hs hne.card_pos)
      simpa using h i
  | succ k ih =>
    obtain ⟨t, hts, ht, ht'⟩ := exists_half hs
    simp only [← sum_sdiff hts]
    exact ((ih ht').add hR (ih ht)).mono (le_of_eq (by ring))

theorem mulVec {κ : Type} [Fintype κ] (hR : Fintype.card R ≤ 2 ^ w) (hκ : Fintype.card κ ≤ 2 ^ k) {g : X → κ → R}
    (h : ∀ c, ValueDepth S d fun x => g x c) (A : Matrix ι κ R) (i : ι) :
    ValueDepth S (d + k * (w + 1)) fun x => (A *ᵥ g x) i :=
  sum hR (s := univ) (g := fun c x => A i c * g x c) hκ fun c χ => h c fun r => χ (A i c * r)

end ValueDepth

end RandomizedEncodings.Fourier
