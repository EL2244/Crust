import AnyHardCode.Exponential.Layouts.Test

/-! # From a match in one window to a true symmetry

This takes the place of Lemma 12.3(b). Let a mask `g` take the code to one that is equal to it in a window that contains a
domain `D₂`. If domains split off, then we get a symmetry of the whole code by exchanging a part of `D₁` with its image in
`D₂`, and leaving all other columns alone. -/

noncomputable section
namespace AnyHardCode
open Finset

variable {F : Type} [Field F] {n ℓ : ℕ} {x : Code F n} {g : Mask F n} {Y Z D₁ D₂ : Finset (Fin n)}

/-- `w` is a codeword that has at most `ℓ` nonzero entries outside `Z`. -/
def NearlyOn (ℓ : ℕ) (x : Code F n) (Z : Finset (Fin n)) (w : Fin n → F) : Prop :=
  w ∈ x ∧ ∃ P : Finset (Fin n), #P ≤ ℓ ∧ ∀ i, i ∉ Z → i ∉ P → w i = 0

/-- Seen on `Z`, the part in `D` of such a word is again such a word. -/
def SplitsOff (ℓ : ℕ) (x : Code F n) (Z D : Finset (Fin n)) : Prop :=
  ∀ w, NearlyOn ℓ x Z w → ∃ w', NearlyOn ℓ x Z w' ∧ ∀ i ∈ Z, w' i = if i ∈ D then w i else 0

/-- The involution that is `g` on `C`, the inverse of `g` on the image of `C`, and the identity elsewhere. -/
theorem exists_involution (g : Mask F n) (C : Finset (Fin n)) (apart : ∀ i ∈ C, g.perm i ∉ C) :
    ∃ k : Mask F n, k⁻¹ = k ∧ k ∈ Mask.on (C ∪ C.map g.perm.toEmbedding) ∧ (∀ u : Point F n, u.1 ∈ C → k • u = g • u) ∧
      ∀ v i, k.onWords v i = if i ∈ C then g⁻¹.onWords v i else if g.perm.symm i ∈ C then g.onWords v i else v i := by
  obtain ⟨pick, def_pick⟩ : ∃ pick : Fin n → Mask F n,
    ∀ i, pick i = if i ∈ C then g else if g.perm.symm i ∈ C then g⁻¹ else 1 := ⟨_, fun _ => rfl⟩
  have back (i) : pick ((pick i).perm i) = (pick i)⁻¹ := by
    rw [def_pick i]
    split_ifs with h h'
    · simp [def_pick, h, apart i h]
    · simp [def_pick, h']
    · simp [def_pick, h, h']
  have involutive : Function.Involutive fun i => (pick i).perm i := fun i => by simp [back]
  refine ⟨⟨involutive.toPerm, fun i => (pick i).scale i⟩, Mask.ext rfl (funext fun i => ?_), Mask.mem_on.2 fun u hu => ?_,
    fun u hu => ?_, fun v i => ?_⟩
  · show ((pick ((pick i).perm i)).scale ((pick i).perm i))⁻¹ = (pick i).scale i
    simp [back]
  · rw [mem_union, mem_map_equiv, not_or] at hu
    show pick u.1 • u = u
    rw [def_pick, ite_eq_right hu.1, ite_eq_right hu.2, one_smul]
  · show pick u.1 • u = g • u
    rw [def_pick, ite_eq_left hu]
  · show (pick ((pick i).perm i)).scale ((pick i).perm i) * v ((pick i).perm i) = _
    rw [back, def_pick]
    split_ifs <;> simp [Mask.onWords_apply]

/-- For a codeword `v`, there is a word `w` on the first half of the exchange such that `w` and its image are codewords. The
exchange changes `v` by their difference. -/
theorem exists_correction (hg : g ∈ Mask.on Z) (equal : EqualAwayFrom Y x (g • x)) (hY : ∀ i ∈ Y, i ∈ Z ∧ i ∉ D₂)
    (split₁ : SplitsOff ℓ x Z D₁) (split₂ : SplitsOff ℓ x Z D₂) {v : Fin n → F} (hv : v ∈ x) :
    ∃ w ∈ x, g.onWords w ∈ x ∧ ∀ i ∈ Z, w i = if i ∈ D₁ ∧ g.perm i ∈ D₂ then v i - g⁻¹.onWords v i else 0 := by
  -- The punctured codes agree, so `g v - v` is a codeword up to its entries in `Y`. Take its part in `D₂`.
  obtain ⟨w₀, hw₀, z, hz, sum⟩ :=
    Submodule.mem_sup.1 (equal.1.le (Submodule.mem_sup_left (Mask.onWords_mem_smul (g := g).2 hv)))
  have away (i) (hi : i ∉ Y) : w₀ i = g.onWords v i := by simp [← sum, mem_wordsOn.1 hz i hi]
  obtain ⟨w₁, ⟨hw₁, P, card, support⟩, part₁⟩ := split₂ (w₀ - v) ⟨x.sub_mem hw₀ hv, ∅, by simp, fun i hi _ => by
    simp [away i fun h => hi (hY i h).1, Mask.onWords_outside hg v hi]⟩
  -- The shortened codes agree, so we can move it back, take the part in `D₁`, and move that forward again.
  have back : g⁻¹.onWords w₁ ∈ x := Mask.mem_smul.1 <| And.left <| equal.2.ge
    ⟨hw₁, mem_wordsOn_compl.2 fun i hi => by rw [part₁ i (hY i hi).1, ite_eq_right (hY i hi).2]⟩
  obtain ⟨w, ⟨hw, -⟩, part₂⟩ := split₁ _ ⟨back, P, card, fun i hi hP => by
    rw [Mask.onWords_outside (inv_mem hg) _ hi, support i hi hP]⟩
  have entries (i) (hi : i ∈ Z) : w i = if i ∈ D₁ ∧ g.perm i ∈ D₂ then v i - g⁻¹.onWords v i else 0 := by
    have inverse (v : Fin n → F) : g⁻¹.onWords v i = (g.scale i : F)⁻¹ * v (g.perm i) := by simp [Mask.onWords_apply]
    rw [part₂ i hi, inverse, inverse, part₁ _ (Mask.perm_inside hg hi)]
    by_cases h : g.perm i ∈ D₂
    · simp [h, away _ fun m => (hY _ m).2 h, mul_sub]
    · simp [h]
  refine ⟨w, hw, And.left <| equal.2.le ⟨Mask.onWords_mem_smul.2 hw, mem_wordsOn_compl.2 fun i hi => ?_⟩, entries⟩
  have := hY i hi
  rw [Mask.onWords_apply, entries (g.perm.symm i) (Mask.perm_inside (inv_mem hg) this.1), ite_eq_right (by simp [this.2]), mul_zero]

/-- A match in the window `D₂` gives a symmetry on two domains. -/
theorem exists_symmetry_of_match (hg : g ∈ Mask.on Z) (equal : EqualAwayFrom Y x (g • x)) (hY : ∀ i ∈ Y, i ∈ Z ∧ i ∉ D₂)
    (split₁ : SplitsOff ℓ x Z D₁) (split₂ : SplitsOff ℓ x Z D₂) (sub₁ : D₁ ⊆ Z) (disjoint : Disjoint D₁ D₂)
    {u : Point F n} (hu : u.1 ∈ D₁) (hgu : g.perm u.1 ∈ D₂) :
    ∃ k : Mask F n, k ∈ Mask.on (D₁ ∪ D₂) ∧ k • x = x ∧ k • u = g • u := by
  obtain ⟨C, mem⟩ : ∃ C : Finset (Fin n), ∀ i, i ∈ C ↔ i ∈ D₁ ∧ g.perm i ∈ D₂ := ⟨D₁.filter (g.perm · ∈ D₂), by simp⟩
  have apart (i) (hi : i ∈ C) : g.perm i ∉ C := fun h => disjoint_left.1 disjoint ((mem _).1 h).1 ((mem i).1 hi).2
  obtain ⟨k, inv, support, points, words⟩ := exists_involution g C apart
  have preserves (v) (hv : v ∈ x) : k.onWords v ∈ x := by
    obtain ⟨w, hw, hgw, entries⟩ := exists_correction hg equal hY split₁ split₂ hv
    simp only [← mem] at entries
    have eq : k.onWords v = v + g.onWords w - w := funext fun j => by
      obtain ⟨i, rfl⟩ := g.perm.surjective j
      rw [words, Equiv.symm_apply_apply, Pi.sub_apply, Pi.add_apply]
      by_cases hi : i ∈ Z
      · rw [g.onWords_perm w, entries i hi, entries _ (Mask.perm_inside hg hi)]
        by_cases h : i ∈ C
        · simp [h, apart i h, Mask.onWords_apply, mul_sub]
        · by_cases h' : g.perm i ∈ C <;> simp [h, h']
      · have h : i ∉ C := fun h => hi (sub₁ ((mem i).1 h).1)
        simp [Mask.perm_outside hg hi, h, Mask.onWords_outside hg w hi]
    exact eq ▸ x.sub_mem (x.add_mem hv hgw) hw
  refine ⟨k, Mask.on_le_on (union_subset_union (fun i h => ((mem i).1 h).1) fun i h => ?_) support,
    Submodule.ext fun v => ⟨fun hv => ?_, fun hv => ?_⟩, points u ((mem _).2 ⟨hu, hgu⟩)⟩
  · simpa using ((mem _).1 (mem_map_equiv.1 h)).2
  · simpa only [← Mask.onWords_mul, mul_inv_cancel, Mask.onWords_one] using preserves _ (Mask.mem_smul.1 hv)
  · rw [Mask.mem_smul, inv]
    exact preserves v hv

end AnyHardCode
