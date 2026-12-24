import AnyHardCode.Exponential.Columns

/-! # Bob's test for the last line

Bob has to tell the orbit of `x` under `Mon(Z)` from the orbit of `τ • x`. The paper gives him a complete membership test
(Lemma 12.3). A coarser invariant does as well, and is simpler: he looks at the two codes through every window of `ℓ`
columns of `Z`. `Layouts.Exchange` shows that if he sees no difference, then `x` has a true symmetry. -/

noncomputable section
namespace AnyHardCode
open Finset

variable {F : Type} [Field F] {n ℓ : ℕ} {Y Z : Finset (Fin n)} {x y : Code F n} {g : Mask F n}

/-- The codes become equal when they are punctured at `Y`, and also when they are shortened at `Y`. -/
def EqualAwayFrom (Y : Finset (Fin n)) (x y : Code F n) : Prop :=
  y ⊔ wordsOn Y = x ⊔ wordsOn Y ∧ y ⊓ wordsOn Yᶜ = x ⊓ wordsOn Yᶜ

/-- For each window `D` of at most `ℓ` columns, a mask on `Z` makes `y` equal to `x` away from the rest of `Z`. -/
def Resembles (ℓ : ℕ) (Z : Finset (Fin n)) (x y : Code F n) : Prop :=
  ∀ D : Finset (Fin n), #D ≤ ℓ → ∃ r : Mask F n, r ∈ Mask.on Z ∧ EqualAwayFrom (Z \ D) x (r • y)

theorem Resembles.refl (x : Code F n) : Resembles ℓ Z x x := fun _ _ => ⟨1, one_mem _, by simp [EqualAwayFrom]⟩

theorem Resembles.smul (h : Resembles ℓ Z x y) (hg : g ∈ Mask.on Z) : Resembles ℓ Z x (g • y) := fun D card =>
  let ⟨r, hr, eq⟩ := h D card
  ⟨r * g⁻¹, mul_mem hr (inv_mem hg), by rwa [mul_smul, inv_smul_smul]⟩

/-- The test is constant on the orbits of `Mon(Z)`. -/
theorem resembles_smul_iff (hg : g ∈ Mask.on Z) : Resembles ℓ Z x (g • y) ↔ Resembles ℓ Z x y :=
  ⟨fun h => by simpa only [inv_smul_smul] using h.smul (inv_mem hg), fun h => h.smul hg⟩

/-! ## Only polynomially many masks have to be tried -/

theorem EqualAwayFrom.smul (h : EqualAwayFrom Y x y) (hg : g ∈ Mask.on Y) : EqualAwayFrom Y x (g • y) := by
  have le {g : Mask F n} (hg : g ∈ Mask.on Y) (y : Code F n) :
      g • y ⊔ wordsOn Y ≤ y ⊔ wordsOn Y ∧ g • y ⊓ wordsOn Yᶜ ≤ y ⊓ wordsOn Yᶜ := by
    refine ⟨sup_le (fun v hv => ?_) le_sup_right, fun v ⟨hv, zero⟩ => ⟨?_, zero⟩⟩
    · exact Submodule.mem_sup.2 ⟨g⁻¹.onWords v, Mask.mem_smul.1 hv, v - g⁻¹.onWords v,
        mem_wordsOn.2 fun i hi => by simp [Mask.onWords_outside (inv_mem hg) v hi], by abel⟩
    · have hv := Mask.mem_smul.1 hv
      rwa [Mask.onWords_eq_self (inv_mem hg) (mem_wordsOn_compl.1 zero)] at hv
  have back := le (inv_mem hg) (g • y)
  rw [inv_smul_smul] at back
  exact ⟨((le hg y).1.antisymm back.1).trans h.1, ((le hg y).2.antisymm back.2).trans h.2⟩

variable [Fintype F]

open Classical in
/-- The products of at most `k` masks, each of which puts one point in place. -/
def placings (F : Type) [Field F] [Fintype F] (n : ℕ) : ℕ → Finset (Mask F n)
  | 0 => {1}
  | k + 1 => insert 1 ((placings F n k).biUnion fun r => univ.image fun p : Point F n × Point F n => .movePoint p.1 p.2 * r)

/-- One of them brings the same points into the window as a given mask does. -/
theorem exists_mem_placings {r : Mask F n} (hr : r ∈ Mask.on Z) {D : Finset (Fin n)} (card : #D ≤ ℓ) :
    ∃ s : Mask F n, s ∈ Mask.on (Z \ D) ∧ s * r ∈ placings F n ℓ := by
  classical
  induction ℓ generalizing D with
  | zero => exact ⟨r⁻¹, by simpa [card_eq_zero.1 (Nat.le_zero.1 card)] using hr, by simp [placings]⟩
  | succ k ih =>
    obtain rfl | ⟨i, hi⟩ := D.eq_empty_or_nonempty
    · exact ⟨r⁻¹, by simpa using hr, by simp [placings]⟩
    obtain ⟨s, hs, mem⟩ := ih (D := D.erase i) (by rw [card_erase_of_mem hi]; omega)
    refine ⟨.movePoint (s • ((i, 1) : Point F n)) (i, 1) * s, Mask.mem_on.2 fun ⟨j, a⟩ hj => ?_, ?_⟩
    · by_cases eq : j = i
      · ext <;> simp [Mask.movePoint, eq]
      · have out : j ∉ Z \ D.erase i := by simpa [eq] using hj
        have ne : j ≠ s.perm i := fun e => eq (s.perm.injective ((Mask.perm_outside hs out).trans e))
        rw [mul_smul, Mask.mem_on.1 hs (j, a) out, Mask.movePoint_smul ne eq]
    · rw [placings, mul_assoc]
      exact mem_insert_of_mem (mem_biUnion.2 ⟨_, mem, mem_image.2 ⟨(_, _), mem_univ _, rfl⟩⟩)

theorem resembles_iff : Resembles ℓ Z x y ↔
    ∀ D : {D : Finset (Fin n) // #D ≤ ℓ}, ∃ r ∈ placings F n ℓ, r ∈ Mask.on Z ∧ EqualAwayFrom (Z \ D.1) x (r • y) := by
  refine ⟨fun h D => ?_, fun h D card => (h ⟨D, card⟩).imp fun _ => And.right⟩
  obtain ⟨r, hr, eq⟩ := h D.1 D.2
  obtain ⟨s, hs, mem⟩ := exists_mem_placings hr D.2
  exact ⟨s * r, mem, mul_mem (Mask.on_le_on sdiff_subset hs) hr, by rw [mul_smul]; exact eq.smul hs⟩

end AnyHardCode
