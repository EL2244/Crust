import FourierGrowth.Triangulated.Slicings
import FourierGrowth.Triangulated.Images
import FourierGrowth.Triangulated.Plane
/-!
# Stability conditions and mass (Definitions 3.5 and 3.7, Lemma 3.8)

In a stability condition, the arrow Z(E) of a semistable object points in the direction of its phase. If an object is
built from semistable pieces, then their arrows, laid end to end, form a path from 0 to Z(E).

The paper's mass is the length of the path in which the phases decrease. We define the mass by the *shortest* path. It
is then clear that the mass is well defined and subadditive. `ShortestPath.lean` shows that the two are equal.
-/
noncomputable section
namespace FourierGrowth
open CategoryTheory Limits Real Set

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A reasonable stability condition with central charge `Z`. -/
structure Stability (Z : C → ℂ) extends Slicing C where
  additive : IsAdditive Z
  /-- A lower bound on the length of the arrow of a semistable object. -/
  μ : ℝ
  μ_pos : 0 < μ
  charge : ∀ {φ E}, semistable φ E → ¬ IsZero E → ∃ r ≥ μ, Z E = r • arrow φ

namespace Stability
variable {Z : C → ℂ} (P : Stability Z) {I : Set ℝ} {φ γ τ a b α m : ℝ} {X Y E : C}

theorem charge_eq (hE : P.semistable φ E) : Z E = ‖Z E‖ • arrow φ := by
  by_cases zero : IsZero E
  · simp [P.additive.eq_zero zero]
  · obtain ⟨r, long, eq⟩ := P.charge hE zero
    rw [eq, norm_smul_arrow (P.μ_pos.le.trans long)]

/-- **Lemma 3.8 (a).** The arrow of a non-zero object lies in the sector of its phases. -/
theorem inSector (hE : P.within I E) (nonzero : ¬ IsZero E) : InSector P.μ I (Z E) := by
  replace hE : extClosure _ E := hE
  induction hE with
  | basic piece =>
    obtain ⟨φ, mem, hE⟩ := piece
    obtain ⟨r, long, eq⟩ := P.charge hE nonzero
    exact eq ▸ .single mem (P.μ_pos.trans_le long) long
  | zero zero => exact absurd zero nonzero
  | @extension X E Y t _ _ ihX ihY =>
    rw [P.additive t]
    by_cases zeroX : IsZero X
    · simpa [P.additive.eq_zero zeroX] using ihY fun zeroY => nonzero (t.isZero zeroX zeroY)
    by_cases zeroY : IsZero Y
    · simpa [P.additive.eq_zero zeroY] using ihX zeroX
    exact (ihX zeroX).add (ihY zeroY)

theorem along_semistable (hE : P.semistable φ E) : along φ (Z E) = ‖Z E‖ := by
  rw [congrArg (along φ) (P.charge_eq hE), map_smul]; simp

theorem across_semistable (hE : P.semistable φ E) : across φ (Z E) = 0 := by
  rw [P.charge_eq hE, map_smul]; simp

theorem across_nonpos [IsTriangulated C] (hE : P.cuts.Between a b E) (narrow : b ≤ a + π) : across b (Z E) ≤ 0 := by
  by_cases zero : IsZero E
  · simp [P.additive.eq_zero zero]
  · exact (P.inSector (P.between_iff.1 hE) zero).across_nonpos fun _ h => ⟨by linarith [h.1], h.2⟩

/-- An object with phases a little above `a` is zero unless its arrow points above `a`. -/
theorem isZero_of_across [IsTriangulated C] (hE : P.cuts.Between a b E) (narrow : b < a + π)
    (below : across a (Z E) ≤ 0) : IsZero E :=
  of_not_not fun nonzero => below.not_gt <|
    (P.inSector (P.between_iff.1 hE) nonzero).across_pos fun _ h => ⟨h.1, h.2.trans_lt narrow⟩

/-! ## Mass -/

/-- `E` is built from semistable pieces whose arrows have the total length `m`. -/
inductive HasPath : C → ℝ → Prop
  | piece {φ : ℝ} {E : C} : P.semistable φ E → HasPath E ‖Z E‖
  | extension {X E Y : C} {m m' : ℝ} : IsExtension X E Y → HasPath X m → HasPath Y m' → HasPath E (m + m')

/-- **Definition 3.7.** The mass of an object. -/
def mass (E : C) : ℝ := sInf {m | P.HasPath E m}

theorem HasPath.nonneg {P : Stability Z} (path : P.HasPath E m) : 0 ≤ m := by
  induction path with
  | piece => exact norm_nonneg _
  | extension _ _ _ hX hY => exact add_nonneg hX hY

theorem HasPath.mass_le {P : Stability Z} (path : P.HasPath E m) : P.mass E ≤ m :=
  csInf_le ⟨0, fun _ => HasPath.nonneg⟩ path

theorem exists_path (E : C) : ∃ m, P.HasPath E m := by
  induction E using P.induction_on_pieces with
  | zero E zero => exact ⟨_, .piece (ExtClosed.zero (P.semistable 0) zero)⟩
  | top φ X E Y t hX _ ih => exact ih.elim fun _ path => ⟨_, .extension t (.piece hX) path⟩

theorem le_mass_of_paths (bound : ∀ m, P.HasPath E m → a ≤ m) : a ≤ P.mass E := le_csInf (P.exists_path E) bound

theorem mass_nonneg (E : C) : 0 ≤ P.mass E := P.le_mass_of_paths fun _ => HasPath.nonneg

theorem mass_extension (t : IsExtension X E Y) : P.mass E ≤ P.mass X + P.mass Y :=
  sub_le_iff_le_add.1 <| P.le_mass_of_paths fun _ pathX => sub_le_comm.1 <| P.le_mass_of_paths fun _ pathY =>
    sub_le_iff_le_add'.2 (pathX.extension t pathY).mass_le

/-- To bound a subadditive quantity by the mass, it is enough to do so for a single piece. -/
theorem le_mass (ν : C → ℝ) (subadditive : ∀ {X E Y}, IsExtension X E Y → ν E ≤ ν X + ν Y)
    (piece : ∀ φ E, P.semistable φ E → ν E ≤ ‖Z E‖) (E : C) : ν E ≤ P.mass E := by
  refine P.le_mass_of_paths fun m path => ?_
  induction path with
  | piece hE => exact piece _ _ hE
  | extension t _ _ hX hY => exact (subadditive t).trans (add_le_add hX hY)

/-- The mass of a single piece is the length of its arrow. -/
theorem mass_semistable (hE : P.semistable φ E) : P.mass E = ‖Z E‖ :=
  le_antisymm (HasPath.piece hE).mass_le <|
    P.le_mass (‖Z ·‖) (fun t => by simpa only [P.additive t] using norm_add_le _ _) (fun _ _ _ => le_rfl) E

/-! ## Bounds on the mass (Lemma 3.8) -/

/-- A linear function that is at least `c` on the unit arrows of a sector bounds `c` times the mass there. -/
theorem mul_mass_le (ℓ : ℂ →ₗ[ℝ] ℝ) {c : ℝ} (nonneg : 0 ≤ c) (bound : ∀ φ ∈ I, c ≤ ℓ (arrow φ))
    (hE : P.within I E) : P.mass E * c ≤ ℓ (Z E) := by
  replace hE : extClosure _ E := hE
  induction hE with
  | @basic E piece =>
    obtain ⟨φ, mem, hE⟩ := piece
    calc P.mass E * c ≤ ‖Z E‖ * ℓ (arrow φ) := by rw [P.mass_semistable hE]; gcongr; exact bound φ mem
      _ = ℓ (Z E) := by rw [← smul_eq_mul, ← map_smul, ← P.charge_eq hE]
  | zero zero => simp [P.mass_semistable (ExtClosed.zero (P.semistable 0) zero), P.additive.eq_zero zero]
  | extension t _ _ hX hY =>
    rw [P.additive t, map_add]
    linarith [mul_le_mul_of_nonneg_right (P.mass_extension t) nonneg]

/-- **Lemma 3.8 (b).** A path that keeps within the angle `τ` of a direction advances by cos τ times its length. -/
theorem mass_mul_cos_le (nonneg : 0 ≤ τ) (narrow : τ ≤ π / 2) (hE : P.within (Icc (γ - τ) (γ + τ)) E) :
    P.mass E * cos τ ≤ along γ (Z E) := by
  refine P.mul_mass_le _ (cos_nonneg_of_mem_Icc ⟨by linarith, narrow⟩) (fun φ mem => ?_) hE
  simpa using (InSector.single mem one_pos le_rfl).le_along narrow nonneg subset_rfl

/-- **Lemma 3.8 (c).** A path in a sector is no longer than the path along the two sides of the sector. -/
theorem mass_le_sides {ξ η : ℝ} (le : a ≤ b) (narrow : b - a < π) (hE : P.within (Icc a b) E)
    (sides : Z E = ξ • arrow a + η • arrow b) : P.mass E ≤ ξ + η := by
  obtain ⟨γ, τ, rfl, rfl⟩ : ∃ γ τ, a = γ - τ ∧ b = γ + τ := ⟨(a + b) / 2, (b - a) / 2, by ring, by ring⟩
  refine le_of_mul_le_mul_right ?_ (cos_pos_of_mem_Ioo (x := τ) ⟨by linarith, by linarith⟩)
  calc P.mass E * cos τ ≤ along γ (Z E) := P.mass_mul_cos_le (by linarith) (by linarith) hE
    _ = (ξ + η) * cos τ := by rw [sides, map_add, map_smul, map_smul]; simp [add_mul]

/-- No object of a heart points backwards. -/
theorem along_nonneg [IsTriangulated C] (hE : P.cuts.InHeart (γ - π / 2) E) : 0 ≤ along γ (Z E) := by
  simpa using P.mass_mul_cos_le (γ := γ) (τ := π / 2) (by positivity) le_rfl <|
    P.within_mono (P.between_iff.1 hE) fun _ mem => ⟨mem.1.le, by linarith [mem.2]⟩

end Stability

/-- Since maps never lower the phase, the phases of an image lie between those of the source and of the target. -/
theorem Slicing.image_within [IsTriangulated C] (P : Slicing C) {α a b : ℝ} {M M' J : C} {f : M ⟶ M'} {p : M ⟶ J}
    {j : J ⟶ M'} (image : P.cuts.IsImage α f p j) (hM : P.within (Ici a) M) (hM' : P.within (Iic b) M')
    (ha : a ≤ α + π) (hb : α ≤ b) : P.within (Icc a b) J := by
  obtain ⟨N, _, t, hN⟩ := image.kernel
  refine P.within_Icc (ExtClosed.extension _ t.isExtension.rotate hM ?_) (image.atMost hM' hb)
  exact P.shift_within (I := Ioi α) hN.above fun φ (lt : α < φ) => show a ≤ φ + π by linarith

end FourierGrowth
