import AnyHardCode.Exponential.Cycle.Claims
import Shared.Algebra.Groups.Alternating

/-! # Conjugates and commutators of 3-cycles

Even if little is known about a symmetry, conjugating by it can give a 3-cycle that is known on all the names, and so can a
commutator. -/

noncomputable section
namespace AnyHardCode
open Complexity Equiv Equiv.Perm Finset
open MulAction (toPerm)

namespace Setting
variable {c : ℕ} (S : Setting c)

/-- "`g` over `B`": some symmetry permutes the names by `g` and fixes the points of `B`. -/
@[efficient] abbrev permutes (g : Perm S.W) (B : Finset S.P) : Line F2 := S.claim g univ B.diag

/-- The 3-cycle `(a b d)` over `B`. -/
@[efficient] abbrev cycle (a b d : S.W) (B : Finset S.P) : Line F2 := S.permutes (threeCycle a b d) B

variable {g g' : Perm S.W} {D D' : Finset S.W} {φ : Finset (S.P × S.P)} {B B' : Finset S.P} {a b d a' b' d' : S.W}

/-! ## Masks that are known on all the names -/

section
variable {S} {k m n : S.G}

theorem fits_diag : S.Fits g D B.diag k ↔ (∀ w ∈ D, k • w = g w) ∧ ∀ s ∈ B, k • s = s := by simp [Fits]

theorem mem_group_diag : k ∈ (S.coset g D B.diag).group ↔ (∀ w ∈ D, k • g w = g w) ∧ ∀ s ∈ B, k • s = s := by
  simp [mem_group]

theorem fits_one (h : k ∈ (S.coset g univ B.diag).group) : S.Fits 1 univ B.diag k :=
  fits_diag.2 <| (mem_group_diag.1 h).imp_left fun names => g.surjective.forall.2 fun w _ => names w (mem_univ w)

theorem fits_toPerm (points : ∀ s ∈ B, k • s = s) : S.Fits (toPerm k) univ B.diag k := fits_diag.2 ⟨fun _ _ => rfl, points⟩

theorem Fits.toPerm (h : S.Fits g D B.diag k) : S.Fits (toPerm k) univ B.diag k := fits_toPerm (fits_diag.1 h).2

theorem Fits.mul (h : S.Fits g univ B.diag k) (h' : S.Fits g' univ B.diag n) : S.Fits (g * g') univ B.diag (k * n) := by
  simp_all [fits_diag, mul_smul]

theorem Fits.inv (h : S.Fits g univ B.diag k) : S.Fits g⁻¹ univ B.diag k⁻¹ := by simp_all [fits_diag, inv_smul_eq_iff]

/-- The commutator is known on the names even if its two copies of `m` agree only there and on `B`. -/
theorem Fits.commutator (hn : S.Fits g univ B.diag n) (hm : S.Fits g' univ B.diag m) (tied : S.Fits 1 univ B.diag (k * m⁻¹)) :
    S.Fits (g * g' * g⁻¹ * g'⁻¹) univ B.diag (n * k * n⁻¹ * m⁻¹) := by
  simpa using ((hn.mul (tied.mul hm)).mul hn.inv).mul hm.inv

/-! ## Conjugates -/

variable (names : (a ∈ D ∧ g a = a') ∧ (b ∈ D ∧ g b = b') ∧ d ∈ D ∧ g d = d')
  (points : φ.image Prod.fst = B ∧ φ.image Prod.snd = B')
include names points

theorem Fits.conjugate (h : S.Fits g D φ n) (h' : S.Fits (threeCycle a' b' d') univ B'.diag k) :
    S.Fits (threeCycle a b d) univ B.diag (n⁻¹ * k * n) := by
  have image (w) : n • threeCycle a b d w = threeCycle (n • a) (n • b) (n • d) (n • w) := by
    simp only [threeCycle, Perm.mul_apply, (MulAction.injective n).swap_apply]
  simp only [fits_diag, mul_smul, inv_smul_eq_iff, ← points.1, ← points.2, forall_mem_image] at h' ⊢
  grind [Fits]

/-- What the claim leaves open fixes the three names and the points of `B'`, so it commutes with their 3-cycle. -/
theorem Possible.normalizes (h : S.Possible (threeCycle a' b' d') univ B'.diag) :
    (S.coset g D φ).Normalizes (S.coset (threeCycle a' b' d') univ B'.diag) := fun n hn k hk => by
  rw [mem_group] at hn
  have fixed : n • a' = a' ∧ n • b' = b' ∧ n • d' = d' := by grind
  have fits : S.Fits (toPerm n) univ B'.diag n := fits_toPerm (by grind)
  simpa [h.mem, conj_threeCycle, fixed] using (fits.mul (h.mem.1 hk)).mul fits.inv

end

/-- **Pulling back** a 3-cycle along a symmetry that takes `a, b, d` to its three names, and `B` onto `B'`. -/
@[efficient] def pullBack (names : (a ∈ D ∧ g a = a') ∧ (b ∈ D ∧ g b = b') ∧ d ∈ D ∧ g d = d')
    (points : φ.image Prod.fst = B ∧ φ.image Prod.snd = B' := by simp [Finset.insert_comm]) :
    S.claim g D φ ⋏ S.cycle a' b' d' B' ⊢ S.cycle a b d B :=
  S.fromClaims _ _ _ _ _ _ fun h h' =>
    (Coset.conjugate _ _ (S.coset (threeCycle a b d) univ B.diag) S.x (h'.normalizes names points) fun _ hn _ hk =>
      ((h.mem.1 hn).conjugate names points (h'.mem.1 hk)).mem).cast rfl (h.fits.conjugate names points h'.fits).line_eq

/-! ## Commutators -/

section
variable {W : Type} [DecidableEq W] {a b d : W} {D D' : Finset W} {σ τ : Perm W} (known : ∀ w ∈ [a, b, d], w ∈ D ∧ w ∈ D')
  (cover : ∀ w, w ∈ D ∨ w ∈ D') (hσ : ∀ w ∈ D, σ w = swap a b w)
include known cover hσ

/-- If `τ` is the identity on `D'`, then it is disjoint from both the known and the unknown part of `σ`. -/
theorem commute_of_cover (hτ : ∀ w ∈ D', τ w = w) : Commute τ σ := by
  have first : τ.Disjoint (swap a b) := fun w => by grind
  have second : τ.Disjoint (swap a b * σ) := fun w => (cover w).symm.imp (hτ w) (by simp +contextual [hσ])
  simpa using first.commute.mul_right second.commute

/-- So the unknown parts of two transpositions cancel in their commutator. -/
theorem commutator_of_swaps (distinct : a ≠ b ∧ a ≠ d ∧ b ≠ d) (hτ : ∀ w ∈ D', τ w = swap a d w) :
    τ⁻¹ * σ * τ * σ⁻¹ = threeCycle b a d := by
  obtain ⟨ρ, rfl⟩ := mul_right_surjective (swap a d) τ
  have commute : Commute ρ σ := commute_of_cover known cover hσ fun w hw => by simpa using hτ (swap a d w) (by grind)
  calc _ = swap a d * (ρ⁻¹ * σ * ρ * swap a d * σ⁻¹) := by simp [mul_assoc]
    _ = swap a d * swap (σ a) (σ d) := by rw [commute.inv_mul_cancel, swap_apply_apply]
    _ = _ := by ext; simp only [threeCycle, Perm.mul_apply]; grind

end

/-- **The commutator** of two transpositions that are known up to maps on disjoint sets of names. -/
@[efficient] def commutator (distinct : a ≠ b ∧ a ≠ d ∧ b ≠ d) (known : ∀ w ∈ [a, b, d], w ∈ D ∧ w ∈ D')
    (cover : ∀ w, w ∈ D ∨ w ∈ D') : S.claim (swap a d) D' B.diag ⋏ S.claim (swap a b) D B.diag ⊢ S.cycle a b d B :=
  S.fromClaims _ _ _ _ _ _ fun h' h =>
  have names : (a ∈ D ∧ swap a b a = b) ∧ (b ∈ D ∧ swap a b b = a) ∧ d ∈ D ∧ swap a b d = d := by grind
  have sound {m n k} (hm : S.Fits (swap a b) D B.diag m) (hn : S.Fits (swap a d) D' B.diag n)
      (tied : S.Fits 1 univ B.diag (k * m⁻¹)) : S.Fits (threeCycle b a d) univ B.diag (n⁻¹ * k * n * m⁻¹) := by
    simpa [commutator_of_swaps (σ := toPerm m) (τ := toPerm n) known cover hm.1 distinct hn.1]
      using hn.toPerm.inv.commutator hm.toPerm tied
  have some := sound h.fits h'.fits (by rw [mul_inv_cancel]; simp [Fits])
  (Coset.commutator _ _ (S.coset (threeCycle b a d) univ B.diag) (S.coset (threeCycle a b d) univ B.diag) S.x
    (normal := some.possible.normalizes (B := B) names (by simp))
    (commute := fun n hn m hm k tied => by
      obtain ⟨names, points⟩ := mem_group_diag.1 hn
      have commute : Commute (toPerm n : Perm S.W) (toPerm m) :=
        commute_of_cover known cover (h.mem.1 hm).1 fun w hw => by simpa using names (swap a d w) (by grind)
      have fits := (fits_toPerm points).commutator (h.mem.1 hm).toPerm (fits_one tied)
      rw [commute.mul_inv_cancel, mul_inv_cancel, fits_diag] at fits
      exact mem_group_diag.2 ⟨fun _ _ => fits.1 _ (mem_univ _), fits.2⟩)
    (known := fun _ hn _ hm _ tied => (sound (h.mem.1 hm) (h'.mem.1 hn) (fits_one tied)).mem)
    (maps := fun _ hm _ hk => ((h.mem.1 hm).conjugate names (by simp) (some.possible.mem.1 hk)).mem)).cast rfl
    (h.fits.conjugate names (by simp) some).line_eq

end Setting

end AnyHardCode
