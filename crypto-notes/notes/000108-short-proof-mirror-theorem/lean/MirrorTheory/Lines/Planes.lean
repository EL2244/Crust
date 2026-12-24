import MirrorTheory.Lines.Estimates
import MirrorTheory.Systems.Stars
import Shared.Algebra.Fields.Defs
import Shared.Probability.Birthday
/-!
# Systems of lines (Section 5.1)

Coordinates `φ` divide a group into copies of the affine plane over a field `F`. A line is a rigid set, and two lines with
different slopes collide whenever they land in the same plane. The paper also allows vertical lines, which we can do without.
-/
noncomputable section
open Finset Function
open Fintype (card)

namespace MirrorTheory.Lines

/-- The bit strings of length `r + 2 t` form `2 ^ r` planes over the field with `2 ^ t` elements. -/
def coordinates (r : ℕ) {t : ℕ} (ht : t ≠ 0) :
    (Fin (r + 2 * t) → ZMod 2) ≃+ (Fin r → ZMod 2) × GaloisField 2 t × GaloisField 2 t :=
  (LinearEquiv.ofFinrankEq (R := ZMod 2) _ _ (by
    simp only [Module.finrank_prod, Module.finrank_fin_fun, GaloisField.finrank 2 ht, two_mul])).toAddEquiv

variable {A Plane F : Type} [AddCommGroup A] [AddCommGroup Plane] [Field F] (φ : A ≃+ Plane × F × F) {k : ℕ}

/-- The plane in which a point lies. -/
def planeOf (g : Multiplicative A) : Plane := (φ g.toAdd).1

/-- Lines with the given slopes, as rigid sets. -/
def lines (slope : Fin k → F) : Glued (Multiplicative A) (Fin k × F) (Fin k) where
  part a := a.1
  offset a := .ofAdd (φ.symm (0, a.2, slope a.1 * a.2))

theorem lines_nonDegenerate (slope : Fin k → F) : (lines φ slope).NonDegenerate := fun _ _ part offset =>
  Prod.ext part (congrArg (·.2.1) (φ.symm.injective (Multiplicative.ofAdd.injective offset)))

/-- Two lines in one plane meet unless they are parallel. -/
theorem parallel_of_no_collision {slope : Fin k → F} {g : Fin k → Multiplicative A} (h : ((lines φ slope).throw g).Injective) :
    Parallel univ fun j => (planeOf φ (g j), slope j) := by
  intro i _ j _ (same : planeOf φ (g j) = planeOf φ (g i))
  by_contra (ne : slope j ≠ slope i)
  -- The lines meet in the point `a` of line `j`, which is the point `a + d.1` of line `i`.
  let d := (φ (g j).toAdd).2 - (φ (g i).toAdd).2
  obtain ⟨a, ha⟩ : ∃ a, a * (slope j - slope i) = slope i * d.1 - d.2 := ⟨_, div_mul_cancel₀ _ (sub_ne_zero.2 ne)⟩
  have meet : (lines φ slope).throw g (j, a) = (lines φ slope).throw g (i, a + d.1) := by
    refine Multiplicative.toAdd.injective (φ.injective ?_)
    simp only [Glued.throw, lines, toAdd_mul, toAdd_ofAdd, map_add, AddEquiv.apply_symm_apply, Prod.ext_iff, Prod.fst_add,
      Prod.snd_add, d, Prod.fst_sub, Prod.snd_sub] at ha ⊢
    exact ⟨congrArg (· + 0) same, by ring, by linear_combination ha⟩
  exact ne (congrArg (slope ·.1) (h meet))

variable [Fintype A] [Fintype F]

/-- Lines that collide more often than loose points give a system with fewer solutions than average. -/
theorem exists_system {slope : Fin k → F} {c : ℝ} {p : ℕ} (hp : k * card F = p)
    (h : (lines φ slope).noCollision ≤ c * loose (card A) p) :
    ∃ (e : ℕ) (S : System (Multiplicative A) (Fin p) (Fin e)), S.IsAcyclic ∧ S.NonDegenerate ∧
      (∀ C ∈ S.components, #C = card F) ∧ S.distinctSolutions ≤ c * S.average := by
  have : Nontrivial (Multiplicative A) := (Multiplicative.toAdd.trans φ.toEquiv).nontrivial
  obtain ⟨e, S, acyclic, nonDegenerate, sizes, count⟩ :=
    (lines φ slope).exists_system (lines_nonDegenerate φ slope) (fun j => ⟨(j, 0), rfl⟩) (p := p) (by simpa using hp)
  refine ⟨e, S, acyclic, nonDegenerate, fun C hC => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := sizes C hC
    rw [hj, show (lines φ slope).points j = {j} ×ˢ univ by
      ext; simp only [Glued.points, mem_filter, mem_product, mem_singleton, mem_univ, true_and, and_true]; rfl]
    simp
  · have N_pos : (0 : ℝ) < card A := Nat.cast_pos.2 Fintype.card_pos
    rw [loose, ← mul_div_assoc, le_div_iff₀ (pow_pos N_pos p)] at h
    simp only [count, System.average, Fintype.card_multiplicative, Fintype.card_fin, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h (pow_pos N_pos e).le

variable [Fintype Plane]

/-- The lines land in independent uniform planes. -/
theorem noCollision_le (slope : Fin k → F) :
    (lines φ slope).noCollision ≤ (unif (Fin k → Plane)).pr fun x => Parallel univ fun j => (x j, slope j) := by
  have one : law (planeOf φ) = unif Plane := law_fst_of_bijective (φ.bijective.comp Multiplicative.toAdd.bijective)
  have all : (law fun (g : Fin k → Multiplicative A) j => planeOf φ (g j)) = unif (Fin k → Plane) := by
    rw [law_pi_eq_pi fun _ => planeOf φ, one, unif_fun]
  rw [← all, pr_law]
  exact Law.pr_mono _ fun g => parallel_of_no_collision φ

/-- Lines with distinct slopes need distinct planes. -/
theorem noCollision_le_of_injective {slope : Fin k → F} (h : slope.Injective) :
    (lines φ slope).noCollision ≤ loose (card Plane) k := calc
  _ ≤ (unif (Fin k → Plane)).pr Injective :=
    (noCollision_le φ slope).trans (Law.pr_mono _ fun _ parallel i j e => h (parallel j (mem_univ j) i (mem_univ i) e))
  _ = _ := by rw [pr_unif_injective, Fintype.card_fin, loose]

/-- Some slopes are at least as bad as random ones. -/
theorem exists_slopes (k : ℕ) :
    ∃ slope : Fin k → F, (lines φ slope).noCollision ≤ ((unif (Plane × F)).iid (Fin k)).pr (Parallel univ) := by
  obtain ⟨slope, h⟩ := (unif (Fin k → F)).exists_le_ex fun slope => (lines φ slope).noCollision
  refine ⟨slope, h.trans ((Law.ex_mono _ (noCollision_le φ)).trans_eq ?_)⟩
  rw [← unif_prod_unif, Law.iid, Law.pi_prod, Law.pr_map, Law.pr_prod', unif_fun, unif_fun]

end MirrorTheory.Lines
