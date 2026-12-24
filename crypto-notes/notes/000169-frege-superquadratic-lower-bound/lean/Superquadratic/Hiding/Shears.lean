import Shared.Probability.Basic
import Superquadratic.Hiding.Assignment
/-!
# Disjoint parts of a random seed

This is Step 4 in the proof of Lemma 9.4. The restrictions of a random seed to disjoint sets of sites are independent.
They remain so if each is first *sheared*: a fixed function is added to the identifiers, and any function of all the
identifiers is added to the potential. The reason is that shears on disjoint sets combine into one, and that a shear is a
bijection. This takes the place of the paper's conditioning on the identifiers.
-/
noncomputable section
namespace Superquadratic
open Classical
variable [Parameters] {O X Y : Set Site}

/-- The seed that agrees with d on X and with e elsewhere. -/
def spliceSeeds (X : Set Site) (d e : Seed) : Seed := (X.piecewise d.1 e.1, X.piecewise d.2 e.2)

/-- The seed with its values outside X erased. -/
def restrictSeed (X : Set Site) (d : Seed) : Seed := (X.indicator d.1, X.indicator d.2)

theorem restrictSeed_of_mem {v : Site} (h : v ∈ X) (d : Seed) :
    (restrictSeed X d).1 v = d.1 v ∧ (restrictSeed X d).2 v = d.2 v := by simp [restrictSeed, h]

theorem restrictSeed_splice (d e : Seed) : restrictSeed X (spliceSeeds X d e) = restrictSeed X d :=
  Prod.ext (Set.indicator_congr (X.piecewise_eqOn _ _)) (Set.indicator_congr (X.piecewise_eqOn _ _))

theorem restrictSeed_splice_of_disjoint (h : Disjoint Y X) (d e : Seed) :
    restrictSeed Y (spliceSeeds X d e) = restrictSeed Y e := by
  apply Prod.ext <;> exact Set.indicator_congr ((X.piecewise_eqOn_compl _ _).mono h.subset_compl_right)

/-- A part of a random seed may be drawn again. -/
theorem ex_spliceSeeds (X : Set Site) (φ : Seed → ℝ) :
    (unif Seed).ex φ = (unif Seed).ex fun e => (unif Seed).ex fun d => φ (spliceSeeds X d e) := by
  let exchange (p : Seed × Seed) : Seed × Seed := (spliceSeeds X p.2 p.1, spliceSeeds X p.1 p.2)
  have twice : Function.Involutive exchange := fun p => by
    apply Prod.ext <;> apply Prod.ext <;> funext v <;> by_cases mem : v ∈ X <;> simp [exchange, spliceSeeds, mem]
  simpa only [ex_unif_pair, Law.ex_const] using (ex_unif_comp (law_bijective twice.bijective) fun p => φ p.1).symm

/-- What is added to the identifiers, and what is added to the potential as a function of the identifiers. -/
structure Shear where
  ids : Site → Word
  potential : (Site → Word) → Site → Word

namespace Shear

def apply (σ : Shear) (d : Seed) : Seed := (d.1 + σ.ids, d.2 + σ.potential d.1)

theorem law_apply (σ : Shear) : law σ.apply = unif Seed :=
  law_bijective (Equiv.prodShear (Equiv.addRight σ.ids) fun p => Equiv.addRight (σ.potential p)).bijective

theorem exists_comp (σ σ' : Shear) : ∃ both : Shear, ∀ d, both.apply d = σ.apply (σ'.apply d) :=
  ⟨⟨σ'.ids + σ.ids, fun p => σ'.potential p + σ.potential (p + σ'.ids)⟩, fun d => by simp only [apply, add_assoc]⟩

theorem exists_splice (X : Set Site) (σ σ' : Shear) :
    ∃ both : Shear, ∀ d, both.apply d = spliceSeeds X (σ.apply d) (σ'.apply d) := by
  refine ⟨⟨X.piecewise σ.ids σ'.ids, fun p => X.piecewise (σ.potential p) (σ'.potential p)⟩, fun d => ?_⟩
  exact Prod.ext (funext fun v => apply_ite (d.1 v + ·) ..) (funext fun v => apply_ite (d.2 v + ·) ..)

end Shear

variable (hOX : Disjoint O X) (hOY : Disjoint O Y) (hXY : Disjoint X Y) (σ σ' : Shear)
include hOX hOY hXY

/-- Given a random seed on O, its sheared parts on X and on Y are like parts of two new seeds. -/
theorem ex_sheared_parts (F : Seed → Seed → Seed → ℝ) :
    ((unif Seed).ex fun e => F (restrictSeed O e) (restrictSeed X (σ.apply e)) (restrictSeed Y (σ'.apply e))) =
      (unif Seed).ex fun e => (unif Seed).ex fun d => (unif Seed).ex fun d' =>
        F (restrictSeed O e) (restrictSeed X d) (restrictSeed Y d') := by
  -- One shear acts as σ' on Y, as σ on X, and not at all elsewhere.
  obtain ⟨onX, hX⟩ := Shear.exists_splice X σ ⟨0, 0⟩
  obtain ⟨both, hY⟩ := Shear.exists_splice Y σ' onX
  have trivial (d : Seed) : Shear.apply ⟨0, 0⟩ d = d := by simp [Shear.apply]
  have unsheared := ex_unif_comp both.law_apply fun e => F (restrictSeed O e) (restrictSeed X e) (restrictSeed Y e)
  -- Without the shears, draw the parts on Y and on X again.
  have redrawn := unsheared.trans ((ex_spliceSeeds Y _).trans (ex_spliceSeeds X _))
  simpa only [hY, hX, trivial, restrictSeed_splice, restrictSeed_splice_of_disjoint hOX,
    restrictSeed_splice_of_disjoint hOY, restrictSeed_splice_of_disjoint hXY] using redrawn

theorem pr_sheared_parts (Φ Φ' : Seed → Seed → Prop) :
    ((unif Seed).pr fun e =>
        Φ (restrictSeed O e) (restrictSeed X (σ.apply e)) ∧ Φ' (restrictSeed O e) (restrictSeed Y (σ'.apply e))) =
      (unif Seed).ex fun e => ((unif Seed).pr fun d => Φ (restrictSeed O e) (restrictSeed X d)) *
        (unif Seed).pr fun d => Φ' (restrictSeed O e) (restrictSeed Y d) := by
  simp only [← Law.pr_prod_and, Law.pr_prod]
  simpa only [Law.pr_eq] using ex_sheared_parts hOX hOY hXY σ σ' fun e d d' => if Φ e d ∧ Φ' e d' then 1 else 0

end Superquadratic
