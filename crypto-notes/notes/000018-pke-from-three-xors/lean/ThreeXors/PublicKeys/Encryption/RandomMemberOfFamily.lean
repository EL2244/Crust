import ThreeXors.PublicKeys.Encryption.SchemesAndEncapsulations
import Foundations.Prob.Exceptional

/-! # A random member of a family of schemes

This is Lemma 29.2(b). In the scheme `System.draw`, key generation also draws a member of a family of schemes and
publishes its index. If all but a fraction `η` of the members are correct, or secure, then so is this scheme, with `η`
added to the error or the advantage. -/

open scoped Classical

noncomputable section

namespace Pke.Cca.System

variable {D Ω PK R M C : Type}

/-- The scheme that draws an index in `D` with the secret key, adds it to the public key, and runs the scheme with this
index. -/
def draw (E : D → System Ω PK R M C) : System (D × Ω) (D × PK) R M C where
  key p := (p.1, (E p.1).key p.2)
  enc pk := (E pk.1).enc pk.2
  dec p := (E p.1).dec p.2

variable {E : D → System Ω PK R M C} [Finite D] [Nonempty D] [Finite Ω] [Nonempty Ω]

/-- The fraction of incorrect keys grows by at most the fraction of bad indices. -/
theorem draw_correct {δ η : ℝ} (nonneg : 0 ≤ δ) (h : ((unif D).pr fun y => ¬(E y).Correct δ) ≤ η) :
    (draw E).Correct (δ + η) :=
  (pr_unif_prod _).trans_le (((unif D).ex_le_add_pr nonneg (fun _ => Law.pr_le_one _ _) fun _ => not_not.1).trans
    (add_le_add_right h δ))

variable [Finite R] [Nonempty R] [Zero M] [DecidableEq C]

/-- The game is the average of the games of the members, with the index hardwired into the adversary. -/
private theorem accept_draw {σ : Type} (A₁ : (C → F2 × M) → D × PK → (Fin 2 → M) × σ)
    (A₂ : (C → F2 × M) → σ × C → F2) (b : Fin 2) :
    (draw E).accept A₁ A₂ b = (unif D).ex fun y => (E y).accept (fun O pk => A₁ O (y, pk)) A₂ b := by
  rw [accept, ← law_bijective (Equiv.prodAssoc D Ω R).symm.bijective, pr_law, pr_unif_prod]
  rfl

/-- The advantage grows by at most the fraction of bad indices. -/
theorem draw_secure [Bits D] [Bits PK] [Bits M] [Bits C] {s : ℕ} {ε η : ℝ} (nonneg : 0 ≤ ε)
    (h : ((unif D).pr fun y => ¬(E y).Secure s ε) ≤ η) : (draw E).Secure s (ε + η) := by
  intro σ _ A₁ A₂ h₁ h₂
  rw [accept_draw, accept_draw]
  refine (Law.abs_ex_sub_le _ fun _ => le_rfl).trans
    (((unif D).ex_le_add_pr nonneg (fun _ => ?_) fun y good => ?_).trans (add_le_add_right h ε))
  · exact abs_sub_le_of_nonneg_of_le (Law.pr_nonneg _ _) (Law.pr_le_one _ _) (Law.pr_nonneg _ _) (Law.pr_le_one _ _)
  · exact not_not.1 good σ _ _ (h₁.proj .id .id ((IsProj.const y).prodMk .id) .id) h₂

end Pke.Cca.System
