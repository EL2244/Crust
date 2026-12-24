import CipherToDecoding.Definitions
import Shared.Probability.Basic

/-!
# Only the last matrix has to be random

The reductions work for any distribution of the matrices under which the last one is uniform and independent of the
others. They use this in two ways. Section 9 bounds probabilities with everything but the last matrix fixed, and
Lemma 12.1 changes the last matrix by a bijection.
-/

noncomputable section
namespace CipherToDecoding
open Complexity Function

/-- An *ensemble* is a distribution of the matrices that stays the same when the last matrix is drawn afresh. -/
structure Cipher.Ensemble (E : Cipher) where
  matrices : Law E.Matrices
  last_random : E.withRandomLast matrices = matrices

namespace Cipher.Ensemble
variable {E : Cipher}

/-- The ensemble of Definition 7.1, in which all the matrices are random. -/
def uniform : E.Ensemble where
  matrices := unif _
  last_random := Law.ext' fun φ => by
    rw [unif_fun (Fin E.rounds), Law.iid, Law.ex_pi_update _ E.last φ]
    simp only [withRandomLast, Law.ex_bind, ex_law]

/-- The ensemble in which the matrices before the last are drawn from `others`. -/
def ofOthers (others : Law E.Matrices) : E.Ensemble where
  matrices := E.withRandomLast others
  last_random := Law.ext' fun φ => by simp only [withRandomLast, Law.ex_bind, ex_law, update_idem, Law.ex_const]

variable (𝓛 : E.Ensemble) {p : ℝ}

/-- A uniform key, with matrices from the ensemble. -/
def instances : Law E.Instance := (unif _).prod 𝓛.matrices

theorem ex_redraw (φ : E.Matrices → ℝ) :
    𝓛.matrices.ex φ = 𝓛.matrices.ex fun L => (unif _).ex fun A => φ (update L E.last A) := by
  simpa only [withRandomLast, Law.ex_bind, ex_law] using congrArg (Law.ex · φ) 𝓛.last_random.symm

/-- To bound a mean over the instance, fix everything but the last matrix. -/
theorem ex_le_of_last_matrix {φ : E.Instance → ℝ} (h : ∀ K L, ((unif _).ex fun A => φ (K, update L E.last A)) ≤ p) :
    𝓛.instances.ex φ ≤ p := by
  rw [instances, Law.ex_prod]
  exact Law.ex_le_const _ fun K => (𝓛.ex_redraw _).trans_le (Law.ex_le_const _ (h K))

theorem pr_le_of_last_matrix {B : E.Instance → Prop} (h : ∀ K L, ((unif _).pr fun A => B (K, update L E.last A)) ≤ p) :
    𝓛.instances.pr B ≤ p := by
  classical
  rw [Law.pr_eq]
  exact 𝓛.ex_le_of_last_matrix fun K L => (Law.pr_eq _ _).ge.trans (h K L)

/-- The ensemble is invariant under a bijection of the last matrix, even one that depends on the other matrices. -/
theorem map_update_last {Φ : E.Matrices → GL (ZMod E.n) F2 → GL (ZMod E.n) F2}
    (bijective : ∀ L, Bijective (Φ L)) (same : ∀ L A, Φ (update L E.last A) = Φ L) :
    (𝓛.matrices.map fun L => update L E.last (Φ L (L E.last))) = 𝓛.matrices := Law.ext' fun φ => by
  rw [Law.ex_map, 𝓛.ex_redraw, 𝓛.ex_redraw φ]
  simp only [same, update_self, update_idem]
  exact Law.ex_congr _ fun L => ex_unif_comp (law_bijective (bijective L)) fun A => φ (update L E.last A)

end Cipher.Ensemble

end CipherToDecoding
