import Shared.Probability.Basic
import Shared.Probability.Product
/-!
# Two symmetries of independent samples

Any of the samples may be drawn again, and any of them may be regarded as the last.
-/
namespace Superquadratic
open Finset
variable {K Ω : Type} {n : ℕ}

theorem insert_image_removeNth [DecidableEq Ω] (ω : Fin (n + 1) → Ω) (i : Fin (n + 1)) :
    insert (ω i) (univ.image (i.removeNth ω)) = univ.image ω := by
  rw [Fin.univ_succAbove n i, cons_eq_insert, image_insert, map_eq_image, image_image]
  rfl

variable [Finite Ω] [Nonempty Ω]

/-- A uniform tuple stays uniform if its members outside S are drawn again. -/
theorem ex_piecewise [DecidableEq K] [Finite K] (S : Finset K) (φ : (K → Ω) → ℝ) :
    ((unif (K → Ω)).ex fun a => (unif (K → Ω)).ex fun x => φ (S.piecewise a x)) = (unif (K → Ω)).ex φ := by
  have := congrArg (Law.ex · φ) (Law.pi_resample (fun _ : K => unif Ω) (· ∈ S))
  rw [Law.ex_comm, unif_fun]
  exact this

open Classical in
/-- The last of n + 1 independent samples is as good as a random one of them. -/
theorem pr_last_sample (P : (Fin n → Ω) → Ω → Prop) :
    ((unif (Fin n → Ω)).ex fun old => (unif Ω).pr (P old)) =
      ((unif (Fin (n + 1) → Ω)).ex fun ω => #{i | P (Fin.removeNth i ω) (ω i)}) / (n + 1) := by
  have each (i : Fin (n + 1)) : ((unif (Fin (n + 1) → Ω)).pr fun ω => P (Fin.removeNth i ω) (ω i)) =
      (unif (Fin n → Ω)).ex fun old => (unif Ω).pr (P old) := by
    rw [← pr_unif_prod fun p : (Fin n → Ω) × Ω => P p.1 p.2]
    exact pr_unif_equiv ((Fin.insertNthEquiv (fun _ => Ω) i).symm.trans (Equiv.prodComm _ _)) fun p => P p.1 p.2
  rw [Law.ex_card_filter, eq_div_iff (by positivity)]
  simp [each, mul_comm]

end Superquadratic
