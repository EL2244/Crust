import Shared.Quantum.Queries.Degree
import QuantumEvenMansour.Independent.Frame
import QuantumEvenMansour.Basic.Paths

/-! # Functions of low degree live on small databases

After `t` queries every amplitude `f` has degree at most `t`: it is a sum of functions that depend on at most `t` answers
each. In the shared library's terms, this is `DegreeIn answer t f`. -/

noncomputable section
namespace QuantumEvenMansour.Independent
open Equiv Finset
open Shared.Quantum (DegreeIn)
variable {ρ X : Type} {t : ℕ}

/-- Fixing one segment does not raise the degree in the other. -/
theorem degreeIn_join {ℓ : ℕ} {f : (Bool × Fin ℓ → Perm X) → ℝ} (h : DegreeIn answer t f) (b : Bool)
    (other : Fin ℓ → Perm X) : DegreeIn answer t fun own => f (join b own other) := by
  refine (h.comp (m := 1) fun x => ⟨{(x.1.2, x.2)}, le_rfl, fun P P' same => ?_⟩).mono (mul_one t).le
  simp only [answer, join]
  split_ifs
  exacts [same _ (mem_singleton_self _), rfl]

variable [Fintype ρ] [DecidableEq ρ] [DecidableEq X]

/-- Fixing the answers at the points `S` amounts to fixing a database with at most as many entries. -/
theorem exists_database (S : Finset (Point ρ X)) (y : Point ρ X → X) :
    ∃ J : Database ρ X, ∑ c, #(J c) ≤ #S ∧ ∀ P : ρ → Perm X, (∀ x ∈ S, answer P x = y x) ↔ ∀ c, Extends (P c) (J c) := by
  refine ⟨fun c => {x ∈ S | x.1 = c}.image fun x => entry x.2 (y x),
    (sum_le_sum fun _ _ => card_image_le).trans (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).ge, fun P => ?_⟩
  have has (x : Point ρ X) (y : X) : answer P x = y ↔ P x.1 (entry x.2 y).1 = (entry x.2 y).2 := by
    obtain ⟨c, _ | _, u⟩ := x
    exacts [Iff.rfl, (P c).symm_apply_eq.trans eq_comm]
  simp only [Extends, forall_mem_image, mem_filter, has]
  exact ⟨fun h c x hx => hx.2 ▸ h x hx.1, fun h x hx => h x.1 ⟨hx, rfl⟩⟩

/-- A function of degree at most `t` lives on the databases with at most `t` entries. -/
theorem IsFrame.coefficient_eq_zero [Fintype X] {e : Table X × Bool → Perm X → ℝ} (frame : IsFrame e) {f : (ρ → Perm X) → ℝ}
    (degree : DegreeIn answer t f) {I : ρ → Table X × Bool} (large : t < ∑ c, #(I c).1) :
    coefficient (fun (I : ρ → Table X × Bool) (P : ρ → Perm X) => ∏ c, e (I c) (P c)) f I = 0 := by
  have combination := degree.mem_span
  clear degree
  unfold coefficient
  induction combination using Submodule.span_induction with
  | zero => simp
  | add f g _ _ hf hg => simp [add_mul, expect_add_distrib, hf, hg]
  | smul a f _ hf => simp [mul_assoc, ← mul_expect, hf]
  | mem f indicator =>
    obtain ⟨S, P₀, few, rfl⟩ := indicator
    obtain ⟨J, size, same⟩ := exists_database S (answer P₀)
    -- The mean is a product over the rounds, and in some round `J` is smaller than `I`.
    obtain ⟨c, -, smaller⟩ := exists_lt_of_sum_lt ((size.trans few).trans_lt large)
    have product := ex_unif_prod fun c (P : Perm X) => (if Extends P (J c) then 1 else 0) * e (I c) P
    simp only [ex_eq_expect, prod_mul_distrib, Fintype.prod_boole, ← same] at product
    rw [prod_eq_zero (mem_univ c) (frame.orthogonal _ _ smaller)] at product
    convert product

end QuantumEvenMansour.Independent
