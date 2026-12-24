import DeterminantPCP.Verifier.Tests
import Shared.Probability.Part

/-! # Every query is a uniform place (Theorem 8.2(a)) -/

noncomputable section

namespace DeterminantPCP.Verifier

open QuadraticConstraint

variable {F V ρ : Type} [Field F]

/-- Each of the eleven points of a random constraint is uniform. -/
def UniformQueries {X : Type} [Finite X] [Nonempty X] (test : Law (QuadraticConstraint F X)) : Prop :=
  ∀ i, test.map (·.point i) = unif X

theorem uniformQueries_three {Ω X : Type} [Finite Ω] [Nonempty Ω] [Finite X] [Nonempty X] {x y z : Ω → X}
    (P Q R : Ω → Quadratic F) (hx : law x = unif X) (hy : law y = unif X) (hz : law z = unif X) :
    UniformQueries (law fun ω => three (x ω) (P ω) (y ω) (Q ω) (z ω) (R ω)) := fun i => by
  simp only [law_map, three]
  split_ifs <;> assumption

variable [Finite F] [AddCommGroup V] [Finite V] [Fintype ρ]

/-- A block of a uniform place is uniform. -/
theorem law_block (b : Fin 3) : (law fun x : Place F V ρ => x.1 b) = unif V := (isPart_update b).fst.law_get

/-- One can draw a uniform place by drawing its first block first. -/
theorem ex_withFirst (φ : Place F V ρ → ℝ) :
    ((unif V).ex fun m => (unif (Place F V ρ)).ex fun x => φ (withFirst x m)) = (unif (Place F V ρ)).ex φ := by
  have part : IsPart (fun x : Place F V ρ => x.1 0) withFirst := (isPart_update 0).fst
  rw [Law.ex_comm]
  exact (congrArg (·.ex φ) (part.law_eq fun x => x)).symm

/-- The second query of a consistency test is uniform. -/
theorem law_withFirst (b : Fin 3) :
    (law fun p : Place F V ρ × Place F V ρ => withFirst p.2 (p.1.1 b)) = unif (Place F V ρ) := Law.ext' fun φ => by
  rw [ex_law, ex_unif_pair, ← ex_withFirst φ]
  exact ex_unif_comp (law_block b) fun m => (unif (Place F V ρ)).ex fun x => φ (withFirst x m)

/-- A place `(M, v)` is uniform if `M` is uniform and `v` is uniform given `M`. -/
theorem law_place {Ω : Type} [Finite Ω] [Nonempty Ω] (v : (Fin 3 → V) → Ω → ρ → F) (hv : ∀ M, law (v M) = unif _) :
    (law fun p : (Fin 3 → V) × Ω => (p.1, v p.1 p.2)) = unif (Place F V ρ) := law_pair_unif law_id hv

variable [Module F V]

theorem uniformQueries_degree (H : Law V) (b : Fin 4) : UniformQueries (degree H b : Test F V ρ) := fun i => by
  refine Law.ext' fun φ => ?_
  rw [degree, Law.ex_map, Law.ex_map, Law.ex_prod]
  refine (Law.ex_congr _ fun (h, t) => ?_).trans (Law.ex_const _ _)
  induction i using Fin.cases with
  | zero => rfl
  | succ i => exact ex_unif_comp (law_add_right (t i • h)) φ

theorem uniformQueries_tests (I : Identity F V ρ) (H : Law V) : ∀ τ, UniformQueries (tests I H τ) := by
  refine forall_tests UniformQueries (fun b => ?consistency) ?additivity ?homogeneity (uniformQueries_degree H) ?vanishing
  case consistency =>
    exact uniformQueries_three _ _ _ ((law_fst _).trans law_id) (law_withFirst b) (law_withFirst b)
  case additivity =>
    exact uniformQueries_three _ _ _ (law_place (fun _ p => Prod.fst p) fun _ => (law_fst _).trans law_id)
      (law_place (fun _ p => Prod.snd p) fun _ => (law_snd _).trans law_id)
      (law_place (fun _ (p : (ρ → F) × (ρ → F)) => p.1 + p.2) fun _ => law_prod_const law_add_left)
  case homogeneity =>
    have second := law_place (V := V) (fun _ (p : Fˣ × (ρ → F)) => p.2) fun _ => (law_snd _).trans law_id
    exact uniformQueries_three _ _ _ (law_place (fun _ (p : Fˣ × (ρ → F)) => p.1.val • p.2) fun _ =>
      law_prod_const fun a => law_bijective (MulAction.bijective a)) second second
  case vanishing =>
    exact uniformQueries_three _ _ _ law_id (law_place (fun M v => v + I.Z M) fun _ => law_add_right _) law_id

/-- **Every query of the verifier is uniform.** -/
theorem uniformQueries (I : Identity F V ρ) (H : Law V) : UniformQueries (verifier I H) := fun i => by
  simp only [verifier, Law.bind_map, uniformQueries_tests I H _ i, Law.bind_const]

end DeterminantPCP.Verifier
