import ManyRounds.Hint.Loop.Nesting
import ThreeXors.ThreeObjects.InvertingToDistinguishing.RandomLocalFunctions

/-! # A delivery is an instance of the hint problem

The parameter is the sender's message, the hidden bits are the secret, and the receiver's rule computes the labels. In a
true instance the false strings are independent of the message. In ours they are not, but a solver can't tell. -/

noncomputable section
namespace ManyRounds.Loop
open Pke Finset Function Classical

variable {Ω I J : Type} [Finite Ω] [Nonempty Ω] [Fintype I] [Finite J] {T Z : ℕ} {ε δ : ℝ}

/-- A planted distribution is hard, or it has a solver. -/
theorem lock_or_solver {M : Type} [Bits M] [Finite M] (ρ : Ω → M) (secret : Ω → I → F2) {φ : M × (I → F2) → I → J → F2}
    (short : len M ≤ T) (size : HasCirc φ T) (Z : ℕ) :
    AnyPredicate.Lock (Fintype.card I) J T Z ∨ ∃ A : M × (I → F2 → J → F2) → I → F2, HasCirc A Z ∧
      3 / 4 < (unif (Ω × (I → F2 → J → F2))).pr fun p =>
        A (ρ p.1, plant₂ (φ (ρ p.1, secret p.1)) (secret p.1) p.2) = secret p.1 := by
  refine or_iff_not_imp_right.2 fun none => ?_
  obtain ⟨e⟩ : Nonempty (I ≃ Fin (Fintype.card I)) := ⟨Fintype.equivFin I⟩
  refine ⟨Ω, M, inferInstance, inferInstance, inferInstance, inferInstance, ρ, fun ω i => secret ω (e.symm i),
    fun p i => φ (p.1, fun i => p.2 (e i)) (e.symm i), short, ?_, fun A small => ?_⟩
  · exact IsProj.comp_circ (g := fun (y : I → J → F2) i => y (e.symm i)) (by fun_prop) (size.comp_proj (by fun_prop))
  refine le_trans ?_ (not_lt.1 fun h => none ⟨fun p i => A (p.1, fun i => p.2 (e.symm i)) (e i),
    IsProj.comp_circ (g := fun (v : V _) i => v (e i)) (by fun_prop) (small.comp_proj (by fun_prop)), h⟩)
  rw [pr_unif_prod, pr_unif_prod]
  refine Law.ex_mono _ fun ω => ?_
  rw [← law_restrict (Ω := F2 → J → F2) e.symm.injective, pr_law]
  refine Law.pr_mono _ fun Y h => funext fun i => ?_
  simp only [Equiv.symm_apply_apply] at h
  exact (congrFun h (e i)).trans (congrArg _ (e.symm_apply_apply i))

/-- Either the instances of a delivery are hard, or the secret can be found from the sender's data. -/
theorem Delivery.lock_or_finder {good : Ω → Prop} {data secret : Ω → I → F2}
    (X : Delivery (J → F2) good data secret T (Fintype.card I + Z) δ) (rare : (unif Ω).pr (fun ω => ¬good ω) ≤ ε) :
    AnyPredicate.Lock (Fintype.card I) J T Z ∨
      ∃ A : (I → F2) → I → F2, HasCirc A (Z + T) ∧ 3 / 4 - ε - δ ≤ (unif Ω).pr fun ω => A (data ω) = secret ω := by
  -- In the true instance the sender is given only the labels, each of them twice.
  refine (lock_or_solver (fun p : Ω × X.Coins × (I → J → F2) => X.send (data p.1, fun i _ => p.2.2 i, p.2.1))
    (fun p => secret p.1) X.short.2 X.receive_size Z).imp_right fun ⟨A, small, solves⟩ => ?_
  -- The chance that the solver succeeds on the strings Y, if the sender is given the strings Y'.
  let success (Y : I → F2 → J → F2) (Y' : (I → F2) → I → F2 → J → F2) : ℝ :=
    (unif Ω).ex fun ω => (unif X.Coins).pr fun ξ => A (X.send (data ω, Y' (secret ω), ξ), Y) = secret ω
  have planted : 3 / 4 ≤ ((unif _).ex fun Y => success Y fun v i _ => Y i (v i)) + ε := by
    rw [pr_unif_prod, ex_unif_pair] at solves
    rw [Law.ex_comm]
    refine solves.le.trans (ex_le_of_good _ rare (fun _ => Law.ex_le_const _ fun _ => Law.pr_le_one _ _)
      (fun _ => Law.const_le_ex _ fun _ => Law.pr_nonneg _ _) fun ω isGood => le_of_eq ?_)
    rw [ex_unif_pair]
    refine Eq.trans (congrArg _ (funext fun ξ => ?_)) (Law.ex_comm (unif X.Coins) (unif (I → F2 → J → F2)) _)
    show _ = (unif (I → F2 → J → F2)).pr fun Y => A (X.send (data ω, fun i _ => Y i (secret ω i), ξ), Y) = secret ω
    have active (L : I → J → F2) (Y) (i : I) : plant₂ L (secret ω) Y i (secret ω i) = L i := ite_eq_left rfl
    conv => rhs; rw [← law_plant₂ (secret ω), pr_law, pr_prod_swap]
    simp only [X.correct ω isGood, active]
  have unnoticed (Y) : success Y (fun v i _ => Y i (v i)) ≤ success Y (fun _ => Y) + δ := by
    have := X.hides (fun v i _ => Y i (v i)) (fun _ => Y) (fun _ _ => rfl) (fun v m => bitOf (A (m, Y) = v)) fun v =>
      (((hasCirc_eq_const v).comp (small.comp_proj (IsProj.id.prodMk (.const Y)))).mono (by simp)).congr fun m => by
        unfold bitOf; congr
    simpa only [bitOf_eq_one] using this
  -- Fix the best strings and the best coins.
  obtain ⟨Y, bestY⟩ := exists_ex_le (unif _) fun Y => success Y fun v i _ => Y i (v i)
  obtain ⟨ξ, bestCoins⟩ := exists_ex_le (unif X.Coins) fun ξ =>
    (unif Ω).pr fun ω => A (X.send (data ω, Y, ξ), Y) = secret ω
  have swap : success Y (fun _ => Y) =
      (unif X.Coins).ex fun ξ => (unif Ω).pr fun ω => A (X.send (data ω, Y, ξ), Y) = secret ω := Law.ex_comm _ _ _
  exact ⟨fun x => A (X.send (x, Y, ξ), Y), (small.comp_proj (IsProj.id.prodMk (.const Y))).comp
    (X.send_size.comp_proj (IsProj.id.prodMk (.const (Y, ξ)))), by linarith [unnoticed Y]⟩

end ManyRounds.Loop
