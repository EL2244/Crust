import MinRankToLPN.Conventions.Cosets
import Shared.LinearAlgebra.Subspaces

/-!
# Flooding the errors that lie in a small subspace

Most errors lie in a hidden subspace of small dimension. To absorb them into the subspace of correct equations, we must add uniform
elements of that subspace. The instance supplies them itself: choose a few *helper* positions at random, and add random combinations
of their equations to all the others. The errors of the helpers span those of most other positions.
-/

noncomputable section
namespace MinRankToLPN.Ending
open PlainMinRank Conditioning Submodule Module

variable {K R : Type} [Field K] [AddCommGroup R] [Module K R] {D q t : ℕ}

variable (K) in
/-- The span of all the equations at the helper positions. -/
def helperSpan (h : Fin t → Fin D) (x : Fin D → Fin q → R) : Submodule K R :=
  span K (Set.range fun p : Fin t × Fin q => x (h p.1) p.2)

theorem helperSpan_le {h : Fin t → Fin D} {x : Fin D → Fin q → R} {U : Submodule K R} :
    helperSpan K h x ≤ U ↔ ∀ i c, x (h i) c ∈ U := by
  simp [helperSpan, span_le, Set.range_subset_iff]

theorem helperSpan_cons (ω : Fin D) (h : Fin t → Fin D) (x : Fin D → Fin q → R) :
    helperSpan K (Fin.cons ω h : Fin (t + 1) → Fin D) x = span K (Set.range (x ω)) ⊔ helperSpan K h x :=
  eq_of_forall_ge_iff fun U => by simp [helperSpan_le, Fin.forall_fin_succ, span_le, Set.range_subset_iff]

theorem finrank_helperSpan (h : Fin t → Fin D) (x : Fin D → Fin q → R) : finrank K (helperSpan K h x) ≤ t * q :=
  (finrank_range_le_card _).trans (by simp)

variable [Finite R]

/-- The fraction of the positions whose errors lie in `Λ` but not in `U`. -/
def missed [NeZero D] (x : Fin D → Fin q → R) (Λ U : Submodule K R) : ℝ :=
  (unif (Fin D)).pr fun ω => span K (Set.range (x ω)) ≤ Λ ∧ ¬span K (Set.range (x ω)) ≤ U

/-- **A few random helpers miss few positions.** A helper that is itself a missed position raises the dimension of `U ⊓ Λ`, and this
cannot happen often. -/
theorem few_missed [NeZero D] (x : Fin D → Fin q → R) (Λ U : Submodule K R) (t : ℕ) :
    t * ((unif (Fin t → Fin D)).ex fun h => missed x Λ (U ⊔ helperSpan K h x)) + finrank K ↥(U ⊓ Λ) ≤ finrank K Λ := by
  classical
  induction t generalizing U with
  | zero => simpa using Submodule.finrank_mono (inf_le_right : U ⊓ Λ ≤ Λ)
  | succ t ih =>
    have later := (unif (Fin D)).ex_le_const fun ω => ih (U ⊔ span K (Set.range (x ω)))
    have falls : ((unif (Fin (t + 1) → Fin D)).ex fun h => missed x Λ (U ⊔ helperSpan K h x)) ≤ missed x Λ U :=
      Law.ex_le_const _ fun h => Law.pr_mono _ fun ω m => ⟨m.1, fun le => m.2 (le.trans le_sup_left)⟩
    have grows : missed x Λ U ≤
        (unif (Fin D)).ex fun ω => (finrank K ↥((U ⊔ span K (Set.range (x ω))) ⊓ Λ) : ℝ) - finrank K ↥(U ⊓ Λ) := by
      have le (ω : Fin D) : U ⊓ Λ ≤ (U ⊔ span K (Set.range (x ω))) ⊓ Λ := inf_le_inf_right _ le_sup_left
      refine Law.pr_le_ex _ (fun ω => sub_nonneg.2 (Nat.cast_le.2 (Submodule.finrank_mono (le ω)))) fun ω m => ?_
      have := Submodule.finrank_lt_finrank_of_lt ((le ω).lt_of_ne fun e =>
        m.2 ((le_inf le_sup_right m.1).trans (e.ge.trans inf_le_left)))
      exact le_sub_iff_add_le'.2 (by exact_mod_cast this)
    have first := congrArg (·.ex id) (law_finCons fun h : Fin (t + 1) → Fin D => missed x Λ (U ⊔ helperSpan K h x))
    simp only [Law.ex_bind, ex_law, id, helperSpan_cons, ← sup_assoc] at first
    rw [Law.ex_add, Law.ex_const_mul, ← first] at later
    rw [Law.ex_sub, Law.ex_const] at grows
    push_cast
    linarith

/-- Each position has a block of independent equations. Those at `ω` have the errors `x ω` modulo the subspace `U ω`. -/
def blocks (U : Fin D → Submodule K R) (x : Fin D → Fin q → R) : Law (Fin D → Fin q → R) :=
  Law.pi fun ω => Law.pi fun c => coset (U ω) (x ω c)

theorem blocks_top (x : Fin D → Fin q → R) : blocks (fun _ => (⊤ : Submodule K R)) x = unif _ := by
  simp only [blocks, coset_top, ← unif_pi]

theorem blocks_bind (U U' : Fin D → Submodule K R) (x : Fin D → Fin q → R) :
    (blocks U x).bind (blocks U') = blocks (fun ω => U ω ⊔ U' ω) x := by
  simp only [blocks, ← coset_bind, Law.pi_bind]
  rfl

variable (K) in
/-- Add random combinations of the helpers to the other equations, and then replace the helpers by uniform equations. -/
def flood (h : Fin t → Fin D) (v : Fin D → Fin q → R) : Law (Fin D → Fin q → R) :=
  blocks (fun ω => if ∃ i, h i = ω then ⊤ else helperSpan K h v) v

/-- A sample that is put together from two independent samples can be drawn in two steps. -/
theorem bind_of_resample {α β : Type} {μ : Law α} {join : α → α → α} {κ : α → Law β} {κ' : α → α → Law β}
    (same : (μ.bind fun v => μ.map (join v)) = μ) (h : ∀ v y, κ (join v y) = κ' y v) :
    μ.bind κ = μ.bind fun y => μ.bind (κ' y) := by
  obtain rfl : (fun y v => κ (join v y)) = κ' := funext fun y => funext fun v => h v y
  exact (congrArg (·.bind κ) same.symm).trans (Law.bind_comm μ μ fun v y => κ (join v y))

/-- Flooding enlarges the subspace of correct equations by the errors of the helpers. -/
theorem blocks_flood (U : Submodule K R) (x : Fin D → Fin q → R) (h : Fin t → Fin D) :
    (blocks (fun _ => U) x).bind (flood K h) = blocks (fun ω => if ∃ i, h i = ω then ⊤ else U ⊔ helperSpan K h x) x := by
  -- Draw the helpers, as `y`, before the other equations.
  have separate (v y : Fin D → Fin q → R) : (flood K h fun ω => if ∃ i, h i = ω then y ω else v ω) =
      blocks (fun ω => if ∃ i, h i = ω then ⊤ else helperSpan K h y) v := by
    have : (helperSpan K h fun ω => if ∃ i, h i = ω then y ω else v ω) = helperSpan K h y := by simp [helperSpan]
    rw [flood, this]
    refine congrArg Law.pi (funext fun ω => ?_)
    by_cases helper : ∃ i, h i = ω <;> simp only [helper, ite_true, ite_false, coset_top]
  have twice : ((blocks (fun _ => U) x).bind fun v => (blocks (fun _ => U) x).map fun y ω =>
    if ∃ i, h i = ω then y ω else v ω) = blocks (fun _ => U) x := Law.pi_resample _ _
  rw [bind_of_resample twice separate]
  refine (Law.bind_congr_support _ fun y hy => ?_).trans (Law.bind_const _ _)
  have near (ω c) : y ω c - x ω c ∈ U := sub_mem_of_mem_coset (Law.mem_support_pi.1 (Law.mem_support_pi.1 hy ω) c)
  have same : U ⊔ helperSpan K h y = U ⊔ helperSpan K h x := eq_of_forall_ge_iff fun S => by
    simp only [sup_le_iff, helperSpan_le]
    exact and_congr_right fun le => forall₂_congr fun i c => by rw [← S.add_mem_iff_right (y := x _ _) (le (near (h i) c)), sub_add_cancel]
  simp only [blocks_bind, apply_ite (U ⊔ ·), sup_top_eq, same]

theorem flood_isReduction [Finite K] (h : Fin t → Fin D) : IsReduction (flood K h : (Fin D → Fin q → R) → _) where
  affine := by
    have entry (ω c) : Affine fun v : Fin D → Fin q → R => v ω c := by affine
    refine .pi fun ω => .pi fun c => ?_
    by_cases helper : ∃ i, h i = ω <;> simp only [helper, ite_true, ite_false]
    exacts [.coset _ (entry ω c), .coset_span (fun _ => entry _ _) (entry ω c)]
  uniform := by simpa only [top_sup_eq, ite_self, blocks_top] using blocks_flood (⊤ : Submodule K R) (0 : Fin D → Fin q → R) h

end MinRankToLPN.Ending
