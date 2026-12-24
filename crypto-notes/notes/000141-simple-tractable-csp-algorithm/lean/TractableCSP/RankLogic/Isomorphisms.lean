import TractableCSP.RankLogic.Definable
import TractableCSP.Algorithm

/-!
# Isomorphic instances

Neither a formula nor the algorithm can tell isomorphic instances apart. The first fact is a check on the definition of the
logic. The second settles the instances with at most one variable, on which nothing can be coded: up to isomorphism, there
are only finitely many of them.
-/

noncomputable section
namespace TractableCSP
open Finset Function RankLogic

variable {V W D : Type} [Fintype V] [Fintype W]

/-- A bijection that respects the relations respects every formula. -/
theorem Formula.holds_iff_of_bijection (e : V ≃ W) {σ : Vocabulary} {X : Type} (φ : Formula σ X) {M : σ.Structure V}
    {N : σ.Structure W} (isomorphic : ∀ n (R : σ.Relations n) x, N.RelMap R (e ∘ x) ↔ M.RelMap R x) (a : X → V) :
    φ.Holds N (e ∘ a) ↔ φ.Holds M a := by
  induction φ with
  | rel R x => exact isomorphic _ R (a ∘ x)
  | eq x y => exact e.injective.eq_iff
  | not φ ih => exact not_congr (ih isomorphic a)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ isomorphic a) (ihψ isomorphic a)
  | ex φ ih =>
    refine e.surjective.exists.trans (exists_congr fun v => ?_)
    rw [← ih isomorphic]
    exact iff_of_eq (congrArg (φ.Holds N) (funext fun x => by cases x <;> rfl))
  | ifp n φ x ih =>
    refine exists_congr fun stage => ?_
    rw [comp_assoc]
    generalize a ∘ x = y
    induction stage generalizing y with
    | zero => rfl
    | succ stage earlier =>
      rw [iterate_succ_apply', iterate_succ_apply']
      refine or_congr (earlier y) ?_
      rw [Set.mem_ofPred_eq, ← Sum.comp_elim]
      exact ih (fun | _, .inr .new => earlier | _, .inl R => isomorphic _ R) _
  | sameRank p prime m n φ ψ ihφ ihψ =>
    have onto (j : ℕ) : Surjective fun x : Fin j → V => e ∘ x := e.surjective.comp_left
    refine (Eq.congr (rankMod_repeat prime (onto m) (onto n) fun _ _ => ?_)
      (rankMod_repeat prime (onto m) (onto n) fun _ _ => ?_)).symm
    · simp only [← Sum.comp_elim, ihφ isomorphic]
    · simp only [← Sum.comp_elim, ihψ isomorphic]

open FirstOrder in
/-- **The logic sees no order on the elements:** a formula has the same truth value in isomorphic structures. -/
theorem Formula.holds_iff_of_isomorphic {σ : Vocabulary} {X : Type} (φ : Formula σ X) [M : σ.Structure V]
    [N : σ.Structure W] (e : V ≃[σ] W) (a : X → V) : φ.Holds N (e ∘ a) ↔ φ.Holds M a :=
  φ.holds_iff_of_bijection e.toEquiv (fun _ => e.map_rel) a

variable [DecidableEq V] [DecidableEq W] [Fintype D] {Γ : ConstraintLanguage D} {k d : ℕ}

namespace RankLogic

/-- The algorithm does not depend on the names of the variables. -/
theorem accepts_of_isomorphic (e : V ≃ W) {I : Instance Γ V} {J : Instance Γ W}
    (isomorphic : ∀ i x, ⟨i, x⟩ ∈ J → ⟨i, e.symm ∘ x⟩ ∈ I) (accepts : Accepts k d I) : Accepts k d J := by
  obtain ⟨Z, solutions, ⟨z, mem⟩, passes⟩ := accepts_iff_exists_family.1 accepts
  have size (y : Partial W D) : #(vars (y ∘ e)) = #(vars y) := card_equiv e (by simp [vars])
  refine accepts_iff_exists_family.2 ⟨{y | y ∘ e ∈ Z}, fun y mem => ?_, ⟨z ∘ e.symm, by simpa [comp_def] using mem⟩, ?_⟩
  · exact ⟨size y ▸ (solutions mem).1, fun c hc t assigns =>
      (solutions mem).2 _ (isomorphic c.1 c.2 hc) t (by simpa using assigns)⟩
  intro z mem p prime small
  obtain ⟨μ, solves⟩ := passes _ mem p prime small
  refine ⟨fun y => μ (y ∘ e), fun y v few free => ?_, fun y few out => solves.support _ (size y ▸ few) out,
    solves.fixes.1, fun y same other => solves.fixes.2 _ ?_ (e.surjective.injective_comp_right.ne other)⟩
  · simpa only [assign, update_comp_equiv] using solves.marginal (y ∘ e) (e.symm v) (size y ▸ few) (by simpa using free)
  · ext v
    simpa [vars] using Finset.ext_iff.1 same (e v)

/-- A structure with at most one element is determined by whether it has one, and by which relations are nonempty. -/
def shape {V : Type} (M : Γ.vocabulary.Structure V) : Option (Fin Γ.size) → Prop
  | none => ∃ _ : V, True
  | some i => ∃ x, M.RelMap (.mk i) x

/-- On the instances with at most one variable, the answer of the algorithm is definable. -/
theorem definable_one_variable (Γ : ConstraintLanguage D) (k d : ℕ) : ∃ Q : Query Γ.vocabulary Empty, Definable Q ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Subsingleton V] (I : Instance Γ V) a,
      Q V (structureOf I) a ↔ Accepts k d I := by
  let accepted (s : Option (Fin Γ.size) → Prop) := ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Subsingleton W)
    (J : Instance Γ W), shape (structureOf J) = s ∧ Accepts k d J
  have tests (R : Option (Fin Γ.size)) : Definable (σ := Γ.vocabulary) (X := Empty) fun _ _ _ M _ => shape M R := by
    cases R <;> simp only [shape] <;> first_order [Definable.rel ..]
  refine ⟨_, Definable.cases tests fun s => .const (accepted s), fun V _ _ _ I _ =>
    ⟨fun ⟨W, _, _, _, J, same, accepts⟩ => ?_, fun accepts => ⟨V, _, _, ‹_›, I, rfl, accepts⟩⟩⟩
  let e : W ≃ V := equivOfSubsingletonOfSubsingleton (fun u => ((congrFun same none).mp ⟨u, trivial⟩).choose)
    fun v => ((congrFun same none).mpr ⟨v, trivial⟩).choose
  refine accepts_of_isomorphic e (fun i x mem => ?_) accepts
  obtain ⟨x', mem'⟩ := (congrFun same (some i)).mpr ⟨x, mem⟩
  exact Subsingleton.elim x' (e.symm ∘ x) ▸ mem'

end RankLogic
end TractableCSP
