import BlockCiphers.Standard.Translation.Foundations
import BlockCiphers.Standard.Translation.Learning
import LearningDnf.Definitions
import LearningDnf.Learning.Classes
import LearningDnf.Learning.Learners
import Shared.Complexity.Circuit.Bool

/-! # From the working model to the definition of learning

The statements have Boolean variables and arbitrary distributions. The proofs have bits in `F2`, and they draw points with
uniform coins. A learner in the second sense is one in the first. -/

noncomputable section
namespace LearningDnf
open Complexity BlockCiphers.Standard

variable {N K s : ℕ}

/-! ## Classes of functions -/

/-- The same function, with 0 for false and 1 for true. -/
def overF2 (f : Point N → Bool) (x : Fin N → F2) : F2 := F2.ofBool (f fun i => F2.toBool (x i))

/-- The same terms, with 0 for false and 1 for true. -/
def termsOverF2 (F : DNF (Fin N)) : List (Term N) := F.map fun T => T.map fun l => (l.1, F2.ofBool l.2)

theorem toBool_eq_iff {c : F2} {b : Bool} : F2.toBool c = b ↔ c = F2.ofBool b := by decide +revert

theorem isOr_overF2 (F : DNF (Fin N)) : IsOr (termsOverF2 F) (overF2 F.eval) := fun x => by
  simp only [overF2, F2.ofBool_eq_one, DNF.eval, List.any_eq_true, List.all_eq_true, beq_iff_eq, toBool_eq_iff, termsOverF2,
    List.mem_map, exists_exists_and_eq_and]
  simp only [Holds, List.forall_mem_map]

theorem width_termsOverF2 {F : DNF (Fin N)} (narrow : F.WidthAtMost K) : ∀ T ∈ termsOverF2 F, T.length ≤ K :=
  List.forall_mem_map.2 fun T mem => (List.length_map _).trans_le (narrow T mem)

variable {f : Point N → Bool}

theorem isDnf_overF2 (h : f ∈ dnfs N) : IsDnf N (overF2 f) := by
  obtain ⟨F, few, rfl⟩ := h
  exact ⟨_, (List.length_map _).trans_le few, isOr_overF2 F⟩

theorem isNarrowDnf_overF2 (h : f ∈ narrowDnfs N) : IsNarrowDnf (4 * Nat.log 2 N) N (overF2 f) := by
  obtain ⟨F, few, narrow, rfl⟩ := h
  exact ⟨_, (List.length_map _).trans_le few, width_termsOverF2 narrow, isOr_overF2 F⟩

theorem isJunta_overF2 [NeZero N] (h : f ∈ juntas K N) : IsJunta K N (overF2 f) := by
  obtain ⟨S, few, depends⟩ := h
  obtain ⟨place⟩ : Nonempty (S ↪ Fin K) := Function.Embedding.nonempty_of_card_le (by simpa using few)
  refine ⟨fun z => overF2 f fun i => if mem : i ∈ S then z (place ⟨i, mem⟩) else 0, Function.extend place Subtype.val 0,
    fun x => congrArg F2.ofBool (depends fun i (mem : i ∈ S) => ?_)⟩
  simp [mem, place.injective.extend_apply]

/-! ## Learners -/

/-- The same predictor, on Boolean points and labels. -/
def Predictor.onBool (P : Predictor N (Fin s)) (p : (Fin s → Point N × Bool) × Point N) : Bool :=
  F2.toBool (P (fun r => (fun i => F2.ofBool ((p.1 r).1 i), F2.ofBool (p.1 r).2), fun i => F2.ofBool (p.2 i)))

theorem Predictor.hasCirc_onBool {P : Predictor N (Fin s)} (small : Pke.HasCirc P s) : HasCirc P.onBool s :=
  ((hasCirc_iff.1 small).comp_proj (by fun_prop)).toBool

/-- The two definitions of the error agree. -/
theorem Learner.error_eq (A : Learner N (Fin s) s) (f : Point N → Bool) (Ξ : Coins) (point : Ξ → Fin N → F2) :
    A.error ⟨overF2 f, Ξ, point⟩ =
      (unif A.Ω).ex fun ω => predictionError (A.predict ω).onBool f (law fun ξ i => F2.toBool (point ξ i)) := by
  simp only [Learner.error, Target.error, Target.sample, overF2, ex_unif_eq, pr_unif_eq_pr, predictionError_law,
    ← unif_prod_unif, Law.pr_prod, Predictor.onBool, F2.ofBool_toBool, ne_eq, toBool_eq_iff]

variable {C : Set (Point N → Bool)} (A : Learner N (Fin s) s)

theorem Learner.learns_uniform (h : ∀ f ∈ C, A.error (.uniform (overF2 f)) ≤ 1 / N) : Learnable C (uniformOnly N) s := by
  refine CanLearn.of_coins (fun ω => (A.predict ω).onBool) (fun ω => Predictor.hasCirc_onBool (A.circuit ω)) ?_
  rintro f _ ⟨mem, rfl⟩
  have uniform : (law fun (x : Fin N → F2) i => F2.toBool (x i)) = unif (Point N) :=
    law_bijective (Function.Bijective.comp_left (g := F2.toBool) (by decide))
  exact uniform ▸ (A.error_eq f (.of (Fin N → F2)) fun x => x).ge.trans (h f mem)

theorem Learner.learns_all (h : ∀ f ∈ C, ∀ Ξ point, A.error ⟨overF2 f, Ξ, point⟩ ≤ 1 / N) :
    Learnable C (allDistributions N) s := by
  refine (CanLearn.of_rational (C := (· ∈ C)) ?_).mono (fun _ _ => And.left) le_rfl le_rfl
  refine CanLearn.of_coins (fun ω => (A.predict ω).onBool) (fun ω => Predictor.hasCirc_onBool (A.circuit ω)) ?_
  rintro f _ ⟨mem, m, x, rfl⟩
  have small := (A.error_eq f (.of (Fin (m + 1))) fun ξ i => F2.ofBool (x ξ i)).ge.trans (h f mem _ _)
  simp only [F2.toBool_ofBool] at small
  exact small

end LearningDnf
