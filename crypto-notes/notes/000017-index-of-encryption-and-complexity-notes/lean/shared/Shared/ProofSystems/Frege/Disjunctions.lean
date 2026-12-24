import Shared.ProofSystems.Frege.DerivedRules
import Shared.ProofSystems.Frege.Shoenfield
/-!
# Rearranging a disjunction

Permuting, regrouping, contracting and weakening a disjunction take quadratically many lines and a constant amount of depth,
in any complete system (`System.Complete.rearrange`). Each disjunct of the old line implies the new line, so the old line does.
-/
namespace ProofSystems.Frege
open Formula Shoenfield

local infixr:65 " ⋎ " => Formula.or
local prefix:max "∼" => Formula.not

/-- Sound rules that make it convenient to work with disjunctions. Every complete system imitates them. -/
def disjunctionRules : System :=
  [rule [] (∼p ⋎ p), rule [] (∼(const false) ⋎ p), rule [∼p ⋎ q] (∼p ⋎ q ⋎ r), rule [∼p ⋎ r] (∼p ⋎ q ⋎ r),
    rule [∼p ⋎ r, ∼q ⋎ r] (∼(p ⋎ q) ⋎ r), rule [p, ∼p ⋎ q] q, rule [p ⋎ q, ∼p ⋎ q] q]

variable {V : Type} {basis : List Connective} {s d : Nat} {Γ : List (Formula V)} {A B : Formula V}

namespace disjunctionRules

theorem over (hnot : .not ∈ basis) (hor : .or ∈ basis) (h0 : .const false ∈ basis) :
    ∀ R ∈ disjunctionRules, ∀ A ∈ R.conclusion :: R.premises, A.Over basis := by
  simp [disjunctionRules, rule, Over, hnot, hor, h0]

/-- Rule number `i`, with `A`, `B` and `C` for its variables. -/
theorem use {P : Formula V → Prop} (i : Fin 7) (A B C : Formula V)
    (h : P ((disjunctionRules.get i).conclusion.subst ([A, B].getD · C))) :
    disjunctionRules.Derives P ((disjunctionRules.get i).premises.map (.subst ([A, B].getD · C)))
      ((disjunctionRules.get i).conclusion.subst ([A, B].getD · C)) 1 :=
  .rule _ _ (List.get_mem ..) h

variable (hnot : .not ∈ basis) (hor : .or ∈ basis)
include hnot hor

theorem within_implies (hA : A.Within basis s d) (hB : B.Within basis s d) : (∼A ⋎ B).Within basis (2 * s + 2) (d + 1) :=
  ((hA.not hnot).or hor hB).mono (by omega) (Nat.le_refl _)

/-- A disjunct implies the disjunction. -/
theorem disjunct_implies (hA : A.Within basis s d) (hB : B.Within basis s d) (h : A ∈ B.disjuncts) :
    disjunctionRules.Derives (Within basis (2 * s + 2) (d + 1)) Γ (∼A ⋎ B) B.size := by
  induction B with
  | or B C ihB ihC =>
    have fits := within_implies hnot hor hA hB
    obtain h | h := List.mem_append.1 h
    · exact ((ihB hB.of_or.1 h).trans (use 2 A B C fits)).le (by simp only [size]; omega)
    · exact ((ihC hB.of_or.2 h).trans (use 3 A B C fits)).le (by simp only [size]; omega)
  | _ =>
    rw [← List.mem_singleton.1 h]
    exact ((use 0 A A A (within_implies hnot hor hA hA)).weaken (List.nil_subset _)).le A.size_pos

/-- If every disjunct of `A` other than 0 is a disjunct of `B`, then `A` implies `B`. -/
theorem implies (hA : A.Within basis s d) (hB : B.Within basis s d) (h : A.disjuncts ⊆ const false :: B.disjuncts) :
    disjunctionRules.Derives (Within basis (2 * s + 2) (d + 1)) Γ (∼A ⋎ B) (A.size * B.size) := by
  have single {A : Formula V} (hA : A.Within basis s d) (h : A ∈ const false :: B.disjuncts) :
      disjunctionRules.Derives (Within basis (2 * s + 2) (d + 1)) Γ (∼A ⋎ B) (A.size * B.size) := by
    refine .le ?_ (Nat.le_mul_of_pos_left _ A.size_pos)
    obtain rfl | h := List.mem_cons.1 h
    · exact ((use 1 B B B (within_implies hnot hor hA hB)).weaken (List.nil_subset _)).le B.size_pos
    · exact disjunct_implies hnot hor hA hB h
  induction A with
  | or A C ihA ihC =>
    rw [disjuncts, List.append_subset] at h
    refine ((ihA hA.of_or.1 h.1).trans₂ (ihC hA.of_or.2 h.2) (use 4 A C B (within_implies hnot hor hA hB))).le ?_
    have := B.size_pos
    simp only [size, Nat.add_mul]; omega
  | _ => exact single hA (h (.head _))

theorem rearrange (hA : A.Within basis s d) (hB : B.Within basis s d) (h : A.disjuncts ⊆ const false :: B.disjuncts) :
    disjunctionRules.Derives (Within basis (2 * s + 2) (d + 1)) [A] B (s * s + 1) := by
  refine ((System.Derives.mem (n := 0) (.head _)).trans₂ (implies hnot hor hA hB h)
    (use 5 A B B (hB.mono (by omega) (by omega)))).le ?_
  have := Nat.mul_le_mul hA.size_le hB.size_le
  omega

end disjunctionRules

/-- **Rearranging a disjunction.** If every disjunct of `A` other than 0 is a disjunct of `B`, then `B` has a short and shallow
derivation from `A`. -/
theorem System.Complete.rearrange {F : System} (hF : F.Complete basis) (h0 : .const false ∈ basis) :
    ∃ c, ∀ {V : Type} {A B : Formula V} {s d}, A.Within basis s d → B.Within basis s d →
      A.disjuncts ⊆ const false :: B.disjuncts → F.Derives (Within basis (c * s) (c + d)) [A] B (c * (s * s)) := by
  obtain ⟨c, hpos, hc⟩ := hF.imitates disjunctionRules (disjunctionRules.over hF.not_mem hF.or_mem h0)
  refine ⟨c * 4, fun {V A B s d} hA hB h => ?_⟩
  have hs : 0 < s := Nat.lt_of_lt_of_le A.size_pos hA.size_le
  have hss := Nat.mul_pos hs hs
  have := hc (List.forall_mem_singleton.2 (hA.mono (by omega) (by omega)))
    (disjunctionRules.rearrange hF.not_mem hF.or_mem hA hB h)
  simp only [Nat.mul_assoc]
  exact (this.mono fun _ h => h.mono (Nat.mul_le_mul_left _ (by omega)) (by omega)).le (Nat.mul_le_mul_left _ (by omega))

end ProofSystems.Frege
