import Mod2Mod3.Entropy.Basic
import Mod2Mod3.Polarization.Step
import Shared.Probability.Uniform

/-! # The steps as parity checks and a hash

A sequence of l steps acts on 2^l of our bits. The bits that it reveals on the way are the parity checks, and the bit that it
keeps in the end is the hash. The key holder sees the checks and a pattern for each of our bits, so to her the hash is a
source. We show that these sources follow the steps, and that the first has the entropy of our bit. -/

noncomputable section
namespace Mod2Mod3
open Complexity Finset

/-- Checks and a hash of a family of bits. -/
structure Transform : Type 1 where
  (Pos Check : Type)
  [fintypePos : Fintype Pos] [fintypeCheck : Fintype Check]
  [decidablePos : DecidableEq Pos] [decidableCheck : DecidableEq Check]
  checks : (Pos → F2) → Check → F2
  hash : (Pos → F2) → F2

attribute [instance] Transform.fintypePos Transform.fintypeCheck Transform.decidablePos Transform.decidableCheck

namespace Transform

/-- One bit, which is its own hash. -/
abbrev single : Transform where
  Pos := Unit
  Check := Empty
  checks _ := Empty.elim
  hash X := X ()

/-- Apply A to both halves of the bits, and then the step s to the two hashes. -/
abbrev step (A : Transform) (s : Step) : Transform where
  Pos := A.Pos ⊕ A.Pos
  Check := A.Check ⊕ A.Check ⊕ Unit
  checks X := Sum.elim (A.checks fun p => X (.inl p)) <| Sum.elim (A.checks fun p => X (.inr p))
    fun _ => s.reveal (A.hash fun p => X (.inl p)) (A.hash fun p => X (.inr p))
  hash X := s.keep (A.hash fun p => X (.inl p)) (A.hash fun p => X (.inr p))

/-- The transform of a sequence of steps. The last step is listed first. -/
def ofPath : List Step → Transform
  | [] => single
  | s :: path => (ofPath path).step s

variable {Corner : Type} [Fintype Corner] (A : Transform)

/-! ## For fixed patterns -/

/-- The checks and the hash, if our bits are the entries of the patterns U at the corners u. -/
def run (U : A.Pos → Corner → F2) (u : A.Pos → Corner) : (A.Check → F2) × F2 :=
  (A.checks fun p => U p (u p), A.hash fun p => U p (u p))

/-- The number of choices of corners that give the checks c and the hash h. -/
def count (U : A.Pos → Corner → F2) (c : A.Check → F2) (h : F2) : ℕ := ∑ u, if A.run U u = (c, h) then 1 else 0

theorem count_le (U : A.Pos → Corner → F2) (c : A.Check → F2) (h : F2) :
    A.count U c h ≤ Fintype.card Corner ^ Fintype.card A.Pos :=
  (card_filter ..).ge.trans ((card_le_univ _).trans_eq Fintype.card_fun)

theorem count_single (U : Unit → Corner → F2) (c : Empty → F2) (h : F2) :
    single.count U c h = ∑ u, if U () u = h then 1 else 0 :=
  Fintype.sum_equiv (Equiv.funUnique Unit Corner) _ _ fun _ =>
    if_congr ⟨congrArg Prod.snd, fun hash => Prod.ext (Subsingleton.elim ..) hash⟩ rfl rfl

theorem sum_mul_count (U : A.Pos → Corner → F2) (c : A.Check → F2) (g : F2 → ℕ) :
    ∑ h, g h * A.count U c h = ∑ u, if (A.run U u).1 = c then g (A.run U u).2 else 0 := by
  simp only [count, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun u _ => ?_)
  by_cases checks : (A.run U u).1 = c <;> simp [Prod.ext_iff, checks]

/-- The recursion of successive cancellation decoding. -/
theorem count_step (s : Step) (U : A.Pos ⊕ A.Pos → Corner → F2) (c : A.Check ⊕ A.Check ⊕ Unit → F2) (h : F2) :
    (A.step s).count U c h = s.weight (A.count (fun p => U (.inl p)) fun i => c (.inl i))
      (A.count (fun p => U (.inr p)) fun i => c (.inr (.inl i))) (c (.inr (.inr ()))) h := by
  have nested (w w' : F2 → ℕ) (σ : F2) : s.weight w w' σ h =
      ∑ x, (∑ y, (if s.reveal x y = σ ∧ s.keep x y = h then 1 else 0) * w' y) * w x := by
    simp only [Step.weight, F2.sum_univ]
    ring
  rw [nested, sum_mul_count]
  simp only [sum_mul_count, ite_sum_zero]
  rw [count, ← (Equiv.sumArrowEquivProdArrow ..).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun u' _ => ?_
  rw [← ite_and, ← ite_and]
  refine if_congr ⟨fun same => ?_, fun ⟨⟨left, right⟩, revealed, kept⟩ => Prod.ext (funext ?_) kept⟩ rfl rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  · rintro (i | i | _)
    exacts [congrFun left i, congrFun right i, revealed]

variable [Nonempty Corner]

/-- The probability of the checks c and the hash h, for uniform corners. -/
def chance (U : A.Pos → Corner → F2) (c : A.Check → F2) (h : F2) : ℝ := (law (A.run U)).mass (c, h)

theorem chance_eq (U : A.Pos → Corner → F2) (c : A.Check → F2) (h : F2) :
    A.chance U c h = A.count U c h / (Fintype.card Corner : ℝ) ^ Fintype.card A.Pos := by
  rw [chance, Law.mass_def, pr_law, pr_unif, Fintype.card_fun, Nat.cast_pow, card_filter, count]

theorem sum_chance (U : A.Pos → Corner → F2) : ∑ c, (A.chance U c 0 + A.chance U c 1) = 1 := by
  simpa only [Fintype.sum_prod_type, F2.sum_univ, chance] using (law (A.run U)).sum_mass

/-! ## For random patterns -/

variable [DecidableEq Corner] (P : Law (Corner → F2))

/-- The hash as the key holder sees it, if the patterns are independent with the distribution P. -/
abbrev source : Source where
  View := (A.Pos → Corner → F2) × (A.Check → F2)
  weight v h := (P.iid A.Pos).mass v.1 * A.chance v.1 v.2 h
  nonneg _ _ := mul_nonneg (Law.mass_nonneg ..) (Law.mass_nonneg ..)
  total := by simp only [Fintype.sum_prod_type, ← mul_add, ← mul_sum, sum_chance, mul_one, Law.sum_mass]

/-- A measure of the source is the mean of that measure over the patterns. -/
theorem sum_source {φ : ℝ → ℝ → ℝ} (homogeneous : Weights.Homogeneous φ) :
    (A.source P).sum φ = (P.iid A.Pos).ex fun U => ∑ c, φ (A.chance U c 0) (A.chance U c 1) := by
  simp only [Source.sum, Fintype.sum_prod_type, homogeneous _ _ _ (Law.mass_nonneg ..), Law.ex_eq_sum_mass, mul_sum]

/-- **The sources follow the steps.** -/
theorem isStep_source (s : Step) : Source.IsStep s (A.source P) ((A.step s).source P) := by
  -- A view consists of the views of the two halves and the bit that the step reveals.
  let split : ((A.step s).source P).View ≃ (A.source P).View × (A.source P).View × F2 :=
    { toFun := fun v => ((fun p => v.1 (.inl p), fun i => v.2 (.inl i)), (fun p => v.1 (.inr p), fun i => v.2 (.inr (.inl i))),
        v.2 (.inr (.inr ())))
      invFun := fun v => (Sum.elim v.1.1 v.2.1.1, Sum.elim v.1.2 (Sum.elim v.2.1.2 fun _ => v.2.2))
      left_inv := fun v => Prod.ext (funext (by rintro (_ | _) <;> rfl)) (funext (by rintro (_ | _ | _) <;> rfl))
      right_inv := fun _ => rfl }
  have weights (v : ((A.step s).source P).View) (h : F2) : ((A.step s).source P).weight v h =
      s.weight ((A.source P).weight (split v).1) ((A.source P).weight (split v).2.1) (split v).2.2 h := by
    change _ = s.weight ((A.source P).weight (fun p => v.1 (.inl p), fun i => v.2 (.inl i)))
      ((A.source P).weight (fun p => v.1 (.inr p), fun i => v.2 (.inr (.inl i)))) (v.2 (.inr (.inr ()))) h
    simp only [chance_eq, count_step, Step.weight, F2.sum_univ, Law.mass_pi, Fintype.prod_sum_type, Fintype.card_sum, pow_add,
      div_eq_mul_inv, mul_inv]
    push_cast
    ring
  intro φ
  refine Eq.trans (Fintype.sum_equiv split _ (fun v => φ (s.weight ((A.source P).weight v.1) ((A.source P).weight v.2.1) v.2.2 0)
    (s.weight ((A.source P).weight v.1) ((A.source P).weight v.2.1) v.2.2 1)) fun v => by rw [weights, weights]) ?_
  exact (Fintype.sum_prod_type _).trans (sum_congr rfl fun _ _ => Fintype.sum_prod_type _)

/-- **The first source has the entropy of our bit.** -/
theorem entropy_source_single : (single.source P).entropy = uncertainty P := by
  rw [Source.entropy, sum_source _ _ Weights.homogeneous_entropy, uncertainty, ← Law.ex_pi_apply (fun _ => P) ()]
  refine Law.ex_congr _ fun U => ?_
  have total := single.sum_chance U
  rw [Fintype.sum_unique] at total ⊢
  rw [eq_sub_of_add_eq total, Weights.entropy_one_sub, chance_eq, count_single, card_filter, Fintype.card_unit, pow_one]

end Transform
end Mod2Mod3
