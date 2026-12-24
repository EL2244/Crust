import Majority.Definitions.Formulas
import Majority.Background.Cube
import Shared.Complexity.Boolean.Formula

/-!
# Formula size and other complexity measures

A complexity measure is a real function of Boolean functions that is 0 on constants, ignores negation, and is
subadditive at gates. The sizes `L` and `Lxor` are such measures, and `L` is the largest one that is at most 1 on the
variables.
-/

namespace Majority
open Complexity Finset

variable {ι κ : Type}

/-- A formal complexity measure. -/
structure IsMeasure (μ : BoolFn ι → ℝ) : Prop where
  const : ∀ b, μ (fun _ => b) = 0
  not : ∀ f : BoolFn ι, μ (fun x => !f x) = μ f
  and_le : ∀ f g : BoolFn ι, μ (fun x => f x && g x) ≤ μ f + μ g

namespace IsMeasure
variable {μ : BoolFn ι → ℝ} (hμ : IsMeasure μ)
include hμ

theorem nonneg (f : BoolFn ι) : 0 ≤ μ f := by
  have h := hμ.and_le f fun x => !f x
  simp only [Bool.and_not_self, hμ.const, hμ.not] at h
  linarith

theorem beq (f : BoolFn ι) (c : Bool) : μ (fun x => f x == c) = μ f := by cases c <;> simp [hμ.not]

theorem or_le (f g : BoolFn ι) : μ (fun x => f x || g x) ≤ μ f + μ g := by
  have h := hμ.and_le (fun x => !f x) fun x => !g x
  simpa only [← Bool.not_or, hμ.not] using h

theorem gate_le (c : Bool) (f g : BoolFn ι) : μ (gate c f g) ≤ μ f + μ g := by
  cases c
  · exact gate_false f g ▸ hμ.and_le f g
  · exact gate_true f g ▸ hμ.or_le f g

/-- An XOR takes two copies of each argument. -/
theorem xor_le (f g : BoolFn ι) : μ (fun x => f x ^^ g x) ≤ 2 * (μ f + μ g) := by
  have e : (fun x => f x ^^ g x) = fun x => (f x || g x) && !(f x && g x) := by
    funext x; cases f x <;> cases g x <;> rfl
  have h := hμ.and_le (fun x => f x || g x) fun x => !(f x && g x)
  rw [hμ.not, ← e] at h
  linarith [hμ.or_le f g, hμ.and_le f g]

/-- Functions of measure at most `k` are substituted into a formula. -/
theorem eval_le (F : DeMorganFormula κ) {g : κ → BoolFn ι} {k : ℝ} (hg : ∀ i, μ (g i) ≤ k) :
    μ (fun x => F.eval fun i => g i x) ≤ k * F.size := by
  induction F with
  | const b => simp [DeMorganFormula.eval, DeMorganFormula.size, hμ.const]
  | lit i b => simpa [DeMorganFormula.eval, DeMorganFormula.size, hμ.beq] using hg i
  | and F G hF hG => refine (hμ.and_le _ _).trans ?_; simp only [DeMorganFormula.size]; push_cast; linarith
  | or F G hF hG => refine (hμ.or_le _ _).trans ?_; simp only [DeMorganFormula.size]; push_cast; linarith

end IsMeasure

/-! ## Every function has a formula -/

/-- A formula is a monotone formula of its literals. -/
theorem exists_monotone_in_literals : ∀ F : DeMorganFormula κ,
    ∃ G : DeMorganFormula (κ × Bool), G.IsMonotone ∧ G.size = F.size ∧ ∀ x, G.eval (fun l => x l.1 == l.2) = F.eval x
  | .const b => ⟨.const b, trivial, rfl, fun _ => rfl⟩
  | .lit i b => ⟨.lit (i, b) true, rfl, rfl, fun _ => by simp [DeMorganFormula.eval]⟩
  | .and F F' =>
    let ⟨G, m, s, v⟩ := exists_monotone_in_literals F
    let ⟨G', m', s', v'⟩ := exists_monotone_in_literals F'
    ⟨.and G G', ⟨m, m'⟩, congrArg₂ (· + ·) s s', fun x => congrArg₂ and (v x) (v' x)⟩
  | .or F F' =>
    let ⟨G, m, s, v⟩ := exists_monotone_in_literals F
    let ⟨G', m', s', v'⟩ := exists_monotone_in_literals F'
    ⟨.or G G', ⟨m, m'⟩, congrArg₂ (· + ·) s s', fun x => congrArg₂ or (v x) (v' x)⟩

theorem L_le_size (F : DeMorganFormula ι) : L F.eval ≤ F.size := Nat.sInf_le ⟨F, rfl, rfl⟩

theorem Lxor_le_size (F : DeMorganFormula (Finset ι)) : Lxor (evalParities F) ≤ F.size := Nat.sInf_le ⟨F, rfl, rfl⟩

theorem L_variable (i : ι) : L (fun x => x i) ≤ 1 :=
  Nat.sInf_le ⟨.lit i true, funext fun x => by simp [DeMorganFormula.eval], rfl⟩

theorem Lxor_parity (S : Finset ι) : Lxor (parity S) ≤ 1 :=
  Nat.sInf_le ⟨.lit S true, funext fun x => by simp [evalParities, DeMorganFormula.eval], rfl⟩

variable [Fintype ι] [DecidableEq ι]

/-- Induction on the number of variables that a function depends on. -/
theorem shannon_induction {P : BoolFn ι → Prop} (const : ∀ b, P fun _ => b)
    (step : ∀ f i, (∀ b, P fun x => f (Function.update x i b)) → P f) (f : BoolFn ι) : P f := by
  suffices h : ∀ (S : Finset ι) (f : BoolFn ι), DependsOn f S → P f from h univ f (by simpa using dependsOn_univ f)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro f hf
    obtain ⟨b, rfl⟩ := IsConstant.exists_eq (f := f) fun _ _ => hf (by simp)
    exact const b
  | insert i S _ ih =>
    refine fun f hf => step f i fun b => ih _ fun x y e => hf fun j hj => ?_
    by_cases h : j = i
    · subst h; simp
    · simpa [Function.update_of_ne h] using e j (by simpa [h] using hj)

theorem exists_formula (f : BoolFn ι) : ∃ F : DeMorganFormula ι, F.eval = f := by
  induction f using shannon_induction with
  | const b => exact ⟨.const b, rfl⟩
  | step f i ih =>
    choose F hF using ih
    refine ⟨.or (.and (.lit i true) (F true)) (.and (.lit i false) (F false)), funext fun x => ?_⟩
    conv_rhs => rw [← Function.update_eq_self i x]
    simp only [DeMorganFormula.eval, hF]
    cases x i <;> simp

theorem exists_smallest_formula (f : BoolFn ι) : ∃ F : DeMorganFormula ι, F.eval = f ∧ F.size = L f :=
  let ⟨F, hF⟩ := exists_formula f
  Nat.sInf_mem (s := {s | ∃ F : DeMorganFormula ι, F.eval = f ∧ F.size = s}) ⟨_, F, hF, rfl⟩

theorem exists_smallest_parityFormula (f : BoolFn ι) : ∃ F, evalParities F = f ∧ F.size = Lxor f := by
  obtain ⟨F, rfl⟩ := exists_formula f
  exact Nat.sInf_mem (s := {s | ∃ G, evalParities G = F.eval ∧ G.size = s})
    ⟨_, F.subst fun i => .lit {i} true, funext fun x => by simp [evalParities, DeMorganFormula.eval], rfl⟩

/-! ## The two sizes are measures -/

theorem isMeasure_L : IsMeasure fun f : BoolFn ι => (L f : ℝ) where
  const b := Nat.cast_eq_zero.2 (Nat.le_zero.1 (L_le_size (.const b)))
  not f := by
    have le (f : BoolFn ι) : L (fun x => !f x) ≤ L f := by
      obtain ⟨F, rfl, hF⟩ := exists_smallest_formula f
      exact Nat.sInf_le ⟨F.negation, funext F.eval_negation, by simpa using hF⟩
    exact congrArg Nat.cast (le_antisymm (le f) (by simpa using le fun x => !f x))
  and_le f g := by
    obtain ⟨F, rfl, hF⟩ := exists_smallest_formula f
    obtain ⟨G, rfl, hG⟩ := exists_smallest_formula g
    rw [← hF, ← hG]
    exact_mod_cast L_le_size (.and F G)

theorem isMeasure_Lxor : IsMeasure fun f : BoolFn ι => (Lxor f : ℝ) where
  const b := Nat.cast_eq_zero.2 (Nat.le_zero.1 (Lxor_le_size (.const b)))
  not f := by
    have le (f : BoolFn ι) : Lxor (fun x => !f x) ≤ Lxor f := by
      obtain ⟨F, rfl, hF⟩ := exists_smallest_parityFormula f
      exact Nat.sInf_le ⟨F.negation, funext fun _ => F.eval_negation _, by simpa using hF⟩
    exact congrArg Nat.cast (le_antisymm (le f) (by simpa using le fun x => !f x))
  and_le f g := by
    obtain ⟨F, rfl, hF⟩ := exists_smallest_parityFormula f
    obtain ⟨G, rfl, hG⟩ := exists_smallest_parityFormula g
    rw [← hF, ← hG]
    exact_mod_cast Lxor_le_size (.and F G)

/-- Functions of measure at most `k` are substituted for the variables of `f`. -/
theorem IsMeasure.comp_le {μ : BoolFn κ → ℝ} (hμ : IsMeasure μ) (f : BoolFn ι) {g : ι → BoolFn κ} {k : ℝ}
    (hg : ∀ i, μ (g i) ≤ k) : μ (fun x => f fun i => g i x) ≤ k * L f := by
  obtain ⟨F, rfl, hF⟩ := exists_smallest_formula f
  exact hF ▸ hμ.eval_le F hg

theorem IsMeasure.le_L {μ : BoolFn ι → ℝ} (hμ : IsMeasure μ) (h : ∀ i, μ (fun x => x i) ≤ 1) (f : BoolFn ι) : μ f ≤ L f := by
  simpa using hμ.comp_le f h

theorem Lxor_le_L (f : BoolFn ι) : (Lxor f : ℝ) ≤ L f :=
  isMeasure_Lxor.le_L (fun i => by rw [← funext (parity_singleton i)]; exact_mod_cast Lxor_parity {i}) f

theorem card_relevant_le_L (g : BoolFn ι) : (#(relevant g) : ℝ) ≤ L g := by
  refine IsMeasure.le_L (μ := fun g => #(relevant g)) ⟨by simp [relevant], by simp [relevant], fun f g => ?_⟩ (fun i => ?_) g
  · have sub : (relevant fun x => f x && g x) ⊆ relevant f ∪ relevant g := fun i => by
      simp only [mem_union, mem_relevant]; grind
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  · have sub : (relevant fun x : ι → Bool => x i) ⊆ {i} := fun j hj =>
      (mem_relevant.1 hj).elim fun x hx => mem_singleton.2 (by_contra fun ne => hx (flipAt_of_ne (Ne.symm ne) x))
    exact_mod_cast card_le_card sub

theorem L_restrict_le (f : BoolFn ι) (ρ : Restriction ι) : (L (restrict f ρ) : ℝ) ≤ L f := by
  refine (isMeasure_L.comp_le f (g := fun i x => ρ.fill x i) (k := 1) fun i => ?_).trans_eq (one_mul _)
  unfold Restriction.fill
  cases ρ i with
  | none => exact_mod_cast L_variable i
  | some b => exact (isMeasure_L.const b).trans_le zero_le_one

end Majority
