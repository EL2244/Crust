import Mod2Mod3.Prediction.Basic
import Shared.Complexity.Circuit.Boolean
import Shared.Probability.Triangular

/-! # What can be made from examples

A random string may be defined in terms of the key, and yet be easy to sample for someone who has only examples. Such a
string is of no help in predicting the function. -/

namespace Mod2Mod3
open Complexity Cryptography

variable {K X Y Ω Ω' α β : Type} [Bits X] [Finite X] [Nonempty X] [Bits Y] [Finite Ω] [Nonempty Ω] [Finite Ω']
  [Nonempty Ω'] [Bits α] [Bits β] {F : K → X → Y} {T T' : ℕ}

/-- One probabilistic circuit of size T, given at most T examples for any key k, samples the distribution of `Z k`. -/
def FromExamples (F : K → X → Y) (Z : K → Ω → α) (T : ℕ) : Prop :=
  ∃ (ι Coins : Type) (_ : Fintype ι) (_ : Finite Coins) (_ : Nonempty Coins) (make : Coins → (ι → X × Y) → α),
    Fintype.card ι ≤ T ∧ (∀ c, HasCirc (make c) T) ∧
      ∀ k, (law fun ω : Coins × (ι → X) => make ω.1 (examplesAt (F k) ω.2)) = law (Z k)

theorem FromExamples.mono {Z : K → Ω → α} (h : FromExamples F Z T) (le : T ≤ T') : FromExamples F Z T' := by
  obtain ⟨ι, Coins, _, _, _, make, few, small, same⟩ := h
  exact ⟨ι, Coins, ‹_›, ‹_›, ‹_›, make, few.trans le, fun c => (small c).mono le, same⟩

theorem fromExamples_examples (M : ℕ) : FromExamples F (fun k (x : Fin M → X) => examplesAt (F k) x) M :=
  ⟨Fin M, Unit, inferInstance, inferInstance, inferInstance, fun _ e => e, (Fintype.card_fin M).le,
    fun _ => IsProj.id.hasCirc, fun k => law_snd (examplesAt (F k))⟩

/-- Two independent strings are made from disjoint sets of examples. -/
theorem FromExamples.prod {Z : K → Ω → α} {Z' : K → Ω' → β} (h : FromExamples F Z T) (h' : FromExamples F Z' T') :
    FromExamples F (fun k (ω : Ω × Ω') => (Z k ω.1, Z' k ω.2)) (T + T') := by
  obtain ⟨ι, Coins, _, _, _, make, few, small, same⟩ := h
  obtain ⟨ι', Coins', _, _, _, make', few', small', same'⟩ := h'
  refine ⟨ι ⊕ ι', Coins × Coins', inferInstance, inferInstance, inferInstance,
    fun c e => (make c.1 fun i => e (.inl i), make' c.2 fun i => e (.inr i)), ?_, fun c => ?_, fun k => ?_⟩
  · rw [Fintype.card_sum]; exact Nat.add_le_add few few'
  · exact ((small c.1).comp_proj (by fun_prop)).prodMk ((small' c.2).comp_proj (by fun_prop))
  · let split : (Coins × Coins') × (ι ⊕ ι' → X) ≃ (Coins × (ι → X)) × Coins' × (ι' → X) :=
      { toFun := fun ω => ((ω.1.1, fun i => ω.2 (.inl i)), ω.1.2, fun i => ω.2 (.inr i))
        invFun := fun ω => ((ω.1.1, ω.2.1), Sum.elim ω.1.2 ω.2.2)
        left_inv := fun ω => Prod.ext rfl (funext fun i => by cases i <;> rfl)
        right_inv := fun _ => rfl }
    rw [law_pair (Z k) (Z' k), ← same, ← same', ← law_pair, ← law_equiv split]
    rfl

/-- The same for a family of independent strings. -/
theorem FromExamples.pi {I : Type} [Fintype I] {Ω α : I → Type} [∀ t, Finite (Ω t)] [∀ t, Nonempty (Ω t)]
    [∀ t, Bits (α t)] {Z : ∀ t, K → Ω t → α t} (h : ∀ t, FromExamples F (Z t) T) :
    FromExamples F (fun k (ω : ∀ t, Ω t) t => Z t k (ω t)) (Fintype.card I * T) := by
  choose ι Coins fintype finite nonempty make few small same using h
  refine ⟨Σ t, ι t, ∀ t, Coins t, inferInstance, inferInstance, inferInstance,
    fun c e t => make t (c t) fun i => e ⟨t, i⟩, ?_, fun c => ?_, fun k => ?_⟩
  · rw [Fintype.card_sigma]
    exact (Finset.sum_le_sum fun t _ => few t).trans (by simp)
  · exact .pi_const fun t => (small t (c t)).comp_proj (by fun_prop)
  · let split : (∀ t, Coins t) × ((Σ t, ι t) → X) ≃ ∀ t, Coins t × (ι t → X) :=
      { toFun := fun ω t => (ω.1 t, fun i => ω.2 ⟨t, i⟩)
        invFun := fun ω => (fun t => (ω t).1, fun i => (ω i.1).2 i.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine Eq.trans ?_ (law_pi_congr fun t => same t k)
    rw [← law_equiv split]
    rfl

/-- A function that is unpredictable from examples is also unpredictable from whatever can be made from them. -/
theorem MildlyUnpredictable.of_fromExamples [Finite K] [Nonempty K] {Z : K → Ω → α} {S : ℕ} {δ : ℝ}
    (hard : MildlyUnpredictable F uniformInputs (S + T) δ) (h : FromExamples F Z T) {A : α × X → Y}
    (size : HasCirc A S) : δ ≤ (unif K).ex fun k => (unif (Ω × X)).pr fun ω => A (Z k ω.1, ω.2) ≠ F k ω.2 := by
  obtain ⟨ι, Coins, _, _, _, make, few, small, same⟩ := h
  have each (c : Coins) : δ ≤ (unif K).ex fun k => error (fun e => A (make c e.1, e.2)) (F k) (uniformInputs k) :=
    hard ι (by omega) _ (size.comp (((small c).comp_proj IsProj.id.fst).prodMk (t := 0) IsProj.id.snd.hasCirc))
  refine ((unif Coins).const_le_ex each).trans (le_of_eq ?_)
  rw [Law.ex_comm]
  refine congrArg _ (funext fun k => ?_)
  have key := congrArg (fun μ : Law α => μ.ex fun z => (unif X).pr fun x => A (z, x) ≠ F k x) (same k)
  simp only [law, Law.ex_map, ex_unif_pair] at key
  simp only [error, pr_unif_prod]
  exact key

end Mod2Mod3
