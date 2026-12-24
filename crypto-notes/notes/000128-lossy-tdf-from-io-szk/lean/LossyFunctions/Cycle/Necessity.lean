import LossyFunctions.Statements
import LossyFunctions.Cycle.WorstCase
import Shared.Cryptography.ZeroKnowledge.Completeness

/-!
# There is no lossy function unless SZK is hard

A function that loses a bit has less entropy than a one-to-one function, and comparing entropies is a problem in SZK.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Shared

variable {α : Type} [Coded α] {A : PromiseProblem α}

/-- Telling a one-to-one function from one with at most half as many values is in SZK. -/
theorem inSZK_of_loss {l m : α → ℕ} (f : ∀ a, Str (l a) → Str (m a)) (hf : PSample enc fun a => law (f a)) (hl : PTime enc l)
    (yes : ∀ a ∈ A.yes, Injective (f a)) (no : ∀ a ∈ A.no, Nat.card (Set.range (f a)) ≤ (2 : ℝ) ^ ((l a : ℝ) - 1)) : A.InSZK := by
  refine ((PEntropy.entropy hf).sub (.natCast hl)).inSZK (low := -1) (high := 0) (by norm_num) (fun a ha => ?_) fun a ha => ?_
  · have : (law (f a)).entropy = l a := by
      rw [law, Law.entropy_map_of_injOn _ fun _ _ _ _ h => yes a ha h, Law.entropy_unif]
      simp [Real.logb_pow]
    linarith
  · have values : (law (f a)).support.card = Nat.card (Set.range (f a)) := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => mem_support_law)
    have := (law (f a)).entropy_le_logb_card_support.trans ((Real.logb_le_iff_le_rpow one_lt_two
      (Nat.cast_pos.2 (law (f a)).support_nonempty.card_pos)).2 (values ▸ no a ha))
    linarith

/-- If the codes of the instances can be recognized, then a problem in SZK is one about strings. -/
theorem exists_on_strings [Nonempty α] (inSZK : A.InSZK) (codes : Recognized (enc : List Bool → Tree) fun _ => α) :
    ∃ B : PromiseProblem (List Bool), B.InSZK ∧ (∀ a ∈ A.yes, encode a ∈ B.yes) ∧ ∀ a ∈ A.no, encode a ∈ B.no := by
  obtain ⟨read, hread, reads⟩ : ∃ read : List Bool → α, PolyTime read ∧ ∀ a, read (encode a) = a :=
    ⟨fun w => (ofPrefix α w).getD (Classical.arbitrary α), by efficient, fun a => by simp [ofPrefix_encode]⟩
  exact ⟨⟨{w | read w ∈ A.yes}, {w | read w ∈ A.no}, fun _ => A.disjoint _⟩,
    PromiseProblem.ReducesTo.inSZK ⟨read, hread, fun _ h => h, fun _ h => h⟩ inSZK, by simp [reads], by simp [reads]⟩

theorem SZKHard.intro [Nonempty α] (inSZK : A.InSZK) (hard : HardInWorstCase A)
    (codes : Recognized (enc : List Bool → Tree) fun _ => α) : SZKHard :=
  let ⟨B, inSZK, yes, no⟩ := exists_on_strings inSZK codes
  ⟨B, inSZK, hard.of_reducesTo ⟨fun a => encode a, by efficient, yes, no⟩⟩

/-- Given a key, decide whether its function is one-to-one or loses a bit. -/
def keyProblem (F : ∀ n, TwoModes n) : PromiseProblem (Σ n, Str (F n).keyLength) where
  yes := {p | Injective ((F p.1).eval p.2)}
  no := {p | Nat.card (Set.range ((F p.1).eval p.2)) ≤ (2 : ℝ) ^ ((p.1 : ℝ) - 1)}
  disjoint p one few := by
    refine absurd (lt_of_le_of_lt few (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (sub_one_lt (p.1 : ℝ)))) ?_
    rw [Nat.card_range_of_injective one]
    simp

/-- The injective and the lossy keys are nearly all yes-instances and no-instances of a problem in SZK. -/
theorem IsLossyFunction.exists_problem {F : ∀ n, TwoModes n} (hF : IsLossyFunction F fun n => n - 1) :
    ∃ (A : PromiseProblem (List Bool)) (s : ℕ → ℕ) (f : ∀ n, Str (F n).keyLength → List Bool), A.InSZK ∧ PolyBounded s ∧
      (∀ n key, codeLength (f n key) ≤ s n) ∧ (PolySize fun n key => input (s n) (f n key)) ∧
      (Negligible fun n => (F n).injective.pr fun key => f n key ∉ A.yes) ∧
      Negligible fun n => (F n).lossy.pr fun key => f n key ∉ A.no := by
  have length := hF.injective_samplable.length
  have : Nonempty (Σ n, Str (F n).keyLength) := ⟨⟨0, 0⟩⟩
  obtain ⟨A, inSZK, yes, no⟩ := exists_on_strings (A := keyProblem F) (inSZK_of_loss (fun p => (F p.1).eval p.2)
    (by ptime [hF.eval_efficient.call₂]) (by ptime) (fun _ h => h) fun _ h => h) (by ptime [called length])
  obtain ⟨f, hf, f_eq⟩ : ∃ f : ∀ n, Str (F n).keyLength → List Bool, Efficient f ∧
      ∀ n key, f n key = encode (⟨n, key⟩ : Σ n, Str (F n).keyLength) :=
    ⟨fun n key => encode (⟨n, key⟩ : Σ n, Str (F n).keyLength),
      (by efficient : PolyTime fun p : Σ n, Str (F n).keyLength => encode p), fun _ _ => rfl⟩
  obtain ⟨s, hs, short⟩ := (by ptime [hf.call] : PSample enc fun n => law (f n)).exists_codeLength_le
  refine ⟨A, s, f, inSZK, polyBounded_of_pbound hs.pbound, fun n key => short n _ (mem_support_law.2 ⟨key, rfl⟩),
    Efficient.polySize (by efficient [hf.call]), hF.one_to_one.of_le (.of_forall fun n => ?_),
    hF.few_values.of_le (.of_forall fun n => ?_)⟩ <;> simp only [abs_of_nonneg (Law.pr_nonneg _ _), f_eq]
  · exact Law.pr_mono _ fun key h one => h (yes ⟨n, key⟩ one)
  · exact Law.pr_mono _ fun key h => not_le.1 fun few => h (no ⟨n, key⟩ few)

/-- **(vi) implies (i).** The hard problem is to tell the keys of the lossy function apart. -/
theorem hardness_is_necessary : HardnessIsNecessary := by
  intro ⟨F, hF⟩
  obtain ⟨A, s, f, inSZK, hs, short, hf, yes, no⟩ := hF.exists_problem
  have mostly {S : Set (List Bool)} {μ : ∀ n, Law (Str (F n).keyLength)}
      (h : Negligible fun n => (μ n).pr fun key => f n key ∉ S) : ∀ᶠ n in atTop,
      ((μ n).pr fun key => ¬ ∃ a ∈ S, codeLength a ≤ s n ∧ input (s n) (f n key) = input (s n) a) ≤ 1 / 4 :=
    ((h 0).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)).mono fun n rare =>
      (Law.pr_mono _ fun key h mem => h ⟨_, mem, short n key, rfl⟩).trans (by simpa using rare)
  exact ⟨A, inSZK, .of_indistinguishable hF.hidden hs _ hf (mostly yes) (mostly no)⟩

theorem collisionProblem_inSZK : collisionProblem.InSZK := by
  refine inSZK_of_loss AnyCircuit.run (by unfold AnyCircuit.run; ptime) (by ptime) (fun _ => regular_one_iff.1) fun f two => ?_
  rw [Real.rpow_sub two_pos, Real.rpow_one, Real.rpow_natCast, le_div_iff₀ two_pos]
  exact_mod_cast ((Regular.card_range_mul two).trans (by simp : Fintype.card (Str f.1) = 2 ^ f.1)).le

end LossyFunctions
