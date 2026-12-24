import Validator.ValidatorParts.Validator
import Validator.ValidatorProofs.LeafIface
import Validator.ValidatorProofs.FrontIface
import Validator.ValidatorProofs.EqIface
import Validator.ValidatorProofs.Appr
/-! Lemmas toward the soundness of the block proofs that theV accepts: sums over windows of a vector, the layout of words, the words W of an item, the length of placesOf, lists of tasks, and union and monotonicity bounds for Pr. -/
open Finset
set_option linter.deprecated false
namespace ByteValidator
open SealFront
attribute [local irreducible] Tables.gw ApTab.words GW.w5 ApW.a5 Tables.keep Tables.pre Tables.okW Tables.ok Tables.census Prog.wf PFile.agree
theorem sum_win (nu : V) (o n : ℕ) (p : ℕ → F) :
    ∑ j ∈ range n, nu[o + j]! * p j = ∑ j ∈ range nu.size, nu[j]! * if o ≤ j ∧ j < o + n then p (j - o) else 0 := by
  rw [sum_subset (range_subset_range.2 (Nat.le_add_left nu.size (o + n))) fun j _ h => by rw [get_ge (by simpa using h), zero_mul],
    sum_range_add, sum_range_add, sum_eq_zero (s := range o) fun j m => by rw [if_neg (by have := mem_range.1 m; omega), mul_zero],
    sum_eq_zero (s := range nu.size) fun j m => by rw [if_neg (by omega), mul_zero], zero_add, add_zero]
  exact sum_congr rfl fun j m => by rw [if_pos (by have := mem_range.1 m; omega), Nat.add_sub_cancel_left]
theorem word4 (a b c d : V) (k) : word #[a, b, c, d] k = (if k % 4 = 0 then a else if k % 4 = 1 then b else if k % 4 = 2 then c else d)[k / 4]! := by
  have h : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  unfold word
  rcases h with h | h | h | h <;> rw [h] <;> rfl
namespace Files
variable (fl : Files Lib)
/-- The words of item t for row j. -/
noncomputable def W (t : Item) (j k : ℕ) : F :=
  if k % 4 = 1 then if 0 ≤ j ∧ j < 0 + 40 then (fl.tb.gw fl.tb.pre t).p (j - 0) (k / 4) else 0
  else if k % 4 = 3 then if t.pair then if fl.fa ≤ j ∧ j < fl.fa + 185 then (fl.x.ap.words t.st.as t.st.m t.st.g t.ac).p5 (j - fl.fa) (k / 4) else 0 else 0
  else word (fl.wd fl.tb.pre t #[]) k
theorem wlin : WLin (fl.wd fl.tb.pre) fl.W := fun t nu k => by
  have h : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  simp only [W, wd, apply_ite (word · k), word4]
  rcases h with h | h | h | h <;> simp only [h, if_true, Nat.reduceEqDiff, if_false, ite_self] <;> refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> try omega
  · exact fun _ => trivial
  · simp only [← sum_win nu 0 40 ((fl.tb.gw fl.tb.pre t).p · (k / 4)), GW.w5_get]; simp only [zero_add]
  · exact fun _ => trivial
  · split
    · rw [← sum_win nu fl.fa 185 (ApW.p5 _ · (k / 4)), ApW.a5_get]
    · simp
theorem W0 (t j k) : fl.W t j (4 * k) = (fl.tb.gw fl.tb.pre t).w[k]! := by
  simp only [W, wd, apply_ite (word · (4 * k)), word4, Nat.mul_mod_right, if_true, Nat.reduceEqDiff, if_false, ite_self, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
end Files
theorem placesOf_len : ∀ n s, (placesOf n s).length = n
  | 0, _ => rfl
  | n + 1, _ => congrArg (· + 1) (placesOf_len n _)
theorem all_task {α : Type} {f : α → Bool} {l : List α} (h : ((l.map fun i => Task.spawn fun _ => f i).map Task.get).all id) : ∀ i ∈ l, f i :=
  fun _ m => List.all_eq_true.1 h _ (List.mem_map_of_mem (List.mem_map_of_mem m))
theorem Pr_or {Ω : Type} [Fintype Ω] {E A B : Ω → Prop} (h : ∀ x, E x → A x ∨ B x) : Pr E ≤ Pr A + Pr B := by
  unfold Pr mean
  rw [← add_div, ← sum_add_distrib]
  gcongr with x
  have := h x
  by_cases E x <;> by_cases A x <;> by_cases B x <;> simp_all
theorem Pr_le {Ω : Type} [Fintype Ω] {E A : Ω → Prop} (h : ∀ x, E x → A x) : Pr E ≤ Pr A :=
  (Pr_or (B := fun _ => False) fun x e => .inl (h x e)).trans (by simp [Pr, mean])
end ByteValidator
