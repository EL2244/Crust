import Mathlib
import CircuitMinimization.Identity.ShortSums

/-! # Different products may cut in different ways

The check on each wire ε is a sum of terms φ ε T, where T is the small set of directions in which the term hops. We expand the product
of all the checks, and give each term of the expansion to the direction in which the fewest wires hop. The terms of one direction form
a short sum for the cut in that direction. This is Step 2 in the proof of Theorem 10.3. -/

noncomputable section
namespace CircuitMinimization.Identity
open Pke Finset Classical

variable {E G W Q : Type} [Fintype G] [Fintype W] [DecidableEq Q]

/-- The number of wires that hop in the direction q. -/
def traffic (T : W → Finset Q) (q : Q) : ℕ := ∑ ε, if q ∈ T ε then 1 else 0

theorem traffic_le (T : W → Finset Q) (q : Q) : traffic T q ≤ Fintype.card W :=
  (sum_le_card_nsmul _ _ 1 fun ε _ => by split_ifs <;> omega).trans (by simp)

variable [Fintype Q]

/-- Suppose that all terms of a wire are computed on one side. Then a condition on the total traffic costs little, because we can guess
how much of it each side contributes. -/
theorem isShortSum_of_traffic {side : E → G} (home : W → G) (φ : W → Finset Q → (E → F2) → F2)
    (loc : ∀ ε T, Local side (home ε) (φ ε T)) (P : (Q → ℕ) → Prop) [DecidablePred P] :
    IsShortSum side ((Fintype.card W + 1) ^ (Fintype.card Q * Fintype.card G))
      fun α => ∑ T : W → Finset Q with P (traffic T), ∏ ε, φ ε (T ε) α := by
  let share (g : G) (T : {ε // home ε = g} → Finset Q) (q : Q) : Fin (Fintype.card W + 1) :=
    ⟨traffic T q, Nat.lt_succ_of_le ((traffic_le T q).trans (Fintype.card_subtype_le _))⟩
  have total (T : W → Finset Q) : (fun q => ∑ g, (share g (fun ε => T ε.1) q).val) = traffic T :=
    funext fun q => Fintype.sum_fiberwise home fun ε => if q ∈ T ε then 1 else 0
  have one (t : G → Q → Fin (Fintype.card W + 1)) := IsShortSum.product (side := side)
    (fun g α => ∑ T : {ε // home ε = g} → Finset Q, if share g T = t g then ∏ ε, φ ε.1 (T ε) α else 0)
    fun g α α' same => sum_congr rfl fun T _ => by
      rw [prod_congr rfl fun (ε : {ε // home ε = g}) _ => loc ε.1 (T ε) fun e here => same e (Eq.trans here ε.2)]
  refine (IsShortSum.sum (univ.filter fun t : G → Q → Fin (Fintype.card W + 1) => P fun q => ∑ g, (t g q).val) one).congr ?_
    fun α => ?_
  · rw [mul_one]
    exact (card_le_univ _).trans (by simp [Fintype.card_fun, pow_mul])
  · have each (t : G → Q → Fin (Fintype.card W + 1)) :
        (∏ g, ∑ T : {ε // home ε = g} → Finset Q, if share g T = t g then ∏ ε, φ ε.1 (T ε) α else 0) =
        ∑ T : W → Finset Q, if (fun g => share g fun ε => T ε.1) = t then ∏ ε, φ ε (T ε) α else 0 := by
      rw [← sum_prod_sides home]
      refine sum_congr rfl fun T _ => ?_
      rw [Fintype.prod_ite_zero, Fintype.prod_fiberwise home fun ε => φ ε (T ε) α]
      exact if_congr funext_iff.symm rfl rfl
    simp only [each]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun T _ => ?_
    rw [sum_ite_eq]
    exact if_congr (by simp only [mem_filter, mem_univ, true_and, total]) rfl rfl

variable [Nonempty Q]

/-- A direction with the least traffic. -/
abbrev quietest (t : Q → ℕ) : Q := Function.argmin t

/-- If each wire hops in at most w directions, then few wires hop in the quietest one. -/
theorem traffic_quietest {T : W → Finset Q} {w : ℕ} (short : ∀ ε, #(T ε) ≤ w) :
    traffic T (quietest (traffic T)) ≤ w * Fintype.card W / Fintype.card Q := by
  refine (Nat.le_div_iff_mul_le Fintype.card_pos).2 ?_
  calc _ = ∑ _q : Q, traffic T (quietest (traffic T)) := by simp [mul_comm]
    _ ≤ ∑ q, traffic T q := sum_le_sum fun q _ => Function.argmin_le (traffic T) q
    _ = ∑ ε, #(T ε) := by unfold traffic; rw [sum_comm]; exact sum_congr rfl fun ε _ => by simp
    _ ≤ _ := (sum_le_card_nsmul _ _ w fun ε _ => short ε).trans (by simp [mul_comm])

/-- The terms of the expanded product that belong to the direction q. -/
def part (φ : W → Finset Q → (E → F2) → F2) (q : Q) (α : E → F2) : F2 :=
  ∑ T : W → Finset Q with quietest (traffic T) = q, ∏ ε, φ ε (T ε) α

theorem sum_part (φ : W → Finset Q → (E → F2) → F2) (α : E → F2) : ∑ q, part φ q α = ∏ ε, ∑ T, φ ε T α := by
  rw [Fintype.prod_sum]
  exact sum_fiberwise univ _ _

/-- Suppose that a term is computed on the side of the wire's tail if it hops in the direction q, and otherwise on the side of its head.
Once we guess the few wires that hop, every wire has a side. -/
theorem isShortSum_part {side : E → G} {φ : W → Finset Q → (E → F2) → F2} {w θ : ℕ} (q : Q) (tail head : W → G)
    (sparse : ∀ ε T α, w < #T → φ ε T α = 0) (loc : ∀ ε T, Local side (if q ∈ T then tail ε else head ε) (φ ε T))
    (enough : w * Fintype.card W / Fintype.card Q ≤ θ) :
    IsShortSum side (#{C : Finset W | #C ≤ θ} * (Fintype.card W + 1) ^ (Fintype.card Q * Fintype.card G))
      (part φ q) := by
  have given (C : Finset W) := isShortSum_of_traffic (side := side) (fun ε => if ε ∈ C then tail ε else head ε)
    (fun ε T α => if q ∈ T ↔ ε ∈ C then φ ε T α else 0)
    (fun ε T α α' same => by
      by_cases fits : q ∈ T ↔ ε ∈ C
      · simp only [ite_eq_left fits]
        exact loc ε T fun e here => same e (Eq.trans here (if_congr fits rfl rfl))
      · simp only [ite_eq_right fits])
    fun t => quietest t = q
  refine (IsShortSum.sum (univ.filter fun C : Finset W => #C ≤ θ) given).congr le_rfl fun α => ?_
  rw [sum_comm]
  refine sum_congr rfl fun T quiet => ?_
  have hopping (C : Finset W) : (∀ ε, q ∈ T ε ↔ ε ∈ C) ↔ (univ.filter fun ε => q ∈ T ε) = C := by
    simp only [Finset.ext_iff, mem_filter, mem_univ, true_and]
  simp only [Fintype.prod_ite_zero, hopping, sum_ite_eq]
  by_cases short : ∀ ε, #(T ε) ≤ w
  · have few := (traffic_quietest short).trans enough
    rw [(mem_filter.1 quiet).2, traffic, ← card_filter] at few
    rw [ite_eq_left]
    simpa only [mem_filter, mem_univ, true_and] using few
  · obtain ⟨ε, long⟩ := not_forall.1 short
    rw [prod_eq_zero (mem_univ ε) (sparse ε _ α (not_le.1 long)), ite_self]

end CircuitMinimization.Identity
