import ParityThreshold.Subcube.Dial
import ParityThreshold.Subcube.Margins
import Shared.LinearAlgebra.Logb

/-!
# The most profitable allocation (Lemmas 3.3 and 3.4)

A gate switches a dial on by buying a batch of bits, whose weights set the dial's scale. No bit is sold twice. The profit is
the logarithm of the total squared length of the product of the dials, less the prices of those that are on. At the greatest
profit no single switch helps, and for an input drawn according to the dials this has two consequences.

* A dial that is on has a narrow margin, so its batch turns it. Since few bits turn dials, few bits are sold.
* A dial that is off has a wide margin, so fewer unsold bits are heavy than would make up its batch.

Nothing here depends on the choice of the batch sizes and the powers.
-/

noncomputable section

namespace ParityThreshold

open Finset Cube Real InnerProductGeometry

/-- A dial on offer to a gate, with its power and the size of the batch that it needs. -/
structure Offer (ι : Type) [Fintype ι] where
  gate : StrictGate ι
  size : ℕ
  power : ℕ
  size_pos : 0 < size
  seven_le_power : 7 ≤ power

variable {ι δ : Type} [Fintype ι]

namespace Offer

variable (o : Offer ι) (B : Finset ι) (x : ι → Bool)

/-- The scale of the dial, if it is given the batch `B`. An empty batch leaves the dial off. -/
def scale : ℝ := if h : B.Nonempty then o.power / 20 * B.inf' h fun i => |o.gate.w i| else 0

/-- A dial that is on costs its power. -/
def price : ℕ := if B.Nonempty then o.power else 0

/-- The position of the dial at the input `x`. -/
def dialAt : EuclideanSpace ℂ (Fin (o.power + 1)) := dial (o.scale B) o.power (o.gate.ℓ x)

/-- The squared length of the dial's pointer at the input `x`. -/
def pointerSq : ℝ := o.gate.ℓ x ^ 2 + o.scale B ^ 2

theorem pointerSq_pos : 0 < o.pointerSq B x := add_pos_of_pos_of_nonneg (o.gate.sq_pos x) (sq_nonneg _)

theorem pointerSq_empty : o.pointerSq ∅ x = o.gate.ℓ x ^ 2 := by simp [pointerSq, scale]

theorem scale_le {B : Finset ι} {i : ι} (hi : i ∈ B) : o.scale B ≤ o.power / 20 * |o.gate.w i| := by
  rw [scale, dite_eq_left ⟨i, hi⟩]
  exact mul_le_mul_of_nonneg_left (inf'_le _ hi) (by positivity)

theorem le_scale {B : Finset ι} {a : ℝ} (isOn : B.Nonempty) (h : ∀ i ∈ B, a ≤ |o.gate.w i|) :
    o.power / 20 * a ≤ o.scale B := by
  rw [scale, dite_eq_left isOn]
  exact mul_le_mul_of_nonneg_left (le_inf' isOn _ h) (by positivity)

end Offer

section
variable (M : δ → Offer ι) (A : δ → Finset ι)

/-- An *allocation* gives each dial either nothing or a batch of the right size, and sells no bit twice. -/
structure IsAllocation : Prop where
  card_eq : ∀ p, (A p).Nonempty → #(A p) = (M p).size
  disjoint : ∀ p q, p ≠ q → Disjoint (A p) (A q)

variable [Fintype δ]

/-- `W_A(x)`, the product of the squared lengths of all the dials. -/
def weight (x : ι → Bool) : ℝ := ∏ p, (M p).pointerSq (A p) x ^ (M p).power

theorem weight_pos (x : ι → Bool) : 0 < weight M A x := prod_pos fun p _ => pow_pos ((M p).pointerSq_pos _ x) _

variable [DecidableEq ι]

/-- The bits that are sold. -/
def sold : Finset ι := univ.biUnion A

/-- The logarithm of the total weight, less the prices. -/
def profit : ℝ := logb 2 (∑ x, weight M A x) - ∑ p, ((M p).price (A p) : ℝ)

/-- The distribution `μ` of the input. -/
def inputLaw : Law (ι → Bool) := proportionalTo (weight M A) (weight_pos M A)

/-- An allocation with the greatest profit. -/
structure MostProfitable : Prop extends IsAllocation M A where
  best : ∀ A', IsAllocation M A' → profit M A' ≤ profit M A

theorem exists_mostProfitable : ∃ A, MostProfitable M A :=
  let ⟨A, valid, best⟩ := Set.exists_max_image {A | IsAllocation M A} (fun A => profit M A) (Set.toFinite _)
    ⟨fun _ => ∅, fun _ h => absurd h not_nonempty_empty, fun _ _ _ => disjoint_empty_left _⟩
  ⟨A, valid, best⟩

end

/-- Markov's inequality, for a power. -/
theorem markov_pow {α : Type} {μ : Law α} {E : α → Prop} {φ : α → ℝ} {c e : ℝ} {u : ℕ} (nonneg : ∀ x, 0 ≤ φ x)
    (mean : (μ.ex fun x => φ x ^ u) ≤ e ^ u) (hc : 0 < c) (large : ∀ x, E x → c ≤ φ x) : μ.pr E ≤ (e / c) ^ u :=
  calc μ.pr E ≤ μ.pr fun x => c ^ u ≤ φ x ^ u := μ.pr_mono fun x h => pow_le_pow_left₀ hc.le (large x h) u
    _ ≤ (μ.ex fun x => φ x ^ u) / c ^ u := μ.pr_ge_le (fun x => pow_nonneg (nonneg x) u) (pow_pos hc u)
    _ ≤ (e / c) ^ u := div_pow e c u ▸ div_le_div_of_nonneg_right mean (pow_pos hc u).le

namespace MostProfitable

variable [Fintype δ] [DecidableEq ι] {M : δ → Offer ι} {A : δ → Finset ι} (hA : MostProfitable M A) {p : δ}
include hA

/-- No single switch raises the profit: a new batch multiplies the total weight by no more than its price allows. -/
theorem switch (p : δ) {B : Finset ι} (size : B.Nonempty → #B = (M p).size) (unsold : B ⊆ (sold A)ᶜ) :
    ((inputLaw M A).ex fun x => ((M p).pointerSq B x / (M p).pointerSq (A p) x) ^ (M p).power) ≤
      2 ^ (M p).price B / 2 ^ (M p).price (A p) := by
  classical
  obtain ⟨A', new, old⟩ : ∃ A' : δ → Finset ι, A' p = B ∧ ∀ q, q ≠ p → A' q = A q :=
    ⟨Function.update A p B, Function.update_self .., fun q h => Function.update_of_ne h ..⟩
  have fresh (q) : Disjoint B (A q) :=
    disjoint_left.2 fun i hi hq => mem_compl.1 (unsold hi) (mem_biUnion.2 ⟨q, mem_univ q, hq⟩)
  have valid : IsAllocation M A' := by
    refine ⟨fun q => ?_, fun q r ne => ?_⟩
    · rcases eq_or_ne q p with rfl | hq
      exacts [new ▸ size, old q hq ▸ hA.card_eq q]
    · rcases eq_or_ne q p with rfl | hq
      · rw [new, old r ne.symm]; exact fresh r
      rcases eq_or_ne r p with rfl | hr
      · rw [new, old q hq]; exact (fresh q).symm
      · rw [old q hq, old r hr]; exact hA.disjoint q r ne
  have others {q} (hq : q ∈ ({p}ᶜ : Finset δ)) : A' q = A q := old q (by simpa using hq)
  have weights (x) :
      weight M A x * ((M p).pointerSq B x / (M p).pointerSq (A p) x) ^ (M p).power = weight M A' x := by
    rw [weight, weight, Fintype.prod_eq_mul_prod_compl p, Fintype.prod_eq_mul_prod_compl p, new, mul_right_comm,
      ← mul_pow, mul_div_cancel₀ _ ((M p).pointerSq_pos _ x).ne']
    exact congrArg _ (prod_congr rfl fun q hq => by rw [others hq])
  have prices : ∑ q ∈ {p}ᶜ, ((M q).price (A' q) : ℝ) = ∑ q ∈ {p}ᶜ, ((M q).price (A q) : ℝ) :=
    sum_congr rfl fun q hq => by rw [others hq]
  have total (A) : 0 < ∑ x, weight M A x := sum_pos (fun x _ => weight_pos M A x) univ_nonempty
  have best := hA.best A' valid
  rw [profit, profit, Fintype.sum_eq_add_sum_compl p, Fintype.sum_eq_add_sum_compl p, new, prices] at best
  rw [inputLaw, ex_proportionalTo, sum_congr rfl fun x _ => weights x,
    ← logb_le_logb one_lt_two (div_pos (total A') (total A)) (by positivity), logb_div (total A').ne' (total A).ne',
    logb_div (by positivity) (by positivity), logb_two_two_pow, logb_two_two_pow]
  linarith

/-- **Lemma 3.3(a).** If a dial is on, the margin is very likely at most twice its scale. Otherwise it would pay to switch
the dial off. -/
theorem narrow_if_on (isOn : (A p).Nonempty) :
    ((inputLaw M A).pr fun x => 2 * (M p).scale (A p) < |(M p).gate.ℓ x|) ≤ (5 / 8) ^ (M p).power := by
  have mean := hA.switch p (B := ∅) (fun h => absurd h not_nonempty_empty) (empty_subset _)
  have nonneg : 0 ≤ (M p).scale (A p) := (mul_zero _).ge.trans ((M p).le_scale isOn fun _ _ => abs_nonneg _)
  rw [show (5 / 8 : ℝ) = (1 / 2) / (4 / 5) by norm_num]
  refine markov_pow (fun x => (div_pos ((M p).pointerSq_pos ∅ x) ((M p).pointerSq_pos (A p) x)).le)
    (mean.trans_eq (by simp [Offer.price, isOn])) (by norm_num) fun x wide => ?_
  rw [le_div_iff₀ ((M p).pointerSq_pos _ x), Offer.pointerSq_empty, Offer.pointerSq]
  linarith [pow_le_pow_left₀ (by linarith) wide.le 2, sq_abs ((M p).gate.ℓ x)]

/-- **Lemma 3.3(b).** If a dial is off although a batch of bits of weight at least `a` is for sale, the margin very likely
exceeds `u a / 40`. Otherwise it would pay to buy that batch. -/
theorem wide_if_off (off : A p = ∅) {a : ℝ} (forSale : (M p).size ≤ #{i ∈ (sold A)ᶜ | a ≤ |(M p).gate.w i|}) :
    ((inputLaw M A).pr fun x => |(M p).gate.ℓ x| ≤ (M p).power * a / 40) ≤ (2 / 5) ^ (M p).power := by
  obtain ⟨B, sub, card⟩ := exists_subset_card_eq forSale
  have isOn : B.Nonempty := card_pos.1 (card ▸ (M p).size_pos)
  have mean := hA.switch p (fun _ => card) (sub.trans (filter_subset _ _))
  have scale := (M p).le_scale isOn fun i hi => (mem_filter.1 (sub hi)).2
  refine markov_pow (fun x => (div_pos ((M p).pointerSq_pos B x) ((M p).pointerSq_pos (A p) x)).le)
    (mean.trans_eq (by simp [Offer.price, isOn, off])) (by norm_num) fun x narrow => ?_
  have half : |(M p).gate.ℓ x| ≤ (M p).scale B / 2 := by linarith
  rw [le_div_iff₀ ((M p).pointerSq_pos _ x), off, Offer.pointerSq_empty, Offer.pointerSq]
  linarith [pow_le_pow_left₀ (abs_nonneg _) half 2, sq_abs ((M p).gate.ℓ x)]

/-- A sold bit usually turns the dial that bought it. -/
theorem sold_bit_turns {i : ι} (hi : i ∈ A p) : 2 / 3 ≤ (inputLaw M A).ex fun x =>
    sin (angle ((M p).dialAt (A p) x) ((M p).dialAt (A p) (flipAt i x))) ^ 2 := by
  have rare := (hA.narrow_if_on ⟨i, hi⟩).trans
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (M p).seven_le_power).trans
      (by norm_num : (5 / 8 : ℝ) ^ 7 ≤ 1 / 9))
  calc (2 / 3 : ℝ) ≤ (inputLaw M A).ex fun x => if 2 * (M p).scale (A p) < |(M p).gate.ℓ x| then 0 else 3 / 4 := by
        rw [Law.ex_ite]
        linarith
    _ ≤ _ := Law.ex_mono _ fun x => by
        split_ifs with wide
        · exact sq_nonneg _
        · refine dial_turns (M p).seven_le_power (by linarith [(M p).gate.margin_pos x, not_lt.1 wide]) (not_lt.1 wide) ?_
          rw [StrictGate.abs_flipAt_sub]
          linarith [(M p).scale_le hi]

/-- **Lemma 3.4.** The number of bits sold is at most six times the total power. -/
theorem few_sold [Nonempty δ] : (#(sold A) : ℝ) ≤ 6 * (∑ p, (M p).power : ℕ) := by
  classical
  let P (p : δ) (x : ι → Bool) := (M p).dialAt (A p) x
  let turning (i : ι) (x : ι → Bool) := univ.sup' univ_nonempty fun p => sin (angle (P p x) (P p (flipAt i x))) ^ 2
  have le_turning (p i x) : sin (angle (P p x) (P p (flipAt i x))) ^ 2 ≤ turning i x :=
    le_sup' (fun p => sin (angle (P p x) (P p (flipAt i x))) ^ 2) (mem_univ p)
  have := calc #(sold A) * (2 / 3 : ℝ) = ∑ _i ∈ sold A, (2 / 3 : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ sold A, (inputLaw M A).ex (turning i) := sum_le_sum fun i hi =>
        let ⟨p, _, hp⟩ := mem_biUnion.1 hi
        (hA.sold_bit_turns hp).trans (Law.ex_mono _ (le_turning p i))
    _ ≤ ∑ i, (inputLaw M A).ex (turning i) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
        Law.ex_nonneg _ _ fun x => (sq_nonneg _).trans (le_turning (Classical.arbitrary δ) i x)
    _ ≤ 4 * (∑ p, (M p).power : ℕ) := (Law.ex_sum _ _ _).ge.trans <|
        few_bits_turn P _ (fun p => degreeLE_dial (M p).gate.degreeLE _ _) (weight_pos M A)
          fun x => prod_congr rfl fun p _ => norm_dial_sq.symm
  linarith

/-- A dial that is off very likely has less than a batch of unsold bits that are heavy, in that each could use up `40 / u` of
the margin. This is Lemma 3.3(b), applied at the widest margin for which there is a whole batch of them. -/
theorem few_heavy_if_off (p : δ) :
    ((inputLaw M A).pr fun x =>
      A p = ∅ ∧ (M p).size ≤ #{i ∈ (sold A)ᶜ | 40 / ((M p).power : ℝ) ≤ (M p).gate.share x i}) ≤
      (2 / 5) ^ (M p).power := by
  have power : (0 : ℝ) < (M p).power := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (M p).seven_le_power)
  let bad := {x | A p = ∅ ∧ (M p).size ≤ #{i ∈ (sold A)ᶜ | 40 / ((M p).power : ℝ) ≤ (M p).gate.share x i}}
  by_cases some : bad.Nonempty
  · obtain ⟨y, ⟨off, many⟩, widest⟩ := bad.exists_max_image (fun x => |(M p).gate.ℓ x|) (Set.toFinite _) some
    refine le_trans (Law.pr_mono _ fun x hx => (widest x hx).trans_eq (by field_simp))
      (hA.wide_if_off off (a := 40 / (M p).power * |(M p).gate.ℓ y|) ?_)
    simpa only [StrictGate.share, le_div_iff₀ ((M p).gate.margin_pos y)] using many
  · exact (Law.pr_eq_zero _ fun x hx => some ⟨x, hx⟩).trans_le (by positivity)

/-- **The input.** If the powers are large enough for a union bound, then at some input, every dial that is off has less
than a batch of unsold heavy bits. -/
theorem exists_input (exceptions : ∑ p, (2 / 5 : ℝ) ^ (M p).power < 1) :
    ∃ x, ∀ p, A p = ∅ → #{i ∈ (sold A)ᶜ | 40 / ((M p).power : ℝ) ≤ (M p).gate.share x i} < (M p).size :=
  let ⟨x, hx⟩ := (inputLaw M A).exists_forall_not ((sum_le_sum fun p _ => hA.few_heavy_if_off p).trans_lt exceptions)
  ⟨x, fun p off => not_le.1 fun many => hx p ⟨off, many⟩⟩

end MostProfitable

end ParityThreshold
