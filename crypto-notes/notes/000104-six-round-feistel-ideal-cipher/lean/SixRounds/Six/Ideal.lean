import SixRounds.Six.Simulator
import SixRounds.Rounds.Ciphers
import Shared.Probability.Basic

/-!
# The ideal cipher, given some of its values

A new answer of the cipher is uniform on the blocks that are still possible. So it takes any one of them with probability at
least `1 / N²` (`pr_agrees_le`), and passes a check of the second kind with probability at most `2 / N` (`pr_lucky_le`).
These are the facts behind the paper's Lemmas 16.6 and 16.5.
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

open Classical
variable {K W : Type}

/-- A cipher on pairs of words. -/
abbrev Cipher (K W : Type) : Type := K → Equiv.Perm (W × W)

/-- The side to which the cipher takes a side. -/
def across (E : Cipher K W) (c : Side K W) : Side K W := c.opposite (oracleOf E c.query)

@[simp] theorem Side.query_ofQuery (z : K × Bool × (W × W)) : (ofQuery z).query = z := by
  obtain ⟨k, _ | _, x⟩ := z <;> rfl

@[simp] theorem Side.ofQuery_query (c : Side K W) : ofQuery c.query = c := by
  obtain ⟨_ | _, k, x, y⟩ := c <;> rfl

theorem Side.opposite_injective (c : Side K W) : Function.Injective c.opposite := fun y y' h => by
  simpa [opposite] using congrArg query h

@[simp] theorem across_across (E : Cipher K W) (c : Side K W) : across E (across E c) = c := by
  obtain ⟨_ | _, k, x, y⟩ := c <;> simp [across, oracleOf, bothWays, Side.opposite, Side.ofQuery, Side.query]

/-- The cipher satisfies the equations. -/
def Agrees (A : List (Equation K W)) (E : Cipher K W) : Prop := ∀ e ∈ A, across E e.1 = e.2

/-- The sides that occur in the equations. -/
def queried (A : List (Equation K W)) : Set (Side K W) := {c | ∃ e ∈ A, e.1 = c ∨ e.2 = c}

variable {A : List (Equation K W)} {E : Cipher K W} {c : Side K W}

theorem exists_of_queried (h : c ∈ queried A) :
    ∃ s, ((c, s) ∈ A ∨ (s, c) ∈ A) ∧ ∀ E, Agrees A E → across E c = s := by
  obtain ⟨e, he, rfl | rfl⟩ := h
  exacts [⟨e.2, .inl he, fun E h => h e he⟩, ⟨e.1, .inr he, fun E h => by rw [← h e he, across_across]⟩]

/-- The answer to a new query is a new side. -/
theorem Agrees.across_not_mem (h : Agrees A E) (new : c ∉ queried A) : across E c ∉ queried A := fun m => by
  obtain ⟨s, hs, eq⟩ := exists_of_queried m
  obtain rfl : c = s := by simpa using eq E h
  exact new (hs.elim (⟨_, ·, .inr rfl⟩) (⟨_, ·, .inl rfl⟩))

variable [Finite K] [Finite W]

theorem pr_agrees_eq_sum [Fintype W] (A : List (Equation K W)) (c : Side K W) :
    (unif (Cipher K W)).pr (Agrees A) = ∑ y, (unif (Cipher K W)).pr fun E => Agrees A E ∧ oracleOf E c.query = y := by
  simp only [Law.pr_eq_sum_fiber _ (Agrees A) fun E => oracleOf E c.query, and_comm]

/-- No answer is more likely than one that is still possible. -/
theorem pr_answer_le (new : c ∉ queried A) (y : W × W) {y' : W × W} (possible : c.opposite y' ∉ queried A) :
    ((unif (Cipher K W)).pr fun E => Agrees A E ∧ oracleOf E c.query = y) ≤
      (unif (Cipher K W)).pr fun E => Agrees A E ∧ oracleOf E c.query = y' := by
  -- Exchange the two blocks on the far side.
  let π (k : K) (d : Bool) : Equiv.Perm (W × W) := if k = c.key ∧ d = !c.forward then Equiv.swap y y' else Equiv.refl _
  let twist : Cipher K W ≃ Cipher K W := .piCongrRight fun k => (π k true).equivCongr (π k false)
  have twisted (E) (s : Side K W) (fixed : π s.key s.forward s.query.2.2 = s.query.2.2) :
      oracleOf (twist E) s.query = π s.key (!s.forward) (oracleOf E s.query) := by
    have : ∀ k d x, oracleOf (twist E) (k, d, π k d x) = π k (!d) (oracleOf E (k, d, x)) := by
      rintro k (_ | _) x <;> simp [oracleOf, bothWays, twist, Equiv.equivCongr]
    exact (congrArg (fun x => oracleOf (twist E) (s.key, s.forward, x)) fixed.symm).trans (this ..)
  rw [← pr_unif_equiv twist fun E => Agrees A E ∧ oracleOf E c.query = y']
  refine Law.pr_mono _ fun E ⟨agrees, answer⟩ => ⟨fun e he => ?_, by rw [twisted E c (by simp [π]), answer]; simp [π]⟩
  have fixed (k d x) (m : Side.ofQuery (k, d, x) ∈ queried A) : π k d x = x := by
    simp only [π]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact Equiv.swap_apply_of_ne_of_ne (fun e => agrees.across_not_mem new (by rwa [across, answer, ← e]))
        fun e => possible (e ▸ m)
    · rfl
  rw [across, twisted E e.1 (fixed _ _ _ ⟨e, he, .inl e.1.ofQuery_query.symm⟩), fixed _ _ _ ⟨e, he, .inr (agrees e he).symm⟩]
  exact agrees e he

/-- Each further equation that can hold does so with probability at least `1 / N²`. -/
theorem pr_agrees_le (G : List (Equation K W)) (h : Agrees (G ++ A) E) :
    (unif (Cipher K W)).pr (Agrees A) ≤ ((Nat.card W : ℝ) ^ 2) ^ G.length * (unif (Cipher K W)).pr (Agrees (G ++ A)) := by
  letI := Fintype.ofFinite W
  induction G with
  | nil => simp
  | cons e G ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 h
    rw [List.length_cons, pow_succ, mul_assoc]
    refine (ih rest).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [pr_agrees_eq_sum (G ++ A) e.1]
    refine (Finset.sum_le_sum (g := fun _ => (unif (Cipher K W)).pr (Agrees (e :: G ++ A))) fun y _ => ?_).trans
      (by simp [sq, Nat.card_eq_fintype_card])
    by_cases old : e.1 ∈ queried (G ++ A)
    · obtain ⟨s, -, eq⟩ := exists_of_queried old
      exact Law.pr_mono _ fun E' h' => List.forall_mem_cons.2 ⟨by rw [eq E' h'.1, ← eq E rest, first], h'.1⟩
    · exact (pr_answer_le old y (Agrees.across_not_mem rest old)).trans
        (Law.pr_mono _ fun E' h' => List.forall_mem_cons.2 ⟨by rw [across, h'.2]; exact first, h'.1⟩)

/-- While at most `N² / 2` sides have been queried, a new answer has a given inner word with probability at most `2 / N`. -/
theorem pr_lucky_le (new : c ∉ queried A) (x : W) {sides : Finset (Side K W)} (sub : queried A ⊆ sides)
    (few : 2 * sides.card ≤ Nat.card W ^ 2) :
    ((unif (Cipher K W)).pr fun E => Agrees A E ∧ (across E c).inner = x) ≤
      2 / Nat.card W * (unif (Cipher K W)).pr (Agrees A) := by
  letI := Fintype.ofFinite W
  have : Nonempty W := ⟨x⟩
  rw [Nat.card_eq_fintype_card] at few ⊢
  have pos : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  set p := fun y => (unif (Cipher K W)).pr fun E => Agrees A E ∧ oracleOf E c.query = y
  set possible := Finset.univ.filter fun y => ¬ c.opposite y ∈ sides
  have many : (Fintype.card W : ℝ) ^ 2 ≤ 2 * possible.card := by
    have total := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun y => c.opposite y ∈ sides
    have : (Finset.univ.filter fun y => c.opposite y ∈ sides).card ≤ sides.card :=
      Finset.card_le_card_of_injOn c.opposite (fun y hy => by simpa using hy) c.opposite_injective.injOn
    rw [Finset.card_univ, Fintype.card_prod, ← sq] at total
    exact_mod_cast (by simp only [possible]; omega : Fintype.card W ^ 2 ≤ 2 * possible.card)
  have each (y) : p y ≤ 2 * (unif (Cipher K W)).pr (Agrees A) / Fintype.card W ^ 2 := by
    have : possible.card * p y ≤ (unif (Cipher K W)).pr (Agrees A) := calc
      _ = ∑ _y ∈ possible, p y := by simp
      _ ≤ ∑ y' ∈ possible, p y' := Finset.sum_le_sum fun y' h => pr_answer_le new y fun m => (Finset.mem_filter.1 h).2 (sub m)
      _ ≤ ∑ y', p y' := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Law.pr_nonneg _ _
      _ = _ := (pr_agrees_eq_sum A c).symm
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left many (show 0 ≤ p y from Law.pr_nonneg _ _)]
  calc _ ≤ (unif (Cipher K W)).pr fun E => ∃ w, Agrees A E ∧ oracleOf E c.query = if c.forward then (x, w) else (w, x) :=
        Law.pr_mono _ fun E h => ⟨(across E c).outer, h.1, by
          rw [← h.2]; cases d : c.forward <;> simp [across, Side.opposite, Side.ofQuery, d]⟩
    _ ≤ _ := Law.pr_exists_le_card_mul_const _ fun w => each _
    _ = _ := by field_simp

/-! ## The value of a position -/

/-- The expectation of a payoff `Y` for an ideal cipher that satisfies the equations `A`. The checks in `failed` have been
presumed to fail, and a cipher for which one of them succeeds gets the full payoff 1. -/
def value (A : List (Equation K W)) (failed : Finset (Side K W × W)) (Y : Cipher K W → ℝ) : ℝ :=
  ((unif (Cipher K W)).ex fun E => if Agrees A E then if ∃ t ∈ failed, (across E t.1).inner = t.2 then 1 else Y E else 0) /
    (unif (Cipher K W)).pr (Agrees A)

variable {failed : Finset (Side K W × W)} {Y Y' : Cipher K W → ℝ}

theorem value_nil : value [] ∅ Y = (unif (Cipher K W)).ex Y := by
  simp [value, show Agrees (K := K) (W := W) [] = fun _ => True from funext fun _ => eq_true nofun]

theorem value_nonneg (h : ∀ E, 0 ≤ Y E) : 0 ≤ value A failed Y :=
  div_nonneg (Law.ex_nonneg _ _ fun E => by split_ifs <;> simp [h]) (Law.pr_nonneg _ _)

theorem value_one (h : Agrees A E) : value A failed (fun _ => 1) = 1 := by
  simp only [value, ite_self, ← Law.pr_eq]
  exact div_self (pr_unif_pos ⟨E, h⟩).ne'

theorem value_congr (h : ∀ E, Agrees A E → (∀ t ∈ failed, (across E t.1).inner ≠ t.2) → Y E = Y' E) :
    value A failed Y = value A failed Y' := by
  refine congrArg (· / _) (Law.ex_congr _ fun E => ?_)
  split_ifs with agrees lucky
  exacts [rfl, h E agrees fun t ht e => lucky ⟨t, ht, e⟩, rfl]

/-- Presuming that a check fails costs at most `2 / N`. -/
theorem value_insert_le [DecidableEq (Side K W × W)] (new : c ∉ queried A) {x : W} {sides : Finset (Side K W)}
    (sub : queried A ⊆ sides) (few : 2 * sides.card ≤ Nat.card W ^ 2) (nonneg : ∀ E, 0 ≤ Y E)
    (same : ∀ E, (across E c).inner ≠ x → Y' E = Y E) :
    value A (insert (c, x) failed) Y' ≤ value A failed Y + 2 / Nat.card W := by
  have lucky : ((unif (Cipher K W)).pr fun E => Agrees A E ∧ (across E c).inner = x) / (unif (Cipher K W)).pr (Agrees A) ≤
      2 / Nat.card W := div_le_of_le_mul₀ (Law.pr_nonneg _ _) (by positivity) (pr_lucky_le new x sub few)
  refine le_trans ?_ (add_le_add le_rfl lucky)
  rw [value, value, ← add_div, Law.pr_eq _ fun E => _ ∧ _, ← Law.ex_add]
  refine div_le_div_of_nonneg_right (Law.ex_mono _ fun E => ?_) (Law.pr_nonneg _ _)
  have := nonneg E
  have := same E
  simp only [Finset.mem_insert, exists_eq_or_imp]
  split_ifs <;> first | linarith | grind

/-- Suppose that a procedure picks `i` uniformly among those for which the cipher satisfies `l` further equations `G i`, which are
one in `N²ˡ`. Then it does at least as well as picking `i` uniformly and conditioning the cipher on `G i`. -/
theorem ex_value_le {I : Type} [Finite I] [Nonempty I] (G : I → List (Equation K W)) {l : ℕ} (length : ∀ i, (G i).length = l)
    (pick : Cipher K W → Law I)
    (uniform : ∀ E φ, (pick E).ex φ = ((Nat.card W : ℝ) ^ 2) ^ l * (unif I).ex fun i => if Agrees (G i) E then φ i else 0)
    {Y : I → Cipher K W → ℝ} (nonneg : ∀ i E, 0 ≤ Y i E) :
    ((unif I).ex fun i => value (G i ++ A) failed (Y i)) ≤ value A failed fun E => (pick E).ex fun i => Y i E := by
  set Z := fun i (E : Cipher K W) => if ∃ t ∈ failed, (across E t.1).inner = t.2 then 1 else Y i E
  have split (E) : (if Agrees A E then if ∃ t ∈ failed, (across E t.1).inner = t.2 then 1 else (pick E).ex (Y · E) else 0) =
      ((Nat.card W : ℝ) ^ 2) ^ l * (unif I).ex fun i => if Agrees (G i ++ A) E then Z i E else 0 := by
    have both (i) : Agrees (G i ++ A) E ↔ Agrees (G i) E ∧ Agrees A E := List.forall_mem_append
    by_cases agrees : Agrees A E
    · simp only [both, agrees, and_true, ite_true]
      rw [← uniform]
      simp only [Z]
      split_ifs <;> simp
    · simp [both, agrees]
  rw [value, Law.ex_congr _ split, Law.ex_const_mul, Law.ex_comm, ← Law.ex_const_mul, ← Law.ex_div_const]
  refine Law.ex_mono _ fun i => ?_
  by_cases possible : ∃ E, Agrees (G i ++ A) E
  swap; · simp [value, not_exists.1 possible]
  obtain ⟨E, agrees⟩ := possible
  have mass : 0 ≤ (unif (Cipher K W)).ex fun E => if Agrees (G i ++ A) E then Z i E else 0 :=
    Law.ex_nonneg _ _ fun E => by simp only [Z]; split_ifs <;> simp [nonneg]
  rw [value, div_le_div_iff₀ (pr_unif_pos ⟨E, agrees⟩) (pr_unif_pos ⟨E, (List.forall_mem_append.1 agrees).2⟩)]
  exact (mul_le_mul_of_nonneg_left (pr_agrees_le (G i) agrees) mass).trans (by rw [length]; exact le_of_eq (by ring))

/-- The side opposite to `c` with the words `x₆` and `x₇`. -/
def Side.far (c : Side K W) (x : W × W) : Side K W := ⟨!c.forward, c.key, x.2, x.1⟩

/-- In particular, querying the cipher does at least as well as choosing two uniform words for its answer. -/
theorem ex_value_query_le [Nonempty W] (c : Side K W) {Y : Side K W → Cipher K W → ℝ} (nonneg : ∀ s E, 0 ≤ Y s E) :
    ((unif W).ex fun x₆ => (unif W).ex fun x₇ => value ((c, c.far (x₆, x₇)) :: A) failed (Y (c.far (x₆, x₇)))) ≤
      value A failed fun E => Y (across E c) E := by
  letI := Fintype.ofFinite W
  have pos : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have far_eq (E) : c.far ((across E c).inner, (across E c).outer) = across E c := by
    cases d : c.forward <;> simp [Side.far, across, Side.opposite, Side.ofQuery, d]
  have uniform (E : Cipher K W) (φ : W × W → ℝ) : (Law.pure ((across E c).inner, (across E c).outer)).ex φ =
      ((Nat.card W : ℝ) ^ 2) ^ 1 * (unif (W × W)).ex fun x => if Agrees [(c, c.far x)] E then φ x else 0 := by
    rw [ex_unif, Finset.sum_eq_single ((across E c).inner, (across E c).outer)
      (fun x _ ne => ite_eq_right fun agrees => ne (by rw [show across E c = c.far x from agrees _ (.head _)]; rfl)) (by simp),
      ite_eq_left (by simp [Agrees, far_eq]), Law.ex_pure, Nat.card_eq_fintype_card, Fintype.card_prod]
    push_cast
    field_simp
  simpa only [Law.ex_pure, far_eq, ex_unif_pair, List.singleton_append] using
    ex_value_le (A := A) (failed := failed) (fun x => [(c, c.far x)]) (fun _ => rfl) _ uniform fun x => nonneg (c.far x)

end SixRounds.Six
