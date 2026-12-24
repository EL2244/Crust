import RefutingSat.Dense.Walks.Pieces

/-!
# The linearity test (Lemma 10.10(b), "Unlikely moves")

Absorb three sublists of random letters that cancel, as in the test of Blum, Luby and Rubinfeld. A function that this
hardly changes lies almost wholly in heavy pieces, and there are few of those. Now split the function by one letter
after the other. A path to a heavy piece can only seldom take the branch with fewer heavy pieces below it. So at most
letters one half gets nearly everything, which means that the defect is small.
-/

noncomputable section
namespace RefutingSat.Dense.Walks
open Complexity Finset

variable {V I : Type} [Fintype V] [Nonempty V] [Fintype I] (H : System V I) {R : ℕ}

/-- Three sublists of `R` random letters, in which each letter occurs an even number of times. -/
def linearityTest (R : ℕ) : Law (Equation V) :=
  (unif (Fin R → V)).bind fun q => (unif (Fin R → F2)).bind fun ζ => (unif (Fin R → F2)).map fun ζ' =>
    ((word q ζ').reverse ++ (word q ζ ++ word q (ζ' + ζ)), 0)

theorem wrong_linearityTest (x : V → F2) : wrong x (linearityTest R) = 0 := by
  have cancel : ∀ a b : F2, a + (b + (a + b)) + 0 ≠ 0 ↔ False := by decide
  simp only [wrong, linearityTest, Law.pr_bind, Law.pr_map, residue, total_append, total_reverse, total_word_bits,
    dotProduct_add, cancel, Law.pr_false, Law.ex_const]

theorem load_linearityTest {g : V → ℝ} (h : ∀ a, 0 ≤ g a) : load g (linearityTest R) ≤ 3 * (R * (unif V).ex g) := by
  rw [← ex_sum_letters, ← Law.ex_const_mul]
  simp only [load, linearityTest, Law.ex_bind, Law.ex_map, total_append, total_reverse]
  refine Law.ex_mono _ fun q => Law.ex_le_const _ fun ζ => Law.ex_le_const _ fun ζ' => ?_
  linarith [total_word_le h q ζ, total_word_le h q ζ', total_word_le h q (ζ' + ζ)]

/-- Split `f` by the letters in turn, and add up the defects of all pieces at the letter that splits them. -/
def splitDefect : {R : ℕ} → (Fin R → V) → ((I → V) → ℝ) → ℝ
  | 0, _, _ => 0
  | _ + 1, q, f =>
    defect H f (q 0) + splitDefect (Fin.tail q) (half H (q 0) 0 f) + splitDefect (Fin.tail q) (half H (q 0) 1 f)

open Classical in
/-- How much of `f` lies in the pieces whose strings have the property `P`. -/
def share (q : Fin R → V) (P : (Fin R → F2) → Prop) (f : (I → V) → ℝ) : ℝ :=
  ∑ c, if P c then dot (piece H q c f) (piece H q c f) else 0

namespace Reversible
variable {H} (h : Reversible H)
include h

theorem share_le (q : Fin R → V) (P : (Fin R → F2) → Prop) (f : (I → V) → ℝ) : share H q P f ≤ dot f f :=
  le_trans (sum_le_sum fun c _ => by split_ifs <;> simp [dot_self_nonneg]) (h.sum_pieces_le q f)

open Classical in
/-- If `f` lies mostly in fewer than `2 ^ k` pieces, then its defects add up to little more than `2k`. -/
theorem splitDefect_le (q : Fin R → V) (P : (Fin R → F2) → Prop) (f : (I → V) → ℝ) (k : ℕ)
    (few : ∑ c, (if P c then 1 else 0) < 2 ^ k) :
    splitDefect H q f ≤ 2 * k * dot f f + R * (dot f f - share H q P f) := by
  induction R generalizing f k with
  | zero =>
    rw [splitDefect, Nat.cast_zero, zero_mul, add_zero]
    exact mul_nonneg (by positivity) (dot_self_nonneg f)
  | succ R ih =>
    have ih (b : F2) := ih (Fin.tail q) (fun c => P (Fin.cons b c)) (half H (q 0) b f)
    have le (b : F2) := h.share_le (Fin.tail q) (fun c => P (Fin.cons b c)) (half H (q 0) b f)
    have split : share H q P f = share H (Fin.tail q) (fun c => P (Fin.cons 0 c)) (half H (q 0) 0 f) +
        share H (Fin.tail q) (fun c => P (Fin.cons 1 c)) (half H (q 0) 1 f) := by
      rw [share, sum_cons]
      simp only [piece_cons, share]
    obtain ⟨difference, loss⟩ :
        dot f (act H [q 0] f) = dot (half H (q 0) 0 f) (half H (q 0) 0 f) - dot (half H (q 0) 1 f) (half H (q 0) 1 f) ∧
        0 ≤ dot f f - dot (half H (q 0) 0 f) (half H (q 0) 0 f) - dot (half H (q 0) 1 f) (half H (q 0) 1 f) := by
      simp only [half, bitSign_zero, bitSign_one, smul_dot, dot_smul, add_dot, dot_add, dot_comm (act H [q 0] f) f]
      constructor <;> linarith [h.contracts [q 0] f]
    have loss_R := mul_nonneg (Nat.cast_nonneg (α := ℝ) R) loss
    rw [splitDefect, Nat.cast_succ]
    rcases k with _ | k
    · have none : share H q P f = 0 := sum_eq_zero fun c mem => ite_eq_right fun hc =>
        few.not_ge ((ite_eq_left hc).ge.trans (single_le_sum (f := fun c => if P c then 1 else 0) (by simp) mem))
      rw [sum_cons] at few
      have first := ih 0 0 (by omega)
      have second := ih 1 0 (by omega)
      have := congrArg ((R : ℝ) * ·) (none.symm.trans split)
      simp only [Nat.cast_zero, none] at first second this ⊢
      linarith [defect_le_dot H f (q 0)]
    · -- The defect is at most about twice either half. Charge it to the half with fewer of the pieces.
      have loss_k := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) loss
      rw [sum_cons] at few
      rw [split, defect]
      by_cases light : ∑ c, (if P (Fin.cons 0 c) then 1 else 0) < 2 ^ k
      · have second := ih 1 (k + 1) (by omega)
        rw [Nat.cast_succ] at second ⊢
        linarith [ih 0 k light, le 0, le 1, neg_abs_le (dot f (act H [q 0] f))]
      · have first := ih 0 (k + 1) (by omega)
        rw [Nat.cast_succ] at first ⊢
        linarith [ih 1 k (by rw [pow_succ] at few; omega), le 0, le 1, le_abs_self (dot f (act H [q 0] f))]

/-- What lies outside the heavy pieces fails the test half of the time. -/
theorem ex_share_heavy (f : (I → V) → ℝ) :
    ((unif (Fin R → V)).ex fun q => dot f f - share H q (Heavy H q) f) ≤ 2 * energy H (linearityTest R) f := by
  rw [energy, linearityTest, Law.ex_bind, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun q => ?_
  simp only [Law.ex_bind, Law.ex_map, Law.ex_sub, Law.ex_const, act_append, h.dot_act (List.reverse _),
    List.reverse_reverse, parseval, Law.ex_sum, ← dot_piece]
  have : 2 * ∑ c, dot (piece H q c f) (piece H q c (piece H q c f)) ≤
      ∑ c, dot (piece H q c f) (piece H q c f) + share H q (Heavy H q) f := by
    rw [share, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun c mem => ?_
    generalize piece H q c f = g
    split_ifs with heavy
    · have := (single_le_sum (fun c _ => dot_self_nonneg (piece H q c g)) mem).trans (h.sum_pieces_le q g)
      linarith [two_mul_dot_le g (piece H q c g) 1]
    · linarith [not_lt.1 (not_exists.1 heavy g)]
  linarith [h.sum_pieces_le q f]

/-- **A function that passes the linearity test splits into pieces with small defects.** -/
theorem ex_splitDefect_le {Λ : ℕ} (few : Fintype.card V ^ Fintype.card I ≤ 2 ^ Λ) (f : (I → V) → ℝ) :
    (unif (Fin R → V)).ex (splitDefect H · f) ≤ 2 * (Λ + 3 : ℕ) * dot f f + R * (2 * energy H (linearityTest R) f) := by
  classical
  refine (Law.ex_mono _ fun q => h.splitDefect_le q (Heavy H q) f (Λ + 3) ?_).trans ?_
  · have := Nat.two_pow_pos Λ
    rw [← card_filter, pow_add]
    exact (card_heavy_le H q).trans_lt (by omega)
  · rw [Law.ex_add, Law.ex_const, Law.ex_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.ex_share_heavy f) R.cast_nonneg)

end Reversible

end RefutingSat.Dense.Walks
