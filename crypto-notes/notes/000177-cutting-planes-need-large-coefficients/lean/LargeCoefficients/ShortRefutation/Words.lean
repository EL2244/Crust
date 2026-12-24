import LargeCoefficients.ShortRefutation.Calculus
import LargeCoefficients.Formula.Size
import LargeCoefficients.Background.Binary
/-!
# Reasoning about words with large coefficients (Lemmas 5.3 and 5.4)

Each group of clauses of the formula is turned, in `O(K)` lines, into a single line about the numbers that its words stand
for.
-/
namespace LargeCoefficients
open ProofSystems Finset
variable {V : Type} {K : ℕ}

/-- The linear form `∑ 2ⁱ Aᵢ`. -/
def word (A : Word V K) : Form V := fun x => ∑ i, 2 ^ i.val * lit (A i) true x

theorem word_succ (A : Word V (K + 1)) (x) : word A x = lit (A 0) true x + 2 * word (Fin.tail A) x := by
  simp [word, Fin.sum_univ_succ, Fin.tail, mul_sum, pow_succ', mul_assoc]

theorem word_mem (A : Word V K) (x) : 0 ≤ word A x ∧ word A x < 2 ^ K := by
  induction K with
  | zero => simp [word]
  | succ K ih =>
    have := ih (Fin.tail A)
    have := lit_mem (A 0) true x
    rw [word_succ]; omega

theorem abs_word_sub_le (P Q : Word V K) (x) : |word Q x - word P x| ≤ 2 ^ K := by
  have := word_mem P x
  have := word_mem Q x
  exact abs_le.2 (by omega)

/-- The carries cancel in a weighted sum. -/
theorem sum_carries (d : Fin (K + 1) → ℤ) :
    ∑ i : Fin K, 2 ^ i.val * (d i.castSucc - 2 * d i.succ) = d 0 - 2 ^ K * d (Fin.last K) := by
  have first := Fin.sum_univ_succ fun i => 2 ^ i.val * d i
  have last := Fin.sum_univ_castSucc fun i => 2 ^ i.val * d i
  simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last, pow_succ, mul_assoc] at first last
  simp only [mul_sub, sum_sub_distrib]
  linarith

/-- An equation `f = 0` is the two lines `sign t * f ≥ 0`. -/
def sign (t : Bool) : ℤ := if t then 1 else -1

namespace Derives
variable [DecidableEq V] {Φ : CNF V} {known : Set (Form V)}

theorem unit {v : V} {b : Bool} (h : [(v, b)] ∈ Φ) (t : Bool) :
    Derives Φ known (fun x => sign t * (lit v true x - b.toNat)) 3 3 := by
  obtain rfl | rfl := Bool.eq_or_eq_not t b
  · exact (clause h).as (fun x => by cases t <;> simp [sign, lit_false]) le_rfl le_rfl
  · exact (bound v !b).as (fun x => by cases b <;> simp [sign, lit_false]) (by omega) (by omega)

/-- One position of an addition: the fourteen clauses give `a + b + c = s + 2d`. -/
theorem of_fullAdder {a b c s d : V} (h : fullAdder a b c s d ⊆ Φ) (t : Bool) :
    Derives Φ known (fun x => lit a t x + lit b t x + lit c t x - lit s t x - 2 * lit d t x) 140 256 := by
  have h := conj_subset.1 h t
  simp only [List.cons_subset] at h
  obtain ⟨ab, only_a, bc, only_b, ca, only_c, abc, -⟩ := h
  have carry := ((((clause (known := known) ab).add (clause bc)).add (clause ca)).add (bound d !t)).div 2 1
    (fun x => lit a t x + lit b t x + lit c t x - 2 * lit d t x) (by omega) fun x => by simp [lit_not]; ring
  have both {a b c : V} (ab : [(a, t), (b, t), (d, !t)] ∈ Φ) (ca : [(c, t), (a, t), (d, !t)] ∈ Φ)
      (only_a : [(a, t), (b, !t), (c, !t), (s, !t)] ∈ Φ) :
      Derives Φ known (fun x => lit a t x - lit s t x - lit d t x + 1) 31 26 :=
    (((((clause ab).add (clause ca)).add (clause only_a)).add (bound d !t)).add ((bound s !t).mul 2 two_pos)).div 3 2 _
      (by omega) fun x => by simp [lit_not]; ring
  have all := ((both ab ca only_a).add (both bc ab only_b)).add (both ca bc only_c)
  exact ((((carry.mul 4 (by omega)).add (clause abc)).add (all.mul 2 two_pos)).div 7 6 _ (by omega)
    fun x => by simp [lit_not]; ring).weaken (by simp) (by simp)

variable [Nonempty V] {A B S P Q : Word V K} {d : Word V (K + 1)} {σ : V}

/-- **Lemma 5.3.** The clauses `[A + B = S]` give the equation `A + B = S`. -/
theorem of_adder (h : adder A B S d ⊆ Φ) (t : Bool) :
    Derives Φ known (fun x => sign t * (word A x + word B x - word S x)) (142 * K + 13) (262 * 2 ^ K) := by
  simp only [adder, List.append_subset, List.cons_subset, conj_subset] at h
  obtain ⟨⟨first, last, -⟩, positions⟩ := h
  have pos : (0 : ℤ) < 2 ^ K := by positivity
  refine (((weighted (fun i => of_fullAdder (positions i) t) (by omega)).add (unit first !t)).add
    ((unit last t).mul _ pos)).as (fun x => ?_) (by omega) (by omega)
  have position (i : Fin K) : 2 ^ i.val * (lit (A i) t x + lit (B i) t x + lit (d i.castSucc) t x - lit (S i) t x -
      2 * lit (d i.succ) t x) = sign t * (2 ^ i.val * lit (A i) true x + 2 ^ i.val * lit (B i) true x -
      2 ^ i.val * lit (S i) true x + 2 ^ i.val * (lit (d i.castSucc) true x - 2 * lit (d i.succ) true x)) := by
    cases t <;> simp [sign, lit_false] <;> ring
  simp only [position, ← mul_sum, sum_add_distrib, sum_sub_distrib, sum_carries fun i => lit (d i) true x, word]
  cases t <;> simp [sign] <;> ring

theorem of_constant {n : ℕ} (h : constant A n ⊆ Φ) (hn : n < 2 ^ K) (t : Bool) :
    Derives Φ known (fun x => sign t * (word A x - n)) (5 * K + 4) (3 * 2 ^ K) := by
  refine (weighted (fun i => unit (conj_subset.1 h i (.head _)) t) (by omega)).as (fun x => ?_) le_rfl le_rfl
  conv_rhs => rw [← ofBits_testBit_of_lt hn]
  simp only [word, ofBits_eq_sum, Nat.cast_sum, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun i _ => by push_cast; ring

theorem of_bitwiseLE {b : ℕ} (h : bitwiseLE b P Q ⊆ Φ) :
    Derives Φ known (fun x => word Q x - word P x) (7 * K + 4) (5 * 2 ^ K) := by
  have each (i) : Derives Φ known (fun x => lit (Q i) true x - lit (P i) true x) 5 5 := by
    have h := conj_subset.1 h i
    split at h
    · exact (clause (h (.head _))).as (fun x => by simp [lit_false]; ring) le_rfl le_rfl
    · exact ((clause (h (.head _))).add (bound (Q i) true)).as (fun x => by simp [lit_false]; ring) le_rfl (by simp)
  exact (weighted each (by omega)).as (fun x => by simp [word, mul_sub]) le_rfl le_rfl

/-- `[A + B = S]` gives `S ≥ A`. -/
theorem le_of_adder (h : adder A B S d ⊆ Φ) : Derives Φ known (fun x => word S x - word A x) (145 * K + 18) (264 * 2 ^ K) :=
  ((of_adder h false).add (weighted (fun i => (bound (B i) true).weaken le_rfl one_le_two) le_rfl)).as
    (fun x => by simp [sign, word]; ring) (by omega) (by omega)

/-- If moreover `B = 0` in the case `σ = t`, then `A ≥ S` in that case. -/
theorem ge_of_adder {t : Bool} (h : adder A B S d ⊆ Φ) (zero : zeroIf σ t B ⊆ Φ) :
    Derives Φ known (fun x => word A x - word S x + 2 ^ K * lit σ (!t) x) (149 * K + 20) (268 * 2 ^ K) := by
  have pos : (0 : ℤ) < 2 ^ K := by positivity
  refine (((of_adder h true).add (weighted (n := 5) (B := 5) (fun i => clause (conj_subset.1 zero i (.head _)))
    (by omega))).add (bound σ !t)).as (fun x => ?_) (by omega) (by omega)
  have ones := sum_carries (K := K) fun _ => -lit σ (!t) x
  simp only [show ∀ a : ℤ, -a - 2 * -a = a from fun a => by ring] at ones
  simp [sign, word, lit_false, mul_add, mul_sub, sum_add_distrib, ones]
  ring

/-- **Lemma 5.4.** If `Q ≥ P` in each of the cases `σ = 0` and `σ = 1`, then `Q ≥ P`. Cutting planes has no rule for
combining cases. But the claim for the words without their lowest bit gives `Q - P ≥ -1`, and with that a coefficient 1 will
do for `σ`. -/
theorem of_cases (h : ∀ t, (fun x => word Q x - word P x + 2 ^ K * lit σ t x) ∈ known) :
    Derives Φ known (fun x => word Q x - word P x) (28 * K + 4) (8 * (2 ^ K) ^ 2) := by
  induction K generalizing known with
  | zero => exact zero.as (by simp [word]) le_rfl (by omega)
  | succ K ih =>
    have pos : (1 : ℤ) ≤ 2 ^ K := one_le_pow₀ one_le_two
    have square : (2 : ℤ) ^ K ≤ (2 ^ K) ^ 2 := le_self_pow₀ pos two_ne_zero
    have case {more} (sub : known ⊆ more) (t) := reuse (Φ := Φ) (4 * 2 ^ K) (sub (h t)) fun x => by
      have := _root_.abs_le.1 (abs_word_sub_le P Q x)
      rw [_root_.abs_le, lit]; split <;> omega
    -- Halve both cases, and apply induction to the words without their lowest bit.
    have high {more} (sub : known ⊆ more) (t) : Derives Φ more
        (fun x => word (Fin.tail Q) x - word (Fin.tail P) x + 2 ^ K * lit σ t x) 5 (8 * (2 ^ (K + 1)) ^ 2) :=
      ((((case sub t).add (bound (Q 0) false)).add (bound (P 0) true)).div 2 1 _ (by omega)
        fun x => by simp only [word_succ, lit_false]; ring).weaken le_rfl (by rw [pow_succ 2 K]; linarith)
    refine ((high .rfl true).cut <| (high (by grind) false).cut <|
      ((ih (P := Fin.tail P) (Q := Fin.tail Q) (by simp)).weaken le_rfl (by rw [pow_succ 2 K]; linarith)).cut
        (n := 18) ?_).weaken (by omega) le_rfl
    generalize eq : insert (fun x => word (Fin.tail Q) x - word (Fin.tail P) x) (_ : Set (Form V)) = more
    have tails := reuse (Φ := Φ) (known := more) _ (eq ▸ Set.mem_insert ..) (abs_word_sub_le (Fin.tail P) (Fin.tail Q))
    -- This gives `Q - P + 1 ≥ 0`. Add `2 ^ (K + 1) - 1` times that line to each case and divide: the literal of `σ`
    -- now has coefficient 1, and the two cases add up to `2 (Q - P) + 1 ≥ 0`.
    have near := ((tails.mul 2 two_pos).add (bound (Q 0) true)).add (bound (P 0) false)
    have small (t) := ((case (by grind) t).add (near.mul (2 * 2 ^ K - 1) (by omega))).div (2 * 2 ^ K) (2 * 2 ^ K - 1)
      (fun x => word Q x - word P x + lit σ t x) (by omega) fun x => by simp only [word_succ, lit_false (P 0)]; ring
    exact (((small true).add (small false)).div 2 1 _ (by omega) fun x => by rw [lit_false]; ring).weaken le_rfl
      (by rw [pow_succ 2 K]; linarith)

end Derives
end LargeCoefficients
