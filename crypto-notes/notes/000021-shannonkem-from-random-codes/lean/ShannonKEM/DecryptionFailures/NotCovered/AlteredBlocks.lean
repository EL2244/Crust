import ShannonKEM.DecryptionFailures.NotCovered.CorrectBlocks
/-! This file treats the erased or altered blocks, here the inner blocks whose rank `I x` is
nonzero. Given tail bounds on the bit length of a rank, `m0` shows that `draw` bounds the
expectation of a nonnegative monotone function of the capped bit lengths of `j` independent ranks,
on the event that all of them are nonzero. Given such tail bounds on the events `q` and `q'` too,
`m1` multiplies the bound by `j * c` if some block must also satisfy `q`, and `m2` by a further
`j * c'` if in addition at least two blocks must satisfy `q'`. -/
noncomputable section
namespace ShannonKEM.ReedSolomon.Patterns
open Classical Counting ShannonKEM.Tables
variable {Ξ : Type} {N : Nums} {most : ℕ} {I : Ξ → ℕ} {q q' : Ξ → Prop} {c c' : ℚ}
/-- A nonnegative function of a list of bit lengths that does not fall when one of them grows. -/
def Mono (f : List ℕ → ℚ) : Prop := (∀ r, 0 ≤ f r) ∧ ∀ s a b r, a ≤ b → f (s ++ a :: r) ≤ f (s ++ b :: r)
theorem Mono.cons {f} (h : Mono f) (l : ℕ) : Mono fun r => f (l :: r) := ⟨fun _ => h.1 _, fun s => h.2 (l :: s)⟩
/-- Longer ranks stay over the budget. -/
theorem over_mono (e eta c : ℕ) : Mono fun r => ind (Over e eta most c r) := ⟨fun _ => ind_nonneg _, fun s a b r h => ind_le fun ⟨l, x, y, z, w⟩ => ⟨l, x, y, by
  simp only [List.countP_append, List.countP_cons, decide_eq_true_eq] at z ⊢
  split at z <;> split <;> omega, w.imp_right fun w => by
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at w ⊢
  omega⟩⟩
theorem draw_le (ok : N.Ok most) : ∀ j {f g : List ℕ → ℚ}, (∀ r, f r ≤ g r) → draw N most j f ≤ draw N most j g
  | 0, _, _, h => h _
  | j + 1, _, _, h => sum_range_le _ fun l _ => mul_le_mul_of_nonneg_left (draw_le ok j fun _ => h _) (by have : N.t (l + 2) ≤ _ := ok.2.1 (l + 1) (by omega); keep this; lin)
theorem draw_nn (ok : N.Ok most) : ∀ j {f : List ℕ → ℚ}, (∀ r, 0 ≤ f r) → 0 ≤ draw N most j f
  | 0, _, h => h _
  | j + 1, f, h => by
    have := sum_range_le (f := fun _ => 0) (most + 1) fun l _ => Rat.mul_nonneg (show 0 ≤ N.t (l + 1) - N.t (l + 2) by have : N.t (l + 2) ≤ _ := ok.2.1 (l + 1) (by omega); keep this; lin) (draw_nn ok j fun r => h ((l + 1) :: r))
    rwa [sum_range_const, Rat.mul_zero] at this
/-- The constant `c` is nonnegative, and for each `l` from 1 to `most + 1`, the probability that
`q x` holds and the rank `I x` has bit length at least `l` is at most `c * N.t l`. -/
def Thin (N : Nums) (most : ℕ) (I : Ξ → ℕ) (q : Ξ → Prop) (c : ℚ) : Prop := 0 ≤ c ∧ ∀ l, 1 ≤ l → l ≤ most + 1 → (Pr fun x => l ≤ Nat.size (I x) ∧ q x) ≤ c * N.t l
theorem len_pos {i : ℕ} : 1 ≤ Nat.size i ↔ ¬ i = 0 := Nat.size_pos.trans Nat.pos_iff_ne_zero
/-- Summation by parts: bounds on the tails of the bit length bound the mean of any increasing
function of it. This is the paper's "Dominance". -/
theorem parts (h : Thin N most I q c) {φ : ℕ → ℚ} (φ0 : ∀ l, 0 ≤ φ l) (φ1 : ∀ l, φ l ≤ φ (l + 1)) : ∀ K, K ≤ most → (avg fun x => ind (¬ I x = 0) * (ind (q x) * φ (min (Nat.size (I x)) (K + 1)))) ≤
    c * ((∑ l ∈ Finset.range K, (N.t (l + 1) - N.t (l + 2)) * φ (l + 1)) + N.t (K + 1) * φ (K + 1))
  | 0, _ => by
    refine Rat.le_trans (le_of_eq ?_) (Rat.le_trans (mul_le_mul_of_nonneg_left (h.2 1 (by omega) (by omega)) (φ0 1)) (by rw [Finset.sum_range_zero, Nat.zero_add]; keep; lin))
    rw [Pr, ← avg_mul]
    refine avg_congr fun x => ?_
    rw [ind_and, ← len_pos]
    by_cases w : 1 ≤ Nat.size (I x)
    · rw [show min (Nat.size (I x)) (0 + 1) = 1 by omega]; keep; lin
    · rw [ind_neg w]; keep; lin
  | K + 1, k => by
    refine Rat.le_trans (le_of_eq ?_) (Rat.le_trans (add_le_add (parts h φ0 φ1 K (by omega)) (mul_le_mul_of_nonneg_left (h.2 (K + 2) (by omega) (by omega))
      (show 0 ≤ φ (K + 2) - φ (K + 1) from sub_nonneg.2 (φ1 (K + 1)))))
      (by rw [Finset.sum_range_succ, show K + 1 + 1 = K + 2 from rfl]; keep; lin))
    rw [Pr, ← avg_mul, ← avg_add]
    refine avg_congr fun x => ?_
    rw [ind_and, ← len_pos]
    by_cases w : K + 2 ≤ Nat.size (I x)
    · rw [show min (Nat.size (I x)) (K + 1 + 1) = K + 2 by omega, show min (Nat.size (I x)) (K + 1) = K + 1 by omega, ind_pos w, ind_pos (show 1 ≤ _ by omega)]; keep; lin
    · rw [show min (Nat.size (I x)) (K + 1 + 1) = min (Nat.size (I x)) (K + 1) by omega, ind_neg w]; keep; lin
/-- The bit length of the rank, cut off at `most + 1`. -/
def cl (most : ℕ) (I : Ξ → ℕ) (x : Ξ) : ℕ := min (Nat.size (I x)) (most + 1)
/-- One more block, which must also satisfy `q`, costs one more draw and the factor `c`. -/
theorem step (ok : N.Ok most) (h : Thin N most I q c) {f} (m : Mono f) (j : ℕ) :
    (avg fun x => ind (¬ I x = 0) * (ind (q x) * draw N most j fun r => f (cl most I x :: r))) ≤ c * draw N most (j + 1) f := by
  refine Rat.le_trans (parts h (φ := fun l => draw N most j fun r => f (l :: r)) (fun _ => draw_nn ok j fun _ => m.1 _) (fun l => draw_le ok j fun r => m.2 [] _ _ r (by omega)) most (Nat.le_refl _)) (le_of_eq ?_)
  rw [draw, Finset.sum_range_succ, show N.t (most + 2) = 0 by rw [Nums.t, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by have := ok.1; omega), Rat.div_def]; exact Rat.zero_mul _]
  keep; lin
variable [Fintype Ξ] (ok : N.Ok most) (h0 : Thin N most I (fun _ => True) 1)
include ok h0
/-- The bit lengths of `j` blocks with nonzero rank are dominated by `j` independent draws. -/
theorem m0 : ∀ j f, Mono f → (ex (¬ I · = 0) j fun r => f (r.map (cl most I))) ≤ draw N most j f
  | 0, f, _ => le_of_eq ex_zero
  | j + 1, f, m => by
    have := step ok h0 m j
    simp only [ind_pos trivial, Rat.one_mul] at this
    rw [ex_succ]
    exact Rat.le_trans (avg_le fun x => mul_le_mul_of_nonneg_left (m0 j _ (m.cons _)) (ind_nonneg _)) this
/-- If one of the `j` blocks must satisfy `q`, a union bound gives the factor `j c`. -/
theorem m1 (h : Thin N most I q c) : ∀ j f, Mono f → (ex (¬ I · = 0) j fun r => ind (1 ≤ ct q r) * f (r.map (cl most I))) ≤ j * c * draw N most j f
  | 0, f, _ => by rw [ex_zero, ind_neg (by simp [ct_nil]), Rat.zero_mul]; exact le_of_eq (by show _ = (0 : ℚ) * _ * _; keep; lin)
  | j + 1, f, m => by
    rw [ex_succ, Nat.cast_succ]
    refine Rat.le_trans ?_ (Rat.le_trans (add_le_add (step ok h m j) (mul_le_mul_of_nonneg_left (step ok h0 m j) (mul_nonneg j.cast_nonneg h.1))) (by keep; lin))
    rw [← avg_mul, ← avg_add]
    refine avg_le fun x => Rat.le_trans (mul_le_mul_of_nonneg_left (Rat.le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (m0 ok h0 j _ (m.cons (cl most I x))) (ind_nonneg (q x))) (m1 h j _ (m.cons (cl most I x))))) (ind_nonneg _)) (by rw [ind_pos trivial]; keep; lin)
    rw [← ex_mul, ← ex_add]
    refine ex_le fun r _ => ?_
    rw [← Rat.add_mul]
    exact Rat.mul_le_mul_of_nonneg_right (ind_or fun w => by rw [ct_cons] at w; split at w; exact .inl ‹_›; exact .inr w) (m.1 _)
/-- If one block must satisfy `q` and two must satisfy `q'`, the conditions fall on two different
blocks, and both factors appear. -/
theorem m2 (h : Thin N most I q c) (h' : Thin N most I q' c') : ∀ j f, Mono f → (ex (¬ I · = 0) j fun r => ind (1 ≤ ct q r ∧ 2 ≤ ct q' r) * f (r.map (cl most I))) ≤ j * c * (j * c') * draw N most j f
  | 0, f, _ => by rw [ex_zero, ind_neg (by simp [ct_nil]), Rat.zero_mul]; exact le_of_eq (by show _ = (0 : ℚ) * _ * _ * _; keep; lin)
  | j + 1, f, m => by
    have a := Rat.mul_nonneg (Rat.natCast_nonneg (a := j)) h.1
    have b := Rat.mul_nonneg (Rat.natCast_nonneg (a := j)) h'.1
    have d := Rat.mul_nonneg (Rat.mul_nonneg h.1 h'.1) (draw_nn ok (j + 1) m.1)
    rw [ex_succ, Nat.cast_succ]
    refine Rat.le_trans ?_ (Rat.le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (step ok h m j) b) (add_le_add (mul_le_mul_of_nonneg_left (step ok h' m j) a) (mul_le_mul_of_nonneg_left (step ok h0 m j) (Rat.mul_nonneg a b)))) d) (le_of_eq (by keep; lin)))
    rw [Rat.add_zero, ← avg_mul, ← avg_mul, ← avg_mul, ← avg_add, ← avg_add]
    refine avg_le fun x => Rat.le_trans (mul_le_mul_of_nonneg_left (Rat.le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (m1 ok h0 h' j _ (m.cons (cl most I x))) (ind_nonneg (q x)))
      (add_le_add (mul_le_mul_of_nonneg_left (m1 ok h0 h j _ (m.cons (cl most I x))) (ind_nonneg (q' x))) (m2 h h' j _ (m.cons (cl most I x)))))) (ind_nonneg _)) (le_of_eq (by rw [ind_pos trivial]; keep; lin))
    rw [← ex_mul, ← ex_mul, ← ex_add, ← ex_add]
    refine ex_le fun r _ => ?_
    rw [← Rat.mul_assoc, ← Rat.mul_assoc, ← Rat.add_mul, ← Rat.add_mul, ← ind_and, ← ind_and]
    refine Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (ind_or fun w => ?_) (add_le_add Rat.le_refl (ind_or id))) (m.1 _)
    simp only [ct_nil, ct_cons] at w
    by_cases u : q x
    · exact .inl ⟨u, by split at w <;> split at w <;> omega⟩
    · rw [ite_eq_right u] at w
      split at w
      · exact .inr (.inl ⟨‹_›, w.1⟩)
      · exact .inr (.inr w)
end ShannonKEM.ReedSolomon.Patterns
