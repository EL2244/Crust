import ShannonKEM.DecryptionFailures.Steps.BlockBounds
import ShannonKEM.Background.GroupedSums
/-! This file treats independent uniform inner blocks as a list, and `split` writes a mean over `n`
blocks as a binomial sum that separates the blocks that satisfy a property `p` from the others. The
main result, `idles`, is meant for the blocks kept at their best symbol: it bounds by
`both a b n x y` the probability that all `n` blocks satisfy `p`, at least `x` satisfy `q`, and at
least `y` satisfy a property `q'` that implies `q`. Here `a` and `b`, with `0 ≤ b ≤ a ≤ 1`, bound
the probabilities that one block satisfies `p` together with `q` and with `q'`, respectively. -/
noncomputable section
namespace ShannonKEM.ReedSolomon.Patterns
open Classical Counting ShannonKEM.Tables
variable {Ξ β : Type} {p q : Ξ → Prop} {n : ℕ} {G H : List Ξ → ℚ} {a b : ℚ}
/-- The blocks of a list that have the property `p`. -/
def flt (p : Ξ → Prop) (r : List Ξ) : List Ξ := r.filter (p ·)
/-- Their number. -/
def ct (p : Ξ → Prop) (r : List Ξ) : ℕ := r.countP (p ·)
theorem flt_cons (x : Ξ) (r : List Ξ) : flt p (x :: r) = if p x then x :: flt p r else flt p r := by
  simp [flt, List.filter_cons]
theorem ct_nil : ct p [] = 0 := rfl
theorem ct_cons (x : Ξ) (r : List Ξ) : ct p (x :: r) = ct p r + if p x then 1 else 0 := by
  simp [ct, List.countP_cons]
theorem ct_mono (h : ∀ x, p x → q x) (r : List Ξ) : ct p r ≤ ct q r :=
  List.countP_mono_left fun x _ => by simpa using h x
theorem ct_all (h : ∀ x, p x) (r : List Ξ) : ct p r = r.length := by simp [ct, h]
/-- Counting in a filtered list of blocks is counting their indices. -/
theorem ct_flt : ∀ {n : ℕ} (ξ : Fin n → Ξ), ct q (flt p (List.ofFn ξ)) = cn fun i => p (ξ i) ∧ q (ξ i)
  | 0, ξ => by rw [List.ofFn_zero, cn_nil]; rfl
  | n + 1, ξ => by
    rw [List.ofFn_succ, cn_succ, ← ct_flt, flt_cons]
    by_cases w : p (ξ 0)
    · rw [ite_eq_left w, ct_cons]; simp only [w, true_and]
    · rw [ite_eq_right w]; simp only [w, false_and, ite_false, Nat.add_zero]
theorem sum_flt (f : Ξ → ℕ) : ∀ {n : ℕ} (ξ : Fin n → Ξ), ((flt p (List.ofFn ξ)).map f).sum = ∑ i, if p (ξ i) then f (ξ i) else 0
  | 0, ξ => by rw [List.ofFn_zero]; rfl
  | n + 1, ξ => by
    rw [List.ofFn_succ, Fin.sum_univ_succ, ← sum_flt f, flt_cons]
    split
    · rfl
    · rw [Nat.zero_add]
/-- The mean of `G` over `n` independent uniform inner blocks, where an outcome counts as zero
unless all its blocks satisfy `p`. -/
def ex (p : Ξ → Prop) (n : ℕ) (G : List Ξ → ℚ) : ℚ := avg fun ξ : Fin n → Ξ => ind (∀ i, p (ξ i)) * G (List.ofFn ξ)
theorem ex_le (h : ∀ r, r.length = n → G r ≤ H r) : ex p n G ≤ ex p n H := avg_le fun _ => mul_le_mul_of_nonneg_left (h _ List.length_ofFn) (ind_nonneg _)
theorem ex_mul (c : ℚ) : ex p n (fun r => c * G r) = c * ex p n G := by
  rw [ex, ex, ← avg_mul]; exact avg_congr fun _ => by keep; lin
theorem ex_add : ex p n (fun r => G r + H r) = ex p n G + ex p n H := by
  rw [ex, ex, ex, ← avg_add]; exact avg_congr fun _ => Rat.mul_add ..
theorem ex_sum_range (G : List Ξ → ℕ → ℚ) (k : ℕ) : ex p n (fun r => ∑ i ∈ Finset.range k, G r i) = ∑ j ∈ Finset.range k, ex p n fun r => G r j := by
  simp only [ex, Finset.mul_sum, avg_sum]
theorem ex_avg (G : β → List Ξ → ℚ) : (avg fun x => ex p n (G x)) = ex p n fun r => avg fun x => G x r := by
  simp only [ex, ← avg_mul]; exact avg_comm _
theorem ex_zero' : ex p n (fun _ => 0) = 0 := by have := ex_mul (p := p) (n := n) (G := fun _ => 0) 0; rwa [Rat.zero_mul, Rat.zero_mul] at this
variable [Fintype Ξ]
theorem ex_zero : ex p 0 G = G [] := by rw [ex, avg_nil _ Fin.elim0, ind_pos fun i => i.elim0, Rat.one_mul, List.ofFn_zero]
/-- The first block is drawn first, and then the others. -/
theorem ex_succ : ex p (n + 1) G = avg fun x => ind (p x) * ex p n fun r => G (x :: r) := by
  rw [ex, avg_cons, avg_comm]
  refine avg_congr fun x => ?_
  rw [ex, ← avg_mul]
  exact avg_congr fun ξ => by simp only [List.ofFn_succ, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, ind_and, Rat.mul_assoc]
omit [Fintype Ξ] in
theorem Bn_avg : ∀ (n : ℕ) (f : β → ℕ → ℚ), (avg fun x => Bn 1 1 n (f x)) = Bn 1 1 n fun j => avg fun x => f x j
  | 0, _ => rfl
  | n + 1, f => by simp only [Bn, avg_add, avg_mul, Bn_avg n]
/-- A mean over `n` blocks is a binomial sum over the number `j` of those that violate `p`. The two
groups are then independent. -/
theorem split : ∀ (n : ℕ) (K : List Ξ → List Ξ → ℚ), (avg fun ξ : Fin n → Ξ => K (flt (¬ p ·) (List.ofFn ξ)) (flt p (List.ofFn ξ))) =
    Bn 1 1 n fun j => ex p (n - j) fun B => ex (¬ p ·) j fun A => K A B
  | 0, K => by rw [avg_nil _ Fin.elim0, List.ofFn_zero, Bn, ex_zero, ex_zero]; rfl
  | n + 1, K => by
    rw [avg_cons, avg_comm, Bn, Rat.one_mul, Rat.one_mul, Bn_congr (f := fun j => ex p (n + 1 - j) fun B => ex (¬ p ·) j fun A => K A B)
      (g := fun j => avg fun x => ind (p x) * ex p (n - j) fun B => ex (¬ p ·) j fun A => K A (x :: B)) n fun j h => by rw [show n + 1 - j = n - j + 1 by omega, ex_succ]]
    simp only [Nat.add_sub_add_right, ex_succ, ← ex_avg, ex_mul, ← Bn_avg, Bn_mul, ← avg_add, ← split n]
    refine avg_congr fun x => ?_
    simp only [List.ofFn_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, flt_cons]
    by_cases w : p x
    · simp only [w, _root_.not_true, ite_true, ite_false, ind_pos trivial, ind_neg (p := False) id, Rat.zero_mul, Rat.one_mul, Rat.zero_add]
    · simp only [w, not_false_iff, ite_true, ite_false, ind_pos trivial, ind_neg (p := False) id, Rat.zero_mul, Rat.one_mul, Rat.add_zero]
/-- Asking for fewer blocks makes the event more likely. -/
theorem both_mono (b0 : 0 ≤ b) (ba : b ≤ a) (a1 : a ≤ 1) : ∀ n x y x' y', x' ≤ x → y' ≤ y → 0 ≤ both a b n x y ∧ both a b n x y ≤ both a b n x' y'
  | 0, x, y, x', y', _, _ => by
    simp only [both]; split
    · rw [ite_eq_left (by omega)]; exact ⟨by decide, Rat.le_refl⟩
    · split; exact ⟨Rat.le_refl, by decide⟩; exact ⟨Rat.le_refl, Rat.le_refl⟩
  | n + 1, x, y, x', y', h, k => by
    have c : 0 ≤ a - b := by keep ba; lin
    have d : 0 ≤ 1 - a := by keep a1; lin
    have i := both_mono b0 ba a1 n (x - 1) (y - 1) (x' - 1) (y' - 1) (by omega) (by omega)
    have j := both_mono b0 ba a1 n (x - 1) y (x' - 1) y' (by omega) k
    have l := both_mono b0 ba a1 n x y x' y' h k
    exact ⟨Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg b0 i.1) (Rat.mul_nonneg c j.1)) (Rat.mul_nonneg d l.1), add_le_add (add_le_add (mul_le_mul_of_nonneg_left i.2 b0) (mul_le_mul_of_nonneg_left j.2 c)) (mul_le_mul_of_nonneg_left l.2 d)⟩
/-- If one block is of the two kinds with probabilities at most `a` and `b`, then the paper's Θ
bounds the probability that `n` blocks have `x` and `y` of these kinds. -/
theorem idles [Nonempty Ξ] {q' : Ξ → Prop} (b0 : 0 ≤ b) (ba : b ≤ a) (a1 : a ≤ 1) (s : ∀ x, q' x → q x) (h : (Pr fun x => p x ∧ q x) ≤ a) (h' : (Pr fun x => p x ∧ q' x) ≤ b) :
    ∀ n x y, (ex p n fun r => ind (x ≤ ct q r ∧ y ≤ ct q' r)) ≤ both a b n x y
  | 0, x, y => by rw [ex_zero, both]; split; exact ind_le_one _; exact le_of_eq (ind_neg (by simp only [ct_nil, ct_cons]; omega))
  | n + 1, x, y => by
    have i := both_mono b0 ba a1 n (x - 1) y (x - 1) (y - 1) (by omega) (by omega)
    have j := both_mono b0 ba a1 n x y (x - 1) y (by omega) (by omega)
    have k (x' y' z) (e : ∀ r, x ≤ ct q (z :: r) ∧ y ≤ ct q' (z :: r) → x' ≤ ct q r ∧ y' ≤ ct q' r) := Rat.le_trans (ex_le (p := p) fun r _ => ind_le (e r)) (idles b0 ba a1 s h h' n x' y')
    have k1 (z) := k (x - 1) (y - 1) z fun r => by simp only [ct_nil, ct_cons]; split <;> split <;> omega
    have k2 (z) (w : ¬ q' z) := k (x - 1) y z fun r => by simp only [ct_nil, ct_cons, ite_eq_right w]; split <;> omega
    have k3 (z) (w : ¬ q z) := k x y z fun r => by simp only [ct_nil, ct_cons, ite_eq_right w, ite_eq_right fun v => w (s z v)]; omega
    rw [ex_succ, both]
    generalize both a b n (x - 1) (y - 1) = A at *; generalize both a b n (x - 1) y = B at *; generalize both a b n x y = C at *
    obtain ⟨-, i⟩ := i
    obtain ⟨c, j⟩ := j
    refine Rat.le_trans (avg_le (g := fun z => C + ((B - C) * ind (p z ∧ q z) + (A - B) * ind (p z ∧ q' z))) fun z => ?_) ?_
    · by_cases w : p z
      · simp only [w, true_and, ind_pos trivial, Rat.one_mul]
        by_cases u : q' z
        · rw [ind_pos u, ind_pos (s z u)]; exact Rat.le_trans (k1 z) (by keep; lin)
        · by_cases v : q z
          · rw [ind_neg u, ind_pos v]; exact Rat.le_trans (k2 z u) (by keep; lin)
          · rw [ind_neg u, ind_neg v]; exact Rat.le_trans (k3 z v) (by keep; lin)
      · simp only [w, false_and, ind_neg (p := False) id, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]; exact c
    · rw [avg_add, avg_add, avg_mul, avg_mul, avg_const]
      exact Rat.le_trans (add_le_add Rat.le_refl (add_le_add (mul_le_mul_of_nonneg_left h (by keep j; lin)) (mul_le_mul_of_nonneg_left h' (by keep i; lin)))) (by keep; lin)
end ShannonKEM.ReedSolomon.Patterns
