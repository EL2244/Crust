import ShannonKEM.DecryptionFailures.OneBlock.Moments.TwoCodewords
import ShannonKEM.DecryptionFailures.OneBlock.Moments.Computation
/-! This file shows that the steps of a computation on packed numbers, each of which holds a
sequence in digits of `B` bits, give upper bounds on the exact rational sums that they stand for.
Here `Up B u n x` says that `u` holds a sequence whose first `n` entries are at least those of `x`.
The main results are `cross_ok` and `cut_ok` for convolutions, `had_ok` for termwise products with
the distribution `pt` of a sum of independent variables, and `below_ok` for the probability `be`
that a sum of independent binomial variables is below a given value. -/
noncomputable section
namespace ShannonKEM.Slots
open Classical Counting ReedSolomon NoiseLaw NoiseLaw.Packed ShannonKEM.Tables ShannonKEM.Tables.Metrics
variable {α : Type} {B W K N n hi lo l G e r : ℕ} {u v : NoiseLaw.V} {x y γ μ f : ℕ → ℚ} {g : ℕ → ℕ} {X : Src}
/-- The packed table `u` holds upper bounds on the first `n` values of `x`. -/
def Up (B : ℕ) (u : NoiseLaw.V) (n : ℕ) (x : ℕ → ℚ) : Prop := ∃ A, NoiseLaw.Has B u A ∧ ∀ i, i < n → x i ≤ A i
theorem Up.mono (h : Up B u n x) (q : ∀ i, i < n → y i ≤ x i) : Up B u n y := h.imp fun _ h => ⟨h.1, fun i a => Rat.le_trans (q i a) (h.2 i a)⟩
theorem Up.add : Up B u n x → Up B v n y → Up B (u.add v) n fun i => x i + y i
  | ⟨_, a, h⟩, ⟨_, b, k⟩ => ⟨_, a.add b, fun i q => by rw [Rat.natCast_add]; exact add_le_add (h i q) (k i q)⟩
theorem Up.take : Up B u n x → Up B (u.take (B * n)) n x
  | ⟨_, a, h⟩ => ⟨_, a.take n, fun i q => by rw [ite_eq_left q]; exact h i q⟩
theorem fv_eq (k : NoiseLaw.V → α) : fv u k = k u := by rw [fv, NoiseLaw.force_eq, NoiseLaw.force_eq]
theorem lit_eq (x : ℕ) : lit x = ⟨x, x⟩ := NoiseLaw.force_eq ..
theorem sh_nn (h : ∀ i, 0 ≤ x i) (a i : ℕ) : 0 ≤ sh x a i := by unfold sh; split; exact Rat.le_refl; exact h _
theorem sh_up {a i : ℕ} (h : a ≤ i → x (i - a) ≤ y (i - a)) : sh x a i ≤ sh y a i := by unfold sh; split; exact Rat.le_refl; exact h (by omega)
theorem sh_mul (c : ℚ) (a i : ℕ) : sh (fun j => c * x j) a i = c * sh x a i := by unfold sh; split; exact (Rat.mul_zero _).symm; rfl
/-- The convolution of two tables of upper bounds bounds the convolution. -/
theorem Up.conv (z : ∀ i, 0 ≤ y i) : Up B u n x → Up B v N y → Up B (V.conv B n u v) N fun i => ∑ j ∈ Finset.range n, x j * sh y j i
  | ⟨A, a, h⟩, ⟨A', b, k⟩ => ⟨_, a.conv b n, fun i q => by
    rw [cv, ns_eq]
    refine sum_range_le _ fun j p => Rat.le_trans (mul_le_mul (h j p) (sh_up (y := (A' ·)) fun _ => k _ (by omega)) (sh_nn z ..) Rat.natCast_nonneg) (le_of_eq ?_)
    unfold sh; split; exact Rat.mul_zero _; exact (Rat.natCast_mul ..).symm⟩
theorem pk_succ (f : ℕ → NoiseLaw.V) (k : ℕ) : pk f K hi (k + 1) lo = if lo + 2 ^ k < hi then (pk f K hi k lo).add ((pk f K hi k (lo + 2 ^ k)).shl (K * 2 ^ k)) else pk f K hi k lo := by
  simp only [← Nat.blt_eq, ← Bool.cond_eq_ite]; exact NoiseLaw.force_eq (lo + 2 ^ k) fun m => cond (m.blt hi) ((pk f K hi k lo).add ((pk f K hi k m).shl (K * 2 ^ k))) (pk f K hi k lo)
/-- Tables that are packed side by side keep their bounds, at offsets `W` entries apart. -/
theorem pk_ok {f : ℕ → NoiseLaw.V} {x : ℕ → ℕ → ℚ} (hK : K = B * W) : ∀ k lo, lo < hi → (∀ j, lo ≤ j → j < hi → Up B (f j) n (x j)) →
    ∃ A, NoiseLaw.Has B (pk f K hi k lo) A ∧ ∀ j i, j < 2 ^ k → lo + j < hi → i < n → x (lo + j) i ≤ A (W * j + i)
  | 0, lo, q, h => (h lo (Nat.le_refl _) q).imp fun A h => ⟨h.1, fun j i a _ c => by rw [show j = 0 by omega, Nat.mul_zero, Nat.zero_add]; exact h.2 i c⟩
  | k + 1, lo, q, h => by
    obtain ⟨A, a, p⟩ := pk_ok hK k lo q h
    rw [pk_succ]; split
    · obtain ⟨A', b, s⟩ := pk_ok hK k _ ‹_› fun j w => h j (Nat.le_trans (Nat.le_add_right ..) w)
      refine ⟨_, by rw [show K * 2 ^ k = B * (W * 2 ^ k) by rw [hK, Nat.mul_assoc]]; exact a.add (b.shl _), fun j i c d e => ?_⟩
      by_cases w : j < 2 ^ k
      · exact Rat.le_trans (p j i w d e) (Rat.natCast_le_natCast.2 (Nat.le_add_right ..))
      · obtain ⟨j, rfl⟩ := Nat.le.dest (Nat.not_lt.1 w)
        rw [← Nat.add_assoc, Nat.mul_add, Nat.add_assoc (W * _), ite_eq_right (by omega), Nat.add_sub_cancel_left]
        exact Rat.le_trans (s j i (by omega) (by omega) e) (Rat.natCast_le_natCast.2 (Nat.le_add_left ..))
    · exact ⟨A, a, fun j i _ d => p j i (by omega) d⟩
theorem lit_ok (c : ℕ) : Up B (lit c) n fun i => (if i = 0 then c else 0 : ℕ) := ⟨_, lit_eq c ▸ has_pt c, fun _ _ => Rat.le_refl⟩
/-- The table of `g` bounds whatever `g` bounds. -/
theorem vec_ok (q : 0 < n ∧ n ≤ 2048) (h : ∀ i, i < n → x i ≤ g i) : Up B (vec B n g) n x :=
  (pk_ok (n := 1) (Nat.mul_one B).symm 11 0 q.1 fun j _ _ => lit_ok (g j)).imp fun A p => ⟨p.1, fun i a => Rat.le_trans (h i a) (by simpa using p.2 i 0 (by omega) (by omega) (by decide))⟩
/-- One product by a sparse table of the numbers `g` adds up shifted multiples of `v`. -/
theorem prod_ok {A : ℕ → ℕ} (h : NoiseLaw.Has B v A) : ∀ k lo, Up B (prod (pk (fun i => lit (g i)) (B * W) n k lo) v) N fun i => ∑ j ∈ Finset.range (2 ^ k), if lo + j < n then g (lo + j) * sh (A ·) (W * j) i else 0
  | 0, lo => ⟨_, by show NoiseLaw.Has B (prod (lit (g lo)) v) _; rw [lit_eq]; exact h.mul _, fun i _ => by
    dsimp only; rw [Nat.pow_zero, Finset.sum_range_one]; split; exact le_of_eq (Rat.natCast_mul ..).symm; exact Rat.natCast_nonneg⟩
  | k + 1, lo => by
    rw [pk_succ, Nat.pow_succ, Nat.mul_two]; simp only [Finset.sum_range_add]; split
    · obtain ⟨A1, a, p⟩ := prod_ok h k lo
      obtain ⟨A2, b, s⟩ := prod_ok h k (lo + 2 ^ k)
      refine ⟨_, (a.add (b.shl (W * 2 ^ k))).mono ?_ (Nat.le_of_eq (Nat.add_mul ..).symm), fun i q => ?_⟩
      · simp only [prod, V.add, V.shl, Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm v.x]
      · rw [Rat.natCast_add]
        refine add_le_add (p i q) ?_
        simp only [Nat.mul_add, sh_add, ← Nat.add_assoc]
        split
        · rw [sum_range_congr (g := fun _ => 0) _ fun j _ => by rw [sh, ite_eq_left ‹i < W * 2 ^ k›, Rat.mul_zero, ite_self], sum_range_const, Rat.mul_zero]; exact Rat.le_refl
        · exact Rat.le_trans (le_of_eq (sum_range_congr _ fun j _ => by rw [sh, ite_eq_right ‹¬ i < W * 2 ^ k›])) (s _ (by omega))
    · exact (prod_ok h k lo).mono fun i _ => by rw [sum_range_congr (g := fun _ => 0) (f := fun j => if lo + (2 ^ k + j) < n then _ else 0) _ fun j _ => ite_eq_right (by omega), sum_range_const, Rat.mul_zero, Rat.add_zero]
/-- So `cross` bounds a convolution over the index of a family of tables. -/
theorem cross_ok {Q : ℕ → NoiseLaw.V} {x : ℕ → ℕ → ℚ} (q : n ≤ 2048 ∧ lo < hi ∧ hi ≤ 2048) (h : ∀ j, lo ≤ j → j < hi → Up B (Q j) W (x j)) : ∃ R : ℕ → NoiseLaw.V,
    (∀ d, d < hi → lo = 0 ∨ lo + n ≤ d + 1 → Up B (R d) W fun i => ∑ j ∈ Finset.range n, g j * sh (fun c => sh (x c) (e * j) i) j d) ∧ ∀ k : _ → α, cross B W e n lo hi g Q k = k R := by
  obtain ⟨A, a, p⟩ := pk_ok (W := W) rfl 11 lo q.2.1 h
  obtain ⟨A', b, s⟩ := (prod_ok (g := g) (W := W + e) (n := n) (N := W * (hi - lo)) a 11 0).take
  refine ⟨_, fun d c w => Up.take ⟨_, b.shr (W * (d - lo)), fun i t => Rat.le_trans ?_ (s _ ?_)⟩, fun k => fv_eq _⟩
  · obtain ⟨r, o⟩ := Nat.le.dest q.1
    dsimp only
    rw [show 2 ^ 11 = n + r from o.symm, Finset.sum_range_add, sum_range_congr (g := fun _ => 0) r fun j _ => ite_eq_right (by omega), sum_range_const, Rat.mul_zero, Rat.add_zero]
    refine sum_range_le _ fun j z => ?_
    rw [Nat.zero_add, ite_eq_left z]
    refine mul_le_mul_of_nonneg_left ?_ Rat.natCast_nonneg
    have n0 := sh_nn (x := (A ·)) (fun _ => Rat.natCast_nonneg) ((W + e) * j) (W * (d - lo) + i)
    rw [sh]; split; exact n0
    rw [sh]; split; exact n0
    obtain ⟨m, rfl⟩ : ∃ m, d = lo + (j + m) := ⟨d - lo - j, by omega⟩
    rw [Nat.add_sub_cancel_left, Nat.mul_add, Nat.add_mul, sh, ite_eq_right (by omega), show lo + (j + m) - j = lo + m by omega, show W * j + W * m + i - (W * j + e * j) = W * m + (i - e * j) by omega]
    exact p _ _ (by omega) (by omega) (by omega)
  · have := Nat.mul_le_mul_left W (show d - lo + 1 ≤ hi - lo by omega)
    rw [Nat.mul_succ] at this; omega
theorem I_sum_range : ∀ n (f : ℕ → ℕ → ℚ), (I l μ n fun s => ∑ i ∈ Finset.range N, f s i) = ∑ j ∈ Finset.range N, I l μ n (f · j)
  | 0, _ => rfl
  | n + 1, f => by simp only [I, I_sum_range n, M, Finset.mul_sum]; exact Finset.sum_comm
/-- The mass of the value `y` for a sum of `n` terms, the paper's ψ_n(y). -/
def pt (l : ℕ) (μ : ℕ → ℚ) (n y : ℕ) : ℚ := I l μ n fun s => ind (s = y)
/-- The probability that `n` fresh strings have a total weight below `y`, the paper's β_n(y - 1). -/
def be (l n y : ℕ) : ℚ := I l (bin l) n fun s => ind (s < y)
theorem be_nn (y : ℕ) : 0 ≤ be l n y := I_nn (fun _ => div_nn ..) fun _ => ind_nonneg _
/-- A weighted sum over `n` terms, grouped by their total. -/
theorem I_pt (h : ∀ x, 0 ≤ μ x) (f : ℕ → ℚ) : I l μ n f ≤ ∑ y ∈ Finset.range (n * l + 1), pt l μ n y * f y := by
  simp only [pt, ← I_mul', ← I_sum_range, Rat.mul_comm (ind _)]
  exact I_le h n fun s q => by rw [sum_range_mul_ind, ite_eq_left (by omega)]
theorem pt_sh (k d : ℕ) : (I l μ n fun s => ind (k + s = d)) = sh (pt l μ n) k d := by
  unfold sh; split
  · exact (congrArg _ (funext fun s => ind_neg (by omega))).trans I_zero
  · exact congrArg _ (funext fun s => ind_congr (by omega))
theorem be_sh (k d : ℕ) : (I l (bin l) n fun s => ind (k + s < d)) = sh (be l n) k d := by
  unfold sh; split
  · exact (congrArg _ (funext fun s => ind_neg (by omega))).trans I_zero
  · exact congrArg _ (funext fun s => ind_congr (by omega))
/-- `cut` bounds a sum over `n` components whose total shifts `x` and is weighted by `γ`. -/
theorem cut_ok (h : ∀ x, 0 ≤ μ x) (z : ∀ i, 0 ≤ x i) (a : Up B u (n * l + 1) fun y => pt l μ n y * γ y) (b : Up B v N x) : Up B (cut B (n * l + 1) N u v) N fun y => I l μ n fun j => γ j * sh x j y :=
  ((a.conv z b).mono fun y _ => by simpa only [Rat.mul_assoc] using I_pt h fun j => γ j * sh x j y).take
/-- The source `X` passes its check and has the masses `μ` on the weights up to `l`. -/
def Good (X : Src) (G l : ℕ) (μ : ℕ → ℚ) : Prop := X.fit G = true ∧ X.l = l ∧ μ = fun x => (X.x x : ℚ) / (2 ^ X.s : ℕ)
theorem Good.nn (h : Good X G l μ) (x) : 0 ≤ μ x := h.2.2 ▸ div_nn ..
/-- Repeated convolution of the scaled masses bounds the sum over `n` terms. -/
theorem rows_le {σ : ℚ} (z : ∀ x, 0 ≤ μ x) (h : ∀ i, i < l + 1 → μ i * σ ≤ g i) (σ0 : 0 ≤ σ) : ∀ n f, (∀ i, 0 ≤ f i) → I l μ n f * σ ^ n ≤ ∑ d ∈ Finset.range (n * l + 1), rows g (fun i => if i = 0 then 1 else 0) (l + 1) n d * f d
  | 0, f, _ => by rw [Nat.zero_mul, Finset.sum_range_one, pow_zero, Rat.mul_comm]; exact Rat.le_refl
  | n + 1, f, q => by
    refine Rat.le_trans ?_ (conv_le (m := n * l) q _ _ (by rw [Nat.succ_mul n]; omega))
    rw [I, M, Rat.mul_comm, Finset.mul_sum]
    refine sum_range_le _ fun j a => Rat.le_trans (le_of_eq ?_) (mul_le_mul (h j a) (rows_le z h σ0 n _ fun _ => q _) (Rat.mul_nonneg (I_nn z fun _ => q _) (pow_nonneg σ0 _)) Rat.natCast_nonneg)
    rw [pow_succ]; grind
variable (h : Good X G l μ) (hn : n ≤ G)
include h hn
theorem Good.len : n * l + 1 ≤ 1024 := by
  obtain ⟨h, rfl, -⟩ := h
  have h := _root_.of_decide_eq_true h
  have := Nat.mul_le_mul (Nat.le_trans hn h.2.2.1) (Nat.le_of_lt_succ h.2.1); omega
/-- `X.tb` gives scaled upper bounds on the mass of any set of totals that lies between `i - m` and
`i`. -/
theorem tb_ok (m N r : ℕ) : ∃ g : ℕ → ℕ, (∀ i, i < N → ∀ p : ℕ → Prop, (∀ s, s ≤ n * l → p s → s ≤ i ∧ i ≤ s + m) → 2 ^ r * (I l μ n fun s => ind (p s)) ≤ g i) ∧ ∀ k : _ → α, X.tb n m N r k = k g := by
  refine ⟨_, fun i a p q => ?_, fun k => by rw [Src.tb, NoiseLaw.force_eq, NoiseLaw.force_eq, NoiseLaw.force_eq]⟩
  have z := h.nn
  obtain ⟨h, rfl, e⟩ := h
  have h := _root_.of_decide_eq_true h
  obtain ⟨A, b, s⟩ := vec_ok (B := X.b) (n := X.l + 1) (g := X.x) (by omega) fun _ _ => Rat.le_refl
  have c := rows_le z (σ := 2 ^ X.s) (g := A) (l := X.l)
    (fun i q => by simpa [e] using s i q) (two0 _) n _ fun s => ind_nonneg (p s)
  have d : dig X.b ((X.sums n m).take (X.b * N)).x i = _ := ((((b.rows (has_pt 1) _ n).conv (Has.one (k := ⟨X.b, 1, m, 0, 0⟩) h.1) _).take N) (h.2.2.2 n (by omega)) i).1
  replace c : _ ≤ (dig X.b ((X.sums n m).take (X.b * N)).x i : ℚ) := Rat.le_trans c (by
    rw [d]; dsimp only; rw [ite_eq_left a, cv, ns_eq]
    refine sum_range_le _ fun j w => ?_
    by_cases o : p j
    · have := q j (by omega) o
      rw [ind_pos o, ite_eq_right (by omega), un, ite_eq_left (by omega), Nat.mul_one, Rat.mul_one]
    · rw [ind_neg o, Rat.mul_zero]; exact Rat.natCast_nonneg)
  rw [← cast2, ← Nat.cast_pow, ← Nat.pow_mul] at c
  have σ0 := Nat.two_pow_pos (X.s * n)
  generalize dig _ _ _ = t at c ⊢; generalize 2 ^ (X.s * n) = σ at c σ0 ⊢
  refine Rat.le_of_mul_le_mul_right ?_ (Rat.natCast_pos.2 σ0)
  rw [Rat.mul_assoc]
  refine Rat.le_trans (mul_le_mul_of_nonneg_left c (two0 r)) ?_
  rw [← cast2, ← Rat.natCast_mul, ← Rat.natCast_mul, Nat.mul_comm]
  have := Nat.lt_div_mul_add (a := t * 2 ^ r + (σ - 1)) σ0
  exact Rat.natCast_le_natCast.2 (by omega)
/-- `X.had` bounds the products of the mass of `y` with `γ (d - y)`. -/
theorem had_ok (q : 0 < N ∧ N ≤ 2048) (z : ∀ j, 0 ≤ γ j) (a : ∀ j, j < N → γ j ≤ g j) : ∃ R : ℕ → NoiseLaw.V, (∀ d, d < N → Up B (R d) (n * l + 1) fun y => pt l μ n y * (2 ^ r * sh γ y d)) ∧ ∀ k : _ → α, X.had B n N r g k = k R := by
  have := h.len hn
  obtain ⟨m, p, e⟩ := tb_ok (α := α) h hn 0 (n * l + 1) r
  obtain ⟨R, s, e'⟩ := cross_ok (α := α) (B := B) (W := n * l + 1) (n := n * l + 1) (e := 1) (g := m) ⟨by omega, q⟩ fun j _ _ => lit_ok (g j)
  refine ⟨R, fun d c => (s d c (.inl rfl)).mono fun y w => ?_, fun k => by rw [Src.had, NoiseLaw.force_eq, h.2.1, e, e']⟩
  rw [← Rat.mul_assoc, Rat.mul_comm (pt ..)]
  refine Rat.le_trans (mul_le_mul (p y w _ (by omega)) (sh_up (y := (g ·)) fun _ => a _ (by omega)) (sh_nn z ..) Rat.natCast_nonneg) ?_
  refine Rat.le_trans (le_of_eq ((sum_range_mul_ind (fun y => m y * sh (g ·) y d) y _).trans (ite_eq_left w)).symm) (sum_range_le _ fun j _ => ?_)
  by_cases o : y = j
  · subst o; simp [ind, sh]
  · rw [ind_neg o, Rat.mul_zero]; exact Rat.mul_nonneg Rat.natCast_nonneg (sh_nn (fun _ => sh_nn (fun _ => Rat.natCast_nonneg) ..) ..)
omit h in
/-- `below` bounds `c` times the scaled binomial distribution function. -/
theorem below_ok (h : Good X G l (bin l)) (q : 0 < N ∧ N ≤ 2048) (c : ℕ) : ∃ β, Up B β N (fun y => c * (2 ^ r * be l n y)) ∧ ∀ k : _ → α, below X B n N r c k = k β := by
  obtain ⟨m, p, e⟩ := tb_ok (α := α) h hn N N r
  exact ⟨_, vec_ok q fun y w => Rat.le_trans (mul_le_mul_of_nonneg_left (p (y - 1) (by omega) _ (by omega)) Rat.natCast_nonneg) (le_of_eq (Rat.natCast_mul ..).symm), fun k => by rw [below, e, fv_eq]⟩
end ShannonKEM.Slots
