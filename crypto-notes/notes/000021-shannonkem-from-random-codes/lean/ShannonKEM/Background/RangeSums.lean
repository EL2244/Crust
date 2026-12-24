import ShannonKEM.Background.FixedWeight
/-! This file has rules for sums over a range and for the number `cn` of indices that have a given
property, and relates them to the binomial sums `Bn`. Its main result, `two`, shows that for
independent uniform samples, the numbers of occurrences of an event inside and outside a fixed set of
indices are independent and binomially distributed. The theorem `one` is the special case of a single
count over all the samples. -/
noncomputable section
namespace ShannonKEM.Counting
open Classical
variable {Ξ κ α β : Type} {u v : ℚ} {n : ℕ}
theorem sum_range_le {f g : ℕ → ℚ} (n : ℕ) (h : ∀ j, j < n → f j ≤ g j) : ∑ j ∈ Finset.range n, f j ≤ ∑ j ∈ Finset.range n, g j :=
  Finset.sum_le_sum fun j hj => h j (Finset.mem_range.1 hj)
theorem sum_range_congr {f g : ℕ → ℚ} (n : ℕ) (h : ∀ j, j < n → f j = g j) : ∑ j ∈ Finset.range n, f j = ∑ j ∈ Finset.range n, g j :=
  Finset.sum_congr rfl fun j hj => h j (Finset.mem_range.1 hj)
theorem sum_range_const (c : ℚ) (n : ℕ) : ∑ _ ∈ Finset.range n, c = n * c := by simp
theorem sum_range_mul_ind (f : ℕ → ℚ) (k n : ℕ) : ∑ j ∈ Finset.range n, f j * ind (k = j) = if k < n then f k else 0 := by
  simp [ind]
/-- The ratio of consecutive binomial coefficients, with the subtraction in the rational numbers. -/
theorem cast_choose_succ (n k : ℕ) : (n.choose (k + 1) : ℚ) * (k + 1) = n.choose k * (n - k) := by
  rcases le_or_gt k n with h | h
  · exact_mod_cast Nat.choose_succ_right_eq n k
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt h)]
/-- With both weights 1, the weight of the value `k` in a binomial sum is C(n, k). -/
theorem Bn_pt (n : ℕ) : ∀ k, (Bn 1 1 n fun j => ind (j = k)) = Nat.choose n k := by
  induction n with
  | zero => intro k; cases k <;> simp [Bn, Nat.choose, ind]
  | succ n ih =>
    intro k
    cases k with
    | zero => rw [Bn, ih, Bn_congr (g := fun _ => 0) n fun j _ => ind_neg (by omega), Bn_const, Nat.choose_zero_right, Nat.choose_zero_right]; ring
    | succ k => rw [Bn, ih, Bn_congr (g := fun j => ind (j = k)) n fun j _ => ind_congr (by omega), ih, Nat.choose_succ_succ', Nat.cast_add]; ring
theorem Bn_sum (f : ℕ → ℕ → ℚ) : ∀ K, (Bn u v n fun j => ∑ i ∈ Finset.range K, f j i) = ∑ i ∈ Finset.range K, Bn u v n fun j => f j i
  | 0 => by simp only [Finset.sum_range_zero, Bn_const, mul_zero]
  | K + 1 => by
    have := Bn_lin (u := u) (v := v) 1 n (fun j => ∑ i ∈ Finset.range K, f j i) fun j => f j K
    simp only [Finset.sum_range_succ, one_mul] at this ⊢; rw [this, Bn_sum f K]
/-- The number `pm u v n i` is the term of index `i` in the binomial sum for `(u + v) ^ n`. -/
def pm (u v : ℚ) (n i : ℕ) : ℚ := Nat.choose n i * (u ^ i * v ^ (n - i))
/-- The weight of the value `i` in a binomial sum. -/
theorem Bn_pm (i : ℕ) : (Bn u v n fun j => ind (j = i)) = pm u v n i := by
  rw [Bn_one, Bn_congr (g := fun j => (u ^ i * v ^ (n - i)) * ind (j = i)) n fun j _ => by
    by_cases h : j = i
    · rw [h]
    · rw [ind_neg h]; ring, Bn_mul, Bn_pt, pm]; ring
/-- The binomial sum of a function that is cut off at `K`, term by term. -/
theorem Bn_head (f : ℕ → ℚ) (K : ℕ) : (Bn u v n fun j => if j < K then f j else 0) = ∑ i ∈ Finset.range K, f i * pm u v n i := by
  rw [Bn_congr n fun j _ => (sum_range_mul_ind f j K).symm, Bn_sum]
  exact sum_range_congr K fun i _ => by rw [Bn_mul, Bn_pm]
/-- The successes in `N + M` trials are those in `N` trials plus those in `M` others. -/
theorem Bn_add (N : ℕ) : ∀ (M : ℕ) (f : ℕ → ℚ), Bn u v (N + M) f = Bn u v M fun w => Bn u v N fun i => f (i + w)
  | 0, _ => rfl
  | M + 1, f => by rw [← Nat.add_assoc, Bn, Bn_add N M, Bn_add N M, Bn]; rfl
/-- `L` is a mean: it has total mass one, and it is linear and monotone. -/
structure IsMean (L : (α → ℚ) → ℚ) : Prop where
  one : (L fun _ => 1) = 1
  add : ∀ f g, (L fun a => f a + g a) = L f + L g
  mul : ∀ c f, (L fun a => c * f a) = c * L f
  le : ∀ f g, (∀ a, f a ≤ g a) → L f ≤ L g
theorem IsMean.const {L : (α → ℚ) → ℚ} (h : IsMean L) (c : ℚ) : (L fun _ => c) = c := by
  simpa [h.one] using h.mul c fun _ => 1
theorem IsMean.sub {L : (α → ℚ) → ℚ} (h : IsMean L) (f g : α → ℚ) : (L fun a => f a - g a) = L f - L g :=
  eq_sub_of_add_eq (by simp [← h.add])
/-- For a probability `p`, the binomial sum is a mean. -/
theorem law_Bn {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) : IsMean (Bn p (1 - p) n) :=
  ⟨by simp [Bn_const], fun f g => by simpa only [Rat.one_mul] using Bn_lin 1 n f g,
   fun c f => Bn_mul c n f, fun _ _ h => Bn_le h0 (by linarith) n fun j _ => h j⟩

/-- The number of indices with the property `p`. -/
def cn (p : κ → Prop) : ℕ := Nat.card {j // p j}
theorem cn_eq [Fintype κ] (p : κ → Prop) : (cn p : ℚ) = ∑ j, ind (p j) := cast_card_subtype p
theorem cn_congr {p q : κ → Prop} (h : ∀ j, p j ↔ q j) : cn p = cn q := by rw [show p = q from funext fun j => propext (h j)]
theorem cn_nil (p : Fin 0 → Prop) : cn p = 0 := Nat.card_of_isEmpty
theorem cn_succ (p : Fin (n + 1) → Prop) : cn p = (cn fun j : Fin n => p j.succ) + if p 0 then 1 else 0 :=
  Rat.natCast_inj.1 (by rw [Rat.natCast_add, cn_eq, cn_eq, Fin.sum_univ_succ, ind, Rat.add_comm]; split <;> rfl)
theorem cn_le (p : Fin n → Prop) : cn p ≤ n := (Finite.card_subtype_le p).trans_eq (Nat.card_fin n)
theorem cn_true : (cn fun _ : Fin n => True) = n := by simp [cn]
/-- Count inside and outside the set `S` separately. -/
theorem cn_split [Finite κ] (p S : κ → Prop) : cn p = (cn fun j => S j ∧ p j) + cn fun j => ¬ S j ∧ p j :=
  have := Fintype.ofFinite κ
  Rat.natCast_inj.1 (by rw [Rat.natCast_add, cn_eq, cn_eq, cn_eq, ← Finset.sum_add_distrib]; exact Fintype.sum_congr _ _ fun j => by rw [ind_and, ind_and, ind_not]; ring)
theorem cn_not [Finite κ] (S : κ → Prop) : (cn fun j => ¬ S j) = Nat.card κ - cn S := by
  have := Fintype.ofFinite κ
  simp [cn]
/-- Renumbering the indices does not change a count. -/
theorem cn_bij (e : Fin n → κ) (e' : κ → Fin n) (h : ∀ i, e' (e i) = i) (h' : ∀ k, e (e' k) = k) (p : κ → Prop) :
    cn p = cn fun i => p (e i) :=
  (Nat.card_congr (Equiv.subtypeEquivOfSubtype ⟨e, e', h, h'⟩)).symm
variable [Finite Ξ] [Nonempty Ξ]
/-- Among independent samples, the numbers of times that `A` occurs inside and outside the set `S`
are independent and binomially distributed. -/
theorem two [Finite κ] (A : Ξ → Prop) (S : κ → Prop) (ψ : ℕ → ℕ → ℚ) :
    (avg fun G : κ → Ξ => ψ (cn fun j => S j ∧ A (G j)) (cn fun j => ¬ S j ∧ A (G j))) =
      Bn (Pr A) (1 - Pr A) (cn S) fun i => Bn (Pr A) (1 - Pr A) (cn fun j => ¬ S j) (ψ i) := by
  have key (n : ℕ) : ∀ (S : Fin n → Prop) (ψ : ℕ → ℕ → ℚ),
      (avg fun G : Fin n → Ξ => ψ (cn fun j => S j ∧ A (G j)) (cn fun j => ¬ S j ∧ A (G j))) =
      Bn (Pr A) (1 - Pr A) (cn S) fun i => Bn (Pr A) (1 - Pr A) (cn fun j => ¬ S j) (ψ i) := by
    induction n with
    | zero => intro S ψ; rw [avg_nil _ Fin.elim0]; simp only [cn_nil]; rfl
    | succ n ih =>
      intro S ψ
      rw [avg_cons, avg_comm]
      simp only [cn_succ (n := n), Matrix.cons_val_zero, Matrix.cons_val_succ]
      by_cases h : S 0 <;> simp only [h, true_and, false_and, _root_.not_true, not_false_iff, ite_true, ite_false, Nat.add_zero, Bn]
      · rw [← avg_ite]
        refine avg_congr fun x => ?_
        split
        · exact ih _ fun i => ψ (i + 1)
        · exact ih _ ψ
      · rw [Bn_lin, Bn_mul, ← avg_ite]
        refine avg_congr fun x => ?_
        split
        · exact ih _ fun i j => ψ i (j + 1)
        · exact ih _ ψ
  obtain ⟨n, -, e, e', h1, h2⟩ := equiv_fin κ
  rw [avg_reindex e e' h1 h2]
  simp only [cn_bij e e' h1 h2, h1]
  exact key n (fun i => S (e i)) ψ
/-- Among `n` independent samples, the number of times that `A` occurs is binomially distributed. -/
theorem one (A : Ξ → Prop) (φ : ℕ → ℚ) : (avg fun G : Fin n → Ξ => φ (cn fun j => A (G j))) = Bn (Pr A) (1 - Pr A) n φ := by
  have := two A (fun _ : Fin n => True) fun i _ => φ i
  simpa only [true_and, cn_true, cn_not, Nat.card_fin, Nat.sub_self, Bn] using this
end ShannonKEM.Counting
