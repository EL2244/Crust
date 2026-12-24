import ShannonKEM.DecryptionFailures.NotCovered.AlteredBlocks
/-! This file bounds one term in the bound on the probability that no test pattern covers the
correct polynomial, the term with `j` erased or altered inner blocks and `n` blocks kept at their
best symbol. It considers the event that, with reliabilities compared only through the thresholds
`N.cuts`, one of the erased or altered blocks is at least as reliable as `x` of the kept blocks, and
two are at least as reliable as `y` of them, where `y ≤ x`. The main result, `term`, bounds the
probability of this event, weighted by a monotone function `f` that depends on the ranks in the
erased or altered blocks, by `draw N most j f` times a double sum over the thresholds. -/
noncomputable section
namespace ShannonKEM.ReedSolomon.Patterns
open Classical Counting ShannonKEM.Tables
variable {Ξ : Type} {N : Nums} {most : ℕ} {I S : Ξ → ℕ}
/-- The reliability of the block exceeds the first `k` thresholds. -/
def past (N : Nums) (S : Ξ → ℕ) : ℕ → Ξ → Prop
  | 0, _ => True
  | k + 1, x => N.cut k < S x
/-- The reliability of the block is at most threshold `k`, or there is no such threshold. -/
def low (N : Nums) (S : Ξ → ℕ) (k : ℕ) (x : Ξ) : Prop := N.cuts.length ≤ k ∨ S x ≤ N.cut k
/-- The first threshold that at least `x` of the blocks `B` do not exceed. -/
def kk (N : Nums) (S : Ξ → ℕ) (B : List Ξ) (x : ℕ) : ℕ := sInf {k | x ≤ ct (low N S k) B}
/-- There is such a threshold, if `B` has `x` blocks. -/
theorem kk_spec {B : List Ξ} {x : ℕ} (h : x ≤ B.length) : kk N S B x ≤ N.cuts.length ∧ x ≤ ct (low N S (kk N S B x)) B := by
  have all : N.cuts.length ∈ {k | x ≤ ct (low N S k) B} :=
    h.trans_eq (ct_all (fun _ => Or.inl le_rfl) B).symm
  exact ⟨Nat.sInf_le all, Nat.sInf_mem ⟨_, all⟩⟩
/-- A block that is at least as reliable as `x` of the blocks `B` exceeds all earlier thresholds. -/
theorem kk_past {B : List Ξ} {x : ℕ} {z : Ξ} (h : x ≤ ct (S · ≤ S z) B) : past N S (kk N S B x) z := by
  cases e : kk N S B x with
  | zero => trivial
  | succ k =>
    refine Nat.lt_of_not_le fun w => ?_
    have : kk N S B x ≤ k := Nat.sInf_le (Nat.le_trans h (ct_mono (fun y v => .inr (Nat.le_trans v w)) B))
    omega
theorem dyadic_nonneg (a s : ℕ) : (0 : ℚ) ≤ (a : ℚ) / (2 ^ s : ℕ) := by positivity
theorem v_top : N.v N.cuts.length = 1 := by
  rw [Nums.v, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_refl _), Rat.div_def]
  exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.2 (Nat.two_pow_pos _)))
theorem tele (y : ℕ → ℚ) (k : ℕ) : ∀ K, ∑ i ∈ Finset.range K, (y i - y (i + 1)) * ind (k ≤ i) = y (min k K) - y K
  | 0 => by simp
  | K + 1 => by
    rw [Finset.sum_range_succ, tele y k K]
    by_cases w : k ≤ K
    · rw [ind_pos w, show min k (K + 1) = min k K by omega]; keep; lin
    · rw [ind_neg w, show min k (K + 1) = K + 1 by omega, show min k K = K by omega]; keep; lin
/-- The factor y_k is the sum of the differences from `k` on. -/
theorem y_sum (j : ℕ) {k : ℕ} (h : k ≤ N.cuts.length) : N.y j k = ∑ i ∈ Finset.range (N.cuts.length + 1), (N.y j i - N.y j (i + 1)) * ind (k ≤ i) := by
  rw [tele, show min k _ = k by omega, Nums.y, ite_eq_right (Nat.lt_irrefl _)]; keep; lin
variable (ok : N.Ok most)
include ok
/-- A later threshold is met by more blocks, and has a larger bound V_k. -/
theorem rising {k k' : ℕ} (h : k ≤ k') : (∀ x, low N S k x → low N S k' x) ∧ (k' ≤ N.cuts.length → N.v k ≤ N.v k') := by
  induction h with
  | refl => exact ⟨fun _ => id, fun _ => Rat.le_refl⟩
  | @step i _ ih =>
    refine ⟨fun x w => ?_, fun w => Rat.le_trans (ih.2 (Nat.le_of_lt w)) (ok.2.2 i w).1⟩
    by_cases u : i + 1 < N.cuts.length
    · exact .inr (Nat.le_trans ((ih.1 x w).resolve_left (by omega)) ((ok.2.2 i (by omega)).2 u).1)
    · exact .inl (Nat.le_of_not_lt u)
/-- The factors y_k do not increase. -/
theorem y_fall (j : ℕ) : ∀ k, 0 ≤ N.y j k - N.y j (k + 1)
  | 0 => by
    simp only [Nums.y]; split
    · have := (NoiseLaw.m1_le (j * N.w 0)).2; keep this; lin
    · decide +kernel
  | k + 1 => by
    simp only [Nums.y]
    by_cases u : k + 1 < N.cuts.length
    · rw [ite_eq_left u, ite_eq_left (by omega)]
      have := NoiseLaw.le_m1 (Rat.le_trans (NoiseLaw.m1_le (j * N.w (k + 1))).1 (mul_le_mul_of_nonneg_left ((ok.2.2 k (by omega)).2 u).2 Rat.natCast_nonneg)) (NoiseLaw.m1_le _).2
      keep this; lin
    · rw [ite_eq_right u]; split
      · have : 0 ≤ NoiseLaw.m1 (j * N.w k) := NoiseLaw.le_m1 (Rat.mul_nonneg Rat.natCast_nonneg (dyadic_nonneg _ _)) (by decide)
        keep this; lin
      · decide +kernel
variable [Fintype Ξ] [Nonempty Ξ] (h : Facts I S most N)
include h
/-- Asking one block of nonzero rank to exceed `k` thresholds, and two to exceed `k'`, gains the
factors y_k and y_k'. -/
theorem marks {f} (m : Mono f) (j : ℕ) {k k' : ℕ} (a : k ≤ N.cuts.length) (b : k' ≤ N.cuts.length) :
    (ex (¬ I · = 0) j fun r => ind (1 ≤ ct (past N S k) r ∧ 2 ≤ ct (past N S k') r) * f (r.map (cl most I))) ≤ N.y j k * N.y j k' * draw N most j f := by
  have h0 : Thin N most I (fun _ => True) 1 := ⟨by decide, fun l x y => by simp only [and_true, Rat.one_mul]; exact (h.1 l x y).1⟩
  have c (k) (a : k ≤ N.cuts.length) : N.y j k = 1 ∨ ∃ c, Thin N most I (past N S k) c ∧ N.y j k = j * c := by
    cases k with
    | zero => exact .inl rfl
    | succ k =>
      rw [Nums.y, ite_eq_left (show k < _ from a), NoiseLaw.m1, min_def]; split
      · exact .inr ⟨_, ⟨(dyadic_nonneg _ _), fun l x y => (h.1 l x y).2 k a⟩, rfl⟩
      · exact .inl rfl
  rcases c k a with e | ⟨c1, t, e⟩ <;> rcases c k' b with e' | ⟨c2, t', e'⟩ <;> rw [e', e]
  · rw [Rat.one_mul, Rat.one_mul]
    exact Rat.le_trans (ex_le fun r _ => Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (ind_le_one _) (m.1 _)) (le_of_eq (Rat.one_mul _))) (m0 ok h0 j f m)
  · rw [Rat.one_mul]
    exact Rat.le_trans (ex_le fun r _ => Rat.mul_le_mul_of_nonneg_right (ind_le fun w => Nat.le_of_lt w.2) (m.1 _)) (m1 ok h0 t' j f m)
  · rw [Rat.mul_one]
    exact Rat.le_trans (ex_le fun r _ => Rat.mul_le_mul_of_nonneg_right (ind_le fun w => w.1) (m.1 _)) (m1 ok h0 t j f m)
  · exact m2 ok h0 t t' j f m
omit ok h in
/-- The event of one term, weighted by `f`. Judged by the thresholds, one of the blocks `A` is as
reliable as `x` of the blocks `B`, and two are as reliable as `y` of them. -/
def Ev (N : Nums) (S : Ξ → ℕ) (x y : ℕ) (f : List Ξ → ℚ) (A B : List Ξ) : ℚ := ind (x ≤ B.length) * (ind (1 ≤ ct (past N S (kk N S B x)) A ∧ 2 ≤ ct (past N S (kk N S B y)) A) * f A)
/-- The bound on one term: a factor for the ranks of the `j` blocks, and one for the reliabilities. -/
theorem term {f} (m : Mono f) (j n : ℕ) {x y : ℕ} (q : y ≤ x) : (ex (I · = 0) n fun B => ex (¬ I · = 0) j fun A => Ev N S x y (fun r => f (r.map (cl most I))) A B) ≤
    draw N most j f * (∑ k ∈ Finset.range (N.cuts.length + 1), ∑ k' ∈ Finset.range (N.cuts.length + 1), (N.y j k - N.y j (k + 1)) * (N.y j k' - N.y j (k' + 1)) * both (N.v k) (N.v (min k k')) n x y) := by
  have d := draw_nn ok j m.1
  have v (k) (w : k ≤ N.cuts.length) : (Pr fun z => I z = 0 ∧ low N S k z) ≤ N.v k := by
    by_cases u : k < N.cuts.length
    · exact Rat.le_trans (avg_le fun z => ind_le fun w => ⟨w.1, w.2.resolve_left (by omega)⟩) (h.2 k u)
    · rw [show k = N.cuts.length by omega, v_top]; exact avg_le_const fun _ => ind_le_one _
  have δ (k k') := Rat.mul_nonneg (y_fall ok j k) (y_fall ok j k')
  refine Rat.le_trans ?_ (mul_le_mul_of_nonneg_left (sum_range_le _ fun k a => sum_range_le _ fun k' b => mul_le_mul_of_nonneg_left (idles (dyadic_nonneg _ _) ((rising (S := S) ok (Nat.min_le_left k k')).2 (by omega))
    (v_top (N := N) ▸ (rising (S := S) ok (by omega)).2 (Nat.le_refl _)) (rising ok (Nat.min_le_left k k')).1 (v k (by omega)) (v (min k k') (by omega)) n x y) (δ k k')) d)
  simp only [← ex_mul, ← ex_sum_range]
  refine ex_le fun B _ => ?_
  simp only [Ev, ex_mul]
  by_cases w : x ≤ B.length
  · have a := kk_spec (N := N) (S := S) w
    have b := kk_spec (N := N) (S := S) (Nat.le_trans q w)
    rw [ind_pos w, Rat.one_mul]
    refine Rat.le_trans (marks ok h m j a.1 b.1) (Rat.le_trans (le_of_eq (Rat.mul_comm ..)) (mul_le_mul_of_nonneg_left ?_ d))
    rw [y_sum j a.1, Rat.mul_comm, Finset.mul_sum]
    refine sum_range_le _ fun k _ => ?_
    rw [y_sum j b.1, Rat.mul_comm, Finset.mul_sum]
    refine sum_range_le _ fun k' _ => Rat.le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (ind_le (p := kk N S B x ≤ k ∧ kk N S B y ≤ k') fun u => ?_) (δ k k'))
    · rw [ind_and]; keep; lin
    · have a := Nat.le_trans a.2 (ct_mono (rising ok u.1).1 B)
      refine ⟨a, ?_⟩
      rcases Nat.le_total k k' with o | o
      · rw [Nat.min_eq_left o]; omega
      · rw [Nat.min_eq_right o]; exact Nat.le_trans b.2 (ct_mono (rising ok u.2).1 B)
  · rw [ind_neg w, Rat.zero_mul]
    exact Rat.mul_nonneg d (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun k' _ => Rat.mul_nonneg (δ k k') (ind_nonneg _))
end ShannonKEM.ReedSolomon.Patterns
