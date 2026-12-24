import DualDistance.Interpolation.Curve

/-!
# Leading terms

Let `t` and `w` satisfy the equation of the curve, in any algebra. The equation rewrites `w ^ r` as `t ^ (r + 1)`, which
has the same weight, plus something lighter. So the exponent of `w` can be kept below `r`, and up to lighter terms there
is at most one monomial of each weight.
-/

namespace DualDistance
open Filtration Submodule
variable {F R : Type} [Field F] [CommRing R] [Algebra F R] {r : ℕ} {t w : R}

theorem OnCurve.monomial_eq (h : OnCurve r t w) (i j : ℕ) :
    t ^ i * w ^ (j + r) = t ^ (i + (r + 1)) * w ^ j - t ^ i * w ^ (j + 1) := by
  rw [pow_add t, ← h]
  ring

/-- The monomials `tⁱ wʲ` with `j < r` span. -/
theorem OnCurve.weightIn_le (h : OnCurve r t w) (hr : 2 ≤ r) {U : Submodule F R} {c : ℤ}
    (reduced : ∀ i j : ℕ, j < r → r * i + (r + 1) * j ≤ c → t ^ i * w ^ j ∈ U) : weightIn F r t w c ≤ U := by
  refine ofPair_le fun i j hij => ?_
  induction j using Nat.strongRecOn generalizing i with
  | _ j ih =>
    obtain hj | hj := Nat.lt_or_ge j r
    · exact reduced i j hj hij
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have : (2 : ℤ) ≤ r := by exact_mod_cast hr
    push_cast at hij
    rw [h.monomial_eq]
    exact sub_mem (ih j (by omega) _ (by push_cast; linarith)) (ih (j + 1) (by omega) _ (by push_cast; nlinarith))

/-- Two monomials of the same weight differ by lighter terms. -/
theorem OnCurve.monomial_sub_mem (h : OnCurve r t w) (hr : 2 ≤ r) {i j i' j' : ℕ} {n : ℤ}
    (hn : r * i + (r + 1) * j = n) (hn' : r * i' + (r + 1) * j' = n) :
    t ^ i * w ^ j - t ^ i' * w ^ j' ∈ weightIn F r t w (n - 1) := by
  wlog le : i' + j' ≤ i + j generalizing i j i' j'
  · simpa using neg_mem (this hn' hn (by omega))
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le le
  have hr : (2 : ℤ) ≤ r := by exact_mod_cast hr
  have hk : (i + j : ℤ) = i' + j' + k := by exact_mod_cast hk
  obtain rfl : j' = j + k * r := by
    exact_mod_cast show (j' : ℤ) = j + k * r by linear_combination hn' - hn + r * hk
  obtain rfl : i = i' + k * (r + 1) := by
    exact_mod_cast show (i : ℤ) = i' + k * (r + 1) by push_cast at hk; linear_combination hk
  clear * - h hr hn'
  induction k generalizing i' with
  | zero => simp
  | succ k ih =>
    push_cast at hn' ih
    rw [show j + (k + 1) * r = j + k * r + r by ring, h.monomial_eq, ← sub_add,
      show i' + (k + 1) * (r + 1) = i' + (r + 1) + k * (r + 1) by ring]
    exact add_mem (ih (by push_cast; linarith)) (monomial_mem_ofPair (by push_cast; nlinarith))

theorem weightIn_neg_one : weightIn F r t w (-1) = ⊥ :=
  le_bot_iff.1 <| ofPair_le fun i j h => absurd (le_trans (by positivity) h : (0 : ℤ) ≤ -1) (by norm_num)

variable (F r t w) in
/-- Some scalar multiple of `f` is a monomial of weight `n` plus lighter terms. -/
def HasLeadingWeight (f : R) (n : ℕ) : Prop :=
  ∃ (i j : ℕ) (a : F), r * i + (r + 1) * j = (n : ℤ) ∧ t ^ i * w ^ j - a • f ∈ weightIn F r t w (n - 1)

theorem hasLeadingWeight_monomial {i j n : ℕ} (h : r * i + (r + 1) * j = (n : ℤ)) :
    HasLeadingWeight F r t w (t ^ i * w ^ j) n :=
  ⟨i, j, 1, h, by simp⟩

/-- An element of weight at most `n` is a combination of lighter elements and elements of leading weight `n`. -/
theorem weightIn_le_of_leading {U : Submodule F R} {n : ℕ} (lighter : weightIn F r t w (n - 1) ≤ U)
    (leading : ∀ i j : ℕ, r * i + (r + 1) * j = (n : ℤ) → t ^ i * w ^ j ∈ U) : weightIn F r t w n ≤ U :=
  ofPair_le fun i j h => h.eq_or_lt.elim (leading i j) fun h => lighter (monomial_mem_ofPair (by linarith))

namespace HasLeadingWeight
variable {f g : R} {m n : ℕ}

theorem mul (hf : HasLeadingWeight F r t w f m) (hg : HasLeadingWeight F r t w g n) :
    HasLeadingWeight F r t w (f * g) (m + n) := by
  obtain ⟨i, j, a, hm, hf⟩ := hf
  obtain ⟨i', j', b, hn, hg⟩ := hg
  refine ⟨i + i', j + j', a * b, by push_cast; linarith, ?_⟩
  rw [show t ^ (i + i') * w ^ (j + j') - (a * b) • (f * g) =
      (t ^ i * w ^ j - a • f) * (t ^ i' * w ^ j') + t ^ i * w ^ j * (t ^ i' * w ^ j' - b • g) -
        (t ^ i * w ^ j - a • f) * (t ^ i' * w ^ j' - b • g) by simp only [Algebra.smul_def, _root_.map_mul]; ring]
  refine sub_mem (add_mem (mul_mem_of_le _ hf (monomial_mem_ofPair hn.le) ?_)
    (mul_mem_of_le _ (monomial_mem_ofPair hm.le) hg ?_)) (mul_mem_of_le _ hf hg ?_) <;> omega

theorem pow (hf : HasLeadingWeight F r t w f n) (k : ℕ) : HasLeadingWeight F r t w (f ^ k) (n * k) := by
  induction k with
  | zero => exact ⟨0, 0, 1, by simp⟩
  | succ k ih => exact pow_succ f k ▸ ih.mul hf

/-- Together with the lighter elements, one element of leading weight `n` spans all those of weight at most `n`. -/
theorem weightIn_le (hf : HasLeadingWeight F r t w f n) (h : OnCurve r t w) (hr : 2 ≤ r) {U : Submodule F R}
    (lighter : weightIn F r t w (n - 1) ≤ U) (mem : f ∈ U) : weightIn F r t w n ≤ U := by
  obtain ⟨i', j', a, hn', hf⟩ := hf
  refine weightIn_le_of_leading lighter fun i j hn => ?_
  simpa using add_mem (lighter (add_mem (h.monomial_sub_mem hr hn hn') hf)) (U.smul_mem a mem)

end HasLeadingWeight

/-- Every nonzero element has a leading term. -/
theorem OnCurve.exists_hasLeadingWeight (h : OnCurve r t w) (hr : 2 ≤ r) {f : R} (ne : f ≠ 0) {c : ℕ}
    (hf : f ∈ weightIn F r t w (c - 1)) : ∃ n < c, HasLeadingWeight F r t w f n := by
  induction c with
  | zero => exact absurd (by simpa [weightIn_neg_one] using hf) ne
  | succ n ih =>
    rw [Nat.cast_succ, add_sub_cancel_right] at hf
    by_cases light : f ∈ weightIn F r t w (n - 1)
    · exact (ih light).imp fun _ => .imp_left Nat.lt_succ_of_lt
    obtain ⟨i, j, hn⟩ : ∃ i j : ℕ, r * i + (r + 1) * j = (n : ℤ) := by
      by_contra! none
      exact light (weightIn_le_of_leading le_rfl (fun i j hn => absurd hn (none i j)) hf)
    obtain ⟨g, hg, _, multiple, rfl⟩ := mem_sup.1 <|
      (hasLeadingWeight_monomial hn).weightIn_le h hr le_sup_left (mem_sup_right (mem_span_singleton_self _)) hf
    obtain ⟨a, rfl⟩ := mem_span_singleton.1 multiple
    have ha : a ≠ 0 := by rintro rfl; simp [hg] at light
    exact ⟨n, n.lt_succ_self, i, j, a⁻¹, hn, by simpa [smul_smul, ha] using neg_mem (smul_mem _ a⁻¹ hg)⟩

end DualDistance
