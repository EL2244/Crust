import StaggeredTestLogChecker

/-! Checker for staggered_bound, part 2: high types and single sums. -/
open Finset
namespace SampledLists.SRow
open PinProtocolCounts
variable (r : SRow) (t ρ1 h1 h2 h3 : ℕ)
def hi (σ : ℕ) : Bool := allN (fun i => (fc (tb r.LU σ + i) fun u => fc (r.κ + 2 * σ + 1 - t) fun j =>
  fc (r.le + r.ln * u) fun p => fc (tb r.FT u) fun f =>
  (Nat.ble j (r.a - u) &&
    (Nat.ble (p + 4096 * h3) (f + 4096 * (r.L * (1 * (σ + u)))) &&
    Nat.ble (p + r.rp j (r.a - u) + 4096 * h2) (f + tb r.FT (r.a - u) + 4096 * (r.L * (2 * (σ + u)))))).toNat) == 1)
  (r.t0 - σ - tb r.LU σ)
def hs (σ : ℕ) : ℕ := sumN (fun i => fc (tb r.LU σ + i) fun u => 2 ^ ((r.z 2 0 0 σ u - 4096 * h1) / 4096 + 1))
  (r.t0 - σ - tb r.LU σ)
/-- C(n,y')/C(M,y) ≤ bb^r2 -/
def r2 (y' M y : ℕ) : ℕ := r.ln * y' + tb r.FT y + tb r.FT (M - y) + M - (tb r.FT y' + tb r.FT M)
variable {r t ρ1 h1 h2 h3} (h : r.tabs = true)
include h
lemma hi_spec (H : ∀ σ < r.t0, r.hi t h2 h3 σ = true) {σ u : ℕ} (e : σ + u < r.t0) (l : ¬ r.low σ u) :
    r.κ + 2 * σ + 1 - t ≤ r.a - u ∧ r.w 1 σ u ≤ 1 / 2 ^ h3 ∧
      r.w 2 σ u * ((r.n.choose (r.κ + 2 * σ + 1 - t) : ℚ) / (r.a - u).choose (r.κ + 2 * σ + 1 - t)) ≤ 1 / 2 ^ h2 := by
  have l : tb r.LU σ ≤ u := by simpa [low] using l
  have := allN_spec (H σ (by omega)) (u - tb r.LU σ) (by omega)
  simp only [fc_eq, beq_iff_eq, Bool.toNat_eq_one, Bool.and_eq_true, Nat.ble_eq, Nat.add_sub_cancel' l] at this
  obtain ⟨a3, a4, a5⟩ := this
  have ua : u ≤ r.a := by have := (side h).2.2.2.2.2.2.2.2.2; omega
  exact ⟨a3,
    by simpa using (w_up h (.inl rfl) σ ua).le2 (i := 0) (j := h3) (by omega),
    by simpa using ((w_up h (.inr rfl) σ ua).mul (ratio h _ (Nat.sub_le _ u))).le2 (i := 0) (j := h2) (by omega)⟩
lemma hs_le {A : ℕ} (H : ∑ σ ∈ range r.t0, r.hs h1 σ ≤ A) :
    ∑ c ∈ cls r.t0, (if r.low c.1 c.2 then 0 else r.Lx 0 c.1 c.2 * r.w 2 c.1 c.2) ≤ A * 2 ^ h1 := by
  have ka := (side h).2.2.2.2.2.2.2.2.2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 H) (by positivity))
  rw [cls, sum_filter, sum_product, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun σ _ => ?_
  simp only [hs, sumN_eq, fc_eq]
  rw [← sum_Ico_eq_sum_range fun u => 2 ^ ((r.z 2 0 0 σ u - 4096 * h1) / 4096 + 1), Nat.cast_sum, sum_mul,
    ← inter_eq_right.2 (show Ico (tb r.LU σ) (r.t0 - σ) ⊆ range r.t0 from fun u e => by
      have := mem_Ico.1 e; exact mem_range.2 (by omega)), ← sum_ite_mem]
  refine sum_le_sum fun u _ => ?_
  simp only [low, Nat.blt_eq, mem_Ico]
  split_ifs <;> first | omega | positivity | skip
  push_cast
  rw [← pow_add]
  exact (z_up h (.inr rfl) 0 0 σ (by omega)).le (.two _) (by omega)
lemma ratioChoose {y' M y : ℕ} (e1 : y' ≤ r.a) (e2 : M ≤ r.a) (e3 : y ≤ M) : Up (r.n.choose y' * (1 / M.choose y)) (r.r2 y' M y) := by
  rw [Nat.cast_choose ℚ e3, one_div_div]
  exact ((chs h e1).mul (((fact h y (by omega)).2.mul (fact h (M - y) (by omega)).2).div (fact h M e2).1)).mono
    (by unfold r2; omega)
omit h in
lemma cls_sum {t0 : ℕ} {f : ℕ × ℕ → ℚ} {b : ℚ} (b0 : 0 ≤ b) (e : ∀ c : ℕ × ℕ, c.1 + c.2 < t0 → f c ≤ b) :
    ∑ c ∈ cls t0, f c ≤ t0 ^ 2 * b := by
  refine (sum_le_card_nsmul _ _ b fun c k => e c (mem_filter.1 k).2).trans ?_
  rw [nsmul_eq_mul]
  gcongr
  exact_mod_cast (card_filter_le _ _).trans (by simp [sq])

variable (r) in
def one (ρ1 k0 k1 kt : ℕ) : Bool :=
  allN (fun ρ => Nat.ble (r.r2 (r.κ + ρ) (r.a - ρ) r.κ) (4096 * k0)) (min ρ1 r.t0) &&
  (allN (fun ρ' => Nat.blt ρ' ρ1 || (Nat.ble (r.ln * ρ' + 4096 * kt) (tb r.FT ρ' + 4096 * (r.L * ρ')) &&
    (Nat.blt r.a (r.κ + ρ' + 2) || (Nat.ble (2 * r.r2 (r.κ + (ρ' + 2)) (r.a - ρ' - 2) r.κ) (4096 * k1 + 4096 * (r.L * ρ')) &&
      Nat.ble (r.r2 (r.κ + (ρ' - 1 + 2)) (r.a - (ρ' - 1) - 2) r.κ) (r.r2 (r.κ + (ρ' + 2)) (r.a - ρ' - 2) r.κ))))) r.t0 &&
  Nat.ble (2 * r.t0) r.n)
variable {k0 k1 kt : ℕ} (H : r.one ρ1 k0 k1 kt = true)
include H
lemma splS_le {Em : ℕ → ℚ → ℚ} {E : ℚ} (hE : ∀ ρ ≤ ρ1, 0 ≤ Em ρ 0 ∧ Em ρ 0 ≤ E) :
    splS r.q r.n r.κ r.a (min ρ1 r.t0) (r.q ^ 2) Em ≤ ρ1 * (2 ^ k0 * (r.n ^ 2 * E)) := by
  have q0 := one_pos.trans (q1 h)
  have E0 := (hE 0 (Nat.zero_le _)).1.trans (hE 0 (Nat.zero_le _)).2
  have ka := (side h).2.2.2.2.2.2.2.2.2
  refine (sum_le_card_nsmul _ _ (2 ^ k0 * (r.n ^ 2 * E)) fun ρ e => ?_).trans (by
    rw [card_range, nsmul_eq_mul]; gcongr; exact min_le_left _ _)
  have e := mem_range.1 e
  have a := Nat.le_of_ble_eq_true (allN_spec (Bool.and_eq_true_iff.1 H).1 ρ e)
  obtain ⟨b, c⟩ := hE ρ (by omega)
  refine le_of_eq_of_le (by rw [← pow_mul]; field_simp) (mul_le_mul ((ratioChoose h (y' := r.κ + ρ) (M := r.a - ρ)
    (y := r.κ) (by omega) (by omega) (by omega)).le (.two k0) (by omega)) (mul_le_mul
      (show (r.n.choose 2 : ℚ) ≤ _ by exact_mod_cast Nat.choose_le_pow _ _) c b (by positivity))
    (by positivity) (by positivity))
omit h in
lemma oneStep {ρ : ℕ} (e : ρ < r.t0) (e' : ρ1 ≤ ρ) : r.ln * ρ + 4096 * kt ≤ tb r.FT ρ + 4096 * (r.L * ρ) ∧
    (r.κ + ρ + 2 ≤ r.a → 2 * r.r2 (r.κ + (ρ + 2)) (r.a - ρ - 2) r.κ ≤ 4096 * k1 + 4096 * (r.L * ρ) ∧
      r.r2 (r.κ + (ρ - 1 + 2)) (r.a - (ρ - 1) - 2) r.κ ≤ r.r2 (r.κ + (ρ + 2)) (r.a - ρ - 2) r.κ) := by
  have := allN_spec (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 H).2).1 ρ e
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at this
  omega
lemma tailB_le : tailB r.n r.t0 ρ1 r.q ≤ r.t0 ^ 2 / 2 ^ kt := by
  have n2 := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 H).2).2
  have ka := (side h).2.2.2.2.2.2.2.2.2
  refine (sum_le_card_nsmul _ _ ((r.t0 : ℚ) * (2 ^ 0 / 2 ^ kt)) fun ρ e => ?_).trans (by
    rw [Nat.card_Ico, nsmul_eq_mul, pow_zero, ← mul_assoc, mul_one_div, sq]; gcongr; exact Nat.sub_le _ _)
  obtain ⟨e1, e2⟩ := mem_Ico.1 e
  have a := (oneStep H e2 e1).1
  have m : ∀ k u, u + k ≤ ρ → r.n.choose u ≤ r.n.choose (u + k) := fun k u => by
    induction k with
    | zero => simp
    | succ k ih => exact fun c => (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (((chs h (j := ρ) (by omega)).div (.two (r.L * ρ))).le2 (by omega))
    (by positivity))
  rw [qp, ← mul_div_assoc]
  gcongr
  refine (sum_le_card_nsmul _ _ (r.n.choose ρ : ℚ) fun u c => ?_).trans (by
    rw [card_range, nsmul_eq_mul]; gcongr; omega)
  have := m (ρ - u) u (by have := mem_range.1 c; omega)
  rw [Nat.add_sub_cancel' (by have := mem_range.1 c; omega)] at this
  exact_mod_cast this
lemma sumI_le {sB : ℕ → ℕ → ℚ} {E : ℚ} (E0 : 0 ≤ E)
    (hE : ∀ ρ < r.t0, ∀ ρ' < r.t0, sB ρ ρ' ≤ (r.q : ℚ) ^ (ρ + ρ) * r.q ^ ρ' * E) :
    sumI r.q r.n r.κ r.a r.t0 ρ1 sB ≤ 2 * (r.t0 * (r.t0 * (2 ^ k1 * E))) := by
  have q0 := one_pos.trans (q1 h)
  have c : ((rI r.κ r.a r.t0 ρ1).card : ℚ) ≤ r.t0 := by exact_mod_cast (card_filter_le _ _).trans (by simp)
  have m : ∀ k ρ, ρ1 ≤ ρ → ρ + k < r.t0 → r.κ + (ρ + k) + 2 ≤ r.a → r.r2 (r.κ + (ρ + 2)) (r.a - ρ - 2) r.κ ≤
      r.r2 (r.κ + (ρ + k + 2)) (r.a - (ρ + k) - 2) r.κ := fun k ρ a => by
    induction k with
    | zero => simp
    | succ k ih => exact fun b d => (ih (by omega) (by omega)).trans ((oneStep H b (by omega)).2 d).2
  refine mul_le_mul_of_nonneg_left ((sum_le_card_nsmul _ _ (r.t0 * (2 ^ k1 * E)) fun ρ e =>
    (sum_le_card_nsmul _ _ (2 ^ k1 * E) fun ρ' e' => ?_).trans ?_).trans ?_) zero_le_two
  rotate_left
  · rw [nsmul_eq_mul]; gcongr
  · rw [nsmul_eq_mul]; gcongr
  split_ifs with o
  swap
  · positivity
  simp only [rI, mem_filter, mem_range] at e e'
  have a := ((oneStep H e'.1 e'.2.1).2 e'.2.2).1
  have b := m (ρ' - ρ) ρ e.2.1 (by omega) (by omega)
  rw [Nat.add_sub_cancel' o] at b
  refine (mul_le_mul_of_nonneg_left (hE ρ e.1 ρ' e'.1) (by unfold nI; positivity)).trans (le_of_eq_of_le ?_
    (mul_le_mul_of_nonneg_right ((((ratioChoose h (y' := r.κ + (ρ + 2)) (M := r.a - ρ - 2) (y := r.κ) (by omega) (by omega)
      (by omega)).mul (ratioChoose h (y' := r.κ + (ρ' + 2)) (M := r.a - ρ' - 2) (y := r.κ) (by omega) (by omega)
      (by omega))).div (.two (r.L * ρ'))).le (.two k1) (by omega)) E0))
  unfold nI
  rw [← qp, pow_add _ ρ']
  generalize (1 : ℚ) / (r.a - ρ - 2).choose r.κ = u, (1 : ℚ) / (r.a - ρ' - 2).choose r.κ = u'
  field_simp
end SampledLists.SRow
#print axioms SampledLists.SRow.hi_spec
