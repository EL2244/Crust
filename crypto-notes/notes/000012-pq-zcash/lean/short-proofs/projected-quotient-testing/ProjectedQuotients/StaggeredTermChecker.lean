import ProjectedQuotients.ExponentBounds
import ProjectedQuotients.StaggeredRowClaims
/-! The checker for the terms of the staggered test other than `𝖯`. Sums are kept in units of `2^-256`. -/
open Finset
namespace ProjQuotientTest.StaggerCheckTables
open PolyMultLevels (force force_eq)
noncomputable section

/-- Hints: `N ≥ 65536 lg n`, `l = 65536 L`, a table `M`, and exponents for four sums. -/
structure Hint where
  (N l M capA capB capC capD : ℕ)
variable (x : RowStaggered) (h : Hint)

def pre : Prop := x.Fits ∧ x.A ≤ 2100 ∧ x.r < 1000 ∧ h.l = 65536 * x.L ∧ 2 ≤ x.L ∧ h.N ≤ h.l + 65536 ∧
  h.l + 2 * (F x.A - F (x.A - 1)) ≤ 2 * h.N ∧ x.I + x.U ≤ x.r ∧ x.d + 1 + 2 * x.I ≤ x.A ∧ x.U < 2100 ∧
  2 * (2 * x.d + 3 * (x.r + 1)) + 1 ≤ 16384 ∧ x.d + 1 + 2 * x.r ≤ x.A + x.e ∧ (x.n ^ 65536).ble (2 ^ h.N)
instance : Decidable (pre x h) := by unfold pre RowStaggered.Fits; infer_instance
/-- `240 · 65536` -/
def Z : ℕ := 15728640
def bp (ν : ℕ) : ℕ := h.N * (x.d + ν) + F x.d + F (x.A - ν - x.d)
def bn (ν : ℕ) : ℕ := F (x.d + ν) + F (x.A - ν)
def sl (u : ℕ) : ℕ := if u = 0 then h.N - h.l else 0
def w1 (i u : ℕ) : ℕ := up (h.N * u + sl h u + Z - (F u + h.l * (i + u)))
def cC (i u : ℕ) : ℕ := force (x.d + 1 + 2 * i - x.e) fun j =>
  up (h.N * (u + j) + F (x.A - u - j) + 65536 * x.x₁ + Z - (F u + h.l * (2 * (i + u)) + F (x.A - u)))
def sa : ℕ := up (Z - h.l * x.e) + w1 h 0 x.ρ₁ + w1 h 0 x.ν₀ +
  sumN (x.r + 1) (fun u => w1 h (if u ≤ x.U then min (x.I + 1) ((x.A - x.d - x.U) / 2) else 0) u) + 5 * up (Z - 65536 * x.x₂) +
  (up (bp x h (x.r + 1) + 65536 * x.x₁ + Z - (bn x (x.r + 1) + h.l * (2 * (x.r + 1)))) +
    up (h.N * x.A + 65536 * x.x₁ + Z - (F x.A + h.l * (x.ρ₂ + (x.A - x.d)))) + sumH x.r x.I x.U (x.A - x.d) (cC x h))
def sb : ℕ := 3 * up (Z - 65536 * x.x₁) + (w1 h (min (x.I + 1) ((x.A - x.d - x.U) / 2)) 0 + w1 h 0 (x.U + 1)) + up (Z - h.l * x.c')
def cL (i u : ℕ) : ℕ := force (min (2 * i + 1) (x.A - x.d - u)) fun j =>
  up (h.l * (2 * i + 2 - j - 1) + h.N * (x.d + j + u) + F (x.A - u - (x.d + j)) + 65536 * 41 -
    (F (x.A - u) + F u + h.l * (2 * (i + u)) + h.capC))
def sums : Bool :=
  allN x.ρ₁ (fun ν => (bp x h (ν + 2)).ble (bn x (ν + 2) + h.capA)) &&
  allN (x.r + 1) (fun ν => (2 * bp x h (ν + 2)).ble (2 * bn x (ν + 2) + h.l * ν + h.capB)) &&
  (sumH x.r x.I x.U (x.A - x.d) (cL x h)).ble (2 ^ 56) &&
  allN x.ρ₂ fun ν => ν.blt x.ν₀ || (h.capD + 65536 + h.l * (2 * ν + 2 - (x.A - x.d) - 1)).ble (h.l * (ν + (x.A - x.d)))
def s1 : ℕ := up (65536 * (x.x₁ + x.x₂ + 12) + h.capA + Z - h.l * x.e) +
  up (65536 * (2 * (x.x₁ + x.x₂) + 38) + h.capB + Z - h.l * (2 * x.e)) +
  up (65536 * (3 * (x.x₁ + x.x₂) + 14) + 3 * h.capC + Z - h.l * (2 * x.e)) +
  up (65536 * (2 * (x.x₁ + x.x₂ + (x.ρ₂ - x.ν₀).log2) + 16) + 2 * (h.N * x.A) + Z - (h.l * x.e + 2 * (F x.A + h.capD)))
def fin (S b : ℕ) : Bool := (S ^ 10 * 2 ^ b).ble (2 ^ 2560)

abbrev u0 : ℝ := E (-(65536 * 256))
lemma fin_spec {S b : ℕ} (H : fin S b) {y : ℝ} (hy : y ≤ S * u0) : y ≤ (2 : ℝ) ^ (-(b / 10 : ℝ)) := by
  refine hy.trans (le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_)
  have H' : S ^ 10 * 2 ^ b ≤ 2 ^ 2560 := Nat.le_of_ble_eq_true H
  have H2 := natE H'
  rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le, mul_pow, E_pow,
    show -(b / 10 : ℝ) * (10 : ℕ) = -(b : ℝ) by push_cast; ring, Real.rpow_neg two_pos.le, Real.rpow_natCast,
    show -(65536 * 256 : ℝ) * (10 : ℕ) = -(65536 * (2560 : ℕ)) by push_cast; ring, E_neg, mul_one_div,
    div_le_iff₀ (E_pos _), le_inv_mul_iff₀ (by positivity), mul_comm]
  exact_mod_cast H2

variable {x h} (H : pre x h)
lemma eps_eq (m : ℕ) : (1 : ℝ) / 2 ^ m = E (-(65536 * m)) := by rw [E_neg, E_nat]
lemma Zc : (Z : ℝ) = 15728640 := by simp [Z]
lemma hi_mem {t : ℕ × ℕ} (ht : t ∈ types x.r \ x.low) :
    t.1 + t.2 ≤ x.r ∧ ¬ ((t.1 ≤ x.I ∧ t.2 ≤ x.U) ∧ 2 * t.1 + t.2 < x.A - x.d) := by
  simp only [types, RowStaggered.low, mem_sdiff, mem_filter, mem_product, mem_range] at ht; omega
lemma ws_nn (Q n s : ℕ) (t : ℕ × ℕ) : 0 ≤ ws Q n s t := by unfold ws; positivity
lemma bb_nn (n d A ν : ℕ) : 0 ≤ bb n d A ν := by unfold bb; positivity
include H
lemma hN : (x.n : ℝ) ≤ E h.N := le_root (Nat.le_of_ble_eq_true H.2.2.2.2.2.2.2.2.2.2.2.2)
lemma pre' : (x.d + 1 + x.r ≤ x.A ∧ x.r < x.e ∧ 1 < x.e ∧ 2 ≤ x.c' ∧ x.ρ₁ ≤ x.r + 1 ∧ x.ν₀ ≤ x.ρ₂ ∧ x.ρ₂ ≤ x.r + 1) ∧
    x.A ≤ 2100 ∧ x.r < 1000 ∧ 2 ≤ x.L ∧ h.N ≤ h.l + 65536 ∧
    h.l + 2 * (F x.A - F (x.A - 1)) ≤ 2 * h.N ∧ x.I + x.U ≤ x.r ∧ x.d + 1 + 2 * x.I ≤ x.A ∧ x.U < 2100 ∧
    2 * (2 * x.d + 3 * (x.r + 1)) + 1 ≤ 16384 ∧ x.d + 1 + 2 * x.r ≤ x.A + x.e := by
  obtain ⟨⟨-, a, b, c⟩, h1, h2, -, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := H
  exact ⟨⟨a, by omega, by omega, c⟩, h1, h2, h4, h5, h6, h7, h8, h9, h10, h11⟩
lemma qE (m : ℕ) : (x.Q : ℝ) ^ m = E (h.l * m) := by
  rw [RowStaggered.Q, QE, H.2.2.2.1]; push_cast; rfl
lemma wE (s : ℕ) {i u : ℕ} (hu : u ≤ 2100) : ws x.Q x.n s (i, u) ≤ E (h.N * u - F u - h.l * (s * (i + u))) :=
  leE (wsE (hN H) x.L s hu) (by rw [H.2.2.2.1]; push_cast; rfl)
lemma wE1 {i u i₀ u₀ : ℕ} (hu : u ≤ 2100) (h1 : i₀ ≤ i) (h2 : u₀ ≤ u) :
    ws x.Q x.n 1 (i, u) ≤ E (h.N * u₀ + sl h u₀ - F u₀ - h.l * (i₀ + u₀)) := by
  refine leE (wE H 1 hu) ?_
  have b := (pre' H).2.2.2.2.1
  have k : ∀ a j, 1 + a + j ≤ 2100 → h.N * j + F (1 + a) ≤ F (1 + a + j) + h.l * j := fun a j c => by
    have := F_lo a j c
    have := Nat.mul_le_mul_right j b
    rw [add_mul] at this; omega
  have a : h.N * u + F u₀ + h.l * u₀ ≤ h.N * u₀ + sl h u₀ + F u + h.l * u := by
    unfold sl
    split_ifs with c
    · subst c
      rcases u with _ | u
      · omega
      · have := k 0 u (by omega)
        rw [add_zero, F_one.1, add_comm 1 u] at this
        rw [F_zero, mul_add, mul_add]; omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (Nat.pos_of_ne_zero c)
      have := k a j hu
      rw [mul_add h.N _ j, mul_add h.l _ j]
      simp only [Nat.succ_eq_add_one, zero_add] at *; omega
  have a' := (Nat.cast_le (α := ℝ)).2 a
  have c : (i₀ : ℝ) ≤ i := by exact_mod_cast h1
  have f := mul_nonneg (Nat.cast_nonneg h.l : (0 : ℝ) ≤ _) (sub_nonneg.2 c)
  push_cast at a' ⊢; linarith
lemma w1_spec {i u i₀ u₀ : ℕ} (hu : u ≤ 2100) (h1 : i₀ ≤ i) (h2 : u₀ ≤ u) :
    ws x.Q x.n 1 (i, u) ≤ w1 h i₀ u₀ * u0 :=
  upE (wE1 H hu h1 h2) (by push_cast; linarith [Zc])
lemma gE (m : ℕ) : ((x.Q : ℝ) ^ m - 1) / (x.Q - 1) ≤ E (65536 + h.l * (m - 1 : ℕ)) :=
  leE (geoE (by have := pre' H; omega) m) (by rw [H.2.2.2.1]; push_cast; rfl)
lemma bE {ν : ℕ} (hν : x.d + ν ≤ x.A) : bb x.n x.d x.A ν ≤ E (bp x h ν - bn x ν) :=
  leE (bbE (hN H) hν (pre' H).2.1) (by unfold bp bn; push_cast; linarith)

lemma sb_spec : epsStaggeredB x.Q x.n x.r x.ε' x.low (x.c' - 1) x.c' ≤ sb x h * u0 := by
  have P := pre' H
  have p := (E_pos (-(65536 * 256))).le
  rw [epsStaggeredB, sb, show min (x.c' - 1 + 1) x.c' = x.c' by omega]
  push_cast
  rw [add_mul, add_mul, mul_assoc]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) ?_) ?_
  · exact upE (eps_eq _).le (by push_cast; linarith [Zc])
  · refine (fold_max_le _).2 ⟨by positivity, fun t ht => ?_⟩
    have := hi_mem ht
    rw [add_mul]
    by_cases c : t.2 ≤ x.U
    · exact le_add_of_le_of_nonneg (w1_spec H (i := t.1) (u := t.2) (by omega) (by omega) (by omega)) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity) (w1_spec H (i := t.1) (u := t.2) (by omega) (by omega) (by omega))
  · exact upE (divE oneE (qE H _).ge) (by push_cast; linarith [Zc])

lemma sa_spec : epsStaggeredA x.Q x.n x.d x.A x.r x.e x.ε' x.ε'' x.low x.ρ₁ x.ν₀ x.ρ₂ ≤ sa x h * u0 := by
  have P := pre' H
  have p := (E_pos (-(65536 * 256))).le
  have e1 : E (-(65536 * x.x₁)) ≤ x.ε' := (eps_eq _).ge
  rw [epsStaggeredA, sa]
  simp only [Nat.cast_add, add_mul, add_div, Nat.cast_mul, mul_assoc]
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_)
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))) (add_le_add (add_le_add ?_ ?_) ?_)
  · exact upE (divE oneE (qE H _).ge) (by push_cast; linarith [Zc])
  · exact w1_spec H (by omega) le_rfl le_rfl
  · exact w1_spec H (by omega) le_rfl le_rfl
  · refine sum1 fun u hu => (fold_max_le _).2 ⟨by positivity, fun t ht => ?_⟩
    rw [mem_filter] at ht
    have := hi_mem ht.1
    exact w1_spec H (i := t.1) (u := t.2) (by omega) (by split_ifs <;> omega) ht.2.ge
  · exact upE (eps_eq _).le (by push_cast; linarith [Zc])
  · exact upE (divE (divE (bE H (by omega)) (qE H _).ge) e1) (by push_cast; linarith [Zc])
  · split_ifs
    · exact upE (divE (divE (chooseE (hN H) P.2.1) (qE H _).ge) e1) (by push_cast; linarith [Zc])
    · rw [zero_div]; positivity
  · rw [CC, sum_div]
    refine sum2 (fun t => hi_mem) fun t ht => ?_
    have := hi_mem ht
    rw [cC, force_eq]
    exact upE (divE (mulE (wE H 2 (i := t.1) (u := t.2) (by omega)) (ratio (hN H) (by omega) (by omega))
      (by positivity)) e1) (by push_cast; linarith [Zc])

lemma qq : 0 ≤ (x.Q : ℝ) / (x.Q - 1) ∧ (x.Q : ℝ) / (x.Q - 1) ≤ E 65536 := by
  have hQ : (2 : ℝ) ≤ x.Q := by exact_mod_cast Nat.le_self_pow (by have := pre' H; omega) 2
  exact ⟨div_nonneg (by linarith) (by linarith), le_trans (by rw [div_le_iff₀ (by linarith)]; linarith) twoE⟩
lemma pE {a c : ℕ} (ha : x.Q ^ x.e ≤ a + 2 * x.Q ^ (x.e / 2)) (hc : 2 * c + 1 ≤ 16384) :
    (c : ℝ) / a + 1 / x.Q ^ x.e ≤ E (65536 * 14 - h.l * x.e) := by
  have P := pre' H
  have hQ : 4 ≤ x.Q := Nat.pow_le_pow_right (n := 2) two_pos P.2.2.2.1
  have h1 : x.Q ^ (x.e / 2) * 4 ≤ x.Q ^ x.e :=
    (Nat.mul_le_mul_left _ hQ).trans (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (x.Q : ℝ) ^ x.e ≤ 2 * a := by exact_mod_cast (show x.Q ^ x.e ≤ 2 * a by omega)
  have h3 : (0 : ℝ) < x.Q ^ x.e := by rw [qE H]; exact E_pos _
  refine le_trans ?_ (divE (natE (m := 14) hc) (qE H _).ge)
  push_cast
  rw [add_div]
  refine add_le_add_left ?_ _
  rw [div_le_div_iff₀ (by linarith) h3]
  nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
omit H in
lemma powE {y a : ℝ} (h0 : 0 ≤ y) (hy : y ≤ E a) (m : ℕ) : y ^ m ≤ E (a * m) := by
  rw [← E_pow]; exact pow_le_pow_left₀ h0 hy m

lemma s1_spec (S : sums x h) {a : ℕ} (ha : x.Q ^ x.e ≤ a + 2 * x.Q ^ (x.e / 2)) :
    term1 x.Q x.n x.d x.A x.r x.e x.ρ₁ (x.ε' * x.ε'') + term2 x.Q x.n x.d x.A x.r x.e a x.ρ₁ (x.ε' * x.ε'') +
      term3 x.Q x.n x.d x.A x.r x.e x.low a (x.ε' * x.ε'') +
      term4 x.Q x.n x.d x.A x.r x.e a x.ν₀ x.ρ₂ (x.ε' * x.ε'') ≤ s1 x h * u0 := by
  have P := pre' H
  have hQ : 2 ≤ x.Q := Nat.le_self_pow (by omega) 2
  have es : x.ε' * x.ε'' = E (-(65536 * x.x₁) + -(65536 * x.x₂)) := by
    rw [E_add, ← eps_eq, ← eps_eq]; rfl
  have q := qq H
  have p3E : p3 x.Q x.d x.r x.e a ≤ _ := divE (pE H ha P.2.2.2.2.2.2.2.2.2.1) (qE H x.e).ge
  have p30 : 0 ≤ p3 x.Q x.d x.r x.e a := by unfold p3; positivity
  have p2E : p2 x.Q x.d x.r x.e a ≤ _ := pE H ha (by omega)
  have cc : #(costs x.d x.A x.r) ≤ 2 ^ 10 := (card_filter_le _ _).trans (by rw [card_range]; omega)
  simp only [sums, Bool.and_eq_true] at S
  obtain ⟨⟨⟨S1, S2⟩, S3⟩, S4⟩ := S
  rw [s1, es]
  simp only [Nat.cast_add, add_mul]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · rw [term1, qE H, ← E_add]
    refine upE (mulE (divE (powE q.1 q.2 2) le_rfl) (cardE (a := h.capA) ((card_filter_le _ _).trans cc) fun ν hν => ?_)
      (sum_nonneg fun _ _ => bb_nn _ _ _ _)) (by push_cast; linarith [Zc])
    simp only [costs, mem_filter] at hν
    have : (bp x h (ν + 2) : ℝ) ≤ bn x (ν + 2) + h.capA := by
      exact_mod_cast Nat.le_of_ble_eq_true (allN_spec S1 ν hν.2)
    exact leE (bE H hν.1.2) (by linarith)
  · rw [term2, E_pow]
    refine upE (mulE (divE (mulE (mulE twoE (powE q.1 q.2 3) (pow_nonneg q.1 _)) p3E p30) le_rfl)
      (cardE cc fun ν' hν' => cardE (m := 10) (a := h.capB) ?_ fun ν hν => ?_)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => div_nonneg (mul_nonneg (bb_nn _ _ _ _) (bb_nn _ _ _ _))
        (by positivity))) (by push_cast; linarith [Zc])
    all_goals simp only [costs, mem_filter, mem_range, mem_Icc] at hν'
    · rw [Nat.card_Icc]; omega
    rw [mem_Icc] at hν
    have k : ∀ ν < x.r + 1, (2 * bp x h (ν + 2) : ℝ) ≤ 2 * bn x (ν + 2) + h.l * ν + h.capB := fun ν hν => by
      exact_mod_cast Nat.le_of_ble_eq_true (allN_spec S2 ν hν)
    have k3 : (h.l * ν : ℝ) ≤ h.l * ν' := by exact_mod_cast Nat.mul_le_mul_left _ hν.2
    exact leE (divE (mulE (bE H (by omega)) (bE H hν'.2) (bb_nn _ _ _ _)) (qE H _).ge)
      (by linarith [k ν (by omega), k ν' hν'.1])
  · rw [term3, E_pow]
    have n0 : 0 ≤ ∑ t ∈ types x.r \ x.low, LL x.Q x.n x.d x.A t.1 t.2 * ws x.Q x.n 2 t :=
      sum_nonneg fun _ _ => mul_nonneg (LL_nn hQ _ _) (ws_nn _ _ _ _)
    refine upE (mulE (divE p3E le_rfl) (powE n0 (fitE (b := h.capC - 65536 * 56)
      (sum2 (fun t => hi_mem) fun t ht => ?_) (Nat.le_of_ble_eq_true S3)) 3) (pow_nonneg n0 _))
      (by push_cast; linarith [Zc])
    have := hi_mem ht
    rw [cL, force_eq]
    generalize hj : min (2 * t.1 + 1) (x.A - x.d - t.2) = j
    exact upE (mulE ((LL_le_Lj (j := j) (by omega) (by omega) (by omega)).trans
      (mulE (gE H _) (ratio (hN H) (by omega) (by omega)) (by positivity)))
      (wE H 2 (i := t.1) (u := t.2) (by omega)) (ws_nn _ _ _ _)) (by push_cast; linarith)
  · rw [term4, E_pow]
    refine upE (mulE (divE p2E le_rfl) (powE (by positivity) (mulE (chooseE (hN H) P.2.1)
      (cardE (m := (x.ρ₂ - x.ν₀).log2 + 1) (a := -h.capD) (by rw [Nat.card_Ico]; exact Nat.lt_log2_self.le)
      fun ν hν => ?_) (by positivity)) 2) (by positivity))
      (by push_cast; linarith [Zc])
    rw [mem_Ico] at hν
    have k := allN_spec S4 ν hν.2
    simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at k
    have k' : (h.capD + 65536 + h.l * (2 * ν + 2 - (x.A - x.d) - 1 : ℕ) : ℝ) ≤ h.l * (ν + (x.A - x.d) : ℕ) := by
      exact_mod_cast k.resolve_left (by omega)
    exact leE (divE (max_le (leE oneE (by positivity)) (gE H _)) (qE H _).ge) (by linarith)
end
end ProjQuotientTest.StaggerCheckTables
