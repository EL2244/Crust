import RedrawFloors.PinnedForger
/-! Sums over cells and over n. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]

def wD (n : ℕ) : ℝ := 1 / (n * (n - 1))
lemma wD_nonneg : ∀ n, 0 ≤ wD n
  | 0 => by simp [wD]
  | n + 1 => by simp only [wD]; push_cast; rw [add_sub_cancel_right]; positivity
lemma d_geom {a : ℝ} (h1 : a ≤ 1) (N : ℕ) : ∑ m ∈ range N, a * (1 - a) ^ m ≤ 1 := by
  have : ∑ m ∈ range N, a * (1 - a) ^ m = 1 - (1 - a) ^ N := by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, ih]; ring
  have h := pow_nonneg (sub_nonneg.2 h1) N
  linarith
lemma d_swap (N : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ n ∈ range (N + 1), ∑ m ∈ range n, F n m = ∑ m ∈ range (N + 1), ∑ n ∈ Ioc m N, F n m :=
  sum_comm' fun n m => by simp only [mem_range, mem_Ioc]; omega
lemma d_tele (g Ψ : ℕ → ℝ) (m : ℕ) (h0 : ∀ n, m ≤ n → 0 ≤ Ψ n)
    (h : ∀ n, m ≤ n → g (n + 1) ≤ Ψ n - Ψ (n + 1)) (N : ℕ) : ∑ n ∈ Ioc m N, g n ≤ Ψ m := by
  by_cases hN : m ≤ N
  · have : ∑ n ∈ Ioc m N, g n ≤ Ψ m - Ψ N := by
      induction N, hN using Nat.le_induction with
      | base => simp
      | succ N hN ih => rw [sum_Ioc_succ_top hN]; linarith [h N hN]
    linarith [h0 N hN]
  · rw [Ioc_eq_empty (by omega), sum_empty]; exact h0 m le_rfl
lemma wD_tail {m : ℕ} (hm : 1 ≤ m) (N : ℕ) : ∑ n ∈ Ioc m N, wD n ≤ 1 / m :=
  d_tele wD (fun n => 1 / n) m (fun _ _ => by positivity) (fun n hn => by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega)
    simp only [wD]; push_cast; rw [add_sub_cancel_right]
    exact le_of_eq (by field_simp; ring)) N

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)
section cell
variable (r : R0) (f : X → Y) (x : X)
def aD : ℝ := sc.rho.E fun ρ => ind (x ∈ sc.Qc r f ρ f)
def bD : ℝ := sc.rho.E fun ρ => ind (x ∈ sc.V r f ρ f)
lemma aD0 : 0 ≤ sc.aD r f x := Law.E_nonneg _ fun _ => ind_nonneg _
lemma aD1 : sc.aD r f x ≤ 1 := Law.E_le _ fun _ => ind_le_one _
lemma bD0 : 0 ≤ sc.bD r f x := Law.E_nonneg _ fun _ => ind_nonneg _

lemma stepD (n : ℕ) (G A B : List (M × R) → ℝ) (s t : M × R → ℝ)
    (h : ∀ ρ l, l.length = n → G (ρ :: l) ≤ s ρ * A l + t ρ * B l) :
    sc.rho.iid (n + 1) [] G ≤ sc.rho.E s * sc.rho.iid n [] A + sc.rho.E t * sc.rho.iid n [] B := by
  rw [Law.iid_succ, ← Law.iid_mul, ← Law.iid_mul, ← Law.iid_add]
  refine Law.iid_mono' _ _ _ fun l hl => ?_
  rw [← Law.E_mul', ← Law.E_mul', ← Law.E_add]
  exact Law.E_mono _ fun ρ => h ρ _ (by simpa using hl)

lemma cell_none : ∀ n, (sc.rho.iid n [] fun l => ind (x ∉ sc.D r f l)) ≤ (1 - sc.aD r f x) ^ n
  | 0 => ind_le_one _
  | n + 1 => by
      have := sc.stepD n (fun l => ind (x ∉ sc.D r f l)) (fun l => ind (x ∉ sc.D r f l)) (fun _ => 0)
        (fun ρ => 1 - ind (x ∈ sc.Qc r f ρ f)) (fun _ => 0) fun ρ l _ => by
          rw [d_D_cons, not_or, d_ind_and, ← ind_not]; linarith
      simp only [Law.E_sub, Law.E_const, zero_mul, add_zero] at this
      rw [pow_succ']
      exact this.trans (mul_le_mul_of_nonneg_left (cell_none n) (sub_nonneg.2 (sc.aD1 r f x)))

variable {x} (φ : ℕ → ℝ) (hφ : ∀ t, 0 ≤ φ t)
include hφ
lemma cell_one : ∀ n, (sc.rho.iid n [] fun l => ind (x ∈ sc.D r f l ∧ x ∉ sc.Core r f l) * φ (sc.tm r f l x))
    ≤ sc.aD r f x * (1 - sc.aD r f x) ^ (n - 1) * ∑ t ∈ range n, φ (t + 1)
  | 0 => by
      simp only [Law.iid]
      rw [ind_neg fun H => H.2 (d_Core.2 (Or.inl H.1))]; simp
  | n + 1 => by
      have := sc.stepD n (fun l => ind (x ∈ sc.D r f l ∧ x ∉ sc.Core r f l) * φ (sc.tm r f l x))
        (fun l => ind (x ∈ sc.D r f l ∧ x ∉ sc.Core r f l) * φ (sc.tm r f l x))
        (fun l => ind (x ∉ sc.D r f l))
        (fun ρ => 1 - ind (x ∈ sc.Qc r f ρ f)) (fun ρ => ind (x ∈ sc.Qc r f ρ f) * φ (n + 1))
        fun ρ l hl => by
          have c := d_Core_mid (sc := sc) (r0 := r) (f := f) (x := x) (l2 := []) (ρ := ρ) (l1 := l)
          simp only [List.nil_append] at c
          have p := hφ (n + 1)
          by_cases h1 : x ∈ sc.D r f l <;> by_cases h2 : x ∈ sc.Qc r f ρ f <;>
            by_cases h3 : x ∈ sc.Core r f l <;> simp [ind, d_D_cons, c, tm, h1, h2, h3, hl, p]
      simp only [Law.E_sub, Law.E_const, Law.E_mul'] at this
      have a0 := sc.aD0 r f x
      have a1 := sub_nonneg.2 (sc.aD1 r f x)
      refine this.trans ((add_le_add (mul_le_mul_of_nonneg_left (cell_one n) a1)
        (mul_le_mul_of_nonneg_left (sc.cell_none r f x n) (mul_nonneg a0 (hφ _)))).trans_eq ?_)
      rw [sum_range_succ, Nat.add_sub_cancel]
      cases n with
      | zero => simp
      | succ n => rw [Nat.add_sub_cancel]; ring

lemma cell_core : ∀ n,
    (sc.rho.iid n [] fun l => ind (x ∈ sc.Core r f l \ sc.D r f []) * φ (sc.tm r f l x))
    ≤ ∑ m ∈ range n, sc.aD r f x *
      (sc.aD r f x * (1 - sc.aD r f x) ^ (m - 1) * ∑ t ∈ range m, φ (t + 1))
  | 0 => by
      simp only [Law.iid]
      rw [ind_neg fun H => (mem_sdiff.1 H).2 (d_Core_D (mem_sdiff.1 H).1)]; simp
  | n + 1 => by
      have := sc.stepD n (fun l => ind (x ∈ sc.Core r f l \ sc.D r f []) * φ (sc.tm r f l x))
        (fun l => ind (x ∈ sc.Core r f l \ sc.D r f []) * φ (sc.tm r f l x))
        (fun l => ind (x ∈ sc.D r f l ∧ x ∉ sc.Core r f l) * φ (sc.tm r f l x))
        (fun _ => 1) (fun ρ => ind (x ∈ sc.Qc r f ρ f))
        fun ρ l hl => by
          have c := d_Core_mid (sc := sc) (r0 := r) (f := f) (x := x) (l2 := []) (ρ := ρ) (l1 := l)
          simp only [List.nil_append] at c
          have p := hφ (sc.tm r f l x)
          by_cases h3 : x ∈ sc.Core r f l
          · simp [ind, c, tm, h3, d_Core_D h3]
          by_cases h1 : x ∈ sc.D r f l <;> by_cases h2 : x ∈ sc.Qc r f ρ f <;>
            by_cases h0 : x ∈ sc.D r f [] <;> simp [ind, c, tm, h1, h2, h3, h0, p]
      rw [Law.E_const, one_mul] at this
      rw [sum_range_succ]
      exact this.trans (add_le_add (cell_core n)
        (mul_le_mul_of_nonneg_left (sc.cell_one r f φ hφ n) (sc.aD0 r f x)))

lemma cell_D (h0 : φ 0 = 0) : ∀ n, (sc.rho.iid n [] fun l => ind (x ∈ sc.D r f l) * φ (sc.tm r f l x))
    ≤ ∑ t ∈ range n, sc.aD r f x * (1 - sc.aD r f x) ^ t * φ (t + 1)
  | 0 => by simp [Law.iid, tm, h0]
  | n + 1 => by
      have := sc.stepD n (fun l => ind (x ∈ sc.D r f l) * φ (sc.tm r f l x))
        (fun l => ind (x ∈ sc.D r f l) * φ (sc.tm r f l x)) (fun l => ind (x ∉ sc.D r f l))
        (fun _ => 1) (fun ρ => ind (x ∈ sc.Qc r f ρ f) * φ (n + 1))
        fun ρ l hl => by
          by_cases h1 : x ∈ sc.D r f l <;> by_cases h2 : x ∈ sc.Qc r f ρ f <;>
            simp [ind, d_D_cons, tm, h1, h2, hl]
      rw [Law.E_const, one_mul, Law.E_mul'] at this
      rw [sum_range_succ]
      exact this.trans (add_le_add (cell_D h0 n) ((mul_le_mul_of_nonneg_left (sc.cell_none r f x n)
        (mul_nonneg (sc.aD0 r f x) (hφ _))).trans_eq (by unfold aD; ring)))

lemma cell_Re (h0 : φ 0 = 0) : ∀ n,
    (sc.rho.iid n [] fun l => ind (x ∈ sc.Re r f l) * φ (sc.tm r f l x))
    ≤ (n - 1 : ℕ) * (sc.bD r f x * ∑ t ∈ range (n - 1), sc.aD r f x * (1 - sc.aD r f x) ^ t * φ (t + 1))
  | 0 => by simp [Law.iid, Re, ind]
  | n + 1 => by
      have := sc.stepD n (fun l => ind (x ∈ sc.Re r f l) * φ (sc.tm r f l x))
        (fun l => ind (x ∈ sc.Re r f l) * φ (sc.tm r f l x))
        (fun l => ind (x ∈ sc.D r f l) * φ (sc.tm r f l x))
        (fun _ => 1) (fun ρ => ind (x ∈ sc.V r f ρ f))
        fun ρ l hl => by
          have p := hφ (sc.tm r f l x)
          by_cases h3 : x ∈ sc.Re r f l
          · by_cases h2 : x ∈ sc.V r f ρ f <;> simp [ind, Re, tm, h3, h2, d_Core_D (d_Re h3).1, p]
          by_cases h1 : x ∈ sc.D r f l <;> by_cases h2 : x ∈ sc.V r f ρ f <;>
            simp [ind, Re, tm, h1, h2, h3]
      rw [Law.E_const, one_mul] at this
      refine this.trans ((add_le_add (cell_Re h0 n) (mul_le_mul_of_nonneg_left
        (sc.cell_D r f φ hφ h0 n) (sc.bD0 r f x))).trans ?_)
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.add_sub_cancel, sum_range_succ]
        have := mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (sc.bD0 r f x) (mul_nonneg (mul_nonneg
          (sc.aD0 r f x) (pow_nonneg (sub_nonneg.2 (sc.aD1 r f x)) n)) (hφ (n + 1))))
        push_cast; linarith
end cell

lemma cells_sum (s : Finset ℕ) (A : R0 → (X → Y) → List (M × R) → Finset X) (φ : ℕ → ℕ → ℝ)
    (c : R0 → (X → Y) → X → ℝ) (B : ℝ) (hB : ∀ r f, ∑ x, c r f x ≤ B)
    (h : ∀ r f x, ∑ n ∈ s, wD n * (sc.rho.iid n [] fun l => ind (x ∈ A r f l) * φ n (sc.tm r f l x))
      ≤ c r f x) :
    ∑ n ∈ s, wD n * (sc.EE n fun r f l => ∑ x ∈ A r f l, φ n (sc.tm r f l x)) ≤ B := by
  simp only [EE, EW, ← Law.E_mul, ← Law.E_sum]
  refine Law.E_le _ fun r => Law.E_le _ fun f => le_trans ?_ (hB r f)
  simp only [fun n l => (d_sum_ind (A r f l) fun x => φ n (sc.tm r f l x)).symm, Law.iid_sum, mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun x _ => h r f x

lemma core_sum {Q0 qS v q : ℕ} (hb : sc.Bounds Q0 qS v) (hq : qS + v ≤ q) (N : ℕ) (φ : ℕ → ℕ → ℝ)
    (hφ : ∀ n t, 0 ≤ φ n t) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ m, 1 ≤ m → ∑ n ∈ Ioc m N, wD n * ∑ t ∈ range m, φ n (t + 1) ≤ κ) :
    ∑ n ∈ range (N + 1), wD n *
      (sc.EE n fun r f l => ∑ x ∈ sc.Core r f l \ sc.D r f [], φ n (sc.tm r f l x)) ≤ κ * q := by
  refine sc.cells_sum _ _ φ (fun r f x => κ * sc.aD r f x) _ (fun r f => ?_) fun r f x => ?_
  · rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    simp only [aD, ← Law.E_sum]
    refine Law.E_le _ fun ρ => ?_
    have := d_sum_ind (sc.Qc r f ρ f).toFinset fun _ => 1
    simp only [mul_one, List.mem_toFinset, sum_const, nsmul_eq_mul] at this
    rw [this]
    exact_mod_cast (List.toFinset_card_le _).trans (sc.d_Qc_len hb hq r f ρ f)
  · refine (sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (sc.cell_core r f (φ n) (hφ n) n)
      (wD_nonneg n)).trans ?_
    have a0 := sc.aD0 r f x
    have a1 := sc.aD1 r f x
    set a := sc.aD r f x
    simp only [mul_sum (range _) (fun m => a * (a * (1 - a) ^ (m - 1) * ∑ t ∈ range m, φ _ (t + 1)))]
    rw [d_swap, sum_range_succ']
    simp only [range_zero, sum_empty, mul_zero, sum_const_zero, add_zero, Nat.add_sub_cancel]
    refine le_trans (sum_le_sum (g := fun m => κ * a * (a * (1 - a) ^ m)) fun m _ => ?_) ?_
    · have := mul_le_mul_of_nonneg_left (h (m + 1) (by omega))
        (mul_nonneg a0 (mul_nonneg a0 (pow_nonneg (sub_nonneg.2 a1) m)))
      rw [mul_sum] at this
      exact le_trans (le_of_eq (sum_congr rfl fun n _ => by ring)) (this.trans_eq (by ring))
    · rw [← mul_sum]; exact mul_le_of_le_one_right (by positivity) (d_geom a1 N)

lemma re_sum {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) (N : ℕ) (φ : ℕ → ℕ → ℝ)
    (hφ : ∀ n t, 0 ≤ φ n t) (h0 : ∀ n, φ n 0 = 0) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ t, 1 ≤ t → ∑ n ∈ Ioc t N, φ n t / n ≤ κ) :
    ∑ n ∈ range (N + 1), wD n * (sc.EE n fun r f l => ∑ x ∈ sc.Re r f l, φ n (sc.tm r f l x))
      ≤ κ * v := by
  refine sc.cells_sum _ _ φ (fun r f x => κ * sc.bD r f x) _ (fun r f => ?_) fun r f x => ?_
  · rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    simp only [bD, ← Law.E_sum]
    refine Law.E_le _ fun ρ => ?_
    have := d_sum_ind (sc.V r f ρ f) fun _ => 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at this
    rw [this]
    exact_mod_cast sc.V_card hb ..
  · have a0 := sc.aD0 r f x
    have a1 := sc.aD1 r f x
    have b0 := sc.bD0 r f x
    refine (sum_le_sum (g := fun n => ∑ t ∈ range (n - 1),
        sc.bD r f x * (sc.aD r f x * (1 - sc.aD r f x) ^ t) * (φ n (t + 1) / n)) fun n _ =>
      (mul_le_mul_of_nonneg_left (sc.cell_Re r f (φ n) (hφ n) (h0 n) n) (wD_nonneg n)).trans_eq ?_).trans ?_
    · rw [mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun t ht => ?_
      have := mem_range.1 ht
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have : (0 : ℝ) < k := by exact_mod_cast (by omega)
      simp only [wD, Nat.add_sub_cancel]; push_cast; rw [add_sub_cancel_right]; field_simp
    · rw [sum_comm' (t' := range N) (s' := fun t => Ioc (t + 1) N)
        fun n m => by simp only [mem_range, mem_Ioc]; omega]
      refine le_trans (sum_le_sum (g := fun t => κ * sc.bD r f x * (sc.aD r f x * (1 - sc.aD r f x) ^ t))
        fun t _ => ?_) ?_
      · rw [← mul_sum]
        exact (mul_le_mul_of_nonneg_left (h (t + 1) (by omega))
          (mul_nonneg b0 (mul_nonneg a0 (pow_nonneg (sub_nonneg.2 a1) t)))).trans_eq (by ring)
      · rw [← mul_sum]; exact mul_le_of_le_one_right (by positivity) (d_geom a1 N)

lemma EE_nonneg' (n : ℕ) {G : R0 → (X → Y) → List (M × R) → ℝ} (h : ∀ r f l, 0 ≤ G r f l) :
    0 ≤ sc.EE n G := (sc.EE_const n 0).symm.trans_le (sc.EE_mono fun r f l _ => h r f l)

lemma core_cells_le {Q0 qS v q : ℕ} (hb : sc.Bounds Q0 qS v) (hq : qS + v ≤ q) (N : ℕ) :
    ∑ n ∈ range (N + 1), wD n * (sc.EE n fun r f l => (sc.Core r f l \ sc.D r f []).card) ≤ q := by
  have := sc.core_sum hb hq N (fun _ _ => 1) (fun _ _ => zero_le_one) zero_le_one fun m hm => by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [← sum_mul, sum_const, card_range, nsmul_eq_mul, mul_one, ← le_div_iff₀ hm']
    exact wD_tail hm N
  simpa using this

theorem weight_sum_bound : sc.CoreMassSum := by
  intro Q0 qS v q N hb hq
  refine le_trans (le_of_eq (sum_congr rfl fun n _ => ?_)) ((sum_le_sum_of_subset_of_nonneg
    (s := Icc 2 N) (fun n hn => by simp only [mem_Icc, mem_range] at *; omega) fun n _ _ =>
      mul_nonneg (wD_nonneg n) (sc.EE_nonneg' n fun _ _ _ => by positivity)).trans (sc.core_cells_le hb hq N))
  rw [wD, En_eq]; ring
end Scheme
end PlainSigFloors
