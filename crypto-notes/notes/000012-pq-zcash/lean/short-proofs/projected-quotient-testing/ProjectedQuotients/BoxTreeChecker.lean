import ProjectedQuotients.StaggeredTermChecker
/-! The checker for `𝖯`: a tree of boxes in (norm, norm', degree, misses', common points). A leaf is one cell
for each degree. -/
open Finset
open scoped Classical
namespace ProjQuotientTest.StaggerCheckTables
open PolyMultLevels (force force_eq)
noncomputable section

inductive Tr
  | e | a | b | c | d
  | i (m : ℕ) (l r : Tr) | h (m : ℕ) (l r : Tr) | t (m : ℕ) (l r : Tr) | u (m : ℕ) (l r : Tr) | y (m : ℕ) (l r : Tr)

variable (x : RowStaggered) (h : Hint)
def w (i u : ℕ) : ℕ := F u + h.l * (i + u) - (h.N * u + sl h u + 65536 * x.x₁)
def M (i : ℕ) : ℕ := tab h.M i
def tabM : Bool := allN (x.I + 1) fun i => (up (M h i + 65536 * 40 - M h (i + 1)) + sumN (x.U + 1) fun u =>
  if x.d + 1 + 2 * i + u ≤ x.A then up (h.N * (x.d + 1 + 2 * i) + F (x.A - u - (x.d + 1 + 2 * i)) + 65536 * 40 -
    (w x h i u + F (x.A - u) + M h (i + 1))) else 0).ble (2 ^ 56)
def bad : ℕ := 2 ^ 300
def lf (ok : Bool) (i₁ h₁ u₁ c p q : ℕ) : ℕ :=
  bif ok && i₁.ble x.I && h₁.ble x.I && u₁.ble x.U then c * up (p + 65536 * x.x₂ + Z - q) else bad
def ev : Tr → (i₀ i₁ h₀ h₁ t₀ t₁ u₀ u₁ y₀ y₁ : ℕ) → ℕ
  | .e, i₀, i₁, h₀, h₁, t₀, t₁, u₀, u₁, y₀, y₁ =>
    bif i₁.blt h₀ || t₁.blt i₀ || (x.d + i₁ + h₁).blt (y₀ + t₀) || x.A.blt (x.d + 1 + 2 * h₀ + u₀) then 0 else bad
  | .a, i₀, i₁, h₀, h₁, t₀, t₁, u₀, u₁, y₀, y₁ => force (2 * t₁ + 1 - i₀) fun J =>
    lf x ((J + u₁ + y₁).ble x.A) i₁ h₁ u₁ (t₁ + 1 - t₀) (M h (i₁ + 1) + h.N * J + F (x.A - u₁ - y₁ - J))
      (F (x.A - u₁ - y₁) + h.l * (x.e + min t₁ x.e))
  | .b, i₀, i₁, h₀, h₁, t₀, t₁, u₀, u₁, y₀, y₁ => force (2 * t₁ + 1 - i₀) fun J =>
    lf x ((J + u₁ + y₁).ble x.A && (x.d + 2 * h₁ + i₀).ble (3 * t₀)) i₁ h₁ u₁ (t₁ + 1 - t₀)
      (M h (i₁ + 1) + h.N * J + F (x.A - u₁ - y₁ - J) + 65536)
      (F (x.A - u₁ - y₁) + h.l * (x.e + min t₁ x.e) + w x h h₀ u₀)
  | .c, i₀, i₁, h₀, h₁, t₀, t₁, u₀, u₁, y₀, y₁ =>
    lf x (y₀.ble (x.d + 1)) i₁ h₁ u₁ (t₁ + 1 - t₀) (M h (i₁ + 1) + M h (h₁ + 1) + 2 * F x.A + 65536)
      (h.N * y₀ + F y₀ + 2 * F (x.A - y₀) + h.l * (x.e + min t₀ x.e))
  | .d, i₀, i₁, h₀, h₁, t₀, t₁, u₀, u₁, y₀, y₁ =>
    lf x (y₀.ble (x.d + 1) && (x.d + 1 + 2 * h₁ + u₁).ble x.A) i₁ h₁ u₁ ((t₁ + 1 - t₀) * ((h₁ + 1 - h₀) * (u₁ + 1 - u₀)))
      (M h (i₁ + 1) + h.N * (x.d + 1 + 2 * h₁ - y₀) + F (x.A - u₁ - (x.d + 1 + 2 * h₁)) + F x.A + 65536)
      (F y₀ + F (x.A - y₀) + F (x.A - u₁ - y₀) + w x h h₀ u₀ + h.l * (x.e + min t₀ x.e))
  | .i m l r, i₀, i₁, h₀, h₁, t₀, t₁, u₀, u₁, y₀, y₁ =>
    ev l i₀ m h₀ h₁ t₀ t₁ u₀ u₁ y₀ y₁ + ev r m.succ i₁ h₀ h₁ t₀ t₁ u₀ u₁ y₀ y₁
  | .h m l r, i₀, i₁, h₀, h₁, t₀, t₁, u₀, u₁, y₀, y₁ =>
    ev l i₀ i₁ h₀ m t₀ t₁ u₀ u₁ y₀ y₁ + ev r i₀ i₁ m.succ h₁ t₀ t₁ u₀ u₁ y₀ y₁
  | .t m l r, i₀, i₁, h₀, h₁, t₀, t₁, u₀, u₁, y₀, y₁ =>
    ev l i₀ i₁ h₀ h₁ t₀ m u₀ u₁ y₀ y₁ + ev r i₀ i₁ h₀ h₁ m.succ t₁ u₀ u₁ y₀ y₁
  | .u m l r, i₀, i₁, h₀, h₁, t₀, t₁, u₀, u₁, y₀, y₁ =>
    ev l i₀ i₁ h₀ h₁ t₀ t₁ u₀ m y₀ y₁ + ev r i₀ i₁ h₀ h₁ t₀ t₁ m.succ u₁ y₀ y₁
  | .y m l r, i₀, i₁, h₀, h₁, t₀, t₁, u₀, u₁, y₀, y₁ =>
    ev l i₀ i₁ h₀ h₁ t₀ t₁ u₀ u₁ y₀ m + ev r i₀ i₁ h₀ h₁ t₀ t₁ u₀ u₁ m.succ y₁

def price (κ : Cls) : ℝ := 1 / x.Q ^ (x.e + min κ.lam x.e) * ![m1 x.Q x.n x.d x.A x.ε' κ, m2 x.Q x.n x.d x.A x.ε' κ,
  m3 x.Q x.n x.d x.A x.ε' κ 0, m3 x.Q x.n x.d x.A x.ε' κ κ.y₀] κ.mode
def Adm (κ : Cls) : Prop := (∀ t ∈ κ.ts, t ∈ x.low ∧ κ.i ≤ t.1) ∧ (∀ t ∈ κ.ts', t ∈ x.low ∧ t.1 ≤ κ.i' ∧ t.2 ≤ κ.ub) ∧
  κ.y₀ ≤ x.d + 1 ∧ (κ.mode ≤ 1 → κ.j + κ.ub + κ.y₁ ≤ x.A) ∧ (κ.mode = 1 → κ.j + κ.j' x.d + κ.ub ≤ x.A)
abbrev u1 : ℝ := E (-(65536 * x.x₂) - 65536 * 256)
def Cov (p : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) (S : ℕ) : Prop := ∃ cls : Finset Cls, (∀ κ ∈ cls, Adm x κ) ∧
  (∀ i j t u y v, p i j t u y → j ≤ i → i ≤ t → y + t ≤ x.d + i + j → (i, v) ∈ x.low ∧ (j, u) ∈ x.low →
    ∃ κ ∈ cls, κ.Has (i, v) (j, u) t y) ∧
  ∑ κ ∈ cls, price x κ ≤ S * u1 x
def Box (i₀ i₁ h₀ h₁ t₀ t₁ u₀ u₁ y₀ y₁ i j t u y : ℕ) : Prop :=
  i₀ ≤ i ∧ i ≤ i₁ ∧ h₀ ≤ j ∧ j ≤ h₁ ∧ t₀ ≤ t ∧ t ≤ t₁ ∧ u₀ ≤ u ∧ u ≤ u₁ ∧ y₀ ≤ y ∧ y ≤ y₁

variable {x h}
lemma vv_nn (t : ℕ × ℕ) : 0 ≤ vv x.Q x.n x.ε' t :=
  le_min zero_le_one (div_nonneg (ws_nn _ _ _ _) (by unfold RowStaggered.ε'; positivity))
lemma FF_nn (ts : Finset (ℕ × ℕ)) (y : ℕ) : 0 ≤ FF x.Q x.n x.d x.A x.ε' ts y :=
  sum_nonneg fun t _ => mul_nonneg (vv_nn t) (by positivity)
lemma mx_nn {α : Type} (s : Finset α) (f : α → ℝ) : 0 ≤ mx s f := (le_fold_max _).2 (Or.inl le_rfl)
lemma m1_nn (κ : Cls) : 0 ≤ m1 x.Q x.n x.d x.A x.ε' κ := mul_nonneg (FF_nn _ _) (by positivity)
lemma m3_nn (κ : Cls) (y : ℕ) : 0 ≤ m3 x.Q x.n x.d x.A x.ε' κ y :=
  mul_nonneg (mul_nonneg (by positivity) (FF_nn _ _)) (FF_nn _ _)
lemma price_nn (κ : Cls) : 0 ≤ price x κ := by
  refine mul_nonneg (by positivity) ?_
  generalize κ.mode = m
  fin_cases m
  exacts [m1_nn κ, mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (m1_nn κ)) (mx_nn _ _)) (by positivity),
    m3_nn κ _, m3_nn κ _]
lemma Cov.join {p p₁ p₂ : ℕ → ℕ → ℕ → ℕ → ℕ → Prop} {S₁ S₂ : ℕ} (h1 : Cov x p₁ S₁) (h2 : Cov x p₂ S₂)
    (hp : ∀ i j t u y, p i j t u y → p₁ i j t u y ∨ p₂ i j t u y) : Cov x p (S₁ + S₂) := by
  obtain ⟨c₁, a₁, b₁, s₁⟩ := h1
  obtain ⟨c₂, a₂, b₂, s₂⟩ := h2
  refine ⟨c₁ ∪ c₂, fun κ hκ => (mem_union.1 hκ).elim (a₁ κ) (a₂ κ), fun i j t u y v q k1 k2 k3 k4 => ?_, ?_⟩
  · rcases hp _ _ _ _ _ q with q | q
    · obtain ⟨κ, m, z⟩ := b₁ _ _ _ _ _ v q k1 k2 k3 k4; exact ⟨κ, mem_union_left _ m, z⟩
    · obtain ⟨κ, m, z⟩ := b₂ _ _ _ _ _ v q k1 k2 k3 k4; exact ⟨κ, mem_union_right _ m, z⟩
  · have := sum_union_inter (s₁ := c₁) (s₂ := c₂) (f := price x)
    have := sum_nonneg (s := c₁ ∩ c₂) fun κ _ => price_nn (x := x) κ
    push_cast; linarith

lemma cond_lt {k : Bool} {a b : ℕ} (h : (bif k then a else b) < b) : k = true ∧ (bif k then a else b) = a := by
  cases k
  exacts [absurd h (lt_irrefl _), ⟨rfl, rfl⟩]
def cell (x : RowStaggered) (i₀ i₁ h₀ h₁ u₀ u₁ y₀ y₁ : ℕ) (md : Fin 4) (t : ℕ) : Cls :=
  ⟨i₀, h₁, u₁, t, {s ∈ x.low | i₀ ≤ s.1 ∧ s.1 ≤ i₁}, {s ∈ Icc h₀ h₁ ×ˢ Icc u₀ u₁ | s ∈ x.low}, y₀, y₁, md⟩
lemma leaf {ok : Bool} {i₀ i₁ h₀ h₁ t₀ t₁ u₀ u₁ y₀ y₁ c p q : ℕ} (z₀ : ℕ) (md : Fin 4) (hz : z₀ ≤ y₀)
    (hb : lf x ok i₁ h₁ u₁ ((t₁ + 1 - t₀) * c) p q < bad)
    (hp : ok → i₁ ≤ x.I → h₁ ≤ x.I → u₁ ≤ x.U → ∀ t, t₀ ≤ t → i₀ ≤ t → t ≤ t₁ →
      (z₀ ≤ x.d + 1 ∧ (md ≤ 1 → 2 * t + 1 - i₀ + u₁ + y₁ ≤ x.A) ∧ (md = 1 → x.d + 2 * h₁ + i₀ ≤ 3 * t)) ∧
      price x (cell x i₀ i₁ h₀ h₁ u₀ u₁ z₀ y₁ md t) ≤ c * E (p - q)) :
    Cov x (Box i₀ i₁ h₀ h₁ t₀ t₁ u₀ u₁ y₀ y₁) (lf x ok i₁ h₁ u₁ ((t₁ + 1 - t₀) * c) p q) := by
  rw [lf] at hb ⊢
  obtain ⟨hk, e0⟩ := cond_lt hb
  rw [e0]
  clear hb e0
  simp only [Bool.and_eq_true, Nat.ble_eq] at hk
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hk
  replace hp := hp k1 k2 k3 k4
  refine ⟨{t ∈ Icc t₀ t₁ | i₀ ≤ t}.image (cell x i₀ i₁ h₀ h₁ u₀ u₁ z₀ y₁ md), fun κ hκ => ?_,
    fun i j t u y v b _ _ _ b' => ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := mem_image.1 hκ
    rw [mem_filter, mem_Icc] at ht
    obtain ⟨⟨a1, a2, a3⟩, -⟩ := hp t ht.1.1 ht.2 ht.1.2
    refine ⟨fun s hs => ?_, fun s hs => ?_, a1, a2, fun e => ?_⟩
    · simp only [cell, RowStaggered.low, mem_filter, mem_product, mem_Icc, mem_range] at hs ⊢; omega
    · simp only [cell, RowStaggered.low, mem_filter, mem_product, mem_Icc, mem_range] at hs ⊢; omega
    · have := a2 (le_of_eq e); have := a3 e
      simp only [cell, Cls.j, Cls.j']; omega
  · unfold Box at b
    refine ⟨_, mem_image_of_mem _ (show t ∈ _ by rw [mem_filter, mem_Icc]; omega), ?_⟩
    simp only [Cls.Has, cell, mem_filter, mem_product, mem_Icc, b'.1, b'.2, true_and, and_true]; omega
  · refine (sum_le_card_nsmul _ _ (c * (up (p + 65536 * x.x₂ + Z - q) * u1 x)) fun κ hκ => ?_).trans ?_
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 hκ
      rw [mem_filter, mem_Icc] at ht
      exact (hp t ht.1.1 ht.2 ht.1.2).2.trans (mul_le_mul_of_nonneg_left
        (upE le_rfl (by push_cast; linarith [Zc])) (by positivity))
    · have := (E_pos (-(65536 * x.x₂) - 65536 * 256)).le
      rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)
      exact card_image_le.trans ((card_filter_le _ _).trans (Nat.card_Icc _ _).le)

variable (H : pre x h)
include H
lemma vE {i u i₀ u₀ : ℕ} (hu : u ≤ 2100) (h1 : i₀ ≤ i) (h2 : u₀ ≤ u) : vv x.Q x.n x.ε' (i, u) ≤ E (-w x h i₀ u₀) := by
  unfold w
  rcases le_total (F u₀ + h.l * (i₀ + u₀)) (h.N * u₀ + sl h u₀ + 65536 * x.x₁) with c | c
  · rw [Nat.sub_eq_zero_of_le c]; exact (min_le_left _ _).trans (leE oneE (by simp))
  · rw [Nat.cast_sub c]
    exact (min_le_right _ _).trans (leE (divE (wE1 H hu h1 h2) (eps_eq x.x₁).ge) (by push_cast; linarith))
/-- one term of `𝖥(y)`, against the corner of a box -/
lemma fE {i u i₀ u₀ i₁ u₁ y : ℕ} (h1 : i₀ ≤ i) (h2 : u₀ ≤ u) (h3 : i ≤ i₁) (h4 : u ≤ u₁) (h5 : x.d + 1 + 2 * i₁ + u₁ ≤ x.A)
    (hy : y ≤ x.d + 1) :
    vv x.Q x.n x.ε' (i, u) * (x.n.choose (x.d + 1 + 2 * i - y) / (x.A - u - y).choose (x.d + 1 + 2 * i - y)) ≤
      E (h.N * (x.d + 1 + 2 * i₁ - y : ℕ) + F (x.A - u₁ - (x.d + 1 + 2 * i₁)) - F (x.A - u₁ - y) - w x h i₀ u₀) := by
  have P := pre' H
  refine leE (mulE (vE H (by omega) h1 h2) (ratio (hN H) (by omega) (by omega)) (by positivity)) ?_
  obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le h3
  obtain ⟨η, rfl⟩ := Nat.exists_eq_add_of_le h4
  obtain ⟨j, hj⟩ : ∃ j, x.d + 1 + 2 * i = y + j := Nat.exists_eq_add_of_le (by omega)
  obtain ⟨a, ha⟩ : ∃ a, x.A = u + η + y + j + 2 * δ + a := Nat.exists_eq_add_of_le (by omega)
  have c1 := F_conv (a + 2 * δ) j η (by omega)
  have c2 := F_up P.2.1 a (2 * δ) (by omega)
  have c3 : (F x.A - F (x.A - 1)) * (2 * δ) ≤ h.N * (2 * δ) := Nat.mul_le_mul_right _ (by omega)
  rw [show x.d + 1 + 2 * i - y = j by omega, show x.d + 1 + 2 * (i + δ) - y = j + 2 * δ by omega,
    show x.A - u - y - j = a + 2 * δ + η by omega, show x.A - u - y = a + 2 * δ + j + η by omega,
    show x.A - (u + η) - (x.d + 1 + 2 * (i + δ)) = a by omega, show x.A - (u + η) - y = a + 2 * δ + j by omega]
  have c : F (a + 2 * δ + η) + F (a + 2 * δ + j) ≤ F a + h.N * (2 * δ) + F (a + 2 * δ + j + η) := by omega
  have c' := (Nat.cast_le (α := ℝ)).2 c
  push_cast at c' ⊢; linarith
lemma FE (T : tabM x h) {y : ℕ} (hy : y ≤ x.d + 1) : ∀ m ≤ x.I + 1, ∀ ts : Finset (ℕ × ℕ),
    (∀ t ∈ ts, (t.1 < m ∧ t.2 ≤ x.U) ∧ x.d + 1 + 2 * t.1 + t.2 ≤ x.A) → FF x.Q x.n x.d x.A x.ε' ts y ≤ E (M h m + (F x.A - F (x.A - y) - h.N * y)) := by
  have P := pre' H
  intro m hm ts hts
  refine (sum_le_sum_of_subset_of_nonneg (t := {t ∈ range m ×ˢ range (x.U + 1) | x.d + 1 + 2 * t.1 + t.2 ≤ x.A})
    (fun t ht => ?_)
    fun t _ _ => mul_nonneg (vv_nn t) (by positivity)).trans ?_
  · have := hts t ht
    simp only [mem_filter, mem_product, mem_range]; omega
  clear hts
  rw [sum_filter, sum_product]
  induction m with
  | zero => simpa using (E_pos _).le
  | succ m ih =>
    refine leE (fitE (b := M h (m + 1) + (F x.A - F (x.A - y) - h.N * y) - 65536 * 56) ?_
      (Nat.le_of_ble_eq_true (allN_spec T m hm))) (by linarith)
    rw [sum_range_succ, Nat.cast_add, add_mul]
    refine add_le_add (upE (ih (by omega)) (by push_cast; linarith)) (sum1 fun u hu => ?_)
    dsimp only
    split_ifs with hv
    swap
    · simp
    refine upE (fE H le_rfl le_rfl le_rfl le_rfl hv hy) ?_
    have c := F_conv (x.A - u - y) u y (by omega)
    rw [show x.A - u - y + y = x.A - u by omega, show x.A - u - y + u = x.A - y by omega,
      show x.A - y + y = x.A by omega] at c
    have c' := (Nat.cast_le (α := ℝ)).2 c
    rw [Nat.cast_sub (show y ≤ x.d + 1 + 2 * m by omega)]
    push_cast at c' ⊢; linarith
lemma m1E (T : tabM x h) {i₀ i₁ h₀ h₁ t t₁ u₀ u₁ y₁ J : ℕ} {md : Fin 4} (hJ : 2 * t₁ + 1 - i₀ = J) (k : J + u₁ + y₁ ≤ x.A)
    (k1 : i₁ ≤ x.I) (k2 : i₀ ≤ t) (k3 : t ≤ t₁) :
    1 / x.Q ^ (x.e + min t x.e) * m1 x.Q x.n x.d x.A x.ε' (cell x i₀ i₁ h₀ h₁ u₀ u₁ 0 y₁ md t) ≤
      E (M h (i₁ + 1) + h.N * J + F (x.A - u₁ - y₁ - J) - (F (x.A - u₁ - y₁) + h.l * (x.e + min t₁ x.e : ℕ))) := by
  have P := pre' H
  refine leE (mulE (divE oneE (qE H _).ge) (mulE (FE H T (Nat.zero_le _) (i₁ + 1) (by omega) _ fun s hs => ?_)
    (ratio (hN H) (x := x.A - u₁ - y₁) (j := 2 * t + 1 - i₀) (by omega) (by omega)) (by positivity)) (m1_nn _)) ?_
  · simp only [cell, RowStaggered.low, mem_filter, mem_product, mem_Icc, mem_range] at hs; omega
  obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le k3
  generalize hj : 2 * t + 1 - i₀ = j
  obtain rfl : J = j + 2 * δ := by omega
  have c2 := F_up P.2.1 (x.A - u₁ - y₁ - (j + 2 * δ)) (2 * δ) (by omega)
  rw [show x.A - u₁ - y₁ - (j + 2 * δ) + 2 * δ = x.A - u₁ - y₁ - j by omega] at c2
  have c3 := Nat.mul_le_mul_right δ P.2.2.2.2.2.1
  have c4 := Nat.mul_le_mul_left h.l (show x.e + min (t + δ) x.e ≤ x.e + min t x.e + δ by omega)
  generalize x.e + min (t + δ) x.e = a at *
  generalize x.e + min t x.e = b at *
  generalize F x.A - F (x.A - 1) = G at *
  have d2 := (Nat.cast_le (α := ℝ)).2 c2
  have d3 := (Nat.cast_le (α := ℝ)).2 c3
  have d4 := (Nat.cast_le (α := ℝ)).2 c4
  push_cast at d2 d3 d4 ⊢
  simp only [Nat.sub_zero]; linarith
lemma qm {t₀ t : ℕ} (k : t₀ ≤ t) : (1 : ℝ) / x.Q ^ (x.e + min t x.e) ≤ E (-(h.l * (x.e + min t₀ x.e : ℕ))) := by
  have c4 := (Nat.cast_le (α := ℝ)).2 (Nat.mul_le_mul_left h.l (show x.e + min t₀ x.e ≤ x.e + min t x.e by omega))
  rw [Nat.cast_mul, Nat.cast_mul] at c4
  exact leE (divE oneE (qE H _).ge) (by linarith)

lemma ev_spec (T : tabM x h) (tr : Tr) : ∀ i₀ i₁ h₀ h₁ t₀ t₁ u₀ u₁ y₀ y₁, ev x h tr i₀ i₁ h₀ h₁ t₀ t₁ u₀ u₁ y₀ y₁ < bad →
    Cov x (Box i₀ i₁ h₀ h₁ t₀ t₁ u₀ u₁ y₀ y₁) (ev x h tr i₀ i₁ h₀ h₁ t₀ t₁ u₀ u₁ y₀ y₁) := by
  have P := pre' H
  induction tr <;> intro i₀ i₁ h₀ h₁ t₀ t₁ u₀ u₁ y₀ y₁ hb <;> rw [ev] at hb ⊢
  · obtain ⟨hk, e0⟩ := cond_lt hb
    rw [e0]
    simp only [Bool.or_eq_true, Nat.blt_eq] at hk
    exact ⟨∅, by simp, fun i j t u y v b _ _ _ b' => by
      have := (mem_filter.1 b'.2).2
      unfold Box at b; dsimp only at this; omega, by simp⟩
  · rw [force_eq, ← mul_one (t₁ + 1 - t₀)] at hb ⊢
    refine leaf 0 0 (Nat.zero_le _) hb fun k k1 k2 k3 t a1 a2 a3 => ?_
    rw [Nat.ble_eq] at k
    refine ⟨⟨by omega, fun _ => by omega, fun e => absurd e (by decide)⟩, ?_⟩
    rw [Nat.cast_one, one_mul]
    exact leE (m1E H T rfl k k1 a2 a3) (by simp only [Nat.cast_add _ (_ * _), Nat.cast_add _ (F _), Nat.cast_mul]; rfl)
  · rw [force_eq, ← mul_one (t₁ + 1 - t₀)] at hb ⊢
    refine leaf 0 1 (Nat.zero_le _) hb fun k k1 k2 k3 t a1 a2 a3 => ?_
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at k
    refine ⟨⟨by omega, fun _ => by omega, fun e => by omega⟩, ?_⟩
    have j0 : (cell x i₀ i₁ h₀ h₁ u₀ u₁ 0 y₁ 1 t).j' x.d = 0 := by simp only [cell, Cls.j, Cls.j']; omega
    have v : mx {s ∈ Icc h₀ h₁ ×ˢ Icc u₀ u₁ | s ∈ x.low} (vv x.Q x.n x.ε') ≤ E (-w x h h₀ u₀) :=
      (fold_max_le _).2 ⟨(E_pos _).le, fun s hs => by
        simp only [mem_filter, mem_product, mem_Icc] at hs
        exact vE H (i := s.1) (u := s.2) (by omega) hs.1.1.1 hs.1.2.1⟩
    have z := mulE (mulE (m1E H T (h₀ := h₀) (h₁ := h₁) (u₀ := u₀) (md := 1) rfl k.1 k1 a2 a3) twoE two_pos.le) v (mx_nn _ _)
    rw [Nat.cast_one, one_mul]
    refine leE (le_trans (le_of_eq ?_) z) (by generalize x.e + min t₁ x.e = a; push_cast; linarith)
    show _ * m2 _ _ _ _ _ _ = _
    rw [m2, j0]; simp only [cell, Nat.choose_zero_right, Nat.cast_one]; ring
  · rw [← mul_one (t₁ + 1 - t₀)] at hb ⊢
    refine leaf y₀ 3 le_rfl hb fun k k1 k2 k3 t a1 a2 a3 => ?_
    rw [Nat.ble_eq] at k
    refine ⟨⟨k, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩, ?_⟩
    rw [Nat.cast_one, one_mul]
    refine leE (mulE (qm H a1) (mulE (mulE (mulE twoE (chooseE (hN H) (j := y₀) (by omega)) (by positivity))
      (FE H T k (i₁ + 1) (by omega) _ fun s hs => ?_) (FF_nn _ _)) (FE H T k (h₁ + 1) (by omega) _ fun s hs => ?_)
      (FF_nn _ _)) (m3_nn (cell x i₀ i₁ h₀ h₁ u₀ u₁ y₀ y₁ 3 t) _))
      (by generalize x.e + min t₀ x.e = a; push_cast; linarith)
    all_goals simp only [cell, RowStaggered.low, mem_filter, mem_product, mem_Icc, mem_range] at hs; omega
  · refine leaf y₀ 3 le_rfl hb fun k k1 k2 k3 t a1 a2 a3 => ?_
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at k
    obtain ⟨k, k4⟩ := k
    refine ⟨⟨k, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩, ?_⟩
    have z1 := mulE (qm H a1) (mulE (mulE twoE (chooseE (hN H) (j := y₀) (by omega)) (by positivity))
      (FE H T k (i₁ + 1) (by omega) {s ∈ x.low | i₀ ≤ s.1 ∧ s.1 ≤ i₁} fun s hs => by
        simp only [RowStaggered.low, mem_filter, mem_product, mem_Icc, mem_range] at hs; omega) (FF_nn _ _))
      (mul_nonneg (by positivity) (FF_nn _ _))
    have z2 : FF x.Q x.n x.d x.A x.ε' (Icc h₀ h₁ ×ˢ Icc u₀ u₁) y₀ ≤ _ := sum_le_card_nsmul _ _ _ fun s hs => by
      simp only [mem_product, mem_Icc] at hs
      exact fE H (i := s.1) (u := s.2) hs.1.1 hs.2.1 hs.1.2 hs.2.2 k4 k
    rw [card_product, Nat.card_Icc, Nat.card_Icc, nsmul_eq_mul] at z2
    have z3 : FF x.Q x.n x.d x.A x.ε' {s ∈ Icc h₀ h₁ ×ˢ Icc u₀ u₁ | s ∈ x.low} y₀ ≤ _ :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ => mul_nonneg (vv_nn t) (by positivity)).trans z2
    have z := mul_le_mul z1 z3 (FF_nn _ _) (E_pos _).le
    rw [mul_left_comm (E _), ← E_add, mul_assoc] at z
    exact z.trans (mul_le_mul_of_nonneg_left (E_mono (by generalize x.e + min t₀ x.e = a; push_cast; linarith))
      (by positivity))
  all_goals
    rename_i m l r ihl ihr
    exact (ihl _ _ _ _ _ _ _ _ _ _ (by omega)).join (ihr _ _ _ _ _ _ _ _ _ _ (by omega))
      fun i j t u y b => by unfold Box at *; omega
omit H

variable (x h) in
def top (tr : Tr) : ℕ := s1 x h + ev x h tr 0 x.I 0 x.I 0 (x.d + 2 * x.I) 0 x.U 0 (x.d + x.I) +
  up (65536 + h.l * (x.e / 2) + Z - h.l * x.e)

theorem sound {tr : Tr} (H : pre x h) (T : tabM x h) (S : sums x h) (f1 : fin (top x h tr) x.b₁)
    (f2 : fin (sa x h) x.b₂) (f3 : fin (sb x h) x.b₃) : x.Holds := by
  have P := pre' H
  have hb : top x h tr < bad := by
    by_contra c
    have a := Nat.pow_le_pow_left (not_lt.1 c) 10
    have b : top x h tr ^ 10 * 2 ^ x.b₁ ≤ 2 ^ 2560 := Nat.le_of_ble_eq_true f1
    exact absurd (a.trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans b)) (by decide +kernel)
  obtain ⟨cls, a, b, c⟩ := ev_spec H T tr _ _ _ _ _ _ _ _ _ _
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) hb)
  have lo : ∀ t ∈ x.low, t.1 ≤ x.I ∧ t.2 ≤ x.U ∧ x.d + 1 + 2 * t.1 + t.2 ≤ x.A := fun t ht => by
    simp only [RowStaggered.low, mem_filter, mem_product, mem_range] at ht; omega
  refine ⟨H.1, cls, ⟨fun t ht => by have := lo t ht; omega, fun κ k => (a κ k).1, fun κ k => (a κ k).2.1,
    fun κ k => (a κ k).2.2.1, fun κ k => (a κ k).2.2.2.1, fun κ k => (a κ k).2.2.2.2, ?_⟩, fun g hg => fin_spec f1 ?_,
    fin_spec f2 (sa_spec H), fin_spec f3 (sb_spec H)⟩
  · intro t ht t' ht' lam y k1 k2 k3
    have := lo t ht
    have := lo t' ht'
    rcases le_total t'.1 t.1 with o | o
    · obtain ⟨κ, m, z⟩ := b t.1 t'.1 lam t'.2 y t.2 (by unfold Box; omega) o k1 k3 ⟨ht, ht'⟩
      exact ⟨κ, m, Or.inl z⟩
    · obtain ⟨κ, m, z⟩ := b t'.1 t.1 lam t.2 y t'.2 (by unfold Box; omega) o k2 (by omega) ⟨ht', ht⟩
      exact ⟨κ, m, Or.inr z⟩
  · rw [epsStaggered, top, Nat.cast_add, Nat.cast_add, add_mul, add_mul]
    refine add_le_add (add_le_add (s1_spec H S hg) ?_) ?_
    · rw [RowStaggered.ε'', eps_eq, div_le_iff₀ (E_pos _), mul_assoc, ← E_add]
      exact c.trans (mul_le_mul_of_nonneg_left (E_mono (by linarith)) (by positivity))
    · exact upE (divE (mulE twoE (qE H _).le (by positivity)) (qE H _).ge)
        (by generalize x.e / 2 = a; push_cast; linarith [Zc])
end
end ProjQuotientTest.StaggerCheckTables
