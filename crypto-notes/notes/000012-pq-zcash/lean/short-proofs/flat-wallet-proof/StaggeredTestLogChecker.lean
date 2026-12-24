import StaggeredCountAndItems
import PinRowChecker

/-! Checker for staggered_bound, part 1: integer logarithms (unit 2^(1/4096)) and the sum P. -/
open Finset
namespace SampledLists
open PinProtocolCounts

noncomputable def bb : ℝ := 2 ^ ((4096 : ℕ) : ℝ)⁻¹
lemma bb_pow : bb ^ 4096 = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)
lemma bb1 : 1 ≤ bb := Real.one_le_rpow (by norm_num) (by positivity)
lemma bb0 : 0 < bb := one_pos.trans_le bb1
/-- 0 ≤ x ≤ bb^l -/
def Up (x : ℚ) (l : ℤ) : Prop := 0 ≤ x ∧ (x : ℝ) ≤ bb ^ l
def Dn (x : ℚ) (l : ℤ) : Prop := bb ^ l ≤ (x : ℝ)
variable {x y : ℚ} {l k : ℤ}
lemma Up.mono (h : Up x l) (e : l ≤ k) : Up x k := ⟨h.1, h.2.trans (zpow_le_zpow_right₀ bb1 e)⟩
lemma Up.of_le (h : Up x l) (h0 : 0 ≤ y) (e : y ≤ x) : Up y l := ⟨h0, le_trans (by exact_mod_cast e) h.2⟩
lemma Up.zero : Up 0 l := ⟨le_rfl, by simpa using (zpow_pos bb0 l).le⟩
lemma Up.mul (h : Up x l) (h' : Up y k) : Up (x * y) (l + k) := ⟨mul_nonneg h.1 h'.1, by
  rw [zpow_add₀ bb0.ne', Rat.cast_mul]
  exact mul_le_mul h.2 h'.2 (by exact_mod_cast h'.1) (zpow_pos bb0 l).le⟩
lemma Dn.pos (h : Dn x l) : 0 < x := by exact_mod_cast (zpow_pos bb0 l).trans_le h
lemma Up.div (h : Up x l) (h' : Dn y k) : Up (x / y) (l - k) := ⟨div_nonneg h.1 h'.pos.le, by
  rw [zpow_sub₀ bb0.ne', Rat.cast_div]
  exact div_le_div₀ (zpow_pos bb0 l).le h.2 (zpow_pos bb0 k) h'⟩
lemma Dn.mul (h : Dn x l) (h' : Dn y k) : Dn (x * y) (l + k) := by
  unfold Dn; rw [zpow_add₀ bb0.ne', Rat.cast_mul]
  exact mul_le_mul h h' (zpow_pos bb0 k).le (by exact_mod_cast h.pos.le)
lemma Up.pow {l : ℕ} (h : Up x l) (j : ℕ) : Up (x ^ j) (l * j : ℕ) := ⟨pow_nonneg h.1 _, by
  rw [zpow_natCast, pow_mul, Rat.cast_pow]
  exact pow_le_pow_left₀ (by exact_mod_cast h.1) (by simpa using h.2) j⟩
lemma two_eq (j : ℕ) : ((2 ^ j : ℚ) : ℝ) = bb ^ ((4096 * j : ℕ) : ℤ) := by
  rw [zpow_natCast, pow_mul, bb_pow]; simp
lemma Up.two (j : ℕ) : Up (2 ^ j) (4096 * j : ℕ) := ⟨by positivity, (two_eq j).le⟩
lemma Dn.two (j : ℕ) : Dn (2 ^ j) (4096 * j : ℕ) := (two_eq j).ge
lemma Up.le (h : Up x l) (h' : Dn y k) (e : l ≤ k) : x ≤ y := by exact_mod_cast (h.mono e).2.trans h'
lemma Up.le2 (h : Up x l) {i j : ℕ} (e : l + 4096 * j ≤ 4096 * i) : x ≤ 2 ^ i / 2 ^ j :=
  (le_div_iff₀ (by positivity)).2 ((h.mul (.two j)).le (.two i) (by omega))
lemma up_of {l : ℕ} (h0 : 0 ≤ x) (h : x ^ 4096 ≤ 2 ^ l) : Up x l := ⟨h0, by
  rw [zpow_natCast]
  refine le_of_pow_le_pow_left₀ (n := 4096) (by norm_num) (pow_pos bb0 l).le ?_
  rw [← pow_mul, mul_comm, pow_mul, bb_pow]; exact_mod_cast h⟩
lemma dn_of {l : ℕ} (h0 : 0 ≤ x) (h : 2 ^ l ≤ x ^ 4096) : Dn x l := by
  unfold Dn; rw [zpow_natCast]
  refine le_of_pow_le_pow_left₀ (n := 4096) (by norm_num) (by exact_mod_cast h0) ?_
  rw [← pow_mul, mul_comm, pow_mul, bb_pow]; exact_mod_cast h

lemma expB_64 {x y e : ℚ} (h0 : 0 ≤ x) (h : x ≤ y) (h1 : y ≤ 64) (he : (1 + y / 64 + (y / 64) ^ 2) ^ 64 ≤ e) :
    ExpB x e := fun N => by
  have a : (0 : ℝ) ≤ x := by exact_mod_cast h0
  have b : (x : ℝ) ≤ y := by exact_mod_cast h
  have c : (y : ℝ) ≤ 64 := by exact_mod_cast h1
  have d := Real.exp_bound' (x := y / 64) (by linarith) (by linarith) (n := 2) (by norm_num)
  have f : Real.exp y ≤ (1 + y / 64 + (y / 64) ^ 2) ^ 64 := by
    rw [show (y : ℝ) = (64 : ℕ) * (y / 64) by push_cast; ring, Real.exp_nat_mul, show ((64 : ℕ) : ℝ) * (y / 64) = y by push_cast; ring]
    refine pow_le_pow_left₀ (Real.exp_pos _).le (d.trans ?_) _
    simp [sum_range_succ]; nlinarith [sq_nonneg ((y : ℝ) / 64)]
  exact le_trans (by exact_mod_cast ((Real.sum_le_exp_of_nonneg a N).trans (Real.exp_le_exp.2 b)).trans f) he

def tb (T i : ℕ) : ℕ := (T >>> (32 * i)) % 2 ^ 32

lemma rat_step {n M j : ℕ} (h : j < M) (hn : M ≤ n) :
    (n.choose j : ℚ) / M.choose j * (n / M) ≤ n.choose (j + 1) / M.choose (j + 1) := by
  have a : (n.choose (j + 1) : ℚ) * (j + 1) = n.choose j * (n - j) := by
    rw [← Nat.cast_sub (by omega)]; exact_mod_cast Nat.choose_succ_right_eq n j
  have b : (M.choose (j + 1) : ℚ) * (j + 1) = M.choose j * (M - j) := by
    rw [← Nat.cast_sub h.le]; exact_mod_cast Nat.choose_succ_right_eq M j
  have h' : (j : ℚ) < M := by exact_mod_cast h
  have hn' : (M : ℚ) ≤ n := by exact_mod_cast hn
  have j0 : (0 : ℚ) ≤ j := by positivity
  rw [← mul_div_mul_right (n.choose (j + 1) : ℚ) _ (show (j : ℚ) + 1 ≠ 0 by positivity), a, b, mul_div_mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
lemma rat_steps {n M j : ℕ} (hn : M ≤ n) : ∀ k, j + k ≤ M →
    (n.choose j : ℚ) / M.choose j * (n / M) ^ k ≤ n.choose (j + k) / M.choose (j + k)
  | 0, _ => by simp
  | k + 1, h => by
    rw [pow_succ, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (rat_steps hn k (by omega)) (by positivity)).trans (rat_step (by omega) hn)

/-- FT: lg of factorials; LU s: low types are u < LU s; XS: grid of x; PM: partner maxima, row length W -/
structure SRow where
  (L n κ a t0 ln le la ωs G W tn tf en FT LU XS PM : ℕ)
namespace SRow
variable (r : SRow)
def q : ℕ := 2 ^ r.L
def ee (_ : ℕ) : ℚ := r.en / 2 ^ 20
def tabs : Bool := decide (tb r.FT 0 = 0 ∧ r.n ^ 4096 ≤ 2 ^ r.ln ∧ r.ee 1 ^ 4096 ≤ 2 ^ r.le ∧
    (1 + r.n / (r.q : ℚ) / 64 + (r.n / (r.q : ℚ) / 64) ^ 2) ^ 64 ≤ r.ee 1 ∧ ((r.q : ℚ) / (r.q - 1)) ^ 4096 ≤ 2 ^ 1 ∧ 1 ≤ r.L ∧ r.a ≤ r.n ∧
    r.q * r.a ^ 2 ≤ r.n ^ 2 * 2 ^ r.la ∧ tb r.XS 0 = 0 ∧ r.κ + r.t0 ≤ r.a) &&
  allN (fun i => (fc (tb r.FT (i + 1) - tb r.FT i) fun d => fc ((i + 1) ^ 4096) fun z =>
    (Nat.ble (tb r.FT i) (tb r.FT (i + 1)) && (Nat.ble (2 ^ d) z && Nat.ble z (2 ^ (d + 1)))).toNat) == 1) r.a
def low (σ u : ℕ) : Bool := Nat.blt u (tb r.LU σ)
def mm (σ u : ℕ) : ℕ := min (2 * σ + 1) (r.a - r.κ - u)
def Lx (k σ u : ℕ) : ℚ := Lax r.q r.n r.κ r.a k σ u (r.mm σ u)
def w (η σ u : ℕ) : ℚ := wt0 r.n (r.q ^ η) (r.ee η) σ u
/-- C(n,y)/C(M,y) ≤ bb^(rp - FT M) -/
def rp (y M : ℕ) : ℕ := r.ln * y + tb r.FT (M - y) + (M - y)
/-- Λ_k w_η bb^S ≤ bb^z -/
def z (η S k σ u : ℕ) : ℕ := fc (r.mm σ u) fun m => fc (r.a - u - k) fun M =>
  (S + r.rp (r.κ + m - k) M + 4096 * (r.L * (2 * σ + 1 - m)) + 1 + r.le + r.ln * u) -
    (tb r.FT M + tb r.FT u + 4096 * (r.L * (η * (σ + u))))
def pm (i σ : ℕ) : ℕ := tb r.PM (r.W * i + σ)
def o1 (x zz p : ℕ) : ℕ := (r.ln * x + zz + p - (tb r.FT x + 4096 * r.tn)) / (4096 * r.L) + 1
/-- least ω from which grid point i makes the near term ≤ 2^tn -/
def o (i σ u : ℕ) : ℕ := if r.κ + σ < tb r.XS i then 0 else r.o1 (tb r.XS i) (r.z 1 0 (tb r.XS i) σ u) (r.pm i (σ + u))
def far (z0 x lo hi σ u : ℕ) : ℕ := if hi ≤ lo then 0 else if x = 0 ∨ r.a + 2 < x + 2 * hi + u then 2 ^ 200 else
  fc (r.a + 1 - x - σ - u) fun M => (hi - lo) * 2 ^ ((z0 + r.rp (2 * hi - 1 - σ) M + 4096 * (r.la * (hi - lo)) -
    (tb r.FT M + 4096 * (r.L * (hi - 1)) + 4096 * r.tf)) / 4096 + 1)
def go (z0 σ u f : ℕ) : ℕ → ℕ → ℕ := Nat.rec (fun _ hi => if hi ≤ σ then 0 else 2 ^ 200)
  (fun _ k i hi => fc (tb r.XS i) fun x => if r.κ + σ < x then r.far z0 x σ hi σ u + k (i + 1) 0 else
    fc (r.z 1 0 x σ u) fun zz => fc (r.pm i (σ + u)) fun p => fc (min hi (r.o1 x zz p)) fun lo =>
      (if zz + 4096 * u ≤ p then 0 else 2 ^ 200) + r.far z0 x (max σ lo) hi σ u + fc (i + 1) fun i' => k i' lo) f
def rowP (σ : ℕ) : ℕ := sumN (fun u => fc (r.o 0 σ u) fun h => (if h ≤ r.ωs then 0 else 2 ^ 200) +
  fc (r.z 1 0 0 σ u) fun z0 => r.go z0 σ u r.G 0 h) (tb r.LU σ)
def pmOK : Bool := allN (fun i => allN (fun σ => Nat.ble (r.pm i σ + 4096) (r.pm i (σ + 1))) (r.W - 1)) r.G &&
  allN (fun σ => Nat.ble (tb r.LU σ) (r.W - σ)) r.t0
open Classical in
noncomputable def xx (ω σ u : ℕ) : ℕ :=
  if h : r.low σ u ∧ σ < r.t0 ∧ σ ≤ ω ∧ ∃ i, r.o i σ u ≤ ω then tb r.XS (Nat.find h.2.2.2) else 0

variable {r} (h : r.tabs = true)
include h
lemma side : tb r.FT 0 = 0 ∧ r.n ^ 4096 ≤ 2 ^ r.ln ∧ r.ee 1 ^ 4096 ≤ 2 ^ r.le ∧
    (1 + r.n / (r.q : ℚ) / 64 + (r.n / (r.q : ℚ) / 64) ^ 2) ^ 64 ≤ r.ee 1 ∧ ((r.q : ℚ) / (r.q - 1)) ^ 4096 ≤ 2 ^ 1 ∧ 1 ≤ r.L ∧ r.a ≤ r.n ∧
    r.q * r.a ^ 2 ≤ r.n ^ 2 * 2 ^ r.la ∧ tb r.XS 0 = 0 ∧ r.κ + r.t0 ≤ r.a :=
  of_decide_eq_true (Bool.and_eq_true_iff.1 h).1
lemma fact : ∀ i ≤ r.a, Dn i.factorial (tb r.FT i) ∧ Up i.factorial (tb r.FT i + i)
  | 0, _ => by simp [(side h).1, Up, Dn]
  | i + 1, e => by
    obtain ⟨a, b⟩ := fact i (by omega)
    have := allN_spec (Bool.and_eq_true_iff.1 h).2 i e
    simp only [fc_eq, beq_iff_eq, Bool.toNat_eq_one, Bool.and_eq_true, Nat.ble_eq] at this
    obtain ⟨c, d1, d2⟩ := this
    rw [Nat.factorial_succ, Nat.cast_mul]
    generalize hj : i + 1 = j at d1 d2 c e ⊢
    have e1 := (dn_of (x := j) (by positivity) (by exact_mod_cast d1)).mul a
    have e2 := (up_of (x := j) (by positivity) (by exact_mod_cast d2)).mul b
    clear d1 d2
    exact ⟨by convert e1 using 1; omega, e2.mono (by omega)⟩
lemma upn (j : ℕ) : Up (r.n ^ j) (r.ln * j : ℕ) := (up_of (by positivity) (by exact_mod_cast (side h).2.1)).pow j
omit h in
lemma qp (j : ℕ) : (r.q : ℚ) ^ j = 2 ^ (r.L * j) := by simp [q, pow_mul]
lemma q1 : (1 : ℚ) < r.q := by exact_mod_cast Nat.one_lt_two_pow (by have := side h; omega)
lemma chs {j : ℕ} (e : j ≤ r.a) : Up (r.n.choose j) ((r.ln * j : ℕ) - tb r.FT j) :=
  ((upn h j).div (fact h j e).1).of_le (by positivity) (Nat.choose_le_pow_div j r.n)
lemma ratio (y : ℕ) {M : ℕ} (e : M ≤ r.a) : Up (r.n.choose y / M.choose y) (r.rp y M - tb r.FT M) := by
  by_cases c : M < y
  · simp [Nat.choose_eq_zero_of_lt c, Up.zero]
  refine ((((upn h y).mul (fact h (M - y) (by omega)).2).div (fact h M e).1).mono
    (by unfold rp; omega)).of_le (by positivity) ?_
  rw [Nat.cast_choose ℚ (not_lt.1 c), div_div_eq_mul_div, ← mul_assoc]
  gcongr
  exact (le_div_iff₀ (by positivity)).1 (Nat.choose_le_pow_div y r.n)
lemma geo (j : ℕ) : Up (((r.q : ℚ) ^ (j + 1) - 1) / (r.q - 1)) ((4096 * (r.L * j) : ℕ) + 1) := by
  have := sub_pos.2 (q1 h)
  refine ((Up.two (r.L * j)).mul (up_of (l := 1) (by positivity) (side h).2.2.2.2.1)).of_le
    (div_nonneg (sub_nonneg.2 (one_le_pow₀ (q1 h).le)) this.le) ?_
  rw [← qp, ← mul_div_assoc, ← pow_succ]; gcongr; simp
lemma w_up {η : ℕ} (_ : η = 1 ∨ η = 2) (σ : ℕ) {u : ℕ} (e : u ≤ r.a) :
    Up (r.w η σ u) (r.le + (r.ln * u : ℕ) - tb r.FT u - (4096 * (r.L * (η * (σ + u))) : ℕ)) := by
  have : Up (r.ee η) r.le := up_of (by unfold ee; positivity) (side h).2.2.1
  unfold w wt0
  rw [← pow_mul, qp]
  exact ((this.mul ((upn h u).div (fact h u e).1)).div (.two _)).mono (by omega)
lemma z_up {η : ℕ} (hη : η = 1 ∨ η = 2) (S k σ : ℕ) {u : ℕ} (e : u ≤ r.a) :
    Up (r.Lx k σ u * r.w η σ u) (r.z η S k σ u - S) := by
  unfold Lx Lax
  rw [show 2 * σ + 2 - r.mm σ u = 2 * σ + 1 - r.mm σ u + 1 by unfold mm; omega]
  refine (((ratio h _ (by omega)).mul (geo h _)).mul (w_up h hη σ e)).mono ?_
  simp only [z, fc_eq]; omega

lemma far_spec {z0 x lo hi σ u : ℕ} {c : ℚ} (hc : Up c z0) (hl : σ ≤ lo) (e : r.far z0 x lo hi σ u < 2 ^ 200) :
    (∀ ω, lo ≤ ω → ω < hi → x + 2 * ω + u ≤ r.a) ∧ ∑ ω ∈ Ico lo hi, c * r.n.choose (2 * ω + 1 - σ) /
      (r.a + 1 - x - σ - u).choose (2 * ω + 1 - σ) / (r.q : ℚ) ^ ω ≤ r.far z0 x lo hi σ u * 2 ^ r.tf := by
  unfold far at e ⊢
  split_ifs at e ⊢ with c1 c2
  · exact ⟨by omega, by simp [Ico_eq_empty_of_le c1]⟩
  · omega
  refine ⟨by omega, (sum_le_card_nsmul _ _ _ fun ω hω => ?_).trans (le_of_eq (by
    rw [fc_eq, Nat.card_Ico, nsmul_eq_mul, Nat.cast_mul, mul_assoc]))⟩
  obtain ⟨p1, p2⟩ := mem_Ico.1 hω
  obtain ⟨-, -, -, -, -, -, s1, s2, -⟩ := side h
  generalize hM : r.a + 1 - x - σ - u = M
  have k := rat_steps (n := r.n) (M := M) (j := 2 * ω + 1 - σ) (by omega) (2 * (hi - 1 - ω)) (by omega)
  rw [show 2 * ω + 1 - σ + 2 * (hi - 1 - ω) = 2 * hi - 1 - σ by omega, pow_mul] at k
  have q0 := one_pos.trans (q1 h)
  have M0 : (0 : ℚ) < M := by exact_mod_cast (by omega : 0 < M)
  have k2 : (r.q : ℚ) ≤ (r.n / M) ^ 2 * 2 ^ r.la := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)).trans s2
  push_cast
  rw [← pow_add]
  refine le_trans ?_ ((((hc.mul (ratio h (2 * hi - 1 - σ) (M := M) (by omega))).mul (.two (r.la * (hi - lo)))).div
    (.two (r.L * (hi - 1)))).le (.two _) (by omega))
  rw [← qp, show hi - 1 = ω + (hi - 1 - ω) by omega, pow_add, ← div_div, le_div_iff₀ (by positivity),
    div_mul_eq_mul_div, mul_div_assoc c, mul_assoc, mul_assoc]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul k
    (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ (by omega : hi - 1 - ω ≤ hi - lo))) (by positivity)
    (by positivity))) hc.1) (by positivity)
  rw [mul_assoc, pow_mul, ← mul_pow]
  gcongr

lemma go_spec (z0 σ u : ℕ) {c : ℚ} (hc : Up c z0) : ∀ f i hi, r.go z0 σ u f i hi < 2 ^ 200 →
    (∀ j, i ≤ j → j < i + f → tb r.XS j ≤ r.κ + σ → r.z 1 0 (tb r.XS j) σ u + 4096 * u ≤ r.pm j (σ + u)) ∧
    ∃ g : ℕ → ℕ, (∀ ω, σ ≤ ω → ω < hi → i ≤ g ω ∧ g ω < i + f ∧ r.o (g ω) σ u ≤ ω ∧
      (∀ j, i ≤ j → j < g ω → ω < r.o j σ u) ∧ tb r.XS (g ω) + 2 * ω + u ≤ r.a) ∧
      ∑ ω ∈ Ico σ hi, c * r.n.choose (2 * ω + 1 - σ) / (r.a + 1 - tb r.XS (g ω) - σ - u).choose (2 * ω + 1 - σ) /
        (r.q : ℚ) ^ ω ≤ r.go z0 σ u f i hi * 2 ^ r.tf
  | 0, i, hi, e => by
    have e : (if hi ≤ σ then 0 else 2 ^ 200) < 2 ^ 200 := e
    split_ifs at e with c; swap; · omega
    exact ⟨by omega, id, by omega, by simp [Ico_eq_empty_of_le c]⟩
  | f + 1, i, hi, e => by
    have E : ∃ t, r.go z0 σ u (f + 1) i hi = t + r.far z0 (tb r.XS i) (max σ (min hi (r.o i σ u))) hi σ u +
        r.go z0 σ u f (i + 1) (min hi (r.o i σ u)) ∧
        (t < 2 ^ 200 → tb r.XS i ≤ r.κ + σ → r.z 1 0 (tb r.XS i) σ u + 4096 * u ≤ r.pm i (σ + u)) := by
      unfold o go
      simp only [fc_eq]
      by_cases c : r.κ + σ < tb r.XS i
      · exact ⟨0, by simp [c], by omega⟩
      · simp only [c, ite_false]
        exact ⟨_, rfl, by split_ifs <;> omega⟩
    obtain ⟨t, E, ht⟩ := E
    rw [E] at e ⊢
    obtain ⟨a1, g, a2, a3⟩ := go_spec z0 σ u hc f (i + 1) (min hi (r.o i σ u)) (by omega)
    obtain ⟨b1, b2⟩ := far_spec h hc (le_max_left σ (min hi (r.o i σ u))) (x := tb r.XS i) (hi := hi) (u := u)
      (by omega)
    refine ⟨fun j p q => ?_, fun ω => if r.o i σ u ≤ ω then i else g ω, fun ω p q => ?_, ?_⟩
    · rcases p.eq_or_lt with rfl | p; exacts [ht (by omega), a1 j p (by omega)]
    · by_cases c : r.o i σ u ≤ ω <;> simp only [c, ite_true, ite_false]
      · exact ⟨le_rfl, by omega, trivial, by omega, b1 ω (by omega) q⟩
      · obtain ⟨d1, d2, d3, d4, d5⟩ := a2 ω p (by omega)
        exact ⟨by omega, by omega, d3, fun j e1 e2 => e1.eq_or_lt.elim (fun z => z ▸ not_le.1 c) (d4 j · e2), d5⟩
    · rw [← sum_filter_add_sum_filter_not _ (r.o i σ u ≤ ·)]
      push_cast
      rw [add_mul, add_mul, add_assoc]
      refine le_add_of_nonneg_of_le (by positivity) (add_le_add (le_of_eq_of_le ?_ b2) (le_of_eq_of_le ?_ a3)) <;>
        refine sum_congr (by ext; simp only [mem_filter, mem_Ico]; omega) fun ω p => ?_ <;>
        have := mem_Ico.1 p
      · rw [ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega)]

omit h in
lemma low_sum {f : ℕ → ℕ → ℚ} (f0 : ∀ σ u, 0 ≤ f σ u) :
    ∑ c ∈ cls r.t0, (if r.low c.1 c.2 then f c.1 c.2 else 0) ≤ ∑ σ ∈ range r.t0, ∑ u ∈ range (tb r.LU σ), f σ u := by
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by
    split_ifs; exacts [f0 _ _, le_rfl]).trans ?_
  rw [sum_product]
  refine sum_le_sum fun σ _ => ?_
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun u e => by simpa [low] using (mem_filter.1 e).2) fun _ _ _ => f0 _ _

omit h in
lemma geo4 (t0 S e : ℕ) : ∑ c ∈ cls t0, (if c.1 + c.2 ≤ S then (2 : ℚ) ^ e / 2 ^ (S - c.1) else 0) ≤ 4 * 2 ^ e := by
  have a : ∀ S : ℕ, ∑ k ∈ range (S + 1), ((k + 1 : ℕ) : ℚ) / 2 ^ k = 4 - (S + 3) / 2 ^ S := fun S => by
    induction S with
    | zero => norm_num
    | succ S ih => rw [sum_range_succ, ih]; push_cast; field_simp; ring
  rw [← sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg (t := (range (S + 1) ×ˢ range (S + 1)).filter fun c => c.2 < S - c.1 + 1)
    (fun c h => by simp only [mem_filter, mem_product, mem_range] at h ⊢; omega) fun _ _ _ => by positivity).trans ?_
  rw [sum_filter, sum_product]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((a S).le.trans (sub_le_self _ (by positivity))) (by positivity))
  rw [← sum_range_reflect (fun k => ((k + 1 : ℕ) : ℚ) / 2 ^ k), sum_mul]
  refine sum_le_sum fun i _ => ?_
  dsimp only
  rw [← sum_filter, sum_const, nsmul_eq_mul, div_mul_eq_mul_div, mul_div_assoc, Nat.add_sub_cancel]
  gcongr
  exact (card_le_card fun j h => mem_range.2 (mem_filter.1 h).2).trans (card_range _).le

theorem sumP_le (hp : r.pmOK = true) (hG : 0 < r.G) {A om : ℕ} (hA : ∑ σ ∈ range r.t0, r.rowP σ ≤ A)
    (A2 : A < 2 ^ 200) {p : ℕ → ℚ} {P0 mu : ℚ} (m0 : 0 < mu) (P1 : 0 ≤ P0)
    (hP : ∀ ω < om, p ω ≤ P0 / (r.q : ℚ) ^ min ω r.ωs) :
    (∀ ω σ u, 0 < r.xx ω σ u → r.xx ω σ u + 2 * ω + u ≤ r.a) ∧
    sumP r.n r.κ r.a r.t0 om r.low r.xx (r.Lx 0) r.Lx (r.w 1) p mu ≤
      P0 * (A * 2 ^ r.tf / mu + 2 / mu ^ 2 * (om * (sumN (tb r.LU) r.t0 : ℚ) * 4 * 2 ^ r.tn)) := by
  obtain ⟨-, -, -, -, -, L1, -, -, x0, ka⟩ := side h
  have q0 := one_pos.trans (q1 h)
  obtain ⟨hp1, hp2⟩ := Bool.and_eq_true_iff.1 hp
  have pmm : ∀ i < r.G, ∀ s k, s + k < r.W → r.pm i s + 4096 * k ≤ r.pm i (s + k) := fun i e s k => by
    induction k with
    | zero => simp
    | succ k ih => exact fun c => le_trans (by have := ih (by omega); omega) (Nat.le_of_ble_eq_true
        (allN_spec (allN_spec hp1 i e) (s + k) (by omega)))
  have sm : ∀ σ < r.t0, ∀ u, r.low σ u → σ + u < r.W ∧ r.o 0 σ u ≤ r.ωs ∧
      r.go (r.z 1 0 0 σ u) σ u r.G 0 (r.o 0 σ u) < 2 ^ 200 := fun σ e u c => by
    have c : u < tb r.LU σ := by simpa [low] using c
    have a := Nat.le_of_ble_eq_true (allN_spec hp2 σ e)
    have b := (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 e)).trans hA
    rw [rowP, sumN_eq] at b
    have b := (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 c)).trans b
    simp only [fc_eq] at b
    split_ifs at b <;> omega
  have key : ∀ σ < r.t0, ∀ u, r.low σ u → ∀ c, Up c (r.z 1 0 0 σ u) → (∀ ω, σ ≤ ω → ∃ i < r.G, r.xx ω σ u = tb r.XS i ∧
      r.o i σ u ≤ min ω r.ωs ∧ (0 < tb r.XS i → ω < r.o 0 σ u ∧ tb r.XS i + 2 * ω + u ≤ r.a)) ∧
      ∑ ω ∈ Ico σ (r.o 0 σ u), c * r.n.choose (2 * ω + 1 - σ) / (r.a + 1 - r.xx ω σ u - σ - u).choose (2 * ω + 1 - σ) /
        (r.q : ℚ) ^ ω ≤ r.go (r.z 1 0 0 σ u) σ u r.G 0 (r.o 0 σ u) * 2 ^ r.tf := fun σ e u l c hc => by
    obtain ⟨-, s2, s3⟩ := sm σ e u l
    obtain ⟨-, g, g1, g2⟩ := go_spec h _ _ _ hc _ _ _ s3
    have xe : ∀ ω i, σ ≤ ω → r.o i σ u ≤ ω → (∀ j < i, ω < r.o j σ u) → r.xx ω σ u = tb r.XS i := fun ω i a b c => by
      rw [xx, dite_eq_left ⟨l, e, a, i, b⟩]
      exact congrArg _ ((Nat.find_eq_iff _).2 ⟨b, fun j k => not_le.2 (c j k)⟩)
    refine ⟨fun ω a => ?_, le_of_eq_of_le (sum_congr rfl fun ω a => ?_) g2⟩
    · by_cases b : ω < r.o 0 σ u
      · obtain ⟨-, d2, d3, d4, d5⟩ := g1 ω a b
        exact ⟨g ω, by omega, xe _ _ a d3 fun j => d4 j j.zero_le, by omega, fun _ => ⟨b, d5⟩⟩
      · exact ⟨0, hG, xe _ _ a (by omega) (by omega), by omega, by omega⟩
    · obtain ⟨a, b⟩ := mem_Ico.1 a
      obtain ⟨-, -, d3, d4, -⟩ := g1 ω a b
      rw [xe _ _ a d3 fun j => d4 j j.zero_le]
  refine ⟨fun ω σ u e => ?_, ?_⟩
  · by_cases c : r.low σ u ∧ σ < r.t0 ∧ σ ≤ ω ∧ ∃ i, r.o i σ u ≤ ω
    · obtain ⟨i, -, a, -, b⟩ := (key σ c.2.1 u c.1 0 .zero).1 ω c.2.2.1
      rw [a] at e ⊢; exact (b e).2
    · rw [xx, dite_eq_right c] at e; omega
  set nl : ℚ := (sumN (tb r.LU) r.t0 : ℚ) with hnl
  have nl1 : ∀ t : ℚ, ∑ σ ∈ range r.t0, ∑ u ∈ range (tb r.LU σ), t = nl * t := fun t => by
    simp [hnl, sumN_eq, sum_mul]
  have nl0 : 0 ≤ nl := by positivity
  clear_value nl
  have mc : ∀ c ∈ cls r.t0, c.1 < r.t0 ∧ c.2 ≤ r.a := fun c e => by have := (mem_filter.1 e).2; omega
  unfold sumP
  simp only [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum fun c hc => ?_).trans ((low_sum (f := fun σ u => P0 *
    (r.go (r.z 1 0 0 σ u) σ u r.G 0 (r.o 0 σ u) * 2 ^ r.tf / mu + 2 / mu ^ 2 * (om * (4 * 2 ^ r.tn))))
    fun _ _ => by positivity).trans ?_)
  swap
  · simp only [← mul_sum, sum_add_distrib, ← sum_div, ← sum_mul]
    simp only [mul_sum, nl1]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ (le_of_eq (by ring))) P1
    gcongr
    norm_cast
    refine le_trans (sum_le_sum fun σ _ => ?_) hA
    rw [rowP, sumN_eq]
    exact sum_le_sum fun u _ => by simp only [fc_eq]; omega
  obtain ⟨σ, u⟩ := c
  obtain ⟨c1, c2⟩ := mc _ hc
  dsimp only at c1 c2 ⊢
  by_cases l : r.low σ u
  swap
  · simp [l]
  have z0 := (z_up h (.inl rfl) 0 0 σ c2).mono (sub_le_self _ le_rfl)
  obtain ⟨k1, k2⟩ := key σ c1 u l _ z0
  have z1 := z0.1
  rw [ite_eq_left l]
  refine (sum_le_sum (g := fun ω => P0 * ((if ω ∈ Ico σ (r.o 0 σ u) then r.Lx 0 σ u * r.w 1 σ u *
    r.n.choose (2 * ω + 1 - σ) / (r.a + 1 - r.xx ω σ u - σ - u).choose (2 * ω + 1 - σ) / (r.q : ℚ) ^ ω else 0) / mu +
    2 / mu ^ 2 * (4 * 2 ^ r.tn))) fun ω hω => ?_).trans ?_
  swap
  · rw [← mul_sum, sum_add_distrib, ← sum_div, ← mul_sum, sum_const, card_range, nsmul_eq_mul, sum_ite_mem]
    gcongr
    exact (sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => by positivity).trans k2
  by_cases a : σ ≤ ω
  swap
  · rw [ite_eq_right fun z => a z.2, mul_zero, ite_eq_right fun z => a (mem_Ico.1 z).1]; positivity
  obtain ⟨i, i1, i2, i3, i4⟩ := k1 ω a
  have nr : 0 ≤ r.n.choose (tb r.XS i) * (r.Lx (tb r.XS i) σ u * r.w 1 σ u) *
      nearB r.κ r.t0 r.low r.Lx (r.w 1) ω (tb r.XS i) σ u ∧ r.n.choose (tb r.XS i) * (r.Lx (tb r.XS i) σ u * r.w 1 σ u) *
      nearB r.κ r.t0 r.low r.Lx (r.w 1) ω (tb r.XS i) σ u / (r.q : ℚ) ^ min ω r.ωs ≤ 4 * 2 ^ r.tn := by
    have y0 := z_up h (.inl rfl) 0 (tb r.XS i) σ c2
    unfold nearB
    simp only [mul_ite, mul_zero]
    refine ⟨mul_nonneg (mul_nonneg (by positivity) y0.1) (sum_nonneg fun c e => ?_), ?_⟩
    · split_ifs; exacts [(z_up h (.inl rfl) 0 _ _ (mc c e).2).1, le_rfl]
    rw [mul_sum, sum_div]
    refine le_trans (sum_le_sum fun c e => ?_) (geo4 r.t0 (σ + u) r.tn)
    by_cases b : r.low c.1 c.2 ∧ c.1 ≤ ω ∧ c.1 + c.2 ≤ σ + u ∧ tb r.XS i + ω ≤ r.κ + σ + c.1
    swap
    · rw [ite_eq_right b, mul_zero, zero_div]; positivity
    rw [ite_eq_left b, ite_eq_left b.2.2.1, qp]
    have t1 := (go_spec h _ _ _ .zero _ _ _ (sm _ (mc c e).1 _ b.1).2.2).1 i i.zero_le (by omega) (by omega)
    have t2 := pmm i i1 (c.1 + c.2) (σ + u - (c.1 + c.2)) (by have := (sm σ c1 u l).1; omega)
    rw [Nat.add_sub_cancel' b.2.2.1] at t2
    rw [o, ite_eq_right (by omega), o1, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul (by omega), mul_comm (min _ _),
      mul_assoc] at i3
    exact ((((chs h (by omega)).mul y0).mul (z_up h (.inl rfl) 0 _ _ (mc c e).2)).div (.two _)).le2 (by omega)
  rw [ite_eq_left ⟨l, a⟩, i2]
  refine (mul_le_mul_of_nonneg_right (hP ω (mem_range.1 hω)) (add_nonneg (by positivity)
    (le_of_le_of_eq (mul_nonneg (show 0 ≤ 2 / mu ^ 2 by positivity) nr.1) (by ring)))).trans ?_
  rw [div_mul_eq_mul_div, mul_div_assoc, add_div]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (le_of_eq_of_le (by ring)
    (mul_le_mul_of_nonneg_left nr.2 (by positivity)))) P1
  by_cases b : 0 < tb r.XS i
  · have := (sm σ c1 u l).2.1
    rw [ite_eq_left b, ite_eq_left (mem_Ico.2 ⟨a, (i4 b).1⟩), min_eq_left (by have := i4 b; omega), div_right_comm]
  · rw [ite_eq_right b, zero_div]; positivity
end SRow
end SampledLists
#print axioms SampledLists.SRow.sumP_le
