import Vrf.Math.Expect
import Vrf.Core.Statement.Work
/-! # Cantelli's inequality for sums of nearly uncorrelated terms -/
noncomputable section
namespace Vrf.Math.Cantelli
open Classical Common Vrf.Core Finset
open scoped ENNReal
variable {U Y X J : Type}

theorem mass_eq (p : PMF Y) (E : Y → Prop) : mass p {y | E y} = ex p fun y => I (E y) := chance_eq p E
/-- The second moment about any point below the threshold. -/
theorem tail_le (p : PMF Y) {D : Y → ℝ} (hD : Bdd D) {g a : ℝ} (h : 0 < g + a) :
    mass p {y | g < D y} ≤ ex p (fun y => (D y + a) * (D y + a)) / (g + a) ^ 2 := by
  have b := (hD.add (.const a)).mul (hD.add (.const a))
  rw [mass_eq, ← ex_div]
  refine ex_mono p (.ind _) (b.div _) fun y _ => ?_
  rw [le_div_iff₀ (by positivity), I_def]
  split_ifs with e
  · nlinarith
  · rw [zero_mul]; exact mul_self_nonneg _
/-- A variance is at most the mean square about any point. -/
theorem var_le (p : PMF X) {f : X → ℝ} (hf : Bdd f) (c : ℝ) : ex p (fun x => (f x - ex p f) ^ 2) ≤ ex p fun x => (f x - c) ^ 2 := by
  have e (c : ℝ) : ex p (fun x => (f x - c) ^ 2) = ex p (fun x => f x * f x) + (c ^ 2 + -2 * c * ex p f) := by
    rw [← ex_affine p hf, ← ex_add p (hf.mul hf) ((Bdd.const _).add ((Bdd.const _).mul hf))]
    exact congrArg _ (funext fun x => by ring)
  rw [e, e]; nlinarith [sq_nonneg (c - ex p f)]

variable (κ : PMF U) (p : PMF Y) (s : U → Y → J → X) (q : J → PMF X)
/-- How far two terms are from being independent with the laws q, as the tests f and f' see it. -/
def dev (j j' : J) (f f' : X → ℝ) (u : U) : ℝ := |ex p (fun y => f (s u y j) * f' (s u y j')) - ex (q j) f * ex (q j') f'|
def Nearly (δ : ℝ≥0∞) : Prop := ∀ j j', j ≠ j' → ∀ f f' : X → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x, 0 ≤ f' x ∧ f' x ≤ 1) →
  mean κ (fun u => .ofReal (dev p s q j j' f f' u)) ≤ δ
variable {κ p s q} {δ : ℝ≥0∞}
theorem unit_bdd {f : X → ℝ} (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Bdd f := ⟨1, fun x => abs_le.2 ⟨by linarith [h x], (h x).2⟩⟩
theorem Nearly.signed (h : Nearly κ p s q δ) {j j' : J} (e : j ≠ j') {f f' : X → ℝ} {b b' : ℕ} (hb : 0 < b) (hb' : 0 < b')
    (hf : ∀ x, |f x| ≤ b) (hf' : ∀ x, |f' x| ≤ b') : mean κ (fun u => .ofReal (dev p s q j j' f f' u)) ≤ 8 * (b * b' : ℕ) * δ := by
  have half {f : X → ℝ} {b : ℕ} (hb : 0 < b) (hf : ∀ x, |f x| ≤ b) : ∃ g : X → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ f = fun x => -b + 2 * b * g x := by
    have : (0 : ℝ) < b := by exact_mod_cast hb
    refine ⟨fun x => (f x + b) / (2 * b), fun x => ?_, funext fun x => by field_simp; ring⟩
    have := abs_le.1 (hf x)
    exact ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
  obtain ⟨g, hg, rfl⟩ := half hb hf
  obtain ⟨g', hg', rfl⟩ := half hb' hf'
  have one : ∀ _ : X, 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have B := unit_bdd hg
  have B' := unit_bdd hg'
  have key (u : U) : dev p s q j j' (fun x => -b + 2 * b * g x) (fun x => -b' + 2 * b' * g' x) u ≤
      (b * b' : ℕ) * (4 * dev p s q j j' g g' u + (2 * dev p s q j j' g (fun _ => 1) u + 2 * dev p s q j j' (fun _ => 1) g' u)) := by
    have C := B.comp fun y => s u y j
    have C' := B'.comp fun y => s u y j'
    have : ex p (fun y => (-b + 2 * b * g (s u y j)) * (-b' + 2 * b' * g' (s u y j'))) = b * b' * (1 +
        (4 * ex p (fun y => g (s u y j) * g' (s u y j')) - (2 * ex p (fun y => g (s u y j)) + 2 * ex p fun y => g' (s u y j')))) := by
      haveI : Auto fun y => g (s u y j) := ⟨C⟩
      haveI : Auto fun y => g' (s u y j') := ⟨C'⟩
      simp only [← ex_mul_left]
      rw [← ex_add p (by exact bdd) (by exact bdd), ← ex_sub p (by exact bdd) (by exact bdd), ← ex_const p 1, ← ex_add p (by exact bdd) (by exact bdd), ← ex_mul_left]
      exact congrArg _ (funext fun y => by ring)
    simp only [dev, this, ex_affine _ B, ex_affine _ B', mul_one, one_mul, ex_const, Nat.cast_mul]
    generalize ex p (fun y => g (s u y j) * g' (s u y j')) = A, ex p (fun y => g (s u y j)) = A1, ex p (fun y => g' (s u y j')) = A2,
      ex (q j) g = m, ex (q j') g' = m'
    rw [show (b : ℝ) * b' * (1 + (4 * A - (2 * A1 + 2 * A2))) - (-b + 2 * b * m) * (-b' + 2 * b' * m') =
      b * b' * (4 * (A - m * m') - (2 * (A1 - m) + 2 * (A2 - m'))) by ring, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (by positivity) <;>
      linarith [le_abs_self (A - m * m'), neg_abs_le (A - m * m'), le_abs_self (A1 - m), neg_abs_le (A1 - m), le_abs_self (A2 - m'),
        neg_abs_le (A2 - m')]
  have pos (f f' : X → ℝ) (u) : 0 ≤ dev p s q j j' f f' u := abs_nonneg _
  refine (mean_mono κ fun u _ => ENNReal.ofReal_le_ofReal (key u)).trans ?_
  have two (f f' u) := mul_nonneg zero_le_two (pos f f' u)
  simp only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mean_mul, mean_add,
    ENNReal.ofReal_add (mul_nonneg zero_le_four (pos _ _ _)) (add_nonneg (two _ _ _) (two _ _ _)), ENNReal.ofReal_add (two _ _ _) (two _ _ _),
    ENNReal.ofReal_mul zero_le_four, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  calc _ ≤ (b * b' : ℕ) * (4 * δ + (2 * δ + 2 * δ)) := by
        gcongr
        exacts [h j j' e _ _ hg hg', h j j' e _ _ hg one, h j j' e _ _ one hg']
    _ = _ := by ring

/-- **Cantelli's inequality with a union bound.** Terms in [0, 16] have the ideal mean m and variance V at most in all, and fail
with the ideal chance f at most in all. -/
theorem overflow [Fintype J] [Nontrivial J] (h : Nearly κ p s q δ) (c : J → X → ℝ) (hc : ∀ j x, 0 ≤ c j x ∧ c j x ≤ 16)
    (Miss : J → X → Prop) {L m V f : ℝ} {a : ℕ} (hm : ∑ j, ex (q j) (c j) ≤ m)
    (hV : ∑ j, ex (q j) (fun x => (c j x - ex (q j) (c j)) ^ 2) ≤ V) (hf : ∑ j, mass (q j) {x | Miss j x} ≤ f) (hL : 1 ≤ L - m + a) :
    ∃ E : U → ℝ, (∀ u, 0 ≤ E u) ∧ mean κ (fun u => .ofReal (E u)) ≤ (2048 * (Fintype.card J + a + 1) ^ 2 : ℕ) * δ ∧
      ∀ u, mass p {y | L < ∑ j, c j (s u y j) ∨ ∃ j, Miss j (s u y j)} ≤ (V + a ^ 2) / (L - m + a) ^ 2 + f + E u := by
  choose o ho using fun j : J => exists_ne j
  have B (j) : Bdd (c j) := ⟨16, fun x => abs_le.2 ⟨by linarith [hc j x], (hc j x).2⟩⟩
  let d (j : J) (x : X) := c j x - ex (q j) (c j)
  have hd (j x) : |d j x| ≤ (16 : ℕ) := by
    have := le_ex (q j) (B j) fun x _ => (hc j x).1
    have := ex_le (q j) (B j) fun x _ => (hc j x).2
    have := hc j x
    simp only [d, abs_le]; push_cast; constructor <;> linarith
  have D (j) : Bdd (d j) := ⟨_, hd j⟩
  have d0 (j) : ex (q j) (d j) = 0 := by rw [ex_sub _ (B j) (.const _), ex_const, sub_self]
  let e (j j' : J) (u : U) := if j = j' then dev p s q j (o j) (fun x => d j x * d j x) (fun _ => 1) u else dev p s q j j' (d j) (d j') u
  let e1 (j : J) := dev p s q j (o j) (d j) fun _ => 1
  let e2 (j : J) := dev p s q j (o j) (fun x => I (Miss j x)) fun _ => 1
  have p0 (j j' u) : 0 ≤ e j j' u := by simp only [e]; split_ifs <;> exact abs_nonneg _
  have p1 (j u) : 0 ≤ e1 j u := abs_nonneg _
  have p2 (j u) : 0 ≤ e2 j u := abs_nonneg _
  have s0 (u) : 0 ≤ ∑ j, ∑ j', e j j' u := sum_nonneg fun _ _ => sum_nonneg fun _ _ => p0 ..
  have s1 (u) : 0 ≤ (2 * a : ℕ) * ∑ j, e1 j u := mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => p1 ..)
  have s2 (u) : 0 ≤ ∑ j, e2 j u := sum_nonneg fun _ _ => p2 ..
  refine ⟨fun u => (∑ j, ∑ j', e j j' u + (2 * a : ℕ) * ∑ j, e1 j u) + ∑ j, e2 j u, fun u => add_nonneg (add_nonneg (s0 u) (s1 u)) (s2 u),
    ?_, fun u => ?_⟩
  · have one : ∀ _ : X, |(1 : ℝ)| ≤ (1 : ℕ) := fun _ => by simp
    have m0 (j j') : mean κ (fun u => .ofReal (e j j' u)) ≤ 2048 * δ := by
      simp only [e]; split_ifs with t
      · refine (h.signed (ho j).symm (b := 256) (by norm_num) one_pos (fun x => ?_) one).trans_eq (by norm_num)
        have := hd j x
        rw [abs_mul]; push_cast at this ⊢; nlinarith [abs_nonneg (d j x)]
      · exact (h.signed t (by norm_num) (by norm_num) (hd j) (hd j')).trans_eq (by norm_num)
    have m1 (j) : mean κ (fun u => .ofReal (e1 j u)) ≤ 2048 * δ :=
      (h.signed (ho j).symm (by norm_num) one_pos (hd j) one).trans (by gcongr; norm_num)
    have m2 (j) : mean κ (fun u => .ofReal (e2 j u)) ≤ 2048 * δ :=
      (h.signed (ho j).symm (b := 1) one_pos one_pos (fun x => by simpa using abs_I _) one).trans (by gcongr; norm_num)
    simp only [ENNReal.ofReal_add (add_nonneg (s0 _) (s1 _)) (s2 _), ENNReal.ofReal_add (s0 _) (s1 _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun _ _ => sum_nonneg fun _ _ => p0 .., ENNReal.ofReal_sum_of_nonneg fun _ _ => p0 ..,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => p1 .., ENNReal.ofReal_sum_of_nonneg fun _ _ => p2 .., mean_add, mean_mul, mean_sum]
    calc _ ≤ ∑ _ : J, ∑ _ : J, 2048 * δ + (2 * a : ℕ) * ∑ _ : J, 2048 * δ + ∑ _ : J, 2048 * δ :=
        add_le_add (add_le_add (sum_le_sum fun j _ => sum_le_sum fun j' _ => m0 j j') (mul_le_mul_right (sum_le_sum fun j _ => m1 j) _))
          (sum_le_sum fun j _ => m2 j)
      _ = (2048 * (Fintype.card J * Fintype.card J + 2 * a * Fintype.card J + Fintype.card J) : ℕ) * δ := by
        simp only [sum_const, card_univ, nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := by gcongr; nlinarith
  · let T (y : Y) := ∑ j, d j (s u y j)
    have C (j) := (D j).comp fun y => s u y j
    have BT : Bdd T := .sum _ C
    have t1 : mass p {y | L < ∑ j, c j (s u y j) ∨ ∃ j, Miss j (s u y j)} ≤
        mass p {y | L - m < T y} + ∑ j, ex p fun y => I (Miss j (s u y j)) := by
      rw [mass_eq, mass_eq, ← ex_sum p _ fun _ => .ind _, ← ex_add p (.ind _) (.sum _ fun _ => .ind _)]
      refine ex_mono p (.ind _) ((Bdd.ind _).add (.sum _ fun _ => .ind _)) fun y _ => ?_
      have n : 0 ≤ ∑ j, I (Miss j (s u y j)) := sum_nonneg fun _ _ => I_nonneg _
      rw [I_def]; split_ifs with t
      · rcases t with t | ⟨j, t⟩
        · rw [I_pos (p := L - m < T y) (by simp only [T, d, sum_sub_distrib]; linarith)]; linarith
        · have := single_le_sum (f := fun j => I (Miss j (s u y j))) (fun _ _ => I_nonneg _) (mem_univ j)
          simp only [I_pos t] at this
          linarith [I_nonneg (L - m < T y)]
      · exact add_nonneg (I_nonneg _) n
    have t2 : ∑ j, (ex p fun y => I (Miss j (s u y j))) ≤ f + ∑ j, e2 j u := by
      refine le_trans ?_ (add_le_add_left hf _)
      rw [← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      simp only [e2, dev, mul_one, ex_const, mass_eq]
      linarith [le_abs_self ((ex p fun y => I (Miss j (s u y j))) - ex (q j) fun x => I (Miss j x))]
    have t3 : ex p (fun y => T y * T y) ≤ V + ∑ j, ∑ j', e j j' u := by
      refine le_trans ?_ (add_le_add_left hV _)
      simp only [T, sum_mul_sum]
      rw [ex_sum p _ fun j => .sum _ fun j' => (C j).mul (C j'), ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      rw [ex_sum p _ fun j' => (C j).mul (C j'), ← sum_ite_eq_of_mem univ j (fun _ => ex (q j) fun x => (c j x - ex (q j) (c j)) ^ 2) (mem_univ j),
        ← sum_add_distrib]
      refine sum_le_sum fun j' _ => ?_
      simp only [e, dev, mul_one, ex_const, d0, sub_zero, sq]
      split_ifs with t
      · subst t; exact sub_le_iff_le_add'.1 (le_abs_self _)
      · rw [zero_add, zero_mul, sub_zero]; exact le_abs_self _
    have t4 : ex p T ≤ ∑ j, e1 j u := by
      rw [ex_sum p _ C]
      refine sum_le_sum fun j _ => ?_
      simp only [e1, dev, mul_one, ex_const, d0, sub_zero]; exact le_abs_self _
    have t5 : ex p (fun y => (T y + a) * (T y + a)) = ex p (fun y => T y * T y) + (a ^ 2 + 2 * a * ex p T) := by
      rw [← ex_affine p BT, ← ex_add p (BT.mul BT) ((Bdd.const _).add ((Bdd.const _).mul BT))]
      exact congrArg _ (funext fun x => by ring)
    have t6 := tail_le p BT (g := L - m) (a := a) (by linarith)
    have t7 : ex p (fun y => (T y + a) * (T y + a)) ≤ V + a ^ 2 + (∑ j, ∑ j', e j j' u + (2 * a : ℕ) * ∑ j, e1 j u) := by
      have := mul_le_mul_of_nonneg_left t4 (show (0 : ℝ) ≤ 2 * a by positivity)
      push_cast; linarith
    have t8 := div_le_div_of_nonneg_right t7 (sq_nonneg (L - m + a))
    have t9 := div_le_self (add_nonneg (s0 u) (s1 u)) (one_le_pow₀ (n := 2) hL)
    rw [add_div (V + _)] at t8
    linarith
end Vrf.Math.Cantelli
