import MaskedHiding.SeededTools
import MaskedHiding.QuantumAdversaryDefs
/-! Hidden sets under quantum queries: the bound on fixed tables -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {B Pt Val Rq Rc Out σ Ω : Type} [Fintype B]

def Qry.wt (Q : Qry B Pt Val) (h h' : Pt → Val) (ψ : Vec B) : ℝ :=
  ∑ b, if Q.act h' b ≠ Q.act h b then ‖ψ b‖ ^ 2 else 0

theorem Qry.wt_nonneg (Q : Qry B Pt Val) (h h' : Pt → Val) (ψ : Vec B) : 0 ≤ Q.wt h h' ψ :=
  sum_nonneg fun b _ => by split_ifs <;> positivity

theorem Qry.U_apply (Q : Qry B Pt Val) (h : Pt → Val) (ψ : Vec B) (c : B) :
    Q.U h ψ c = ψ ((Q.act h).symm c) := rfl

theorem Qry.diff (Q : Qry B Pt Val) (h h' : Pt → Val) (ψ ψ' : Vec B) :
    ∃ y, 0 ≤ y ∧ y ^ 2 = 4 * Q.wt h h' ψ ∧ ‖Q.U h ψ - Q.U h' ψ'‖ ≤ ‖ψ - ψ'‖ + y := by
  let φ : Vec B := WithLp.toLp 2 fun b => if Q.act h' b ≠ Q.act h b then ψ b else 0
  have e : Q.U h (ψ - φ) = Q.U h' (ψ - φ) := by
    ext c
    simp only [Qry.U_apply, PiLp.sub_apply, φ]
    by_cases z : (Q.act h).symm c = (Q.act h').symm c
    · rw [z]
    · rw [if_pos, if_pos, sub_self, sub_self]
      · intro n; apply z; rw [Equiv.symm_apply_eq, ← n]; simp
      · intro n; apply z; rw [Equiv.eq_symm_apply, n]; simp
  refine ⟨2 * ‖φ‖, by positivity, ?_, ?_⟩
  · rw [mul_pow, EuclideanSpace.norm_sq_eq]; unfold Qry.wt
    congr 1; · norm_num
    refine sum_congr rfl fun b _ => ?_
    simp only [φ]; split_ifs <;> simp
  · have : Q.U h ψ - Q.U h' ψ' = Q.U h' (ψ - ψ') + (Q.U h φ - Q.U h' φ) := by
      simp only [map_sub] at e ⊢
      rw [sub_eq_iff_eq_add] at e; rw [e]; abel
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add (by rw [LinearIsometryEquiv.norm_map]) ?_)
    refine (norm_sub_le _ _).trans ?_
    simp only [LinearIsometryEquiv.norm_map]; linarith

namespace QAdv
theorem val_aff (rd : σ → Pt → Val) (tick) (O : σ → Rq → Law (Rc × σ)) (f : Out → σ → ℝ) (c c' : ℝ)
    (A : QAdv B Pt Val Rq Rc Out) : ∀ s ψ, A.val rd tick O (fun o s => c * f o s + c') s ψ
      = c * A.val rd tick O f s ψ + c' * ‖ψ‖ ^ 2 := by
  induction A with
  | done o => intro s ψ; simp only [val]; ring
  | call x k ih => intro s ψ; exact ih _ _ _
  | req q k ih => intro s ψ; simp only [val, ih, E_add, E_mul, E_const]
  | query Q k ih => intro s ψ; simp only [val, ih, LinearIsometryEquiv.norm_map]
  | meas n M hM k ih => intro s ψ; simp only [val, ih, sum_add_distrib, ← mul_sum, hM]

theorem val_mono (rd : σ → Pt → Val) (tick) (O : σ → Rq → Law (Rc × σ)) {f g : Out → σ → ℝ}
    (h : ∀ o s, f o s ≤ g o s) (A : QAdv B Pt Val Rq Rc Out) :
    ∀ s ψ, A.val rd tick O f s ψ ≤ A.val rd tick O g s ψ := by
  induction A with
  | done o => intro s ψ; exact mul_le_mul_of_nonneg_left (h _ _) (by positivity)
  | call x k ih => intro s ψ; exact ih _ _ _
  | req q k ih => intro s ψ; exact E_mono _ fun a => ih _ _ _
  | query Q k ih => intro s ψ; exact ih _ _
  | meas n M hM k ih => intro s ψ; exact sum_le_sum fun i _ => ih _ _ _

theorem val_abs (rd : σ → Pt → Val) (tick) (O : σ → Rq → Law (Rc × σ)) {f : Out → σ → ℝ}
    (h : ∀ o s, -1 ≤ f o s ∧ f o s ≤ 1) (A : QAdv B Pt Val Rq Rc Out) (s ψ) :
    -‖ψ‖ ^ 2 ≤ A.val rd tick O f s ψ ∧ A.val rd tick O f s ψ ≤ ‖ψ‖ ^ 2 := by
  have a := val_mono rd tick O (f := fun o s => 0 * f o s + -1) (g := f) (fun o s => by linarith [h o s]) A s ψ
  have b := val_mono rd tick O (g := fun o s => 0 * f o s + 1) (f := f) (fun o s => by linarith [h o s]) A s ψ
  rw [val_aff] at a b
  constructor <;> linarith

variable (h h' : σ → Pt → Val) (a a' : σ → Rq → Rc) (tick : σ → Option ℕ → σ) (nx : σ → Rq → Rc → σ)

def cst (α : ℝ) : QAdv B Pt Val Rq Rc Out → σ → Vec B → ℝ
  | done _, _, _ => 0
  | call x k, s, ψ => 2 * (if h' s x ≠ h s x then ‖ψ‖ ^ 2 else 0) + cst α (k (h s x)) (tick s none) ψ
  | req q k, s, ψ => 2 * (if a' s q ≠ a s q then ‖ψ‖ ^ 2 else 0) + cst α (k (a s q)) (nx s q (a s q)) ψ
  | query Q k, s, ψ => α * Q.wt (h s) (h' s) ψ + cst α k (tick s (some Q.s)) (Q.U (h s) ψ)
  | meas _ M _ k, s, ψ => ∑ i, cst α (k i) s (M i ψ)

theorem cst_nonneg {α : ℝ} (h0 : 0 ≤ α) (A : QAdv B Pt Val Rq Rc Out) :
    ∀ s ψ, 0 ≤ cst h h' a a' tick nx α A s ψ := by
  induction A with
  | done o => intro s ψ; exact le_rfl
  | call x k ih => intro s ψ; exact add_nonneg (by split_ifs <;> positivity) (ih _ _ _)
  | req q k ih => intro s ψ; exact add_nonneg (by split_ifs <;> positivity) (ih _ _ _)
  | query Q k ih => intro s ψ; exact add_nonneg (mul_nonneg h0 (Q.wt_nonneg _ _ _)) (ih _ _)
  | meas n M hM k ih => intro s ψ; exact sum_nonneg fun i _ => ih _ _ _

theorem cst_zero (α : ℝ) (A : QAdv B Pt Val Rq Rc Out) : ∀ s, cst h h' a a' tick nx α A s 0 = 0 := by
  induction A with
  | done o => intro s; rfl
  | call x k ih => intro s; simp [cst, ih]
  | req q k ih => intro s; simp [cst, ih]
  | query Q k ih => intro s; simp [cst, ih, Qry.wt]
  | meas n M hM k ih => intro s; simp [cst, ih]

theorem leaf_ineq (ψ ψ' : Vec B) {t r : ℝ} (ht : 0 < t) (hr : 1 ≤ r) :
    |‖ψ‖ ^ 2 - ‖ψ'‖ ^ 2| ≤ r * ‖ψ - ψ'‖ ^ 2 / t + t * (‖ψ‖ ^ 2 + ‖ψ'‖ ^ 2) / 2 := by
  have e := abs_norm_sub_norm_le ψ ψ'
  have n1 := norm_nonneg ψ; have n2 := norm_nonneg ψ'; have n3 := norm_nonneg (ψ - ψ')
  generalize ‖ψ - ψ'‖ = z at *; generalize ‖ψ‖ = x at *; generalize ‖ψ'‖ = y at *
  have a : |x ^ 2 - y ^ 2| ≤ z * (x + y) := by
    rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x + y)]
    exact mul_le_mul_of_nonneg_right e (by positivity)
  refine a.trans ?_
  rw [← sub_le_iff_le_add, le_div_iff₀ ht]
  nlinarith [sq_nonneg (z - t * (x + y) / 2), sq_nonneg (t * (x - y)), mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg z)]

/-- as Bud; rounds that read no point are free -/
def BudFree (live : σ → Prop) (tick : σ → Option ℕ → σ) (nx : σ → Rq → Rc → σ) :
    QAdv B Pt Val Rq Rc Out → σ → ℕ → ℕ → ℕ → ℕ → Prop
  | done _, _, _, _, _, _ => True
  | call _ k, s, d, T, C, N => ∃ C', (if live s then C' + 1 else C') ≤ C ∧
      ∀ y, BudFree live tick nx (k y) (tick s none) d T C' N
  | req q k, s, d, T, C, N => ∃ N', (if live s then N' + 1 else N') ≤ N ∧
      ∀ r, BudFree live tick nx (k r) (nx s q r) d T C N'
  | query Q k, s, d, T, C, N => ∃ d' T', (if live s ∧ ¬ ∀ b, Q.pts b = [] then d' + 1 else d') ≤ d ∧
      (if live s ∧ ¬ ∀ b, Q.pts b = [] then T' + Q.s else T') ≤ T ∧
      BudFree live tick nx k (tick s (some Q.s)) d' T' C N
  | meas _ _ _ k, s, d, T, C, N => ∀ i, BudFree live tick nx (k i) s d T C N

theorem budFree (live : σ → Prop) (A : QAdv B Pt Val Rq Rc Out) : ∀ s d T C N,
    A.Bud live tick nx s d T C N → A.BudFree live tick nx s d T C N := by
  induction A with
  | done o => intros; trivial
  | call x k ih => intro s d T C N ⟨c, e, b⟩; exact ⟨c, e, fun y => ih _ _ _ _ _ _ (b y)⟩
  | req q k ih => intro s d T C N ⟨c, e, b⟩; exact ⟨c, e, fun y => ih _ _ _ _ _ _ (b y)⟩
  | query Q k ih =>
    intro s d T C N ⟨c, c', e, e', b⟩
    refine ⟨c, c', ?_, ?_, ih _ _ _ _ _ b⟩ <;> by_cases l : live s <;> simp only [l, if_true, if_false,
      true_and, false_and] at e e' ⊢ <;> (try split_ifs) <;> omega
  | meas n M hM k ih => intro s d T C N b i; exact ih _ _ _ _ _ _ (b i)

theorem free_act (Q : Qry B Pt Val) {l : Prop} {g g' : Pt → Val} (hl : ¬ l → g' = g)
    (c : ¬ (l ∧ ¬ ∀ b, Q.pts b = [])) : Q.act g' = Q.act g := by
  by_cases x : l
  · have : ∀ b, Q.pts b = [] := by tauto
    exact Equiv.ext fun b => Q.loc _ _ b (by simp [this b])
  · rw [hl x]

theorem core (live : σ → Prop) (hl : ∀ s, ¬ live s → h' s = h s) {f : Out → σ → ℝ}
    (hf : ∀ o s, -1 ≤ f o s ∧ f o s ≤ 1) {t D : ℝ} (ht : 0 < t) (A : QAdv B Pt Val Rq Rc Out) :
    ∀ s (ψ ψ' : Vec B) (d T C N : ℕ) (e : ℝ), 0 < e → e + d ≤ D → A.BudFree live tick nx s d T C N →
    A.val h tick (fun s q => ret (a s q, nx s q (a s q))) f s ψ
      - A.val h' tick (fun s q => ret (a' s q, nx s q (a' s q))) f s ψ'
      ≤ D / e * ‖ψ - ψ'‖ ^ 2 / t + t * (‖ψ‖ ^ 2 + ‖ψ'‖ ^ 2) / 2
        + cst h h' a a' tick nx (4 * D / t) A s ψ := by
  have r1 : ∀ (d : ℕ) (e : ℝ), 0 < e → e + d ≤ D → 1 ≤ D / e ∧ 0 ≤ 4 * D / t ∧ 0 < D := fun d e e0 le => by
    have : (0:ℝ) ≤ d := by positivity
    have : 0 < D := by linarith
    exact ⟨(one_le_div e0).mpr (by linarith), by positivity, this⟩
  induction A with
  | done o =>
    intro s ψ ψ' d T C N e e0 le _
    have := abs_le.mp (leaf_ineq ψ ψ' ht (r1 d e e0 le).1)
    have := hf o s
    simp only [val, cst, add_zero]
    nlinarith
  | call x k ih =>
    intro s ψ ψ' d T C N e e0 le ⟨C', _, b⟩
    simp only [val, cst]
    split_ifs with c
    · have := abs_le.mp (leaf_ineq ψ ψ' ht (r1 d e e0 le).1)
      have := cst_nonneg h h' a a' tick nx (r1 d e e0 le).2.1 (k (h s x)) (tick s none) ψ
      have := (val_abs h tick (fun s q => ret (a s q, nx s q (a s q))) hf (k (h s x)) (tick s none) ψ).2
      have := (val_abs h' tick (fun s q => ret (a' s q, nx s q (a' s q))) hf (k (h' s x)) (tick s none) ψ').1
      linarith
    · rw [not_not.mp c]; have := ih (h s x) _ ψ ψ' d T C' N e e0 le (b _); linarith
  | req q k ih =>
    intro s ψ ψ' d T C N e e0 le ⟨N', _, b⟩
    simp only [val, cst, E_ret]
    split_ifs with c
    · have := abs_le.mp (leaf_ineq ψ ψ' ht (r1 d e e0 le).1)
      have := cst_nonneg h h' a a' tick nx (r1 d e e0 le).2.1 (k (a s q)) (nx s q (a s q)) ψ
      have := (val_abs h tick (fun s q => ret (a s q, nx s q (a s q))) hf (k (a s q)) (nx s q (a s q)) ψ).2
      have := (val_abs h' tick (fun s q => ret (a' s q, nx s q (a' s q))) hf (k (a' s q)) (nx s q (a' s q)) ψ').1
      linarith
    · rw [not_not.mp c]; have := ih (a s q) _ ψ ψ' d T C N' e e0 le (b _); linarith
  | query Q k ih =>
    intro s ψ ψ' d T C N e e0 le ⟨d', T', hd, _, b⟩
    simp only [val, cst]
    have w := mul_nonneg (r1 d e e0 le).2.1 (Q.wt_nonneg (h s) (h' s) ψ)
    by_cases c : live s ∧ ¬ ∀ b, Q.pts b = []
    · rw [if_pos c] at hd
      have hd' : (d' : ℝ) + 1 ≤ d := by exact_mod_cast hd
      have := ih _ (Q.U (h s) ψ) (Q.U (h' s) ψ') d' T' C N (e + 1) (by linarith) (by linarith) b
      simp only [LinearIsometryEquiv.norm_map] at this
      obtain ⟨y, y0, y2, le'⟩ := Q.diff (h s) (h' s) ψ ψ'
      have D0 := (r1 d e e0 le).2.2
      have sq := pow_le_pow_left₀ (norm_nonneg _) le' 2
      generalize ‖Q.U (h s) ψ - Q.U (h' s) ψ'‖ ^ 2 = u at *
      generalize ‖ψ - ψ'‖ = x at *
      have k1 : u / (e + 1) ≤ x ^ 2 / e + y ^ 2 := by
        rw [div_add' _ _ _ e0.ne', div_le_div_iff₀ (by linarith) e0]
        nlinarith [sq_nonneg (x - e * y), mul_le_mul_of_nonneg_right sq e0.le]
      have k2 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ D / t)
      have k3 : D / (e + 1) * u / t = D / t * (u / (e + 1)) := by ring
      have k4 : D / t * (x ^ 2 / e + y ^ 2) = D / e * x ^ 2 / t + 4 * D / t * Q.wt (h s) (h' s) ψ := by
        rw [y2]; ring
      linarith
    · rw [if_neg c] at hd
      have hd' : (d' : ℝ) ≤ d := by exact_mod_cast hd
      have := ih _ (Q.U (h s) ψ) (Q.U (h' s) ψ') d' T' C N e e0 (by linarith) b
      have u : Q.U (h' s) = Q.U (h s) := by unfold Qry.U; rw [free_act Q (hl s) c]
      rw [u] at this ⊢
      simp only [← map_sub, LinearIsometryEquiv.norm_map] at this
      linarith
  | meas n M hM k ih =>
    intro s ψ ψ' d T C N e e0 le b
    simp only [val, cst]
    rw [← sum_sub_distrib]
    refine (sum_le_sum fun i _ => ih i s (M i ψ) (M i ψ') d T C N e e0 le (b i)).trans (le_of_eq ?_)
    simp only [sum_add_distrib, ← sum_div, ← mul_sum, ← map_sub, hM]
end QAdv
end MaskedHiding
