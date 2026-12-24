import MaskedHiding.LaplacianAverages
open Finset Classical
open scoped InnerProductSpace
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {B Pt Val Rq Rc Out : Type} [Fintype B] [Fintype Pt] [Fintype Val] [Nonempty Val]

theorem val_zero' {σ : Type} (rd tick O) (f : Out → σ → ℝ) (A : QAdv B Pt Val Rq Rc Out) :
    ∀ s, A.val rd tick O f s 0 = 0 := by
  induction A with
  | done o => simp [QAdv.val]
  | call x k ih => exact fun s => ih _ _
  | req q k ih => intro s; simp [QAdv.val, ih]
  | query Q k ih => intro s; simp [QAdv.val, ih]
  | meas n M hM k ih => intro s; simp [QAdv.val, ih]

theorem deg_query (Q : Qry B Pt Val) {c : ℕ} : ∀ Φ ∈ Deg (W := Vec B) (Pt := Pt) (Val := Val) c,
    (fun h => Q.U h (Φ h)) ∈ Deg (c + Q.s) := by
  refine Deg.pw (fun h => (Q.U h).toLinearEquiv.toLinearMap) id fun S Φ hS hJ => ?_
  have e : (fun h => (Q.U h).toLinearEquiv.toLinearMap (Φ (id h)))
      = ∑ b, fun h => EuclideanSpace.single (Q.act h b) (Φ h b) := by
    funext h
    ext b'
    simp only [Finset.sum_apply, WithLp.ofLp_sum, EuclideanSpace.single_apply]
    rw [sum_eq_single ((Q.act h).symm b')]
    · simp [Qry.U]
    · intro b _ hb; rw [if_neg]; rintro rfl; simp at hb
    · simp
  rw [e]
  refine Submodule.sum_mem _ fun b _ => Submodule.subset_span ⟨S ∪ (Q.pts b).toFinset, ?_, fun h h' k => ?_⟩
  · have := card_union_le S (Q.pts b).toFinset
    have := List.toFinset_card_le (Q.pts b)
    have := Q.len b
    omega
  · beta_reduce
    rw [hJ h h' fun x hx => k x (mem_union_left _ hx),
      Q.loc h h' b fun x hx => k x (mem_union_right _ (List.mem_toFinset.mpr hx))]

theorem deg_call (x : Pt) (y : Val) {c : ℕ} : ∀ Φ ∈ Deg (W := Vec B) (Pt := Pt) (Val := Val) c,
    (fun h => if h x = y then Φ h else 0) ∈ Deg (c + 1) := by
  intro Φ hΦ
  have := Deg.pw (D := Deg (c + 1)) (fun h => if h x = y then LinearMap.id else 0) id
    (fun S Φ hS hJ => Submodule.subset_span ⟨insert x S, by have := card_insert_le x S; omega,
      fun h h' k => by
        simp only [id, k x (mem_insert_self _ _), hJ h h' fun z hz => k z (mem_insert_of_mem hz)]⟩) Φ hΦ
  convert this using 2
  split_ifs <;> simp

theorem deg_meas (M : Vec B →ₗ[ℂ] Vec B) {c : ℕ} : ∀ Φ ∈ Deg (W := Vec B) (Pt := Pt) (Val := Val) c,
    (fun h => M (Φ h)) ∈ Deg c :=
  Deg.pw (fun _ => M) id fun S Φ hS hJ => Submodule.subset_span ⟨S, hS, fun h h' k => by
    simp only [id, hJ h h' k]⟩

theorem deg_upd (x : Pt) (y : Val) {c : ℕ} : ∀ Φ ∈ Deg (W := Vec B) (Pt := Pt) (Val := Val) c,
    (fun h => Φ (Function.update h x y)) ∈ Deg c :=
  Deg.pw (fun _ => LinearMap.id) _ fun S Φ hS hJ => Submodule.subset_span
    ⟨S.erase x, lt_of_le_of_lt card_erase_le hS, hJ.upd x y⟩

theorem nn_call (x : Pt) (Φ : (Pt → Val) → Vec B) :
    ∑ y, nn (fun h => if h x = y then Φ h else 0) = nn Φ := by
  unfold nn; rw [← E_sum]
  refine E_congr _ fun h => ?_
  rw [sum_eq_single (h x)] <;> simp +contextual [eq_comm]

theorem mass_infl (ν : Law Rc) (pt : Rc → Option Pt) {m : ℝ} (hm : ∀ x, (ν.Pr fun r => pt r = some x) ≤ m)
    (g : Pt → ℝ) (hg : ∀ x, 0 ≤ g x) : (ν.E fun r => (pt r).elim 0 g) ≤ m * ∑ x, g x := by
  have : ∀ r, (pt r).elim 0 g = ∑ x, (if pt r = some x then 1 else 0) * g x := fun r => by
    cases pt r <;> simp
  simp only [this, E_sum, E_mul', mul_sum]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (by convert hm x using 1; unfold Pr; congr!) (hg x)

variable (L : Rq → Law Rc) (pt : Rq → Rc → Option Pt) (f : Out → (Pt → Val) → ℝ)
def Wd (b : Bool) (A : QAdv B Pt Val Rq Rc Out) (Φ : (Pt → Val) → Vec B) : ℝ :=
  (unif (Pt → Val)).E fun h => A.val id (fun s _ => s) (resamp L pt b) f h (Φ h)

theorem Wd_call (b x k) (Φ : (Pt → Val) → Vec B) : Wd L pt f b (.call x k) Φ
    = ∑ y, Wd L pt f b (k y) fun h => if h x = y then Φ h else 0 := by
  unfold Wd; rw [← E_sum]
  refine E_congr _ fun h => ?_
  rw [sum_eq_single (h x)]
  · simp [QAdv.val]
  · intro y _ hy; beta_reduce; rw [if_neg hy.symm, val_zero']
  · simp

theorem resamp_main {m : Rq → ℝ} (m0 : ∀ q, 0 ≤ m q)
    (hm : ∀ q x, ((L q).Pr fun r => pt q r = some x) ≤ m q) {e α β γ : ℝ} (hα : 0 ≤ α)
    (hf : ∀ o h (a b : Vec B), e * (‖a‖ ^ 2 * f o h) - e * (‖b‖ ^ 2 * f o h)
      ≤ α * ‖a - b‖ ^ 2 + β * ‖a‖ ^ 2 + γ * ‖b‖ ^ 2) (A : QAdv B Pt Val Rq Rc Out) :
    ∀ c ε, A.Cost m c ε → ∀ Φ ∈ Deg (c + 1), ∀ Ψ ∈ Deg (c + 1),
      e * Wd L pt f false A Φ - e * Wd L pt f true A Ψ
        ≤ α * nn (fun h => Φ h - Ψ h) + (β + α * ε) * nn Φ + (γ + α * ε) * nn Ψ := by
  induction A with
  | done o =>
    intro c ε hc Φ _ Ψ _
    have := (unif (Pt → Val)).E_mono fun h => hf o h (Φ h) (Ψ h)
    simp only [E_add, E_sub, E_mul] at this
    have a := mul_nonneg (mul_nonneg hα (show 0 ≤ ε from hc)) (nn_nonneg Φ)
    have b := mul_nonneg (mul_nonneg hα (show 0 ≤ ε from hc)) (nn_nonneg Ψ)
    simp only [Wd, QAdv.val]
    unfold nn at *
    linarith
  | call x k ih =>
    intro c ε hc Φ hΦ Ψ hΨ
    have := sum_le_sum fun y (_ : y ∈ univ) => ih y _ _ (hc y) _ (deg_call x y Φ hΦ) _ (deg_call x y Ψ hΨ)
    have e : ∀ y h, (if h x = y then Φ h else 0) - (if h x = y then Ψ h else 0)
      = if h x = y then Φ h - Ψ h else 0 := fun y h => by split_ifs <;> simp
    simpa only [sum_add_distrib, sum_sub_distrib, ← mul_sum, e, nn_call, ← Wd_call] using this
  | query Q k ih =>
    intro c ε hc Φ hΦ Ψ hΨ
    have := ih _ _ hc _ (by simpa only [add_right_comm] using deg_query Q Φ hΦ) _
      (by simpa only [add_right_comm] using deg_query Q Ψ hΨ)
    simp only [nn, ← map_sub, LinearIsometryEquiv.norm_map] at this
    exact this
  | meas n M hM k ih =>
    intro c ε hc Φ hΦ Ψ hΨ
    have := sum_le_sum fun i (_ : i ∈ univ) => ih i _ _ (hc i) _ (deg_meas (M i) Φ hΦ) _
      (deg_meas (M i) Ψ hΨ)
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, nn, ← map_sub, ← E_sum, hM, Wd] at this
    exact this
  | req q k ih =>
    intro c ε hc Φ hΦ Ψ hΨ
    have w : ∀ b Φ, Wd L pt f b (.req q k) Φ = (L q).E fun r => (unif (Pt → Val)).E fun h =>
        (unif Val).E fun y => (k r).val id (fun s _ => s) (resamp L pt b) f
          (if b then (pt q r).elim h fun x => Function.update h x y else h) (Φ h) := fun b Φ => by
      rw [E_comm]; simp only [Wd, QAdv.val]
      exact E_congr _ fun h => by rw [resamp, E_bind]; simp only [E_map]
    have i1 := mass_infl (L q) (pt q) (hm q) (fun x => (infl x Φ + infl x Ψ) / 2) fun x => by
      have := infl_nonneg x Φ; have := infl_nonneg x Ψ; positivity
    have i2 : ∑ x, (infl x Φ + infl x Ψ) / 2 ≤ c * (nn Φ + nn Ψ) := by
      rw [← sum_div, sum_add_distrib]
      have := infl_sum c Φ hΦ; have := infl_sum c Ψ hΨ; linarith
    have i3 := mul_le_mul_of_nonneg_left (i1.trans (mul_le_mul_of_nonneg_left i2 (m0 q))) hα
    rw [w, w, ← E_mul, ← E_mul, ← E_sub]
    refine ((L q).E_mono (g := fun r => α * ((pt q r).elim 0 fun x => (infl x Φ + infl x Ψ) / 2)
      + (α * nn (fun h => Φ h - Ψ h) + (β + α * (ε - c * m q)) * nn Φ
        + (γ + α * (ε - c * m q)) * nn Ψ)) fun r => ?_).trans ?_
    · cases hp : pt q r with
      | none => simpa [Wd] using ih r _ _ (hc r) Φ hΦ Ψ hΨ
      | some x =>
        have a := (unif Val).E_mono fun y => ih r _ _ (hc r) Φ hΦ _ (deg_upd x y Ψ hΨ)
        simp only [E_add, E_sub, E_mul, E_const, nn_upd] at a
        have b := mul_le_mul_of_nonneg_left (nn_step x Φ Ψ) hα
        have s := swap_upd x fun t t' => (k r).val id (fun s _ => s) (resamp L pt true) f t' (Ψ t)
        simp only [Option.elim, if_true, Bool.false_eq_true, if_false, E_const, s]
        rw [E_comm (unif (Pt → Val))]
        simp only [Wd] at a
        linarith
    · rw [E_add, E_mul, E_const]; linarith

theorem base_ineq {V : Type} [NormedAddCommGroup V] {e t φ : ℝ} (he : |e| ≤ 1) (ht : 0 < t) (h0 : 0 ≤ φ)
    (h1 : φ ≤ 1) (a b : V) : e * (‖a‖ ^ 2 * φ) - e * (‖b‖ ^ 2 * φ)
      ≤ 1 / (4 * t) * ‖a - b‖ ^ 2 + (t / 2 + e / 2) * ‖a‖ ^ 2 + (t / 2 - e / 2) * ‖b‖ ^ 2 := by
  have h := abs_norm_sub_norm_le a b
  generalize ‖a - b‖ = d at *
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  generalize ‖a‖ = x at *
  generalize ‖b‖ = y at *
  have k : e * (φ - 1 / 2) * (x - y) ≤ 1 * (1 / 2) * d := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    have : |φ - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    gcongr
  have k2 := mul_le_mul_of_nonneg_right k (add_nonneg ha hb)
  have k3 : 0 ≤ 1 / (4 * t) * (d - t * (x + y)) ^ 2 := by positivity
  have k4 : 1 / (4 * t) * (d - t * (x + y)) ^ 2
      = 1 / (4 * t) * d ^ 2 - d * (x + y) / 2 + t * (x + y) ^ 2 / 4 := by field_simp; ring
  nlinarith [mul_nonneg ht.le (sq_nonneg (x - y))]

theorem le_sqrt_of {d ε : ℝ} (hε : 0 ≤ ε) (h : ∀ t, 0 < t → d ≤ t + ε / (2 * t)) : d ≤ √(2 * ε) := by
  rcases hε.eq_or_lt with rfl | hε
  · simp only [mul_zero, Real.sqrt_zero]
    exact le_of_forall_pos_le_add fun t ht => by simpa using h t ht
  · have p : 0 < √(2 * ε) := Real.sqrt_pos.mpr (by linarith)
    have s := Real.mul_self_sqrt (show 0 ≤ 2 * ε by linarith)
    refine (h (√(2 * ε) / 2) (by linarith)).trans (le_of_eq ?_)
    field_simp; nlinarith

theorem resamp_cost {m : Rq → ℝ} (m0 : ∀ q, 0 ≤ m q)
    (hm : ∀ q x, ((L q).Pr fun r => pt q r = some x) ≤ m q) (f0 : ∀ o h, 0 ≤ f o h) (f1 : ∀ o h, f o h ≤ 1)
    (A : QAdv B Pt Val Rq Rc Out) {ε : ℝ} (hε : 0 ≤ ε) (hc : A.Cost m 0 ε) (ψ : Vec B) (hψ : ‖ψ‖ = 1) :
    |world L pt f A ψ false - world L pt f A ψ true| ≤ √(2 * ε) := by
  have d : (fun _ => ψ) ∈ Deg (Pt := Pt) (Val := Val) (0 + 1) :=
    Submodule.subset_span ⟨∅, by simp, fun _ _ _ => rfl⟩
  have key : ∀ e : ℝ, |e| ≤ 1 → e * world L pt f A ψ false - e * world L pt f A ψ true ≤ √(2 * ε) :=
    fun e he => le_sqrt_of hε fun t ht => by
      have := resamp_main L pt f m0 hm (e := e) (α := 1 / (4 * t)) (β := t / 2 + e / 2)
        (γ := t / 2 - e / 2) (by positivity)
        (fun o h (a b : Vec B) => base_ineq he ht (f0 o h) (f1 o h) a b) A 0 ε hc _ d _ d
      simp only [nn, sub_self, norm_zero, hψ, E_const] at this
      refine this.trans (le_of_eq ?_)
      field_simp; ring
  have a := key 1 (by simp)
  have b := key (-1) (by simp)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem samp_cost {μ : ℝ} (h0 : 0 ≤ μ) (T : ℕ) (A : QAdv B Pt Val Rq Rc Out) :
    ∀ c N ε, A.Samp T c N → N * T * μ ≤ ε → A.Cost (fun _ => μ) c ε := by
  induction A with
  | done o => exact fun c N ε _ h => le_trans (by positivity) h
  | call x k ih => exact fun c N ε h e y => ih y _ _ _ (h y) e
  | query Q k ih => exact fun c N ε h e => ih _ _ _ h e
  | meas n M hM k ih => exact fun c N ε h e i => ih i _ _ _ (h i) e
  | req q k ih =>
    intro c N ε h e r
    refine ih r _ _ _ (h.2.2 r) ?_
    rw [Nat.cast_pred h.1]
    have := mul_le_mul_of_nonneg_right (show (c : ℝ) ≤ T by exact_mod_cast h.2.1) h0
    linarith
end MaskedHiding
