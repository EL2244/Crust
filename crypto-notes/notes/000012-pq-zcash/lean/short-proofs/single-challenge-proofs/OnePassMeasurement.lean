import Mathlib
/-! One-pass measurement bound. Real inner-product space (a complex one is the case re⟪,⟫).
Time runs BACKWARD from T_0: W n undoes a step, psi n is the adversary's state n steps before T_0. -/
open Finset
open scoped RealInnerProductSpace
namespace OneRewindBound
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
structure Proj (P : E →ₗ[ℝ] E) : Prop where
  sym : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫
  idem : ∀ x, P (P x) = P x
theorem Proj.sq {P : E →ₗ[ℝ] E} (h : Proj P) (x : E) : ⟪x, P x⟫ = ‖P x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, h.sym, h.idem]
theorem Proj.pyth {P : E →ₗ[ℝ] E} (h : Proj P) (x : E) : ‖x - P x‖^2 = ‖x‖^2 - ‖P x‖^2 := by
  rw [norm_sub_sq_real, h.sq]; ring
theorem Proj.le {P : E →ₗ[ℝ] E} (h : Proj P) (x : E) : ‖P x‖ ≤ ‖x‖ :=
  abs_le_of_sq_le_sq' (by nlinarith [h.pyth x, sq_nonneg ‖x - P x‖]) (norm_nonneg _) |>.2
/-- free backward evolution -/
def ev (W : ℕ → E ≃ₗᵢ[ℝ] E) (u : E) : ℕ → E
  | 0 => u
  | n+1 => W n (ev W u n)
/-- unnormalised state before the n-th measurement of P, all earlier outcomes 0 -/
def st (W : ℕ → E ≃ₗᵢ[ℝ] E) (P : E →ₗ[ℝ] E) (u : E) : ℕ → E
  | 0 => u
  | n+1 => W n (st W P u n - P (st W P u n))
/-- probability that one of the T+1 measurements gives 1 -/
noncomputable def acc (W : ℕ → E ≃ₗᵢ[ℝ] E) (P : E →ₗ[ℝ] E) (T : ℕ) (u : E) : ℝ :=
  ∑ n ∈ range (T+1), ‖P (st W P u n)‖^2
variable {W : ℕ → E ≃ₗᵢ[ℝ] E} {P : E →ₗ[ℝ] E}
theorem ev_norm (u : E) (n) : ‖ev W u n‖ = ‖u‖ := by induction n <;> simp [ev, *]
theorem ev_comm {V : E →ₗ[ℝ] E} (h : ∀ n x, V (W n x) = W n (V x)) (u : E) (n) : V (ev W u n) = ev W (V u) n := by
  induction n <;> simp [ev, *]
theorem st_norm (hP : Proj P) (u : E) (n) : ‖st W P u n‖^2 = ‖u‖^2 - ∑ k ∈ range n, ‖P (st W P u k)‖^2 := by
  induction n with
  | zero => simp [st]
  | succ n ih => rw [st, LinearIsometryEquiv.norm_map, hP.pyth, sum_range_succ, ih]; ring
theorem split (v u : E) (n) : ⟪v, u⟫ = ∑ k ∈ range n, ⟪ev W v k, P (st W P u k)⟫ + ⟪ev W v n, st W P u n⟫ := by
  induction n with
  | zero => simp [st, ev]
  | succ n ih => rw [st, ev, LinearIsometryEquiv.inner_map_map, inner_sub_right, sum_range_succ, ih]; ring

/-- One block (key, y). P = uniform on a set of answers, V = that set (all answers in Lemma C1), X 0 = "the output names the block",
X (n+1) = "the step undone by W n queries the block", Pi = win. -/
structure Block (W : ℕ → E ≃ₗᵢ[ℝ] E) (P V Pi : E →ₗ[ℝ] E) (X : ℕ → E →ₗ[ℝ] E) : Prop where
  hP : Proj P
  hV : Proj V
  hPi : Proj Pi
  hX : ∀ n, Proj (X n)
  VW : ∀ n x, V (W n x) = W n (V x)
  XP : ∀ n x, X n (P x) = P (X n x)
  XV : ∀ n x, X n (V x) = V (X n x)
  XW : ∀ n x, X (n+1) (W n x) = W n (X (n+1) x)
  off : ∀ n x, X (n+1) x = 0 → P (W n x) = W n (P x)
  VPi : ∀ x, V (Pi x) = Pi x
  XPi : ∀ x, X 0 (Pi x) = Pi x
variable {V Pi : E →ₗ[ℝ] E} {X : ℕ → E →ₗ[ℝ] E}
theorem Block.proj_fixed (h : Block W P V Pi X) (u : E) (hu : X 0 u = u) (n) : X n (P (st W P u n)) = P (st W P u n) := by
  cases n with
  | zero => rw [h.XP, st, hu]
  | succ n =>
    rw [st]; set r := st W P u n - P (st W P u n)
    have r0 : P r = 0 := by simp [r, h.hP.idem]
    have := h.off n (r - X (n+1) r) (by rw [map_sub, (h.hX _).idem, sub_self])
    rw [map_sub P r, ← h.XP, r0, map_zero, sub_zero, map_zero, map_sub, map_sub, ← h.XW, ← h.XP] at this
    exact (sub_eq_zero.1 this).symm
theorem Block.unmeasured (h : Block W P V Pi X) (T : ℕ) (φ : E) (h0 : P (V (ev W φ T)) = V (ev W φ T)) :
    ‖Pi φ‖^2 ≤ ∑ n ∈ range (T+1), ‖X n (ev W φ n)‖ * ‖P (st W P (Pi φ) n)‖ := by
  have e : ‖Pi φ‖^2 = ⟪V φ, Pi φ⟫ := by rw [h.hV.sym, h.VPi, h.hPi.sq]
  have l : ⟪ev W (V φ) T, st W P (Pi φ) T⟫ = ⟪ev W (V φ) T, P (st W P (Pi φ) T)⟫ := by
    rw [← h.hP.sym, ← ev_comm h.VW, h0]
  rw [e, split (W := W) (P := P) _ _ T, l, ← sum_range_succ (fun k => ⟪ev W (V φ) k, P (st W P (Pi φ) k)⟫)]
  refine sum_le_sum fun n _ => ?_
  rw [← h.proj_fixed _ (h.XPi φ) n, ← (h.hX n).sym, h.proj_fixed _ (h.XPi φ) n, ← ev_comm h.VW, h.XV]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h.hV.le _) (norm_nonneg _))
/-- measured branch: B = "cell in Bad(y,mu)", a fixed set of density e; M = times at which P can fire. -/
theorem measured (hP : Proj P) {B : E →ₗ[ℝ] E} (BW : ∀ n x, B (W n x) = W n (B x)) {e : ℝ} (e0 : 0 ≤ e)
    (hB : ∀ x, ‖P (B x)‖^2 ≤ e * ‖x‖^2) (T : ℕ) (u : E) (hu : B u = u) (M : Finset ℕ) (hM : M ⊆ range (T+1))
    (z : ∀ n ∈ range (T+1), n ∉ M → P (st W P u n) = 0) : acc W P T u ≤ 4 * M.card * e * ‖u‖^2 := by
  have s := split (W := W) (P := P) u u (T+1)
  have n := st_norm (W := W) hP u (T+1)
  have i := real_inner_le_norm (ev W u (T+1)) (st W P u (T+1))
  rw [ev_norm] at i; rw [real_inner_self_eq_norm_sq] at s
  have t : ∀ k, ⟪ev W u k, P (st W P u k)⟫ ≤ e * ‖u‖^2 + ‖P (st W P u k)‖^2 / 4 := fun k => by
    have a := hB (ev W u k); rw [ev_comm BW, hu, ev_norm] at a
    have b := real_inner_le_norm (P (ev W u k)) (P (st W P u k))
    rw [hP.sym, hP.idem] at b
    nlinarith [sq_nonneg (‖P (ev W u k)‖ - ‖P (st W P u k)‖ / 2)]
  have m1 : ∑ k ∈ range (T+1), ⟪ev W u k, P (st W P u k)⟫ = ∑ k ∈ M, ⟪ev W u k, P (st W P u k)⟫ :=
    (sum_subset hM fun k a b => by simp [z k a b]).symm
  have m2 : ∑ k ∈ M, ‖P (st W P u k)‖^2 ≤ acc W P T u :=
    sum_le_sum_of_subset_of_nonneg hM fun _ _ _ => sq_nonneg _
  have m3 := sum_le_sum (s := M) fun k _ => t k
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div] at m3
  unfold acc at *
  nlinarith [sq_nonneg (‖u‖ - ‖st W P u (T+1)‖)]

/-- **message_measure_bound.** i ranges over (key, y), φ i = sqrt(Pr key) × final state; Q i m = "message is m".
Right side: the distinguisher's acceptance without and with the measurement of the message (outputs 0 when Pi fails).
N = T+1 for free query times (M = range (T+1)), q+1 for fixed times (M = {0} ∪ query times). -/
theorem message_measure_bound {ι μ : Type*} [Fintype ι] [Fintype μ] (T : ℕ) (W : ι → ℕ → E ≃ₗᵢ[ℝ] E) (P V Pi : ι → E →ₗ[ℝ] E)
    (X : ι → ℕ → E →ₗ[ℝ] E) (Q B : ι → μ → E →ₗ[ℝ] E) (φ : ι → E) (q e b : ℝ) (q0 : 0 ≤ q) (e0 : 0 ≤ e)
    (h : ∀ i, Block (W i) (P i) (V i) (Pi i) (X i))
    (h0 : ∀ i, P i (V i (ev (W i) (φ i) T)) = V i (ev (W i) (φ i) T))
    (out : ∑ i, ‖X i 0 (φ i)‖^2 ≤ 1) (hq : ∑ i, ∑ n ∈ range T, ‖X i (n+1) (ev (W i) (φ i) (n+1))‖^2 ≤ q)
    (hb : b = ∑ i, ‖Pi i (φ i)‖^2)
    (hQ : ∀ i x, ∑ m, ‖Q i m x‖^2 ≤ ‖x‖^2) (XQ : ∀ i m x, X i 0 (Q i m x) = Q i m (X i 0 x))
    (bad : ∀ i m x, B i m (Q i m (Pi i x)) = Q i m (Pi i x))
    (BW : ∀ i m n x, B i m (W i n x) = W i n (B i m x)) (hB : ∀ i m x, ‖P i (B i m x)‖^2 ≤ e * ‖x‖^2)
    (M : Finset ℕ) (hM : M ⊆ range (T+1)) (zM : ∀ i, ∀ n ∈ range (T+1), n ∉ M → X i n = 0) :
    b^2 / (q+1) - 4 * M.card * e * b ≤
      ∑ i, acc (W i) (P i) T (Pi i (φ i)) - ∑ i, ∑ m, acc (W i) (P i) T (Q i m (Pi i (φ i))) := by
  refine sub_le_sub ?_ ?_
  · rw [div_le_iff₀ (by linarith)]
    have b0 : 0 ≤ b := hb ▸ sum_nonneg fun _ _ => sq_nonneg _
    have u := sum_le_sum (s := univ) fun i _ => (h i).unmeasured T (φ i) (h0 i)
    rw [← hb, ← sum_product'] at u
    have c := sum_mul_sq_le_sq_mul_sq (univ ×ˢ range (T+1)) (fun x : ι × ℕ => ‖X x.1 x.2 (ev (W x.1) (φ x.1) x.2)‖)
      (fun x => ‖P x.1 (st (W x.1) (P x.1) (Pi x.1 (φ x.1)) x.2)‖)
    refine ((pow_le_pow_left₀ b0 u 2).trans c).trans ?_
    rw [sum_product, sum_product, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    simp only [sum_range_succ' _ T, sum_add_distrib]
    exact add_le_add hq out
  · rw [hb, mul_sum]
    refine sum_le_sum fun i _ => ?_
    refine (sum_le_sum fun m _ => measured (h i).hP (BW i m) e0 (hB i m) T _ (bad i m _) M hM fun n a c => ?_).trans ?_
    · rw [← (h i).proj_fixed _ (by rw [XQ, (h i).XPi]) n, zM i n a c]; rfl
    · rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hQ i _) (by positivity)


/-- the cell: (Px)(c,r) = [c ∈ Val] avg over Val; Bad of density e in Val gives |PBx|² ≤ e|x|². -/
theorem cell {C R : Type*} [Fintype C] [Fintype R] [DecidableEq C] (Val Bad : Finset C) (hv : Val.Nonempty) (x : C → R → ℝ) :
    ∑ c, ∑ r, (if c ∈ Val then (∑ c' ∈ Val, if c' ∈ Bad then x c' r else 0) / Val.card else 0)^2 ≤
      ((Val ∩ Bad).card / Val.card : ℝ) * ∑ c, ∑ r, x c r ^2 := by
  have n : (0:ℝ) < Val.card := by exact_mod_cast hv.card_pos
  rw [sum_comm, sum_comm (f := fun c r => x c r ^2), mul_sum]
  refine sum_le_sum fun r _ => ?_
  simp only [ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  have c := sq_sum_le_card_mul_sum_sq (s := Val ∩ Bad) (f := fun c => x c r)
  have d : ∑ c ∈ Val ∩ Bad, x c r ^2 ≤ ∑ c, x c r ^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have := c.trans (mul_le_mul_of_nonneg_left d (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ n]; convert this using 1; field_simp
end OneRewindBound
#print axioms OneRewindBound.message_measure_bound
#print axioms OneRewindBound.measured
#print axioms OneRewindBound.cell
