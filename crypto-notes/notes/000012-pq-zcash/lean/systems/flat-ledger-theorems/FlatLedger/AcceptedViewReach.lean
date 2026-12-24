import FlatLedger.HonestProver
/-! Reach: every accepted view is the view of some honest oracle. -/
open Finset BigOperators Classical Polynomial
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
namespace FlatLedger.PaymentProof
open TapeTheorems
namespace Par
variable {k B K F Inst : Type} [Field k] [Field B] [Field K] [Field F] [Algebra k B] [Algebra k K] [Algebra B F]
  [Fintype K] [Fintype F] [Finite B] {P : Par k B K F Inst}

theorem comp_io (c) (g : k[X]) (f : B[X]) : P.R.comp c (P.R.io g * f) = g * P.R.comp c f := by
  rw [← P.R.rd_du, mul_left_comm, P.R.rd_io, P.R.rd_du]
theorem io_eval (g : k[X]) (b : B) : (P.R.io g).eval b = aeval ((P.R.io X).eval b) g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, map_smul, map_pow, map_pow, aeval_X, eval_smul, eval_pow]
theorem comp_deg_lt {a : B[X]} {m : ℕ} (h : a.degree < m) : (a.comp (P.R.io X)).degree < (P.μ * m : ℕ) := by
  rcases (PolyMultLevels.deg_lt_iff _ _).1 h with rfl | h
  · rw [zero_comp]; exact (PolyMultLevels.deg_lt_iff _ _).2 (Or.inl rfl)
  · refine (PolyMultLevels.deg_lt_iff _ _).2 (Or.inr (natDegree_comp_le.trans_lt ?_))
    rw [P.R.io_deg, natDegree_X, mul_one, mul_comm]
    exact Nat.mul_lt_mul_of_pos_left h P.R.pos
theorem root_zero {θ : K} (h : (minpoly k θ).natDegree = Module.finrank k K) {p : k[X]}
    (d : p.degree < (Module.finrank k K : ℕ)) (e : aeval θ p = 0) : p = 0 := by
  haveI : Module.Finite k K := Module.Finite.of_finite
  by_contra z
  have := minpoly.degree_le_of_ne_zero k θ z e
  rw [degree_eq_natDegree (minpoly.ne_zero (Algebra.IsIntegral.isIntegral θ)), h] at this
  exact absurd d (not_lt.2 this)
variable (P) in
noncomputable def pack (W : P.Tab) (i : P.I) : B[X] :=
  ∑ c, P.R.el c * P.R.io (∑ j, (∑ row with P.loc row = some (i, c), W row) j • P.xb j)
theorem pack_co (W : P.Tab) (i c) : P.co (P.R.comp c (P.pack W i)) = ∑ row with P.loc row = some (i, c), W row := by
  rw [pack, P.R.comp_el, co_enc]
theorem pack_free (W : P.Tab) {i c} (h : ∀ row, P.loc row ≠ some (i, c)) : P.co (P.R.comp c (P.pack W i)) = 0 := by
  rw [pack_co, filter_false_of_mem fun row _ => h row, sum_empty]

namespace Hid
variable (H : P.Hid)
include H
theorem one_row {row ic} (h : P.loc row = some ic) : ({row' | P.loc row' = some ic} : Finset _) = {row} := by
  ext row'
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun e => H.loc_inj _ _ _ e h, fun e => e ▸ h⟩
theorem pack_loc (W : P.Tab) {row i c} (h : P.loc row = some (i, c)) : P.co (P.R.comp c (P.pack W i)) = W row := by
  rw [pack_co, H.one_row h, sum_singleton]
theorem pack_deg (W : P.Tab) (i) : (P.pack W i).degree < P.kk := by
  refine PolyMultLevels.deg_sum_lt _ fun c _ => (PolyMultLevels.deg_lt_iff _ _).2 (Or.inr (natDegree_mul_le.trans_lt ?_))
  have h1 := P.R.el_deg c
  have h2 : (∑ j, (∑ row with P.loc row = some (i, c), W row) j • P.xb j).natDegree ≤ P.k0 - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_smul_le _ _).trans (by
      rw [P.xb.natDegree_eq]; have := j.2; omega)
  have h3 : P.μ * (P.k0 - 1) + P.μ = P.μ * P.k0 := by
    rw [← Nat.mul_succ]; congr 1; have := H.ht; have := P.t0; omega
  have := Nat.mul_le_mul_left P.μ h2
  rw [P.R.io_deg]; unfold kk; omega
theorem comp_ph {c} (h : ¬ H.ph0 c) (a : B[X]) : P.R.comp c (a.comp (P.R.io X)) = 0 := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => rw [monomial_comp, ← map_pow, mul_comm, comp_io, H.ph0_spec _ _ h, mul_zero]
theorem phase0 (s : Fin P.t → Fin P.n) (y : Fin P.t → B) :
    ∃ a : B[X], a.degree < P.t ∧ ∀ q, (a.comp (P.R.io X)).eval (P.x (P.pt q (s q))) = y q := by
  have inj : Set.InjOn (fun q => (P.R.io X).eval (P.x (P.pt q (s q)))) (univ : Finset (Fin P.t)) :=
    fun q _ q' _ e => H.apart _ _ _ _ e
  exact ⟨_, by simpa using Lagrange.degree_interpolate_lt y inj, fun q => by
    rw [eval_comp]; exact Lagrange.eval_interpolate_at_node y inj (mem_univ q)⟩
theorem low (s : Fin P.t → Fin P.n) (y : Fin P.t → B) :
    ∃ a : B[X], a.degree < P.t ∧ ∀ q, a.eval (P.x (P.pt q (s q))) = y q := by
  have inj : Set.InjOn (fun q => P.x (P.pt q (s q))) (univ : Finset (Fin P.t)) :=
    fun q _ q' _ e => H.apart _ _ _ _ (congrArg (P.R.io X).eval e)
  exact ⟨_, by simpa using Lagrange.degree_interpolate_lt y inj,
    fun q => Lagrange.eval_interpolate_at_node y inj (mem_univ q)⟩
theorem m_ne (ρ : P.Coins) (b : B) : (P.R.io (minpoly k ρ.θ)).eval b ≠ 0 := fun z => by
  haveI : Module.Finite k K := Module.Finite.of_finite
  haveI : Module.Finite k B := Module.Finite.of_finite
  have hi : IsIntegral k ρ.θ := Algebra.IsIntegral.isIntegral _
  rw [io_eval] at z
  have e := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) z (minpoly.monic hi)
  have := minpoly.natDegree_le (A := k) ((P.R.io X).eval b)
  rw [← e, ρ.hθ] at this
  exact absurd H.small (not_lt.2 this)
theorem c0_ph : ¬ H.ph0 H.c0 := by
  obtain ⟨ic, e, -, n⟩ := H.loc_wide (.inl (.inr H.b0)) (by simp)
  rw [H.loc0] at e; cases e; exact n
theorem mult' (ρ : P.Coins) :
    P.mult ρ.r ρ.θ ρ.ξ (some H.i') = Polynomial.C H.e0 * P.R.io (br k ρ.θ (P.L 2 P.ν (ρ.r 2))) := by
  rw [mult, sum_eq_single H.c0 (fun c _ n => ?_) (by simp), H.du0, γ, H.one_row H.loc0, sum_singleton, coef, H.ζ0, mul_one]
  rw [γ, filter_false_of_mem fun row _ e => n (H.only row c e), sum_empty,
    root_zero ρ.hθ (br_spec ρ.hθ 0).1 (br_spec ρ.hθ 0).2, map_zero, mul_zero]

/-- f' and f_M reach every z of the allowed degree with rd z zero at θ, with no change of rows or openings of f'. -/
theorem tail (ρ : P.Coins) {z : B[X]} (d : z.degree < (P.kk + Module.finrank k K * P.μ : ℕ)) (e : aeval ρ.θ (P.R.rd z) = 0) :
    ∃ h M : B[X], h.degree < P.kk ∧ M.degree < P.kk ∧ P.R.comp H.c0 h = 0 ∧ (∀ q, h.eval (P.x (P.pt q (ρ.s q))) = 0) ∧
      z = P.mult ρ.r ρ.θ ρ.ξ none * M + P.mult ρ.r ρ.θ ρ.ξ (some H.i') * h := by
  have dR := P.mult_deg ρ.hθ ρ.r ρ.ξ (some H.i')
  rw [H.mult'] at dR ⊢
  rw [mult]
  have m0 : P.R.io (minpoly k ρ.θ) ≠ 0 := fun z => H.m_ne ρ 0 (by rw [z, eval_zero])
  have dm : (P.R.io (minpoly k ρ.θ)).natDegree = P.μ * Module.finrank k K := by rw [P.R.io_deg, ρ.hθ]
  have l0 : P.L 2 P.ν (ρ.r 2) ≠ 0 := P.L_ne (ρ.hr 2)
  set a := br k ρ.θ (P.L 2 P.ν (ρ.r 2))
  set a' := br k ρ.θ (P.L 2 P.ν (ρ.r 2))⁻¹
  obtain ⟨w, hw⟩ : minpoly k ρ.θ ∣ 1 - a * a' := minpoly.dvd k _ (by
    rw [map_sub, map_mul, (br_spec ρ.hθ _).2, (br_spec ρ.hθ _).2, mul_inv_cancel₀ l0, map_one, sub_self])
  have hw' := congrArg P.R.io hw
  rw [map_sub, map_mul, map_mul, map_one] at hw'
  set m := P.R.io (minpoly k ρ.θ) with hm
  have ee : Polynomial.C H.e0 * Polynomial.C H.e0⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ H.e0_ne, C_1]
  obtain ⟨h0, n0, d0, e0⟩ : ∃ h0 n0 : B[X], h0.degree < (P.μ * Module.finrank k K : ℕ) ∧
      Polynomial.C H.e0 * h0 = P.R.io a' * z - m * n0 :=
    ⟨(Polynomial.C H.e0⁻¹ * (P.R.io a' * z)) % m, Polynomial.C H.e0 * ((Polynomial.C H.e0⁻¹ * (P.R.io a' * z)) / m), by
      rw [← dm, ← degree_eq_natDegree m0]; exact degree_mod_lt _ m0, by
      rw [EuclideanDomain.mod_eq_sub_mul_div]; linear_combination (P.R.io a' * z) * ee⟩
  have c0 : P.R.comp H.c0 h0 = 0 := root_zero ρ.hθ (P.R.comp_deg _ _ _ d0) (by
    rw [← P.R.rd_du, H.du0, e0, map_sub, hm, P.R.rd_io, P.R.rd_io]; simp [e])
  obtain ⟨b, db, eb⟩ := H.phase0 ρ.s fun q => -h0.eval (P.x (P.pt q (ρ.s q))) / m.eval (P.x (P.pt q (ρ.s q)))
  have le : P.μ * P.t + P.μ * Module.finrank k K ≤ P.kk := by rw [← mul_add]; exact Nat.mul_le_mul_left _ H.ht
  have dh : (h0 + m * b.comp (P.R.io X)).degree < P.kk :=
    PolyMultLevels.deg_add_lt (PolyMultLevels.deg_lt_mono d0 (by omega)) (PolyMultLevels.deg_mul_lt dm.le (comp_deg_lt db) le)
  have ez : z - Polynomial.C H.e0 * P.R.io a * (h0 + m * b.comp (P.R.io X)) =
      m * (P.R.io w * z + P.R.io a * n0 - Polynomial.C H.e0 * P.R.io a * b.comp (P.R.io X)) := by
    linear_combination z * hw' - P.R.io a * e0
  refine ⟨_, _, dh, ?_, ?_, fun q => ?_, (sub_eq_iff_eq_add.1 ez)⟩
  · have := PolyMultLevels.deg_sub_lt d (PolyMultLevels.deg_mul_lt dR dh le_rfl)
    rw [ez, degree_mul, degree_eq_natDegree m0, dm, mul_comm P.μ, Nat.cast_add, add_comm] at this
    exact lt_of_add_lt_add_right this
  · rw [map_add, c0, hm, comp_io, H.comp_ph H.c0_ph, mul_zero, add_zero]
  · rw [eval_add, eval_mul, eb, mul_div_cancel₀ _ (H.m_ne ρ _), add_neg_cancel]

theorem wide_repr (y : Fin P.k0 → K) : P.wide (fun b j => H.zb.repr (y j) b) = y := funext fun j => by
  conv_rhs => rw [← H.zb.sum_repr (y j)]
  exact sum_congr rfl fun b _ => by rw [H.hζ, Algebra.smul_def, mul_comm]

/-- N and Q give v, the P_i and v_0, for any cells. -/
theorem table {X : Inst} {ρ : P.Coins} {V : P.View} (ck : P.Checks X ρ.u ρ.r ρ.θ ρ.ξ V.g V.p V.v V.v0 V.z) (wc : P.Wit) :
    ∃ W : P.Tab, (∀ a, W (.inl (.inl a)) = wc a) ∧ (∀ b (j : Fin P.k0), P.Δ ≤ j → W (.inr (none, b)) j = 0) ∧
      (∀ e b (j : Fin P.k0), ¬ ((j : ℕ) < P.Δ ∧ H.ax j = e.1) → W (.inr (some e, b)) j = 0) ∧
      P.w W ρ.r = V.v ∧ P.w0 W ρ.r = V.v0 ∧ ∀ i a, (V.p i).eval a = P.TT X ρ.u ρ.r W i a := by
  let Wa : P.Tab := Sum.elim (Sum.elim wc fun b j => H.zb.repr
    ((V.v j - P.interp (fun a => algebraMap k K (wc a j)) ρ.r) / P.L 2 P.ν (ρ.r 2)) b) 0
  have wa : P.w Wa ρ.r = V.v := funext fun j => by
    simp only [w, Wa, Sum.elim_inl, Sum.elim_inr, H.wide_repr fun j =>
      (V.v j - P.interp (fun a => algebraMap k K (wc a j)) ρ.r) / P.L 2 P.ν (ρ.r 2)]
    rw [mul_div_cancel₀ _ (P.L_ne (ρ.hr 2)), add_sub_cancel]
  have wa0 : ∀ z, P.w0 Wa z = 0 := fun z => funext fun j => by simp [w0, wide, Wa]
  obtain ⟨Q, q0, q1, q2, s0, s1, s2⟩ := P.masks H.toRanges ρ.hr (fun i a => (V.p i).eval a + -1 * P.TT X ρ.u ρ.r Wa i a)
    (fun i => PD.add ⟨_, ck.dp i, fun _ => rfl⟩ ((TT_pd _ _ _ _ i).cmul _)) V.v0 ck.dv
    (by rw [sum_add_distrib, ck.c2, ← mul_sum]; rfl) (by rw [sum_add_distrib, ck.c2', ← mul_sum]; rfl) (by
      have : P.TT X ρ.u ρ.r Wa 2 (ρ.r 2) = P.Φ X ρ.u Wa ρ.r := congrArg (P.Φ X ρ.u Wa) (eta ρ.r)
      rw [this, ck.c3, Φ, wa, wa0]
      simp [Ψ])
  let Wb : P.Tab := Sum.elim 0 fun eb j => H.zb.repr (Q eb.1 j) eb.2
  have wb : ∀ z, P.w Wb z = 0 := fun z => funext fun j => by simp [w, wide, interp, Wb]
  have wb0 : P.w0 Wb = P.w0Q Q := by
    rw [w0_eq]; exact congrArg P.w0Q (funext fun e => H.wide_repr (Q e))
  refine ⟨Wa + Wb, fun a => by simp [Wa, Wb], fun b j hj => by simp [Wa, Wb, q0 j hj],
    fun e b j hj => by simp [Wa, Wb, q1 e j hj], by rw [w_add, wa, wb, add_zero], by rw [w0_add, wa0, wb0, q2, zero_add],
    fun i a => ?_⟩
  rw [H.TT_add _ _ _ _ _ fun z j _ => congrFun (wb z) j]
  fin_cases i <;> simp [SS, wb0, s0, s1, s2]

/-- Every accepted view is the view of an honest oracle. -/
theorem reach {X : Inst} {wt : P.Wit} (rel : P.Rel X wt) {ρ : P.Coins} {V : P.View} (acc : P.Accept X ρ V) :
    ∃ ω, H.Hon wt ω ∧ P.view X ρ ω = V := by
  obtain ⟨ck, fit⟩ := acc
  have tk : P.μ * H.t' ≤ P.kk := Nat.mul_le_mul_left _ H.t'_le
  have tk' : P.μ * P.t ≤ P.kk := Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans H.ht)
  let W1 : P.Tab := Sum.elim (Sum.elim wt 0) 0
  choose hA dA eA using fun i => H.low ρ.s fun q => (V.col q).1 (some i) - (P.pack W1 i).eval (P.x (P.pt q (ρ.s q)))
  have cA : ∀ i c (j : Fin P.k0), H.t' ≤ j → P.co (P.R.comp c (P.pack W1 i + hA i)) j = P.co (P.R.comp c (P.pack W1 i)) j :=
    fun i c j hj => by
      rw [map_add, co_add, Pi.add_apply, co_low (P.R.comp_deg c _ _ (PolyMultLevels.deg_lt_mono (dA i) H.ht')) hj, add_zero]
  let φA : P.Tup := fun i => i.elim 0 fun i => P.pack W1 i + hA i
  have wA : ∀ a (j : Fin P.k0), H.t' ≤ j → P.wit φA a j = wt a j := fun a j hj => by
    cases e : P.loc (.inl (.inl a)) with
    | none => simp [wit, tab, e, rel.1 a e]
    | some ic => simp only [wit, tab, e, Option.elim, φA]; rw [cA _ _ _ hj, H.pack_loc W1 e]; rfl
  obtain ⟨W, w1, w2, w3, w4, w5, w6⟩ := H.table ck (P.wit φA)
  choose aW dW eW using fun i => H.phase0 ρ.s fun q => (V.col q).1 (some i) - (P.pack W i).eval (P.x (P.pt q (ρ.s q)))
  let φ1 : P.Tup := fun i => i.elim 0 fun i =>
    if H.wd i then P.pack W i + (aW i).comp (P.R.io Polynomial.X) else P.pack W1 i + hA i
  have d1 : ∀ i, (φ1 i).degree < P.kk := by
    rintro (_ | i)
    · simp [φ1]; exact WithBot.bot_lt_coe _
    · simp only [φ1, Option.elim]
      split_ifs
      exacts [PolyMultLevels.deg_add_lt (H.pack_deg _ _) (PolyMultLevels.deg_lt_mono (comp_deg_lt (dW i)) tk'),
        PolyMultLevels.deg_add_lt (H.pack_deg _ _) (PolyMultLevels.deg_lt_mono (dA i) (H.ht'.trans tk))]
  have o1 : ∀ i q, (φ1 (some i)).eval (P.x (P.pt q (ρ.s q))) = (V.col q).1 (some i) := fun i q => by
    simp only [φ1, Option.elim]
    split_ifs <;> simp only [eval_add, eA, eW, add_sub_cancel]
  have t1 : P.tab φ1 = W := funext fun row => by
    by_cases hc : ∃ a, row = .inl (.inl a)
    · obtain ⟨a, rfl⟩ := hc
      rw [w1]
      cases e : P.loc (.inl (.inl a)) with
      | none => simp [wit, tab, e]
      | some ic => simp only [wit, tab, e, Option.elim, φA, φ1, if_neg (H.loc_cell a ic e)]
    · obtain ⟨ic, e, a, b⟩ := H.loc_wide row (not_exists.1 hc)
      simp only [tab, e, Option.elim, φ1, if_pos a]
      rw [map_add, H.comp_ph b, add_zero, H.pack_loc W e]
  obtain ⟨h, M, dh, dM, ch, oh, ez⟩ := H.tail ρ (PolyMultLevels.deg_sub_lt ck.dz (P.zz_deg ρ.hθ ρ.r ρ.ξ d1)) (by
    rw [map_sub, map_sub, ck.c4, P.read ρ.hθ _ _ d1, t1, w4, w5, sub_self])
  let δ : P.Tup := fun i => i.elim M fun i => if i = H.i' then h else 0
  have tδ : P.tab (φ1 + δ) = W := by
    rw [tab_add, t1, add_eq_left]
    funext row
    cases e : P.loc row with
    | none => simp [tab, e]
    | some ic =>
      simp only [tab, e, Option.elim, δ]
      split_ifs with z
      · obtain ⟨i, c⟩ := ic
        obtain rfl : i = H.i' := z
        rw [H.only row c e, ch, co_zero]; rfl
      · rw [map_zero, co_zero]; rfl
  have dφ : ∀ i, ((φ1 + δ) i).degree < P.kk := fun i => PolyMultLevels.deg_add_lt (d1 i) (by
    cases i with
    | none => exact dM
    | some i =>
      simp only [δ, Option.elim]
      split_ifs
      exacts [dh, by simp; exact WithBot.bot_lt_coe _])
  have zφ : P.zz ρ.r ρ.θ ρ.ξ (φ1 + δ) = V.z := by
    rw [zz_add, ← eq_sub_iff_add_eq', ez]
    simp [zz, Fintype.sum_option, δ]
  have oφ : ∀ i q, ((φ1 + δ) (some i)).eval (P.x (P.pt q (ρ.s q))) = (V.col q).1 (some i) := fun i q => by
    rw [Pi.add_apply, eval_add, o1, add_eq_left]
    simp only [δ, Option.elim]
    split_ifs
    exacts [oh q, eval_zero]
  generalize hφ : φ1 + δ = φ at tδ dφ zφ oφ
  let g1 := V.g - ∑ i, Polynomial.C (ρ.α i) * (φ i).map (algebraMap B F)
  have dg1 : g1.degree < P.kk := PolyMultLevels.deg_sub_lt ck.dg
    (PolyMultLevels.deg_sum_lt _ fun s _ => PolyMultLevels.deg_mul_lt (d := 0) (by simp) (degree_map_le.trans_lt (dφ s)) le_rfl)
  let U : P.S → B[X] := fun s => TraceReader.cf (H.kb.coord s) g1
  have gφ : P.gg ρ.α (φ, U) = V.g := by
    rw [gg, ← eq_sub_iff_add_eq]
    ext n
    change _ = g1.coeff n
    conv_rhs => rw [← H.kb.sum_repr (g1.coeff n)]
    simp [finset_sum_coeff, U, TraceReader.cf_coeff, H.hκ, Algebra.smul_def, mul_comm]
  refine ⟨(φ, U), ⟨dφ, fun s => ?_, fun a j hj => by rw [tδ, w1, wA a j hj], fun i c n j hj => ?_,
    tδ ▸ w2, tδ ▸ w3, ?_⟩, View.ext gφ (funext fun i => ?_) (by rw [view, tδ]; exact w4) (by rw [view, tδ]; exact w5) zφ
    (funext fun q => ?_)⟩
  · exact (degree_lt_iff_coeff_zero _ _).2 fun m hm => by
      rw [TraceReader.cf_coeff, (degree_lt_iff_coeff_zero _ _).1 dg1 m hm, map_zero]
  · have wi : H.wd H.i' := by
      obtain ⟨ic, e, n, -⟩ := H.loc_wide (.inl (.inr H.b0)) (by simp)
      rw [H.loc0] at e; cases e; exact n
    have ne : i ≠ H.i' := hj.elim (fun a e => a.1 (e ▸ wi)) (·.2.1)
    simp only [← hφ, Pi.add_apply, φ1, δ, Option.elim, if_neg ne, add_zero]
    rcases hj with ⟨a, b⟩ | ⟨a, -, b⟩
    · rw [if_neg a, cA _ _ _ b, pack_free _ n]; rfl
    · rw [if_pos a, map_add, H.comp_ph b, add_zero, pack_free _ n]; rfl
  · have e1 : ∑ a ∈ P.D 0, P.T0 X ρ.u W a = ∑ ι, P.lam ρ.u ι * P.lhs X (fun a => W (.inl (.inl a))) ι :=
      ((sum_congr rfl fun a _ => (w6 0 a).symm).trans ck.c1).trans (sum_congr rfl fun ι _ => by
        rw [← rel.2 ι, H.lhs_eq (wt := fun a => W (.inl (.inl a))) fun a j hj => (congrFun (w1 a) j).trans (wA a j hj)])
    rw [P.total] at e1
    rw [tδ]; exact add_eq_left.1 e1
  · simp only [view, tδ]
    exact poly_of ((ck.dp i).trans_lt (H.dq i)) (w6 i)
  · have e1 : (P.colAt (φ, U) (P.pt q (ρ.s q))).1 = (V.col q).1 := funext fun i => by
      cases i with
      | some i => exact oφ i q
      | none =>
        have a := fitZ ρ.r ρ.θ ρ.ξ (φ, U) (P.pt q (ρ.s q))
        have b := (fit q).2
        rw [FitZ, Fintype.sum_option] at a b
        rw [zφ, b, sum_congr rfl fun i _ => congrArg _ (oφ i q).symm] at a
        exact (mul_left_cancel₀ (H.m_ne ρ _) (add_right_cancel a)).symm
    refine Prod.ext e1 ?_
    have a := fitG ρ.α (φ, U) (P.pt q (ρ.s q))
    rw [FitG, gφ, (fit q).1, e1] at a
    refine H.kb.equivFun.symm.injective ?_
    simpa only [view, Module.Basis.equivFun_symm_apply, Algebra.smul_def, mul_comm, H.hκ] using (add_right_cancel a).symm
end Hid
end Par
end FlatLedger.PaymentProof
