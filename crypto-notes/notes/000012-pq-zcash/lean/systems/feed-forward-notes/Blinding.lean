import Mathlib
import RejectBitAdversary
open Finset Polynomial
namespace SessionBlindness
variable {L σ Pg G0 Ge : Type*} [Field L] [DecidableEq L] [AddCommGroup Pg] [AddCommGroup G0] [AddCommGroup Ge] {T n : ℕ}

/-- Zone lemma: T low coefficients correspond bijectively to the values at any T distinct points. -/
theorem zone [Finite L] (xs : Fin T → L) (hx : xs.Injective) (hi : L[X]) :
    Function.Bijective fun (ζ : Fin T → L) q => (ofFn T ζ + hi).eval (xs q) := by
  rw [← Finite.injective_iff_bijective]
  intro a b h
  apply injective_ofFn T
  refine eq_of_degrees_lt_of_eval_index_eq (univ : Finset (Fin T)) hx.injOn (by simpa using ofFn_degree_lt a)
    (by simpa using ofFn_degree_lt b) fun q _ => ?_
  simpa [eval_add] using congrFun h q

/-- wires: zone, masks, constrained wires -/
abbrev V (L σ : Type*) (T n : ℕ) := (Fin T → L) × (Fin n → L) × (σ → L)
/-- client randomness: zone, masks, pads, g, g0 -/
abbrev Rnd (L σ Pg G0 : Type*) (T n : ℕ) := (Fin T → L) × (Fin n → L) × Pg × V L σ T n × G0

noncomputable def line (f g : σ → L) (Cn : MvPolynomial σ L) : L[X] :=
  MvPolynomial.aeval (fun i => (C (f i) + X * C (g i) : L[X])) Cn

omit [DecidableEq L] in
theorem line_eval (f g : σ → L) (Cn : MvPolynomial σ L) (a : L) :
    (line f g Cn).eval a = MvPolynomial.eval (f + a • g) Cn := by
  unfold line
  induction Cn using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, eval_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, eval_mul, hp, map_mul]; simp [mul_comm (g i) a]

/-- All public coins of one session, fixed. D = n+1. The batched constraint may depend on the padded messages. -/
structure Coins (L σ Pg G0 Ge : Type*) [Field L] [DecidableEq L] [AddCommGroup G0] [AddCommGroup Ge] (T n : ℕ) where
  (hi : ((Fin n → L) × (σ → L)) →ₗ[L] L[X])
  (al : L) (hal : al ≠ 0) (xs : Fin T → L) (hx : xs.Injective)
  (Cn : Pg → MvPolynomial σ L) (hC : ∀ e, (Cn e).totalDegree ≤ n + 1)
  (pin : V L σ T n → V L σ T n → G0) (ev : Fin T → G0 →+ Ge) (comb : Fin T → L → L → Ge)
  (loc : ∀ q f g, ev q (pin f g) = comb q ((ofFn T f.1 + hi f.2).eval (xs q)) ((ofFn T g.1 + hi g.2).eval (xs q)))

/-- A witness: wires as a function of the pads, and the secret values s sent as pad + s. -/
structure Wit (c : Coins L σ Pg G0 Ge T n) where
  (wit : Pg → σ → L) (s : Pg) (sat : ∀ p, MvPolynomial.eval (wit p) (c.Cn (p + s)) = 0)

variable {c : Coins L σ Pg G0 Ge T n}
noncomputable def Coins.col (c : Coins L σ Pg G0 Ge T n) (f : V L σ T n) (q : Fin T) : L :=
  (ofFn T f.1 + c.hi f.2).eval (c.xs q)
def Wit.f (w : Wit c) (r : Rnd L σ Pg G0 T n) : V L σ T n := (r.1, r.2.1, w.wit r.2.2.1)
/-- P(X) = C(f+Xg)/X + sum_j X^j (m_j + X g_mj) -/
noncomputable def Wit.P (w : Wit c) (r : Rnd L σ Pg G0 T n) : L[X] :=
  divX (line (w.wit r.2.2.1) r.2.2.2.1.2.2 (c.Cn (r.2.2.1 + w.s))) + (ofFn n r.2.1 + X * ofFn n r.2.2.2.1.2.1)
/-- (padded messages, z, P, u, columns of f, g, g0) -/
noncomputable def Wit.view (w : Wit c) (r : Rnd L σ Pg G0 T n) : Pg × G0 × L[X] × V L σ T n × (Fin T → L × L × Ge) :=
  (r.2.2.1 + w.s, r.2.2.2.2 + c.pin (w.f r) r.2.2.2.1, w.P r, w.f r + c.al • r.2.2.2.1,
    fun q => (c.col (w.f r) q, c.col r.2.2.2.1 q, c.ev q r.2.2.2.2))
/-- The free part of the view: f columns, P/(X-al), padded messages, u, z. -/
noncomputable def Wit.free (w : Wit c) (r : Rnd L σ Pg G0 T n) : Rnd L σ Pg G0 T n :=
  (c.col (w.f r), fun j => (w.P r /ₘ (X - C c.al)).coeff j, r.2.2.1 + w.s, w.f r + c.al • r.2.2.2.1,
    r.2.2.2.2 + c.pin (w.f r) r.2.2.2.1)

theorem P_deg (w : Wit c) (r) : (w.P r).natDegree ≤ n := by
  have h1 := MvPolynomial.aeval_natDegree_le (c.Cn (r.2.2.1 + w.s)) (c.hC _)
    (fun i => (C (w.wit r.2.2.1 i) + X * C (r.2.2.2.1.2.2 i) : L[X])) (n := 1) (fun i => by compute_degree)
  refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_add_le _ _).trans (max_le ?_ ?_)))
  · rw [natDegree_divX_eq_natDegree_tsub_one]; unfold line; omega
  · exact natDegree_le_of_degree_le (ofFn_degree_lt _).le
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    rw [coeff_X_mul]
    exact ofFn_coeff_eq_zero_of_ge _ (by omega)

/-- Completeness of the check: C(u) = al (P(al) - sum al^j u_mj). -/
theorem P_check (w : Wit c) (r) : MvPolynomial.eval (w.f r + c.al • r.2.2.2.1).2.2 (c.Cn (r.2.2.1 + w.s))
    = c.al * ((w.P r).eval c.al - (ofFn n (w.f r + c.al • r.2.2.2.1).2.1).eval c.al) := by
  have h := congrArg (eval c.al) (divX_mul_X_add (line (w.wit r.2.2.1) r.2.2.2.1.2.2 (c.Cn (r.2.2.1 + w.s))))
  rw [coeff_zero_eq_eval_zero, line_eval, line_eval, zero_smul, add_zero, w.sat] at h
  simp only [Wit.P, Wit.f, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, map_add, map_smul, ← h]
  simp; ring

omit [AddCommGroup Pg] in
theorem col_lin (f g : V L σ T n) (q) : c.col (f + c.al • g) q = c.col f q + c.al * c.col g q := by
  simp [Coins.col]; ring

/-- The free part is uniform, whatever the witness. -/
theorem free_bij [Finite L] [Finite σ] [Finite Pg] [Finite G0] (w : Wit c) : w.free.Bijective := by
  rw [← Finite.injective_iff_bijective]
  rintro ⟨z, m, p, ⟨gz, gm, gw⟩, g0⟩ ⟨z', m', p', ⟨gz', gm', gw'⟩, g0'⟩ h
  simp only [Wit.free, Wit.f, Wit.P, Prod.mk.injEq, Prod.smul_mk, Prod.mk_add_mk, add_left_inj] at h
  obtain ⟨h1, h2, rfl, ⟨h3, h4, h5⟩, h6⟩ := h
  obtain rfl : gw = gw' := smul_right_injective _ c.hal (add_left_cancel h5)
  have e : ∀ (B : L[X]) (a b : Fin n → L), (B + (ofFn n a + X * ofFn n b)) /ₘ (X - C c.al)
      = (B + ofFn n (a + c.al • b)) /ₘ (X - C c.al) + ofFn n b := by
    intro B a b
    have : B + (ofFn n a + X * ofFn n b) = (B + ofFn n (a + c.al • b)) + (X - C c.al) * ofFn n b := by
      rw [map_add, map_smul, smul_eq_C_mul]; ring
    rw [this, add_divByMonic, mul_divByMonic_cancel_left _ (monic_X_sub_C _)]
  obtain rfl : gm = gm' := by
    funext j
    have := congrFun h2 j
    rw [e, e, h4, coeff_add, coeff_add, ofFn_coeff_eq_val_of_lt _ j.2, ofFn_coeff_eq_val_of_lt _ j.2] at this
    exact add_left_cancel this
  obtain rfl : m = m' := add_right_cancel h4
  obtain rfl : z = z' := (zone c.xs c.hx (c.hi (m, w.wit p))).1 h1
  obtain rfl : gz = gz' := smul_right_injective _ c.hal (add_left_cancel h3)
  rw [add_right_cancel h6]

omit [DecidableEq L] in
/-- A polynomial of degree < D = n+1 is fixed by its value at a and the n coefficients of its quotient by X-a. -/
theorem eq_of_quot (a : L) (p p' : L[X]) (hp : p.natDegree ≤ n) (hp' : p'.natDegree ≤ n) (b : p.eval a = p'.eval a)
    (h : ∀ j : Fin n, (p /ₘ (X - C a)).coeff j = (p' /ₘ (X - C a)).coeff j) : p = p' := by
  have z : ∀ p : L[X], p.natDegree ≤ n → ∀ j, n ≤ j → (p /ₘ (X - C a)).coeff j = 0 := by
    intro p hp j hj
    by_cases p0 : p = 0
    · simp [p0]
    apply coeff_eq_zero_of_degree_lt
    refine (degree_divByMonic_lt p _ p0 (by simp)).trans_le (degree_le_of_natDegree_le (hp.trans hj))
  have q : p /ₘ (X - C a) = p' /ₘ (X - C a) := by
    ext j
    by_cases hj : j < n
    · exact h ⟨j, hj⟩
    · rw [z _ hp j (by omega), z _ hp' j (by omega)]
  have e := modByMonic_add_div p (X - C a)
  rw [q, modByMonic_X_sub_C_eq_C_eval, b, ← modByMonic_X_sub_C_eq_C_eval, modByMonic_add_div] at e
  exact e.symm

/-- The whole view is a witness-independent function of the free part. -/
theorem view_of_free (w w' : Wit c) (r r') (h : w.free r = w'.free r') : w.view r = w'.view r' := by
  simp only [Wit.free, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hg : ∀ q, c.col r.2.2.2.1 q = c.col r'.2.2.2.1 q := fun q => by
    have := col_lin (c := c) (w.f r) r.2.2.2.1 q
    rw [h4, col_lin, h1] at this
    exact (mul_left_cancel₀ c.hal (add_left_cancel this)).symm
  have hP : w.P r = w'.P r' := by
    have a := P_check w r
    rw [h4, h3, P_check w' r'] at a
    have b := sub_left_injective (mul_left_cancel₀ c.hal a)
    exact eq_of_quot c.al _ _ (P_deg _ _) (P_deg _ _) b.symm (congrFun h2)
  simp only [Wit.view, Prod.mk.injEq]
  refine ⟨h3, h5, hP, h4, funext fun q => ?_⟩
  have := congrArg (c.ev q) h5
  rw [map_add, map_add, c.loc, c.loc] at this
  change _ + c.comb q (c.col _ q) (c.col _ q) = _ + c.comb q (c.col _ q) (c.col _ q) at this
  rw [h1, hg] at this ⊢
  rw [add_right_cancel this]

variable [Fintype L] [Fintype σ] [Fintype Pg] [Fintype G0] [DecidableEq σ]
open Classical in
/-- Blindness, fixed coins: any event of the view has the same count for any two satisfying witnesses. -/
theorem blind_fixed (w w' : Wit c) (Ev : _ → Prop) :
    (univ.filter fun r => Ev (w.view r)).card = (univ.filter fun r => Ev (w'.view r)).card := by
  let e := (Equiv.ofBijective _ (free_bij w)).trans (Equiv.ofBijective _ (free_bij w')).symm
  refine card_equiv e fun r => ?_
  have : w.free r = w'.free (e r) := (Equiv.ofBijective_apply_symm_apply _ (free_bij w') _).symm
  simp [view_of_free w w' r _ this]

open Classical SketchChecks in
/-- Adaptive coins: causal clients h, h' whose messages on each coin list are read off the fixed-coin view. -/
theorem blind_adaptive {A M : Type*} (co : List A → Coins L σ Pg G0 Ge T n) (w w' : ∀ as, Wit (co as))
    (enc : List A → _ → List M) (h h' : Rnd L σ Pg G0 T n → List A → M) (k : ℕ)
    (hh : ∀ r as, as.length = k → msgs (h r) as = enc as ((w as).view r))
    (hh' : ∀ r as, as.length = k → msgs (h' r) as = enc as ((w' as).view r)) (adv : List M → A) (ms : List M) :
    (univ.filter fun r => SketchChecks.view adv (h r) k = ms).card = (univ.filter fun r => SketchChecks.view adv (h' r) k = ms).card := by
  have := adaptive_view_eq (fun _ => 1) (fun _ => 1) h h' k (fun as ms ha => by
    have := blind_fixed (w as) (w' as) (fun v => enc as v = ms)
    simp only [hh _ _ ha, hh' _ _ ha, sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj]
    convert this) adv ms
  simpa using this

section Multipliers
variable {K E : Type*} [Field K] [DecidableEq K] [Algebra K L] [Fintype E]

omit [Fintype L] [DecidableEq L] in
theorem eval_coeffs {k : ℕ} (π : L →ₗ[K] K) (p : L[X]) (hp : p.degree < k) (x : K) :
    (ofFn k fun i => π (p.coeff i)).eval x = π (p.eval (algebraMap K L x)) := by
  by_cases h : p = 0
  · simp [h, show (fun _ : Fin k => (0 : K)) = 0 from rfl]
  rw [eval_eq_sum_range' ((natDegree_lt_iff_degree_lt h).mpr hp), ofFn_eq_sum_monomial, eval_finsetSum, map_sum,
    ← Fin.sum_univ_eq_sum_range fun i => π (p.coeff i * algebraMap K L x ^ i)]
  exact sum_congr rfl fun i _ => by rw [eval_monomial, ← map_pow, mul_comm (p.coeff i), ← Algebra.smul_def, map_smul,
    smul_eq_mul, mul_comm]

/-- The test of degrees of Section F.1 is an instance: f and f' have degree below k, their coordinates over K are
taken by the maps π, the multipliers c have degree at most s, and f₀ has k + s coefficients in K. -/
noncomputable def multipliers (k s : ℕ) (hk : T ≤ k) (hi : ((Fin n → L) × (σ → L)) →ₗ[L] L[X])
    (hd : ∀ w, (hi w).degree < k) (al : L) (hal : al ≠ 0) (xs : Fin T → K) (hx : xs.Injective)
    (Cn : Pg → MvPolynomial σ L) (hC : ∀ e, (Cn e).totalDegree ≤ n + 1) (π : E → L →ₗ[K] K) (c c' : E → K[X])
    (hc : ∀ l, (c l).degree ≤ s) (hc' : ∀ l, (c' l).degree ≤ s) : Coins L σ Pg (Fin (k + s) → K) K T n where
  hi := hi; al := al; hal := hal; Cn := Cn; hC := hC
  xs q := algebraMap K L (xs q)
  hx := (algebraMap K L).injective.comp hx
  pin f g j := (∑ l, (c l * ofFn k (fun i => π l ((ofFn T f.1 + hi f.2).coeff i)) +
    c' l * ofFn k fun i => π l ((ofFn T g.1 + hi g.2).coeff i))).coeff j
  ev q := AddMonoidHom.mk' (fun z => (ofFn (k + s) z).eval (xs q)) (fun a b => by simp)
  comb q a b := ∑ l, ((c l).eval (xs q) * π l a + (c' l).eval (xs q) * π l b)
  loc q f g := by
    have d : ∀ v : V L σ T n, (ofFn T v.1 + hi v.2).degree < k := fun v => (degree_add_le _ _).trans_lt
      (max_lt ((ofFn_degree_lt v.1).trans_le (by exact_mod_cast hk)) (hd _))
    have m : ∀ (a : K[X]) (v : Fin k → K), a.degree ≤ s → (a * ofFn k v).degree < (k + s : ℕ) := fun a v ha => by
      rw [degree_mul, add_comm k, Nat.cast_add]
      exact (add_le_add_left ha _).trans_lt (WithBot.add_lt_add_left (WithBot.natCast_ne_bot s) (ofFn_degree_lt v))
    refine (eval_coeffs LinearMap.id _ ((degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr
      fun l _ => (degree_add_le _ _).trans_lt (max_lt (m _ _ (hc l)) (m _ _ (hc' l))))) (xs q)).trans ?_
    simp only [Algebra.algebraMap_self, RingHom.id_apply, LinearMap.id_apply, eval_finsetSum, eval_add, eval_mul,
      eval_coeffs _ _ (d _)]
end Multipliers

omit [Fintype L] [Fintype Pg] [Fintype G0] in
/-- Two different witnesses for one set of challenges: a wire that must be a bit is 0 in one and 1 in the other. -/
theorem two_witnesses (c : Coins L Unit Pg G0 Ge T n)
    (h : ∀ e, c.Cn e = MvPolynomial.X () * (MvPolynomial.X () - 1)) : ∃ w w' : Wit c, ∀ p, w.wit p ≠ w'.wit p :=
  ⟨⟨fun _ _ => 0, 0, fun p => by simp [h]⟩, ⟨fun _ _ => 1, 0, fun p => by simp [h]⟩,
    fun _ e => zero_ne_one (congrFun e ())⟩
end SessionBlindness
#print axioms SessionBlindness.zone
#print axioms SessionBlindness.P_deg
#print axioms SessionBlindness.P_check
#print axioms SessionBlindness.free_bij
#print axioms SessionBlindness.view_of_free
#print axioms SessionBlindness.blind_fixed
#print axioms SessionBlindness.blind_adaptive
#print axioms SessionBlindness.multipliers
