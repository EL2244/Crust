import Vrf.Lattice.Proof.Walk.Plan
import Vrf.Lattice.Proof.Draw.Main
import Vrf.Math.Edges.Main
import Vrf.Math.Ring
/-! # States as a space with a weight, and the moves of a short key -/
noncomputable section
namespace Vrf.Lattice.Walk
open Classical Common Vrf.Core Vrf.Streams Streams Finset Common.Gauss
variable {P : Params}

theorem vinner_comm {n : ℕ} (a b : Vec n) : a.inner b = b.inner a := by simp only [Vec.inner, mul_comm]
theorem vinner_add {n : ℕ} (a a' b : Vec n) : (a + a').inner b = a.inner b + a'.inner b := by
  simp only [Vec.inner, Pi.add_apply, Digest.Poly.add_apply, add_mul, sum_add_distrib]
theorem vinner_nonneg {n : ℕ} (a : Vec n) : 0 ≤ a.inner a := sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _
theorem inner_comm (y y' : State P) : inner y y' = inner y' y := by
  simp only [Lattice.inner, vinner_comm y.2.1, vinner_comm (y.2.2.1 _), vinner_comm (y.2.2.2 _), mul_comm (y.1 _)]
theorem inner_add (x y z : State P) : inner (x + y) z = inner x z + inner y z := by
  simp only [Lattice.inner, Prod.fst_add, Prod.snd_add, Pi.add_apply, vinner_add, add_mul, sum_add_distrib]; ring

/-- Multiplying by X keeps the sum of squares. -/
theorem sq_X (a : R) : ∑ k, (X * a) k * (X * a) k = ∑ k, a k * a k := by
  have e : ∀ k, (X * a) k = Digest.Poly.sign k 1 * a (k - 1) := fun k => by
    have := Math.Ring.mul_X_pow_apply a (1 : Fin 256) k
    rwa [show ((1 : Fin 256) : ℕ) = 1 from rfl, pow_one, mul_comm] at this
  rw [← Equiv.sum_comp (Equiv.subRight (1 : Fin 256)) fun k => a k * a k]
  refine sum_congr rfl fun k _ => ?_
  rw [e, Digest.Poly.sign]; split_ifs <;> simp
theorem sq_X_pow (a : R) : ∀ j : ℕ, ∑ k, (X ^ j * a) k * (X ^ j * a) k = ∑ k, a k * a k
  | 0 => by rw [pow_zero, one_mul]
  | j + 1 => by rw [pow_succ', mul_assoc, sq_X, sq_X_pow a j]
theorem vinner_X {n : ℕ} (j : ℕ) (a : Vec n) : Vec.inner (fun i => X ^ j * a i) (fun i => X ^ j * a i) = a.inner a :=
  sum_congr rfl fun i _ => sq_X_pow (a i) j
theorem inner_move (S : Secrets P) (j : Fin P.T) : inner (move S j) (move S j) = S.norm := by
  simp only [Lattice.inner, move, vinner_X, Secrets.norm, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  congr 3
  rw [Fintype.sum_eq_single j fun i h => by simp [h]]; simp
theorem Λ_pos (M : Masked) : 0 < M.Λ := by rw [Masked.Λ]; positivity
theorem le_norm (S : Secrets P) : (P.κ + S.s0.inner S.s0) * (P.L1.Λ * P.L2.Λ) ≤ S.norm := by
  have a := sum_nonneg (s := univ) fun d _ => vinner_nonneg (S.e1 d)
  have b := sum_nonneg (s := univ) fun d _ => vinner_nonneg (S.e2 d)
  have := vinner_nonneg S.s1
  have := vinner_nonneg S.s2
  have : 0 ≤ (P.L2.Λ : ℤ) * (∑ d, (S.e1 d).inner (S.e1 d) + S.s1.inner S.s1) := by positivity
  have : 0 ≤ (P.L1.Λ : ℤ) * (∑ d, (S.e2 d).inner (S.e2 d) + S.s2.inner S.s2) := by positivity
  rw [Secrets.norm]; linarith
theorem norm_pos (h : Fits P) (S : Secrets P) : 0 < S.norm := by
  have := h.κ
  have := Λ_pos P.L1
  have := Λ_pos P.L2
  have := vinner_nonneg S.s0
  exact lt_of_lt_of_le (by positivity) (le_norm S)

/-! ## The weight -/
theorem wide_pos (h : Fits P) : 0 < √((P.var : ℝ) / P.κ) := by
  have := h.κ
  have := h.var
  positivity
theorem class_share (h : Fits P) (r : ℤ) : (wide P).toOuterMeasure {a | a ≡ r [ZMOD 2]} =
    .ofReal (theta (√(P.var / P.κ) / 2) (-r / 2) / theta √(P.var / P.κ) 0) := by
  have := tsum_gauss_class (wide_pos h).ne' 0 (m := 2) two_ne_zero r
  rw [← TableGauss.mean_class _ two_ne_zero, zero_sub] at this
  rw [← mean_ind]
  exact (mean_congr _ fun a _ => by rw [ind]; congr).trans this
theorem even_eq : {a : ℤ | Even a} = {a | a ≡ 0 [ZMOD 2]} := by
  ext a; simp [Int.modEq_zero_iff_dvd, even_iff_two_dvd]
theorem odd_eq : {a : ℤ | Even a}ᶜ = {a | a ≡ 1 [ZMOD 2]} := by
  ext a; simp [Int.ModEq, Int.odd_iff]
theorem half_le (h : Fits P) : 1 / 2 ≤ evenShare P := by
  have : (wide P).toOuterMeasure {a | Even a}ᶜ ≤ (wide P).toOuterMeasure {a | Even a} := by
    rw [odd_eq, even_eq, class_share h, class_share h]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (theta_pos (wide_pos h) 0).le)
    simpa using theta_le_zero (half_pos (wide_pos h)) _
  have := ENNReal.toReal_mono (event_ne_top _ _) this
  rw [toReal_event_compl] at this
  rw [evenShare, mass]; linarith
theorem share_le : evenShare P ≤ 1 := by
  simpa [evenShare, mass] using ENNReal.toReal_mono ENNReal.one_ne_top (event_le_one (wide P) {a | Even a})
theorem share_eq : (wide P).toOuterMeasure {a | Even a} = .ofReal (evenShare P) :=
  (ENNReal.ofReal_toReal (event_ne_top _ _)).symm

variable (P) in
/-- The law of all but c. -/
def others := both (vecLaw (gauss √P.var) P.n0) (both (blocksLaw (gauss √(P.var * P.L1.Λ)) (P.L1.ℓ + 1) P.n1)
  (blocksLaw (gauss √(P.var * P.L2.Λ)) (P.L2.ℓ + 1) P.n2))
variable (P) in
/-- A state whose c has coefficients of law p. -/
def withLaw (p : PMF ℤ) : PMF (State P) :=
  Draw.parts P p (gauss √P.var) (gauss √(P.var * P.L1.Λ)) (gauss √(P.var * P.L2.Λ))
theorem withLaw_apply (p : PMF ℤ) (y : State P) : withLaw P p y = (∏ j, p (y.1 j)) * others P y.2 := by
  rw [← each_eq]; exact TableGauss.pair_apply _ _ y
theorem weight_split (h : Fits P) (y : State P) :
    weight P y = (∏ j, rho √(P.var / P.κ) (y.1 j)) * weight P (0, y.2) := by
  have : (0 : ℝ) < P.κ := by exact_mod_cast h.κ
  have : (0 : ℝ) < P.var := by exact_mod_cast h.var
  have : (0 : ℝ) < P.L1.Λ := by exact_mod_cast Λ_pos P.L1
  have : (0 : ℝ) < P.L2.Λ := by exact_mod_cast Λ_pos P.L2
  simp only [weight, rho, ← Real.exp_sum, ← Real.exp_add, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ P.var / P.κ), ← sum_div,
    sum_neg_distrib, Lattice.inner, Params.S, ← sq]
  congr 1
  push_cast
  simp only [Pi.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
  field_simp
  ring
theorem weight_pos (y : State P) : 0 < weight P y := Real.exp_pos _

theorem full_apply (h : Fits P) : ∃ K : ℝ, 0 < K ∧
    (∀ y, Draw.exact P y = if ∀ j, Even (y.1 j) then .ofReal (weight P y / K) else 0) ∧
    ∀ y, withLaw P (wide P) y = .ofReal (weight P y * evenShare P ^ P.T / K) := by
  obtain ⟨K, K0, hK⟩ := Draw.Main.byWeight P h.var h.κ
  refine ⟨K, K0, hK, fun y => ?_⟩
  have e0 : 0 < evenShare P := by linarith [half_le h]
  have t := theta_pos (wide_pos h) 0
  have a := (withLaw_apply (given (wide P) Even) (0, y.2)).symm.trans (hK (0, y.2))
  have g : given (wide P) Even 0 = .ofReal (1 / (theta √(P.var / P.κ) 0 * evenShare P)) := by
    rw [given_apply (by rw [share_eq]; simpa using e0), share_eq, if_pos Even.zero, wide, gauss_apply (wide_pos h).ne',
      ← ENNReal.ofReal_inv_of_pos e0, ← ENNReal.ofReal_mul (div_pos (rho_pos _ _) t).le]
    congr 1; simp [rho]; field_simp
  rw [if_pos (by simp)] at a
  simp only [Pi.zero_apply, g, prod_const, card_univ, Fintype.card_fin] at a
  have o : others P y.2 = .ofReal ((theta √(P.var / P.κ) 0 * evenShare P) ^ P.T) * .ofReal (weight P (0, y.2) / K) := by
    rw [weight, ← a, ← mul_assoc, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
      mul_one_div_cancel (by positivity)]; simp
  have w := weight_pos (P := P) (0, y.2)
  rw [withLaw_apply, o, weight_split h y]
  simp only [wide, gauss_apply (wide_pos h).ne', sub_zero]
  rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => (div_pos (rho_pos _ _) t).le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (prod_nonneg fun j _ => (div_pos (rho_pos _ _) t).le), prod_div_distrib, prod_const, card_univ,
    Fintype.card_fin, mul_pow]
  congr 1; field_simp

/-- The states, as a space for the walk. -/
def space (h : Fits P) : Math.Edges.Space (State P) P.T where
  S := P.S
  ip x y := inner x y
  c j := ⟨⟨fun y => y.1 j, rfl⟩, fun _ _ => rfl⟩
  pos := by
    have := h.var
    have := Λ_pos P.L1
    have := Λ_pos P.L2
    rw [Params.S]; positivity
  add x y z := by rw [inner_add]; push_cast; rfl
  symm x y := by rw [inner_comm]
  summable := by
    obtain ⟨K, K0, -, f⟩ := full_apply h
    have e0 : 0 < evenShare P := by linarith [half_le h]
    refine ((ENNReal.summable_toReal (withLaw P (wide P)).tsum_coe_ne_top).mul_right (K / evenShare P ^ P.T)).congr fun y => ?_
    have := weight_pos y
    rw [f, ENNReal.toReal_ofReal (by positivity)]
    change _ = weight P y
    field_simp

theorem start_eq (h : Fits P) : (space h).start = Draw.exact P ∧
    ∀ y, withLaw P (wide P) y = .ofReal (weight P y * evenShare P ^ P.T / (space h).evenMass) := by
  obtain ⟨K, K0, e, f⟩ := full_apply h
  have M := (space h).evenMass_pos
  have s : (space h).start = Draw.exact P :=
    eq_of_scaled (f := fun y => if ∀ j, Even (y.1 j) then .ofReal (weight P y) else 0) (k := .ofReal (space h).evenMass⁻¹)
      (k' := .ofReal K⁻¹) (fun y => by
        rw [Math.Edges.Space.start_apply]
        change (if ∀ j, Even (y.1 j) then ENNReal.ofReal (weight P y / _) else 0) = _
        split_ifs
        · rw [← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
        · simp) fun y => by
        rw [e]
        split_ifs
        · rw [← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
        · simp
  refine ⟨s, ?_⟩
  have a := (space h).start_apply 0
  have w := weight_pos (P := P) 0
  rw [s, e, if_pos (by simp), if_pos (by simp)] at a
  change _ = ENNReal.ofReal (weight P 0 / _) at a
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity), div_eq_div_iff K0.ne' M.ne'] at a
  rwa [mul_left_cancel₀ w.ne' a]

theorem one_le_μ : 1 ≤ P.μ := le_add_of_nonneg_right (by positivity)
theorem moves (h : Fits P) {S : Secrets P} (s : S.Short P.a) : (space h).Moves (move S) S.norm P.μ where
  pos := by exact_mod_cast norm_pos h S
  norm j := congrArg Int.cast (inner_move S j)
  coord i j := Pi.single_apply j 1 i
  room I := by
    have N : (0 : ℝ) < S.norm := by exact_mod_cast norm_pos h S
    rw [Secrets.Short, Params.a] at s
    rw [Params.μ]
    split_ifs at s with e
    · simpa [e, space] using Math.Edges.room7 N s I
    · refine (Math.Edges.room8 N s I).trans ?_
      rw [one_div, ← inv_pow]
      exact add_le_add_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) h.μ) _
end Vrf.Lattice.Walk
