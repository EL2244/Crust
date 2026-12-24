import Shared.Algebra.Polynomial.Lagrange
import ShamirLeakage.ListRecovery.Interpolation
import ShamirLeakage.ListRecovery.Separant
import ShamirLeakage.ListRecovery.Triangular

/-!
# Few rational functions in a parametrized set hit many points (Lemma 17.5, steps 3 and 4)

The numerator and denominator of a rational function are, up to a scalar, the only solution of Padé's linear equations,
whose coefficients are its derivatives. So whether it passes through a given point is decided by a determinant, which
is a polynomial of low degree in the parameters. Two different functions cannot share all of their many points.
Multiplying the tests for the points that one function misses therefore gives a polynomial that tells it from all the
others whose denominator has no higher degree. These polynomials form a triangular system.
-/

namespace ShamirLeakage.ListRecovery

open Finset Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K] {d : Derivation F K K} {x : K} {a b n s : ℕ}

theorem natDegree_cross_le {g q g' q' : K[X]} (hg : g.natDegree ≤ a) (hq : q.natDegree ≤ b) (hg' : g'.natDegree ≤ a)
    (hq' : q'.natDegree ≤ b) : (g * q' - g' * q).natDegree ≤ a + b :=
  (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le_of_le hg hq') (natDegree_mul_le_of_le hg' hq))

namespace IsFraction

variable {φ φ' : K} {g q g' q' : K[X]}

/-- The Padé approximant is unique. -/
theorem pade (h : IsFraction d x a b φ g q) {Φ : K[X]} (series : (X - C x) ^ (a + b + 1) ∣ g - Φ * q)
    (series' : (X - C x) ^ (a + b + 1) ∣ g' - Φ * q') (hg' : g'.natDegree ≤ a) (hq' : q'.natDegree ≤ q.natDegree) :
    ∃ c, g' = C c * g ∧ q' = C c * q := by
  have hq : q ≠ 0 := fun zero => h.regular (by rw [zero, eval_zero])
  have cross : g * q' - g' * q = 0 := by
    refine eq_zero_of_dvd_of_natDegree_lt (p := (X - C x) ^ (a + b + 1)) ?_
      ((natDegree_cross_le h.num_le h.den_le hg' (hq'.trans h.den_le)).trans_lt (by simp))
    convert dvd_sub (series.mul_right q') (series'.mul_right q) using 1
    ring
  obtain ⟨c, rfl⟩ : q ∣ q' := h.coprime.symm.dvd_of_dvd_mul_left ⟨g', by linear_combination cross⟩
  have constant : c = C (c.coeff 0) := by
    by_cases hc : c = 0
    · simp [hc]
    · exact eq_C_of_natDegree_eq_zero (by rw [natDegree_mul hq hc] at hq'; omega)
  refine ⟨c.coeff 0, ?_⟩
  rw [← constant]
  exact ⟨mul_right_cancel₀ hq (by linear_combination -cross), mul_comm _ _⟩

/-- A function that passes through all the many points of another is the same function. -/
theorem eq_of_hits (h : IsFraction d x a b φ g q) (h' : IsFraction d x a b φ' g' q') {points : Finset (K × K)}
    (many : a + b < #(hits points g q))
    (shares : ∀ P ∈ points, g.eval P.1 = P.2 * q.eval P.1 → g'.eval P.1 = P.2 * q'.eval P.1) : φ = φ' := by
  have cross : g * q' - g' * q = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ _ (fun z hz => ?_)
      ((natDegree_cross_le h.num_le h.den_le h'.num_le h'.den_le).trans_lt many)
    obtain ⟨y, point, hit⟩ := mem_hits.1 hz
    rw [eval_sub, eval_mul, eval_mul, hit, shares _ point hit]
    ring
  have := congrArg (eval x) cross
  rw [eval_sub, eval_mul, eval_mul, h.value, h'.value, eval_zero] at this
  exact mul_right_cancel₀ (mul_ne_zero h.regular h'.regular) (by linear_combination this)

end IsFraction

/-- Padé's equations (17.9) for a function whose derivatives at `x` are `Y j / Δ`, together with the condition that it
passes through `(z, y)`. The unknowns are a numerator and a denominator. -/
noncomputable def padeSystem (x z y Δ : K) (Y : Fin n → K) : K[X] × K[X] →ₗ[K] K[X] × K where
  toFun u := (modByMonicHom ((X - C x) ^ n) (Δ • u.1 - taylorPoly x Y * u.2), u.1.eval z - y * u.2.eval z)
  map_add' u u' := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, ← map_add, smul_add, mul_add, eval_add, add_sub_add_comm]
  map_smul' c u := by
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, RingHom.id_apply, ← map_smul, smul_sub, smul_comm Δ c,
      mul_smul_comm, eval_smul]

theorem padeSystem_apply (z y Δ : K) (Y : Fin n → K) (u : K[X] × K[X]) : padeSystem x z y Δ Y u =
    (modByMonicHom ((X - C x) ^ n) (Δ • u.1 - taylorPoly x Y * u.2), u.1.eval z - y * u.2.eval z) := rfl

theorem padeSystem_eq_zero {z y Δ : K} (nonzero : Δ ≠ 0) (Y : Fin n → K) (g q : K[X]) :
    padeSystem x z y Δ (fun j => Δ * Y j) (g, q) = 0 ↔
      (X - C x) ^ n ∣ g - taylorPoly x Y * q ∧ g.eval z = y * q.eval z := by
  rw [padeSystem_apply, Prod.mk_eq_zero, taylorPoly_const_mul, mul_assoc, ← smul_eq_C_mul, ← smul_sub, map_smul,
    smul_eq_zero, or_iff_right nonzero]
  exact and_congr (modByMonic_eq_zero_iff_dvd ((monic_X_sub_C x).pow n)) sub_eq_zero

theorem hasDegreeLEIn_padeSystem {Ω σ : Type} {v : Ω → σ → K} {Δ : Ω → K} {Y : Ω → Fin n → K} (x z y : K)
    (low : HasDegreeLEIn v Δ s) (lows : ∀ j, HasDegreeLEIn v (Y · j) s) (l : K[X] × K →ₗ[K] K) (u : K[X] × K[X]) :
    HasDegreeLEIn v (fun ω => l (padeSystem x z y (Δ ω) (Y ω) u)) s := by
  obtain ⟨l', split⟩ : ∃ l' : K[X] →ₗ[K] K, ∀ f c, l (modByMonicHom ((X - C x) ^ n) f, c) = l' f + l (0, c) :=
    ⟨l ∘ₗ LinearMap.inl K K[X] K ∘ₗ modByMonicHom ((X - C x) ^ n), fun f c => by
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]⟩
  simp only [padeSystem_apply, split]
  simp only [map_sub, map_smul, smul_eq_mul]
  exact ((low.mul_const _).sub (hasDegreeLEIn_taylorPoly x (l' ∘ₗ LinearMap.mulRight K u.2) lows)).add (.const _)

/-- **Step 3.** If `φ₀` misses the point `(z, y)`, a polynomial of low degree in the parameters tells it from all the
functions that pass through the point and whose denominator has no higher degree. -/
theorem exists_point_test (char : IsUnit ((a + b + 1).factorial : K)) {𝒮 : Finset K} {σ : Type}
    {v : 𝒮 → σ → K} {Δ : 𝒮 → K} (nonzero : ∀ φ, Δ φ ≠ 0) (low : HasDegreeLEIn v Δ s)
    (lows : ∀ j < a + b + 1, HasDegreeLEIn v (fun φ => Δ φ * d^[j] φ) s)
    {g q : 𝒮 → K[X]} (fraction : ∀ φ : 𝒮, IsFraction d x a b φ (g φ) (q φ))
    {φ₀ : 𝒮} {z y : K} (misses : (g φ₀).eval z ≠ y * (q φ₀).eval z) :
    ∃ E, HasDegreeLEIn v E ((a + b + 2) * s) ∧ E φ₀ ≠ 0 ∧
      ∀ φ, (q φ).natDegree ≤ (q φ₀).natDegree → (g φ).eval z = y * (q φ).eval z → E φ = 0 := by
  have solves (φ : 𝒮) := padeSystem_eq_zero (x := x) (z := z) (y := y) (nonzero φ) fun j : Fin (a + b + 1) => d^[j] φ
  obtain ⟨E, degree, diagonal, test⟩ := exists_injectivity_test (v := v) (ω₀ := φ₀)
    (V := degreeLT K (a + 1) × degreeLT K ((q φ₀).natDegree + 1)) (W := K[X] × K)
    (fun φ => padeSystem x z y (Δ φ) (fun j : Fin (a + b + 1) => Δ φ * d^[j] φ) ∘ₗ
      (Submodule.subtype _).prodMap (Submodule.subtype _))
    (fun l u => hasDegreeLEIn_padeSystem x z y low (fun j : Fin (a + b + 1) => lows j j.2) l (u.1, u.2))
    fun u hu => by
      obtain ⟨series, through⟩ := (solves φ₀ u.1 u.2).1 hu
      obtain ⟨c, hg, hq⟩ := (fraction φ₀).pade ((fraction φ₀).pow_dvd char) series
        (mem_degreeLT_succ.1 u.1.2) (mem_degreeLT_succ.1 u.2.2)
      rw [hg, hq, eval_C_mul, eval_C_mul, mul_left_comm, mul_eq_mul_left_iff, or_iff_right misses] at through
      rw [through, C_0, zero_mul] at hg hq
      exact Prod.ext (Subtype.ext hg) (Subtype.ext hq)
  refine ⟨E, degree.mono (Nat.mul_le_mul_right s ?_), diagonal, fun φ lower hit => ?_⟩
  · rw [Module.finrank_prod, finrank_degreeLT, finrank_degreeLT]
    linarith [(fraction φ₀).den_le]
  · by_contra ne
    have zero : q φ = 0 := congrArg (·.2.val) <|
      test φ ne (⟨g φ, mem_degreeLT_succ.2 (fraction φ).num_le⟩, ⟨q φ, mem_degreeLT_succ.2 lower⟩)
        ((solves φ (g φ) (q φ)).2 ⟨(fraction φ).pow_dvd char, hit⟩)
    exact (fraction φ).regular (by rw [zero, eval_zero])

/-- **Step 4.** A parametrized set contains few rational functions that hit more than `a + b` of the points. -/
theorem Parametrized.card_le {m : ℕ} {𝒮 : Finset K} (parametrized : Parametrized d m (a + b + 1) s 𝒮)
    (char : IsUnit ((a + b + 1).factorial : K)) {points : Finset (K × K)}
    (close : ∀ φ ∈ 𝒮, ∃ g q, IsFraction d x a b φ g q ∧ a + b < #(hits points g q)) :
    #𝒮 ≤ (#points * ((a + b + 2) * s) + 1) ^ m := by
  classical
  obtain ⟨v, Δ, nonzero, low, lows⟩ := parametrized
  choose g q fraction many using fun φ : 𝒮 => close φ φ.2
  suffices Fintype.card 𝒮 ≤ (#points * ((a + b + 2) * s) + 1) ^ Fintype.card (Fin m) by simpa using this
  refine card_le_of_triangular (v := v) (fun φ => (q φ).natDegree) fun φ₀ => ?_
  let missed := {P ∈ points | (g φ₀).eval P.1 ≠ P.2 * (q φ₀).eval P.1}
  choose! E degree diagonal test using fun P (hP : P ∈ missed) =>
    exists_point_test char nonzero low lows fraction (mem_filter.1 hP).2
  refine ⟨fun φ => ∏ P ∈ missed, E P φ, (HasDegreeLEIn.prod degree).mono ?_, prod_ne_zero_iff.2 diagonal,
    fun φ ne lower => ?_⟩
  · rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_filter_le _ _)
  · by_contra product
    refine ne (Subtype.ext ((fraction φ).eq_of_hits (fraction φ₀) (many φ) fun P point hit => ?_))
    by_contra misses
    have hP : P ∈ missed := mem_filter.2 ⟨point, misses⟩
    exact product (prod_eq_zero hP (test P hP φ lower hit))

end ShamirLeakage.ListRecovery
