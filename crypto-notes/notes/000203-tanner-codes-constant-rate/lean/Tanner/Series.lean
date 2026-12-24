import Tanner.Series.Taylor
import Tanner.Series.Telescope

/-!
# The series `W` gives every function a Taylor expansion (Section 3.2)

The series `W` satisfies `W (x + t 1ᵢ) = uᵢ (t) W (x)` for every `i`, although the `uᵢ` do not commute. So the entries
of `g W` are Taylor expansions of the entries of `g`. Every function on the group is a polynomial in these entries, and
a sum over fibres carries the result to any set on which the group acts.
-/

noncomputable section

namespace Tanner
open Finset Hypergraph
open MvPolynomial (taylor taylor_X)

variable {F : Type} [Field F] [Fintype F] {s : ℕ}

namespace Series
open MvPolynomial (X)

variable (F s) in
/-- The jet of a polynomial. -/
abbrev polynomialJet (P : ℕ) := (jet (F := F) (s := s) P).comp toSeries

variable {n : ℕ} (N : Fin s → Matrix (Fin n) (Fin n) F) (h : Fin s → ℕ)

/-- The infinite product `W = ⋯ B (x ^ q²) B (x ^ q) B (x)`. A coefficient of degree `k` is settled by `k` factors. -/
def W : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin s) F) :=
  .of fun a c m => (partialProduct N h X (∑ j, m j) a c).coeff m

variable {h} (hq : ∏ i, h i = Fintype.card F)
include hq

/-- The partial products converge to `W`. -/
theorem jet_W {P k : ℕ} (hP : P ≤ Fintype.card F ^ k) :
    (jet P).mapMatrix (W N h) = partialProduct N h (fun j => jet P (toSeries (F := F) (X j))) k := by
  have entry (P k a c) := congrFun₂ (map_partialProduct N h (polynomialJet F s P) X k) a c
  refine Matrix.ext fun a c => (jet_eq_iff.2 fun m hm => ?_).trans (entry P k a c)
  -- To a precision Q that includes the monomial m, both partial products agree with a longer one.
  let Q := min P (∑ j, m j + 1)
  have stable {l : ℕ} (hl : l ≤ k + ∑ j, m j) (hQ : Q ≤ Fintype.card F ^ l) :=
    (entry Q l a c).trans
      (congrFun₂ (partialProduct_stable N hq (fun j => pow_eq_zero_of_le hQ (jet_X_pow j)) hl) a c).symm
  have agree := (stable (Nat.le_add_left ..) ((min_le_right ..).trans (Nat.lt_pow_self Fintype.one_lt_card))).trans
    (stable (Nat.le_add_right ..) ((min_le_left ..).trans hP)).symm
  exact (coeff_toSeries ..).symm.trans (jet_eq_iff.1 agree m fun j =>
    lt_min (hm j) (Nat.lt_succ_of_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j))))

omit hq in
/-- `W (0) = 1`. -/
theorem constantCoeff_W : (W N h).map MvPowerSeries.constantCoeff = 1 := by
  ext a c
  show (partialProduct N h X (∑ j, (0 : Fin s →₀ ℕ) j) a c).coeff 0 = _
  by_cases hac : a = c <;> simp [partialProduct, Matrix.one_apply, hac]

variable {N} in
/-- **Lemma 3.3, to a finite precision.** To any precision, `W` is a matrix of polynomials with excess at most `rᵢ` in
`xᵢ`, and translating that matrix by `t 1ᵢ` gives `uᵢ (t) W`. -/
theorem translate_W (hN : ∀ i, N i * N i = 0) (i : Fin s) (P : ℕ) :
    ∃ V, EntriesExcess (slope h) i (twist h i) V ∧ ∀ t : F,
      (polynomialJet F s P).mapMatrix ((taylor (Pi.single i t)).mapMatrix V) =
        u N h i (algebraMap F _ t) * (jet P).mapMatrix (W N h) := by
  have hP : P ≤ Fintype.card F ^ P := (Nat.lt_pow_self Fintype.one_lt_card).le
  refine ⟨_, entriesExcess_partialProduct hq hN i P, fun t => ?_⟩
  -- The translation fixes the partial product. It turns xᵢ ^ q ^ P into xᵢ ^ q ^ P + t, which is t to our precision.
  have fixed : (taylor (Pi.single i t)).mapMatrix (partialProduct N h X P) = partialProduct N h X P := by
    simp only [map_partialProduct, taylor_X]
    exact partialProduct_add N h X (Pi.single i t) P
  have moved : jet P (toSeries (taylor (Pi.single i t) (X i ^ Fintype.card F ^ P))) = algebraMap F _ t := by
    rw [map_pow, taylor_X, Pi.single_eq_same, FiniteField.add_pow_card_pow, ← map_pow, FiniteField.pow_card_pow,
      map_add, map_add, map_pow, map_pow, pow_eq_zero_of_le hP (jet_X_pow i), zero_add]
    exact (polynomialJet F s P).commutes t
  rw [map_mul, map_mul, fixed, map_u, map_u, map_partialProduct, jet_W N hq hP, ← moved]
  rfl

variable {N} in
/-- **Lemma 3.3, the excess.** The entries of `W` have excess at most `rᵢ` in `xᵢ`. -/
theorem excess_W (hN : ∀ i, N i * N i = 0) (i : Fin s) (a c : Fin n) (m : Fin s →₀ ℕ)
    (hm : MvPowerSeries.coeff m (W N h a c) ≠ 0) : m i ≤ twist h i + ∑ j ∈ univ.erase i, slope h i j * m j := by
  obtain ⟨V, excess, translate⟩ := translate_W hq hN i (∑ j, m j + 1)
  have agree := congrFun₂ (translate 0) a c
  rw [map_zero, u_zero N hq, one_mul, Pi.single_zero] at agree
  have same := jet_eq_iff.1 agree m fun j => Nat.lt_succ_of_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j))
  have := excess a c m (MvPolynomial.mem_support_iff.2 fun zero => hm (same.symm.trans (by simpa using zero)))
  omega

omit [Fintype F] hq in
/-- The coefficients of `p (x + t 1ᵢ)`, when `K` bounds the powers of `xᵢ` that can contribute. -/
theorem coeff_taylor_single {p : MvPolynomial (Fin s) F} {i : Fin s} {m : Fin s →₀ ℕ} {K : ℕ} (t : F)
    (hK : ∀ k, K ≤ k → p.coeff (m + .single i k) = 0) :
    (taylor (Pi.single i t) p).coeff m =
      ∑ k ∈ range K, (m i + k).choose k * t ^ k * p.coeff (m + .single i k) := by
  have injective : Function.Injective fun k : ℕ => m + Finsupp.single i k := fun k l same =>
    Finsupp.single_injective i (add_left_cancel same)
  rw [MvPolynomial.coeff_taylor, ← sum_subset (s₁ := p.support ∩ (range K).map ⟨_, injective⟩) inter_subset_left,
    sum_subset inter_subset_right, sum_map]
  · refine sum_congr rfl fun k _ => ?_
    rw [mul_comm, prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp [Polynomial.coeff_X_add_C_pow, Nat.choose_symm_add, mul_comm]
  · intro e he out
    rw [MvPolynomial.notMem_support_iff.1 fun mem => out (mem_inter.2 ⟨mem, he⟩), zero_mul]
  · intro e he out
    refine mul_eq_zero_of_right _ (by_contra fun ne => out (mem_inter.2 ⟨he, ?_⟩))
    have factor := fun j => prod_ne_zero_iff.1 ne j (mem_univ j)
    have above : m i ≤ e i := by
      by_contra! below
      simpa [Polynomial.coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt below] using factor i
    have form : m + .single i (e i - m i) = e := Finsupp.ext fun j => by
      by_cases hj : j = i
      · simp [hj, above]
      · simpa [hj, Polynomial.coeff_X_pow] using factor j
    exact mem_map.2
      ⟨e i - m i, mem_range.2 (not_le.1 fun le => MvPolynomial.mem_support_iff.1 he (form ▸ hK _ le)), form⟩

variable {N} in
/-- **Lemma 3.3, the translation.** Substituting `xᵢ + t` for `xᵢ` in `W` gives `uᵢ (t) W`. By `excess_W`, the sum has
all the terms of `W` that contribute to the monomial `x ^ m`. -/
theorem coeff_translate_W (hN : ∀ i, N i * N i = 0) (i : Fin s) (t : F) (a c : Fin n) (m : Fin s →₀ ℕ) :
    ∑ k ∈ range (twist h i + ∑ j ∈ univ.erase i, slope h i j * m j + 1),
        (m i + k).choose k * t ^ k * MvPowerSeries.coeff (m + .single i k) (W N h a c) =
      MvPowerSeries.coeff m ((u N h i (algebraMap F (MvPowerSeries (Fin s) F) t) * W N h) a c) := by
  set D := twist h i + ∑ j ∈ univ.erase i, slope h i j * m j with hD
  obtain ⟨V, excess, translate⟩ := translate_W hq hN i (∑ j, m j + D + 1)
  have low (j : Fin s) : m j ≤ ∑ j, m j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
  have unmoved := congrFun₂ (translate 0) a c
  rw [map_zero, u_zero N hq, one_mul, Pi.single_zero] at unmoved
  have moved := congrFun₂ (translate t) a c
  rw [← (jet (F := F) (s := s) _).commutes t, ← map_u, ← map_mul] at moved
  refine Eq.trans ?_ (jet_eq_iff.1 moved m fun j => by have := low j; omega)
  refine Eq.trans (sum_congr rfl fun k hk => ?_) ((coeff_toSeries ..).trans (coeff_taylor_single t fun k hk => ?_)).symm
  · refine congrArg _ ((jet_eq_iff.1 unmoved _ fun j => ?_).symm.trans (by simp))
    have := low j
    have := low i
    have := mem_range.1 hk
    by_cases hj : j = i <;> simp [hj] <;> omega
  · by_contra ne
    have bound := excess a c _ (MvPolynomial.mem_support_iff.2 ne)
    rw [sum_congr rfl fun j hj => by rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_mem_erase hj), add_zero],
      Finsupp.add_apply, Finsupp.single_eq_same] at bound
    omega

end Series

open Series

variable {G : Type} [Group G] {U : Fin s → F → G} {h : Fin s → ℕ}

/-- On the group itself, the entries of `g W` are Taylor expansions of the entries of `g`, which tell the edges
apart. -/
theorem IsSquareZero.hasTaylor_group (hU : IsSquareZero U) (hq : ∏ i, h i = Fintype.card F) (φ : G → F) :
    HasTaylor (ofAction (twisted h U) G) (slope h) φ := by
  have := hU.finite
  obtain ⟨n, ρ, N, hρ, hN, hU⟩ := hU
  have step {R : Type} [CommRing R] [Algebra F R] (g : G) (i : Fin s) (t : F) :
      (ρ (g * twisted h U i t)).map (algebraMap F R) = (ρ g).map (algebraMap F R) * u N h i (algebraMap F R t) := by
    rw [map_mul, Matrix.map_mul, twisted, hU]
    exact congrArg _ (map_u N h (Algebra.ofId F R) i t)
  let gW (g : G) := (ρ g).map (algebraMap F (MvPowerSeries (Fin s) F)) * W N h
  have entries (a c : Fin n) : HasTaylor (ofAction (twisted h U) G) (slope h) fun g => ρ g a c := by
    refine ⟨Fintype.card F, fun g => gW g a c, fun i g P => ?_, fun g => ?_⟩
    · obtain ⟨V, excess, translate⟩ := translate_W hq hN i P
      have := Nat.le_of_dvd Fintype.card_pos (twist_dvd hq i)
      refine ⟨_, ((entriesExcess_const (ρ g)).mul excess a c).mono (by omega), fun t => ?_⟩
      have : (jet (F := F) (s := s) P).mapMatrix (gW (g * twisted h U i t)) =
          (polynomialJet F s P).mapMatrix ((taylor (Pi.single i t)).mapMatrix ((ρ g).map (algebraMap F _) * V)) := by
        rw [map_mul, Series.map_const, step, map_mul, map_mul, Series.map_const, Series.map_const,
          translate, mul_assoc]
      exact congrFun₂ this a c
    · have : (gW g).map MvPowerSeries.constantCoeff = ρ g := by
        rw [Matrix.map_mul, constantCoeff_W N, mul_one]
        ext a c
        rw [Matrix.map_apply, Matrix.map_apply, ← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.constantCoeff_C]
      exact congrFun₂ this a c
  refine hasTaylor_of_separating (fun g g' hne => ?_) φ
  by_contra! same
  exact hne (hρ (Matrix.ext fun a c => same _ (entries a c)))

omit [Fintype F] in
open Classical in
/-- The sum of an expansion on the group over the fibres of `g ↦ ω₀ g` is an expansion on `Ω`. -/
theorem IsTaylor.sum_fibres {Ω : Type} [MulAction Gᵐᵒᵖ Ω] [Fintype G] {u : Fin s → F → G} {b : Fin s → Fin s → ℕ}
    {D : ℕ} {ψ : G → MvPowerSeries (Fin s) F} (hψ : IsTaylor (ofAction u G) b D ψ) (ω₀ : Ω) :
    IsTaylor (ofAction u Ω) b D fun ω => ∑ g, if MulOpposite.op g • ω₀ = ω then ψ g else 0 := fun i ω P => by
  choose p hp hψ using fun g => hψ i g P
  refine ⟨∑ g with MulOpposite.op g • ω₀ = ω, p g, .sum fun g _ => hp g, fun t => ?_⟩
  dsimp only
  rw [← Equiv.sum_comp (Equiv.mulRight (u i t))]
  simp only [Equiv.coe_mulRight, MulOpposite.op_mul, mul_smul, ofAction_line, smul_left_cancel_iff, ← sum_filter,
    map_sum, ← hψ]
  rfl

/-- **Every function on `Ω` has a Taylor expansion**, with the slopes `bᵢⱼ`. -/
theorem IsSquareZero.hasTaylor (hU : IsSquareZero U) (hq : ∏ i, h i = Fintype.card F) {Ω : Type} [MulAction Gᵐᵒᵖ Ω]
    [Finite Ω] (φ : Ω → F) : HasTaylor (ofAction (twisted h U) Ω) (slope h) φ := by
  classical
  have := hU.finite
  have := Fintype.ofFinite G
  -- The indicator of 1 in G sums to the indicator of ω₀.
  obtain ⟨D, ψ, hψ, indicator⟩ := hU.hasTaylor_group hq fun g => if g = 1 then 1 else 0
  refine hasTaylor_of_separating (fun ω₀ ω hne => ⟨_, ⟨D, _, hψ.sum_fibres ω₀, fun _ => rfl⟩, ?_⟩) φ
  simp only [← sum_filter, map_sum]
  simp [indicator, hne]

end Tanner
