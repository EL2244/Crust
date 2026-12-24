import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Stepanov's method over a prime field

R is a ring of functions on a curve over F_p with one point at infinity, ν the order of the pole
there, δ a derivation and φ_j functions with poles of growing order. For a function h that is not a constant times a square, an auxiliary
function  ∑ (h^M a_j + h^(M + (p-1)/2) b_j) φ_j^p  is not zero, has small degree and vanishes to an order
M near √p wherever h^((p-1)/2) takes a given value. So there are at most p/2 + O(√p) such points.
-/
namespace HashToGroup.Proof.Stepanov
open Finset

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [IsDomain R] [Algebra (ZMod p) R]

/-- x vanishes to order K at the point ev. -/
def Vanishes (δ : Derivation (ZMod p) R R) (ev : R →ₐ[ZMod p] ZMod p) (K : ℕ) (x : R) : Prop :=
  ∀ k < K, ev (δ^[k] x) = 0

/-- What the method uses of the ring. -/
structure Frame (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [Algebra (ZMod p) R] where
  ν : R → ℕ
  ν_zero : ν 0 = 0
  ν_mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → ν (x * y) = ν x + ν y
  ν_add : ∀ x y, ν (x + y) ≤ max (ν x) (ν y)
  ν_smul : ∀ (c : ZMod p) x, ν (c • x) ≤ ν x
  /-- The leading coefficients. -/
  coord : ℕ → R →ₗ[ZMod p] ZMod p
  coord_ne : ∀ {x}, x ≠ 0 → coord (ν x) x ≠ 0
  coord_eq : ∀ {x n}, ν x < n → coord n x = 0
  /-- φ j has a pole of order j + g. -/
  g : ℕ
  φ : ℕ → R
  φ_ne : ∀ j, φ j ≠ 0
  ν_φ : ∀ j, ν (φ j) = j + g
  δ : Derivation (ZMod p) R R
  /-- δ raises the order of the pole by at most s. -/
  s : ℕ
  ν_δ : ∀ x, ν (δ x) ≤ ν x + s

namespace Frame
variable (A : Frame p R)

theorem ν_mul_le (x y : R) : A.ν (x * y) ≤ A.ν x + A.ν y := by
  by_cases hx : x = 0
  · simp [hx, A.ν_zero]
  by_cases hy : y = 0
  · simp [hy, A.ν_zero]
  exact (A.ν_mul hx hy).le

theorem ν_pow {x : R} (hx : x ≠ 0) (n : ℕ) : A.ν (x ^ n) = n * A.ν x := by
  induction n with
  | zero => have := A.ν_mul (x := 1) (y := 1) one_ne_zero one_ne_zero; simp at this ⊢; omega
  | succ n ih => rw [pow_succ, A.ν_mul (pow_ne_zero _ hx) hx, ih]; ring

theorem ν_add_le {x y : R} {n : ℕ} (hx : A.ν x ≤ n) (hy : A.ν y ≤ n) : A.ν (x + y) ≤ n :=
  (A.ν_add x y).trans (max_le hx hy)

theorem ν_neg_le (x : R) : A.ν (-x) ≤ A.ν x := by simpa using A.ν_smul (-1) x

theorem ν_sum_le {ι : Type*} (S : Finset ι) (t : ι → R) {n : ℕ} (h : ∀ i ∈ S, A.ν (t i) ≤ n) :
    A.ν (∑ i ∈ S, t i) ≤ n :=
  sum_induction t (fun x => A.ν x ≤ n) (fun _ _ => A.ν_add_le) (by simp [A.ν_zero]) h

/-- A sum with one term of top degree is not zero. -/
theorem sum_ne_zero {ι : Type*} [Fintype ι] (t : ι → R) (i₀ : ι) (h0 : t i₀ ≠ 0)
    (h : ∀ i, i ≠ i₀ → t i = 0 ∨ A.ν (t i) < A.ν (t i₀)) : ∑ i, t i ≠ 0 := fun e => by
  have := congrArg (A.coord (A.ν (t i₀))) e
  rw [map_sum, map_zero, sum_eq_single i₀ (fun i _ hi => ?_) (by simp)] at this
  · exact A.coord_ne h0 this
  · rcases h i hi with h | h
    · simp [h]
    · exact A.coord_eq h

theorem sum_pow_ne_zero {ι : Type*} [Fintype ι] (c ψ : ι → R) (hψ : ∀ i, ψ i ≠ 0) (hc : ∀ i, A.ν (c i) < p)
    (i₀ : ι) (h0 : c i₀ ≠ 0) (h : ∀ i, i ≠ i₀ → c i = 0 ∨ A.ν (ψ i) < A.ν (ψ i₀)) :
    ∑ i, c i * ψ i ^ p ≠ 0 := by
  refine A.sum_ne_zero _ i₀ (mul_ne_zero h0 (pow_ne_zero _ (hψ _))) fun i hi => ?_
  by_cases hci : c i = 0
  · simp [hci]
  right
  have h1 := (h i hi).resolve_left hci
  rw [A.ν_mul hci (pow_ne_zero _ (hψ _)), A.ν_mul h0 (pow_ne_zero _ (hψ _)), A.ν_pow (hψ _), A.ν_pow (hψ _)]
  have := hc i
  have : p * (A.ν (ψ i) + 1) ≤ p * A.ν (ψ i₀) := Nat.mul_le_mul_left _ h1
  rw [mul_add] at this
  omega

theorem cast_p : (p : R) = 0 := by
  rw [← map_natCast (algebraMap (ZMod p) R), ZMod.natCast_self, map_zero]

theorem δ_mul_pow (x y : R) : A.δ (x * y ^ p) = A.δ x * y ^ p := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, nsmul_eq_mul, cast_p (p := p)]
  simp [mul_comm]

theorem iter_sum_pow {ι : Type*} [Fintype ι] (k : ℕ) (c ψ : ι → R) :
    A.δ^[k] (∑ i, c i * ψ i ^ p) = ∑ i, A.δ^[k] (c i) * ψ i ^ p := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_sum, δ_mul_pow]

theorem iter_add (k : ℕ) (x y : R) : A.δ^[k] (x + y) = A.δ^[k] x + A.δ^[k] y := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_add]

/-- The k-th derivative of h^(r+k) x is h^r times a linear expression in x of controlled degree. -/
theorem exists_op (h : R) (k : ℕ) : ∀ r : ℕ, ∃ U : R →ₗ[ZMod p] R,
    (∀ x, A.δ^[k] (h ^ (r + k) * x) = h ^ r * U x) ∧ ∀ x, A.ν (U x) ≤ A.ν x + k * (A.ν h + A.s) := by
  induction k with
  | zero => exact fun r => ⟨LinearMap.id, fun x => rfl, fun x => by simp⟩
  | succ k ih =>
    intro r
    obtain ⟨U, h1, h2⟩ := ih (r + 1)
    refine ⟨(LinearMap.mulLeft _ h ∘ₗ (A.δ : R →ₗ[ZMod p] R)
      + ((r + 1 : ℕ) : ZMod p) • LinearMap.mulLeft _ (A.δ h)) ∘ₗ U, fun x => ?_, fun x => ?_⟩
    · rw [Function.iterate_succ_apply', show r + (k + 1) = r + 1 + k by ring, h1, Derivation.leibniz,
        Derivation.leibniz_pow]
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply,
        Derivation.coeFn_coe, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      rw [Algebra.smul_def, map_natCast]
      ring
    · simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply,
        Derivation.coeFn_coe]
      have := h2 x
      have := A.ν_δ (U x)
      have := A.ν_δ h
      have := A.ν_mul_le h (A.δ (U x))
      have := A.ν_mul_le (A.δ h) (U x)
      refine A.ν_add_le (by rw [add_mul]; omega) ((A.ν_smul _ _).trans (by rw [add_mul]; omega))

/-- The function with given coefficients in the basis φ. -/
noncomputable def comb (D : ℕ) : (Fin (D + 1) → ZMod p) →ₗ[ZMod p] R :=
  Fintype.linearCombination (ZMod p) fun i : Fin (D + 1) => A.φ i

theorem ν_comb (D : ℕ) (v) : A.ν (A.comb D v) ≤ D + A.g := by
  rw [comb, Fintype.linearCombination_apply]
  exact A.ν_sum_le _ _ fun i _ => (A.ν_smul _ _).trans (by rw [A.ν_φ]; omega)

private theorem exists_top {n : ℕ} {α : Type*} [Zero α] {v : Fin n → α} (h : v ≠ 0) :
    ∃ i₀, v i₀ ≠ 0 ∧ ∀ i, v i = 0 ∨ i ≤ i₀ := by
  classical
  obtain ⟨i₀, h0, h1⟩ := exists_max_image ({i | v i ≠ 0} : Finset _) id
    (by obtain ⟨i, hi⟩ := Function.ne_iff.1 h; exact ⟨i, by simpa using hi⟩)
  exact ⟨i₀, by simpa using h0, fun i => or_iff_not_imp_left.2 fun hi => h1 i (by simpa using hi)⟩

theorem ν_smul_eq {c : ZMod p} (hc : c ≠ 0) (x : R) : A.ν (c • x) = A.ν x :=
  (A.ν_smul _ _).antisymm (by simpa [hc] using A.ν_smul c⁻¹ (c • x))

theorem comb_ne_zero (D : ℕ) {v} (hv : v ≠ 0) : A.comb D v ≠ 0 := by
  obtain ⟨i₀, h0, h1⟩ := exists_top hv
  rw [comb, Fintype.linearCombination_apply]
  refine A.sum_ne_zero _ i₀ (fun e => A.φ_ne i₀ (by simpa [h0] using congrArg ((v i₀)⁻¹ • ·) e)) fun i hi => ?_
  rcases h1 i with h | h
  · simp [h]
  · right
    rw [A.ν_smul_eq h0, A.ν_φ]
    have : (i : ℕ) < i₀ := Fin.lt_def.1 (lt_of_le_of_ne h hi)
    exact (A.ν_smul _ _).trans_lt (by rw [A.ν_φ]; omega)

/-- No relation h a^2 = c b^2 of small degree, in differential form. -/
def NotSq (h : R) : Prop := ∀ a b : R, a ≠ 0 → b ≠ 0 → A.ν h + 2 * A.ν a < p → 2 * A.ν b < p →
  A.δ h * a * b + 2 * h * (A.δ a * b - a * A.δ b) ≠ 0

theorem aux_ne_zero {h : R} (h0 : h ≠ 0) (hh : A.NotSq h) {e J n : ℕ} (he : 2 * e + 1 = p)
    (hn : A.ν h + 2 * n + A.s < p) (a b : Fin J → R) (ha : ∀ j, A.ν (a j) ≤ n) (hb : ∀ j, A.ν (b j) ≤ n)
    (hab : a ≠ 0 ∨ b ≠ 0) : ∑ j, a j * A.φ j ^ p + h ^ e * ∑ j, b j * A.φ j ^ p ≠ 0 := by
  have one (c : Fin J → R) (hc : ∀ j, A.ν (c j) ≤ n) (h1 : c ≠ 0) : ∑ j, c j * A.φ j ^ p ≠ 0 := by
    obtain ⟨i₀, h2, h3⟩ := exists_top h1
    refine A.sum_pow_ne_zero c (fun j => A.φ j) (fun _ => A.φ_ne _) (fun j => by have := hc j; omega) i₀ h2
      fun i hi => (h3 i).imp_right fun h => ?_
    have : (i : ℕ) < i₀ := Fin.lt_def.1 (lt_of_le_of_ne h hi)
    rw [A.ν_φ, A.ν_φ]; omega
  by_cases ha0 : a = 0
  · simpa [ha0, h0] using one b hb (hab.resolve_left (not_not.2 ha0))
  by_cases hb0 : b = 0
  · simpa [hb0] using one a ha ha0
  intro E
  obtain ⟨i₀, a0, a1⟩ := exists_top ha0
  obtain ⟨k₀, b0, b1⟩ := exists_top hb0
  set S := ∑ j, a j * A.φ j ^ p with hS
  set T := ∑ j, b j * A.φ j ^ p with hT
  have rel : A.δ h * S * T + 2 * h * (A.δ S * T - S * A.δ T) = 0 := by
    have e1 : S = -(h ^ e * T) := by linear_combination E
    have e2 : h * A.δ (h ^ e) = e * h ^ e * A.δ h := by
      rcases e with _ | e
      · simp
      · rw [Derivation.leibniz_pow]; simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]; ring
    have e3 : (2 * e + 1 : R) = 0 := by rw [← cast_p (p := p) (R := R), ← he]; push_cast; ring
    rw [e1, map_neg, Derivation.leibniz]
    simp only [smul_eq_mul]
    linear_combination -2 * T ^ 2 * e2 - h ^ e * A.δ h * T ^ 2 * e3
  have dS : A.δ S = ∑ j, A.δ (a j) * A.φ j ^ p := A.iter_sum_pow 1 _ _
  have dT : A.δ T = ∑ j, A.δ (b j) * A.φ j ^ p := A.iter_sum_pow 1 _ _
  refine A.sum_pow_ne_zero (ι := Fin J × Fin J)
    (fun i => A.δ h * a i.1 * b i.2 + 2 * h * (A.δ (a i.1) * b i.2 - a i.1 * A.δ (b i.2)))
    (fun i => A.φ i.1 * A.φ i.2) (fun _ => mul_ne_zero (A.φ_ne _) (A.φ_ne _)) (fun i => ?_) (i₀, k₀)
    (hh (a i₀) (b k₀) a0 b0 (by have := ha i₀; omega) (by have := hb k₀; omega)) (fun i hi => ?_) ?_
  · have := ha i.1
    have := hb i.2
    have := A.ν_δ h
    have := A.ν_δ (a i.1)
    have := A.ν_δ (b i.2)
    have := A.ν_mul_le (A.δ h) (a i.1)
    have := A.ν_mul_le (A.δ h * a i.1) (b i.2)
    have := A.ν_mul_le (A.δ (a i.1)) (b i.2)
    have := A.ν_mul_le (a i.1) (A.δ (b i.2))
    have := A.ν_neg_le (a i.1 * A.δ (b i.2))
    have h5 : A.ν (A.δ (a i.1) * b i.2 + -(a i.1 * A.δ (b i.2))) ≤ 2 * n + A.s :=
      A.ν_add_le (by omega) (by omega)
    have h6 := A.ν_mul_le h (A.δ (a i.1) * b i.2 + -(a i.1 * A.δ (b i.2)))
    refine lt_of_le_of_lt (A.ν_add_le (n := A.ν h + 2 * n + A.s) (by omega) ?_) hn
    rw [sub_eq_add_neg, mul_assoc, two_mul]
    exact A.ν_add_le (by omega) (by omega)
  · rcases a1 i.1 with h | h
    · simp [h]
    rcases b1 i.2 with h' | h'
    · simp [h']
    right
    have : (i.1 : ℕ) + i.2 < i₀ + k₀ := by
      have h1 : (i.1 : ℕ) ≤ i₀ := h
      have h2 : (i.2 : ℕ) ≤ k₀ := h'
      by_contra hc
      exact hi (Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega)))
    simp only [A.ν_mul (A.φ_ne _) (A.φ_ne _), A.ν_φ]
    omega
  · rw [← rel, dS, dT, hS, hT, Fintype.sum_prod_type, mul_assoc, sum_mul_sum, sum_mul_sum, sum_mul_sum]
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The auxiliary function. -/
theorem exists_aux {h : R} (h0 : h ≠ 0) (hh : A.NotSq h) (ε : ZMod p) {e M J D : ℕ} (he : 2 * e + 1 = p)
    (hD : A.ν h + 2 * (D + A.g) + A.s < p)
    (hdim : M * (D + J + 2 * A.g + M * (A.ν h + A.s) + 1) < 2 * ((J + 1) * (D + 1))) :
    ∃ Φ : R, Φ ≠ 0 ∧ A.ν Φ ≤ (M + e) * A.ν h + D + A.g + p * (J + A.g) ∧
      ∀ ev : R →ₐ[ZMod p] ZMod p, ev h = 0 ∨ ev h ^ e = ε → Vanishes A.δ ev M Φ := by
  choose U hU hU' using A.exists_op h
  set E := D + J + 2 * A.g + M * (A.ν h + A.s) with hE
  let G (k : ℕ) : (Bool → Fin (J + 1) → Fin (D + 1) → ZMod p) →ₗ[ZMod p] R :=
    ∑ j : Fin (J + 1), LinearMap.mulRight _ (A.φ j) ∘ₗ
      (U k (M - k) ∘ₗ A.comb D ∘ₗ LinearMap.proj j ∘ₗ LinearMap.proj false
        + ε • U k (M - k + e) ∘ₗ A.comb D ∘ₗ LinearMap.proj j ∘ₗ LinearMap.proj true)
  have hG (k v) : G k v = ∑ j : Fin (J + 1),
      (U k (M - k) (A.comb D (v false j)) + ε • U k (M - k + e) (A.comb D (v true j))) * A.φ j := by
    simp [G, add_mul]
  let Λ : (Bool → Fin (J + 1) → Fin (D + 1) → ZMod p) →ₗ[ZMod p] (Fin M → Fin (E + 1) → ZMod p) :=
    LinearMap.pi fun k => LinearMap.pi fun n => A.coord n ∘ₗ G k
  obtain ⟨v, hv, hv0⟩ := (LinearMap.ker Λ).ne_bot_iff.1 (LinearMap.ker_ne_bot_of_finrank_lt (f := Λ) (by
    simp only [Module.finrank_pi_fintype, Module.finrank_self, sum_const, card_univ, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul, mul_one]
    exact hdim))
  have hGv (k) (hk : k < M) : G k v = 0 := by
    by_contra hne
    have hν : A.ν (G k v) ≤ E := by
      rw [hG]
      refine A.ν_sum_le _ _ fun j _ => (A.ν_mul_le _ _).trans ?_
      have h1 : k * (A.ν h + A.s) ≤ M * (A.ν h + A.s) := Nat.mul_le_mul_right _ hk.le
      have h2 : A.ν (U k (M - k) (A.comb D (v false j)) + ε • U k (M - k + e) (A.comb D (v true j)))
          ≤ D + A.g + M * (A.ν h + A.s) := by
        have := hU' k (M - k) (A.comb D (v false j))
        have := hU' k (M - k + e) (A.comb D (v true j))
        have := A.ν_comb D (v false j)
        have := A.ν_comb D (v true j)
        exact A.ν_add_le (by omega) ((A.ν_smul _ _).trans (by omega))
      rw [A.ν_φ]; omega
    exact A.coord_ne hne (congrFun (congrFun (LinearMap.mem_ker.1 hv) ⟨k, hk⟩) ⟨_, Nat.lt_succ_of_le hν⟩)
  set a := fun j => A.comb D (v false j)
  set b := fun j => A.comb D (v true j)
  refine ⟨∑ j, (h ^ M * a j + h ^ (M + e) * b j) * A.φ j ^ p, ?_, ?_, fun ev hev k hk => ?_⟩
  · have : ∑ j, (h ^ M * a j + h ^ (M + e) * b j) * A.φ j ^ p
        = h ^ M * (∑ j, a j * A.φ j ^ p + h ^ e * ∑ j, b j * A.φ j ^ p) := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [this]
    refine mul_ne_zero (pow_ne_zero _ h0) (A.aux_ne_zero h0 hh he hD a b (fun _ => A.ν_comb _ _)
      (fun _ => A.ν_comb _ _) ?_)
    by_contra hc
    push Not at hc
    refine hv0 (funext fun i => funext fun j => ?_)
    by_contra hij
    cases i
    · exact A.comb_ne_zero D hij (congrFun hc.1 j)
    · exact A.comb_ne_zero D hij (congrFun hc.2 j)
  · refine A.ν_sum_le _ _ fun j _ => (A.ν_mul_le _ _).trans ?_
    have h1 : A.ν (h ^ M * a j + h ^ (M + e) * b j) ≤ (M + e) * A.ν h + D + A.g := by
      have := A.ν_mul_le (h ^ M) (a j)
      have := A.ν_mul_le (h ^ (M + e)) (b j)
      have := A.ν_comb D (v false j)
      have := A.ν_comb D (v true j)
      rw [A.ν_pow h0] at *
      refine A.ν_add_le (by simp only [a] at *; rw [add_mul]; omega) (by simp only [b] at *; omega)
    have h2 : p * (j + A.g) ≤ p * (J + A.g) := Nat.mul_le_mul_left _ (by omega)
    rw [A.ν_pow (A.φ_ne _), A.ν_φ]; omega
  · have e1 (x) : A.δ^[k] (h ^ M * x) = h ^ (M - k) * U k (M - k) x := by
      rw [← hU, Nat.sub_add_cancel hk.le]
    have e2 (x) : A.δ^[k] (h ^ (M + e) * x) = h ^ (M - k + e) * U k (M - k + e) x := by
      rw [← hU, show M - k + e + k = M + e by omega]
    have e3 := congrArg ev ((hG k v).symm.trans (hGv k hk))
    rw [A.iter_sum_pow]
    simp only [A.iter_add, e1, e2]
    simp only [map_sum, map_mul, map_add, map_pow, ZMod.pow_card, pow_add, map_smul,
      smul_eq_mul, map_zero] at e3 ⊢
    rcases hev with hev | hev
    · simp [hev, Nat.sub_ne_zero_of_lt hk]
    · rw [hev, ← mul_zero (ev h ^ (M - k)), ← e3, mul_sum]
      exact sum_congr rfl fun j _ => by ring

/-- A function has at most ν zeros among the points ev, counted with orders up to B. -/
def Zeros {ι : Type*} (ev : ι → R →ₐ[ZMod p] ZMod p) (B : ℕ) : Prop :=
  ∀ (S : Finset ι) (m : ι → ℕ) x, x ≠ 0 → (∀ c ∈ S, m c ≤ B ∧ Vanishes A.δ (ev c) (m c) x) →
    ∑ c ∈ S, m c ≤ A.ν x

theorem Zeros.mono {A : Frame p R} {ι : Type*} {ev : ι → R →ₐ[ZMod p] ZMod p} {B B' : ℕ} (h : A.Zeros ev B)
    (l : B' ≤ B) : A.Zeros ev B' := fun S m x hx hv => h S m x hx fun c hc => ⟨(hv c hc).1.trans l, (hv c hc).2⟩

/-- Stepanov's bound. -/
theorem card_le {h : R} (h0 : h ≠ 0) (hh : A.NotSq h) (ε : ZMod p) {ι : Type*} (S : Finset ι)
    (ev : ι → R →ₐ[ZMod p] ZMod p)
    (hz : A.Zeros ev (p / 4))
    (hS : ∀ c ∈ S, ev c h = 0 ∨ ev c h ^ (p / 2) = ε)
    (hp : 16 * (A.ν h + 2 * A.g + A.s + 1) ^ 2 ≤ p) (hodd : p % 2 = 1) :
    (#S : ℝ) ≤ p / 2 + 3 * (A.ν h + 2 * A.g + A.s + 1) * √p := by
  set d := A.ν h with hd
  set c := d + 2 * A.g + A.s + 1 with hc
  set m := p.sqrt / 2 with hm
  have r1 : p.sqrt * p.sqrt ≤ p := Nat.sqrt_le p
  have r2 : p < (p.sqrt + 1) * (p.sqrt + 1) := Nat.lt_succ_sqrt p
  have r3 : 4 * c ≤ p.sqrt := Nat.le_sqrt.2 (by nlinarith)
  set r := p.sqrt
  have c1 : 1 ≤ c := by omega
  have m1 : 2 * m ≤ r := by omega
  have m2 : r ≤ 2 * m + 1 := by omega
  have hcp : c ≤ p := by nlinarith
  set D := (p - c) / 2 with hD
  have D1 : 2 * D + c ≤ p := by omega
  have D2 : p ≤ 2 * D + c + 1 := by omega
  obtain ⟨Φ, h1, h2, h3⟩ := A.exists_aux h0 hh ε (e := p / 2) (M := 2 * m) (J := m + d + A.s) (D := D)
    (by omega) (by omega) (by
      rw [← hd]
      have k1 : 2 * m * (2 * m) ≤ p := (Nat.mul_le_mul m1 m1).trans r1
      have k2 : 2 * m * (2 * m) * (d + A.s) ≤ p * (d + A.s) := Nat.mul_le_mul_right _ k1
      have k3 : p * (d + A.s + 1) ≤ (2 * D + c + 1) * (d + A.s + 1) := Nat.mul_le_mul_right _ D2
      have k4 : c * (d + A.s + 1) ≤ c * c := Nat.mul_le_mul_left _ (by omega)
      have k5 : 2 * m * (4 * c) ≤ p := (Nat.mul_le_mul m1 r3).trans r1
      have k6 : 2 * m * c = 2 * m * (d + 2 * A.g + A.s + 1) := by rw [hc]
      nlinarith)
  have hM : 2 * m ≤ p / 4 := (Nat.le_div_iff_mul_le four_pos).2 (by nlinarith)
  have h4 := (hz S (fun _ => 2 * m) Φ h1 fun c hc => ⟨hM, h3 _ (hS c hc)⟩).trans h2
  rw [← hd, sum_const, smul_eq_mul, mul_comm #S] at h4
  have h5 : 4 * m * #S ≤ 4 * m * d + 2 * m * p + p * (3 * d + 2 * A.s + 2 * A.g + 1) := by
    have : 2 * (p / 2) * d ≤ p * d := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have h6 : 4 * m * #S ≤ 2 * m * p + 4 * m * (3 * c * r) := by
    have k1 : p ≤ 4 * m * r := by nlinarith
    have k2 : p * (3 * d + 2 * A.s + 2 * A.g + 1) ≤ 4 * m * r * (3 * d + 2 * A.s + 2 * A.g + 1) :=
      Nat.mul_le_mul_right _ k1
    have k3 : 4 * m * d + 4 * m * r * (3 * d + 2 * A.s + 2 * A.g + 1) ≤ 4 * m * (3 * c * r) := by
      rw [mul_assoc (4 * m), ← mul_add]
      refine Nat.mul_le_mul_left _ ?_
      have : d ≤ r := by omega
      rw [hc]; nlinarith
    omega
  have h7 : 2 * #S ≤ p + 2 * (3 * c * r) :=
    Nat.le_of_mul_le_mul_left (show 2 * m * _ ≤ 2 * m * _ by nlinarith) (by omega)
  have h8 : (r : ℝ) ≤ √p := Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast r1)
  have h9 : (2 * #S : ℝ) ≤ p + 2 * (3 * c * r) := by exact_mod_cast h7
  have h10 : (c : ℝ) = d + 2 * A.g + A.s + 1 := by rw [hc]; push_cast; ring
  rw [← h10]
  have : (c : ℝ) * r ≤ c * √p := mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg _)
  linarith

/-- The sum of χ(h) over a set T of points. -/
theorem abs_sum_le {h : R} (h0 : h ≠ 0) (hh : A.NotSq h) {ι : Type*} (T : Finset ι)
    (ev : ι → R →ₐ[ZMod p] ZMod p)
    (hz : A.Zeros ev (p / 4))
    (hp : 16 * (A.ν h + 2 * A.g + A.s + 1) ^ 2 ≤ p) (hodd : p % 2 = 1) :
    |((∑ c ∈ T, quadraticChar (ZMod p) (ev c h) : ℤ) : ℝ)|
      ≤ p + 6 * (A.ν h + 2 * A.g + A.s + 1) * √p - #T := by
  classical
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have key (ε : ℤ) : (#{c ∈ T | ev c h = 0 ∨ quadraticChar (ZMod p) (ev c h) = ε} : ℝ)
      ≤ p / 2 + 3 * (A.ν h + 2 * A.g + A.s + 1) * √p := by
    refine A.card_le h0 hh (ε : ZMod p) _ ev hz (fun c hc => ?_) hp hodd
    refine (mem_filter.1 hc).2.imp_right fun e => ?_
    rw [← e, quadraticChar_eq_pow_of_char_ne_two' hF, ZMod.card]
  have cases (c : ι) : ev c h = 0 ∨ ev c h ≠ 0 ∧ quadraticChar (ZMod p) (ev c h) = 1
      ∨ ev c h ≠ 0 ∧ quadraticChar (ZMod p) (ev c h) = -1 := by
    by_cases hc : ev c h = 0
    · exact .inl hc
    · exact .inr ((quadraticChar_dichotomy hc).imp (⟨hc, ·⟩) (⟨hc, ·⟩))
  have up : ∑ c ∈ T, quadraticChar (ZMod p) (ev c h) + #T
      ≤ 2 * #{c ∈ T | ev c h = 0 ∨ quadraticChar (ZMod p) (ev c h) = 1} := by
    rw [card_filter, card_eq_sum_ones, Nat.cast_sum, Nat.cast_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun c _ => by rcases cases c with e | ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp [*]
  have lo : -∑ c ∈ T, quadraticChar (ZMod p) (ev c h) + #T
      ≤ 2 * #{c ∈ T | ev c h = 0 ∨ quadraticChar (ZMod p) (ev c h) = -1} := by
    rw [card_filter, card_eq_sum_ones, Nat.cast_sum, Nat.cast_sum, mul_sum, ← sum_neg_distrib,
      ← sum_add_distrib]
    exact sum_le_sum fun c _ => by rcases cases c with e | ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp [*]
  have up' := (Int.cast_le (R := ℝ)).2 up
  have lo' := (Int.cast_le (R := ℝ)).2 lo
  have k1 := key 1
  have k2 := key (-1)
  simp only [Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at up' lo'
  rw [abs_le]; constructor <;> linarith

end Frame

theorem abs_sum_le_card {ι : Type*} (T : Finset ι) (v : ι → ZMod p) :
    |((∑ c ∈ T, quadraticChar (ZMod p) (v c) : ℤ) : ℝ)| ≤ #T := by
  have : |∑ c ∈ T, quadraticChar (ZMod p) (v c)| ≤ #T := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun c _ => ?_
    rcases quadraticChar_isQuadratic (ZMod p) (v c) with h | h | h <;> simp [h]
  exact_mod_cast this

theorem le_mul_sqrt {c : ℕ} (h : ¬16 * c ^ 2 ≤ p) : (p : ℝ) ≤ 4 * c * √p := by
  have h1 : √(p : ℝ) ≤ 4 * c := Real.sqrt_le_iff.2 ⟨by positivity, by
    have : p ≤ (4 * c) ^ 2 := by nlinarith
    exact_mod_cast this⟩
  have := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) p)
  nlinarith [Real.sqrt_nonneg (p : ℝ)]

end HashToGroup.Proof.Stepanov
