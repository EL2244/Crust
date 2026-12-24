import Froberg.Elementary.OneVariable
/-!
# The free module Q (Lemma 7.3)

Let q₁, …, qₘ be coprime polynomials of degree d. The paper's module Q has the components Qⱼ = F[ξ₁, …, ξₘ]ⱼ ⊗
P_{dj+dm-1}, and is free over the polynomial ring in the m + 1 elements u₀ = ξ₁ + ⋯ + ξₘ and uᵢ = ξᵢ qᵢ. This is what
turns m matrices into m + 1. Only two degrees are needed, and we write both out by taking coefficients in ξ.

* Degree one: every ∑ᵢ ξᵢ fᵢ is of the form ∑ₗ uₗ wₗ, that is, fᵢ = w₀ + qᵢ wᵢ.
* Degree two: if ∑ₖₗ uₖ uₗ wₖₗ is zero in Q, then it is zero as a quadratic form in the uₗ.
-/
noncomputable section
namespace Froberg
open Module Polynomial

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {m d N : ℕ} {q : Fin m → F[X]}

/-- The quadratic form with the coefficients `w k l` is zero. -/
structure IsAlternating {α : Type*} (w : α → α → V) : Prop where
  diag : ∀ l, w l l = 0
  skew : ∀ k l, w k l + w l k = 0

/-- The coefficient w₀ + qᵢ wᵢ of ξᵢ in ∑ₗ uₗ wₗ, at the point t = s. -/
def xiCoeff (q : Fin m → F[X]) (w : Fin (m + 1) → V) (s : F) (i : Fin m) : V := w 0 + (q i).eval s • w i.succ

/-- The value at `s` of the polynomial whose coefficients are the vectors `v a`. -/
def curve (v : Fin N → V) (s : F) : V := ∑ a : Fin N, s ^ a.1 • v a

/-- Interpolation: the values at `N` points span the coefficients. -/
theorem mem_of_curve_mem {κ : Type*} {point : κ → F} (distinct : Function.Injective point) {S : Finset κ}
    (many : N ≤ S.card) {v : Fin N → V} {E : Submodule F V} (h : ∀ c ∈ S, curve v (point c) ∈ E) (a : Fin N) :
    v a ∈ E := by
  classical
  have dual (b : Fin N) : ∑ c ∈ S, (Lagrange.basis S point c).coeff a * point c ^ b.1 = if a = b then 1 else 0 := by
    have := Lagrange.coeff_eq_sum_basis (s := S) (f := X ^ b.1) distinct.injOn
      (mem_degreeLT.1 (X_pow_mem_degreeLT (b.2.trans_le many))) a
    simpa [coeff_X_pow, Fin.val_inj, mul_comm] using this.symm
  have : ∑ c ∈ S, (Lagrange.basis S point c).coeff a • curve v (point c) = v a := by
    simp only [curve, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, dual, ite_smul]
  exact this ▸ E.sum_mem fun c hc => E.smul_mem _ (h c hc)

namespace IsCoprimeFamily
variable (hq : IsCoprimeFamily q fun _ => d)
include hq

/-- No nonzero polynomial of degree below dm is a multiple of all the qᵢ. -/
theorem eq_zero_of_dvd {w : F[X]} (hw : w ∈ degreeLT F (d * m)) (h : ∀ i, q i ∣ w) : w = 0 :=
  (mem_degreeLT_iff.1 hw).elim id fun lt => eq_zero_of_dvd_of_natDegree_lt
    (Finset.prod_dvd_of_coprime (t := Finset.univ) (fun _ _ _ _ ne => hq.coprime ne) fun i _ => h i) <| by
      rw [natDegree_prod_of_monic _ _ fun i _ => hq.monic i]
      simpa [hq.natDegree, mul_comm] using lt

/-- **Lemma 7.3, in degree one.** The map (wₗ) ↦ (w₀ + qᵢ wᵢ) is injective, and both sides have the dimension
dm (m + 1). -/
theorem exists_expansion (f : Fin m → F[X]) (hf : ∀ i, f i ∈ degreeLT F (d * m + d)) :
    ∃ w : Fin (m + 1) → F[X], (∀ l, w l ∈ degreeLT F (d * m)) ∧ ∀ i, w 0 + q i * w i.succ = f i := by
  let Φ : (Fin (m + 1) → degreeLT F (d * m)) →ₗ[F] Fin m → degreeLT F (d * m + d) :=
    { toFun w i := ⟨w 0 + q i * w i.succ, add_mem (degreeLT_mono (Nat.le_add_right _ _) (w 0).2)
        (mul_mem_degreeLT (w _).2 (by rw [hq.natDegree]))⟩
      map_add' w w' := funext fun i => Subtype.ext (by simp only [Pi.add_apply, Submodule.coe_add]; ring)
      map_smul' c w := funext fun i => Subtype.ext (by simp) }
  have injective : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun w h => by
    have zero (i) : (w 0 : F[X]) + q i * w i.succ = 0 := congrArg Subtype.val (congrFun h i)
    have first : (w 0 : F[X]) = 0 := hq.eq_zero_of_dvd (w 0).2 fun i => ⟨-(w i.succ).1, by linear_combination zero i⟩
    refine funext (Fin.cases (Subtype.ext first) fun i => Subtype.ext (mul_left_cancel₀ (hq.monic i).ne_zero ?_))
    change q i * w i.succ = q i * 0
    linear_combination zero i - first
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [finrank_pi_fintype, finrank_degreeLT]; ring)).1 injective fun i => ⟨f i, hf i⟩
  exact ⟨fun l => w l, fun l => (w l).2, fun i => congrArg Subtype.val (congrFun hw i)⟩

/-- **Lemma 7.3, in degree two.** The terms with u₀ vanish because they are multiples of all the qᵢ, and then only the
terms ξᵢ ξⱼ qᵢ qⱼ wᵢⱼ are left. -/
theorem isAlternating {w : Fin (m + 1) → Fin (m + 1) → F[X]} (hw : ∀ k l, w k l ∈ degreeLT F (d * m))
    (h : IsAlternating fun i j : Fin m => w 0 0 + q j * w 0 j.succ + q i * (w i.succ 0 + q j * w i.succ j.succ)) :
    IsAlternating w := by
  have cancel (i j) {g : F[X]} (h : q i * q j * g = 0) : g = 0 :=
    (mul_eq_zero.1 h).resolve_left (mul_ne_zero (hq.monic i).ne_zero (hq.monic j).ne_zero)
  have corner : w 0 0 = 0 := hq.eq_zero_of_dvd (hw 0 0) fun i =>
    ⟨-(w 0 i.succ + w i.succ 0 + q i * w i.succ i.succ), by linear_combination h.diag i⟩
  have edge (j : Fin m) : w 0 j.succ + w j.succ 0 = 0 := hq.eq_zero_of_dvd (add_mem (hw _ _) (hw _ _)) fun i => by
    obtain rfl | ne := eq_or_ne i j
    · exact ⟨-w i.succ i.succ, mul_left_cancel₀ (hq.monic i).ne_zero (by linear_combination h.diag i - corner)⟩
    · exact (hq.coprime ne).dvd_of_dvd_mul_left
        ⟨-(w 0 i.succ + w i.succ 0 + q j * (w i.succ j.succ + w j.succ i.succ)),
          by linear_combination h.skew i j - 2 * corner⟩
  refine ⟨Fin.cases corner fun i => cancel i i ?_,
    Fin.cases (Fin.cases (by rw [corner, add_zero]) edge) fun i =>
      Fin.cases ((add_comm _ _).trans (edge i)) fun j => cancel i j ?_⟩
  · linear_combination h.diag i - corner - q i * edge i
  · linear_combination h.skew i j - 2 * corner - q i * edge i - q j * edge j

/-- The same for polynomials with vectors as coefficients: if (∑ₗ uₗ Bₗ)² annihilates a polynomial of degree below
dm, then on each of its coefficients the Bₗ have square zero and anticommute. -/
theorem isAlternating_of_curve [Infinite F] (B : Fin (m + 1) → End F V) (v : Fin (d * m) → V)
    (h : ∀ s, IsAlternating fun i j => xiCoeff q B s i (xiCoeff q B s j (curve v s))) (a : Fin (d * m)) :
    IsAlternating fun k l => B k (B l (v a)) := by
  have scalar (φ : Dual F V) : IsAlternating fun k l => φ (B k (B l (v a))) := by
    have polynomial (k l) : ∃ w ∈ degreeLT F (d * m), ∀ b : Fin (d * m), w.coeff b = φ (B k (B l (v b))) :=
      ((degreeLTEquiv F (d * m)).surjective fun b => φ (B k (B l (v b)))).elim fun w hw => ⟨w, w.2, congrFun hw⟩
    choose w degree coeffs using polynomial
    have value (s i j) : (w 0 0 + q j * w 0 j.succ + q i * (w i.succ 0 + q j * w i.succ j.succ)).eval s =
        φ (xiCoeff q B s i (xiCoeff q B s j (curve v s))) := by
      have each (k l) : (w k l).eval s = φ (B k (B l (curve v s))) := by
        simp [eval_eq_sum_of_mem_degreeLT (degree k l), coeffs, curve, mul_comm]
      simp only [xiCoeff, eval_add, eval_mul, each, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
        smul_eq_mul]
      ring
    have zero := hq.isAlternating degree
      ⟨fun i => Polynomial.funext fun s => by rw [value, (h s).diag, map_zero, eval_zero],
        fun i j => Polynomial.funext fun s => by
          rw [eval_add, value, value, ← map_add, (h s).skew, map_zero, eval_zero]⟩
    exact ⟨fun l => by rw [← coeffs, zero.diag, coeff_zero],
      fun k l => by rw [← coeffs, ← coeffs, ← coeff_add, zero.skew, coeff_zero]⟩
  have separate {x : V} := (forall_dual_apply_eq_zero_iff F x).1
  exact ⟨fun l => separate fun φ => (scalar φ).diag l,
    fun k l => separate fun φ => (map_add φ _ _).trans ((scalar φ).skew k l)⟩

end IsCoprimeFamily
end Froberg
