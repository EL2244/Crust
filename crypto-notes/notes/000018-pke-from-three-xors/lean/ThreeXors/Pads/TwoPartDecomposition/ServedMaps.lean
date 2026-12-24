import Foundations.Bits.Degree
import Foundations.Math.BorderedDet
import Foundations.Extra

/-! # Good functions and the determinant step

The tools for Lemma 17.7. A function is G-good (`Served`) if its product with any monomial of degree G in `u` is visible
to the referee, up to terms of degree at most G. Good functions are closed under sums and linear maps, and a determinant
yields new ones (`Served.step`, which is Step 1 of the paper's proof). -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

open Polynomial

variable {J T W R : Type} [Finite J] [CommRing R] [Algebra F2 R] [Add W]

/-- The function `l` is `G`-good for `B`, as in the proof of Lemma 17.7. Its product with any monomial of degree `G` in
`u` is a function of `(u, w + B t u)`, up to terms of degree at most `G` in `u`. If `l` is linear in `u`, then this
bound is one less than the trivial one. -/
def Served (B : T → (J → F2) → W) (G : ℕ) (l : T → (J → F2) → R) : Prop :=
  ∀ S : Finset J, S.card = G → ∃ V : (J → F2) → W → R,
    ∀ t w, DegLE (fun u => V u (w + B t u) + l t u * algebraMap F2 R (monom S u)) G

variable {B : T → (J → F2) → W}

omit [Add W] in
theorem degLE_algebraMap_monom {d : ℕ} {S : Finset J} (h : S.card ≤ d) :
    DegLE (fun u => algebraMap F2 R (monom S u)) d :=
  (degLE_monom h).linearMap (Algebra.linearMap F2 R)

/-- The degree can be raised, by multiplying with the remaining bits of the monomial. -/
theorem Served.mono {G G' : ℕ} {l : T → (J → F2) → R} (h : Served B G l) (hG : G ≤ G') :
    Served B G' l := by
  classical
  intro S hS
  obtain ⟨S₀, hS₀, hcard⟩ := Finset.exists_subset_card_eq (hG.trans hS.ge)
  obtain ⟨V, hV⟩ := h S₀ hcard
  refine ⟨fun u w => V u w * algebraMap F2 R (monom (S \ S₀) u), fun t w => ?_⟩
  have hdeg := (hV t w).mul (degLE_algebraMap_monom (S := S \ S₀) le_rfl)
  rw [Finset.card_sdiff_of_subset hS₀, hcard, hS, Nat.add_sub_cancel' hG] at hdeg
  refine hdeg.congr fun u => ?_
  rw [add_mul, mul_assoc, ← map_mul, ← monom_union, Finset.union_sdiff_of_subset hS₀]

theorem Served.zero (G : ℕ) : Served B G (fun _ _ => (0 : R)) :=
  fun _ _ => ⟨fun _ _ => 0, fun _ _ => (DegLE.const 0).congr fun _ => by simp⟩

/-- The change that adding `B t u` makes to a function of the masking string is 0-good. This covers the outputs of `B`
themselves. -/
theorem Served.of_eq {l : T → (J → F2) → R} (V : W → R) (h : ∀ t u w, V (w + B t u) + l t u = V w) :
    Served B 0 l := by
  intro S hS
  obtain rfl := Finset.card_eq_zero.1 hS
  exact ⟨fun _ => V, fun t w => (DegLE.const (V w)).congr fun u => by simp [monom, h]⟩

theorem Served.add {G : ℕ} {l l' : T → (J → F2) → R} (h : Served B G l) (h' : Served B G l') :
    Served B G (fun t u => l t u + l' t u) := by
  intro S hS
  obtain ⟨V, hV⟩ := h S hS
  obtain ⟨V', hV'⟩ := h' S hS
  exact ⟨fun u w => V u w + V' u w, fun t w => ((hV t w).add (hV' t w)).congr fun u => by ring⟩

theorem Served.sum {ι : Type} {G : ℕ} (s : Finset ι) {l : ι → T → (J → F2) → R}
    (h : ∀ i ∈ s, Served B G (l i)) : Served B G (fun t u => ∑ i ∈ s, l i t u) := by
  induction s using Finset.cons_induction with
  | empty => exact Served.zero G
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    exact (h i (Finset.mem_cons_self _ _)).add (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

/-- A fixed linear map sends good functions to good functions. -/
theorem Served.map {R' : Type} [CommRing R'] [Algebra F2 R'] {G : ℕ} {l : T → (J → F2) → R}
    (h : Served B G l) (ρ : R →ₗ[F2] R') : Served B G (fun t u => ρ (l t u)) := by
  intro S hS
  obtain ⟨V, hV⟩ := h S hS
  refine ⟨fun u w => ρ (V u w), fun t w => ((hV t w).linearMap ρ).congr fun u => ?_⟩
  simp only [map_add, mul_comm _ (algebraMap _ _ _), ← Algebra.smul_def, map_smul]

/-- The degree of each coefficient of a bordered determinant is bounded by the sum of the column degrees. -/
private theorem degLE_coeff_det_bordered {ι : Type} [Fintype ι] [DecidableEq ι] {G : ℕ}
    {π a b : ι → (J → F2) → R} {v : ι → ι → (J → F2) → R} {c : (J → F2) → R}
    (hπ : ∀ r, DegLE (π r) G) (hv : ∀ r s, DegLE (v r s) G) (ha : ∀ s, DegLE (a s) G)
    (hb : ∀ r, DegLE (b r) (G + 1)) (hc : DegLE c (G + 1)) (k : ℕ) :
    DegLE (fun u => (bordered (π · u) (v · · u) (a · u) (b · u) (c u)).det.coeff k)
      ((Fintype.card ι + 1) * G + 1) := by
  have hC {d : ℕ} {f : (J → F2) → R} (hf : DegLE f d) : DegLE (fun u => C (f u)) d :=
    hf.linearMap ((Polynomial.monomial 0).restrictScalars F2)
  have hdiag (r s : ι) : DegLE (fun u => if r = s then C (π r u) * X else 0) G := by
    split_ifs
    · exact (hC (hπ r)).linearMap (LinearMap.mulRight F2 X)
    · exact .const 0
  -- The first column has degree G + 1, and the others have degree G.
  have hdet := degLE_det (fun s : Option ι => s.elim (G + 1) fun _ => G)
    (A := fun u => bordered (π · u) (v · · u) (a · u) (b · u) (c u)) (by
      rintro (_ | r) (_ | s)
      · exact hC hc
      · exact hC (ha s)
      · exact hC (hb r)
      · exact (hdiag r s).add (hC (hv r s)))
  refine (hdet.linearMap ((lcoeff R k).restrictScalars F2)).mono (le_of_eq ?_)
  simp [Fintype.sum_option]
  ring

/-- Step 1 in the proof of Lemma 17.7. If the products `A r * Γ s` are good after `μ` is added on the diagonal, and the
products `e * Γ s` are good, then `μ` is good in a higher degree. Column operations remove the products from a visible
determinant. One of its coefficients then contains `μ ^ 2 ^ n * e u`, from which `ρ p` recovers `μ * u p`. -/
theorem Served.step {n G : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι + 1 = 2 * 2 ^ n)
    (e : (J → F2) → R) (he : DegLE e 1) (ρ : J → R →ₗ[F2] R)
    (hρ : ∀ p μ u, ρ p (μ ^ 2 ^ n * e u) = μ * algebraMap F2 R (u p))
    (A : ι → (J → F2) → R) (hA : ∀ r, DegLE (A r) 1) (Γ : ι → T → R) (μ : T → (J → F2) → R)
    (h₁ : ∀ r s, Served B G fun t u => A r u * Γ s t + if r = s then μ t u else 0)
    (h₂ : ∀ s, Served B G fun t u => e u * Γ s t) :
    Served B (2 * 2 ^ n * G + 1) μ := by
  classical
  intro S hS
  -- Split the monomial into 2 * 2 ^ n parts π of G bits each, and one further bit p.
  have hι' : Fintype.card (Option ι) = 2 * 2 ^ n := Fintype.card_option.trans hι
  obtain ⟨P, Q, hP, hQ, hprod⟩ := exists_monom_eq_prod (Option ι) (s := G) (S := S) (by rw [hι', hS]; omega)
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 (show Q.card = 1 by rw [hι', hS] at hQ; omega)
  let π : Option ι → (J → F2) → R := fun i u => algebraMap F2 R (monom (P i) u)
  have hπ (i : Option ι) : DegLE (π i) G := degLE_algebraMap_monom (hP i).le
  choose V hV using fun r s => h₁ r s (P (some r)) (hP _)
  choose V' hV' using fun s => h₂ s (P none) (hP _)
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = 2 ^ n := ⟨2 ^ n - 1, Nat.sub_add_cancel Nat.one_le_two_pow⟩
  have hcard : Fintype.card ι = 2 ^ n + k := by omega
  -- The visible function comes from the coefficient k = 2 ^ n - 1 of the determinant of a matrix with visible entries.
  refine ⟨fun u ζ => ρ p ((bordered (fun r => π (some r) u) (V · · u ζ) (V' · u ζ)
    (fun r => π (some r) u * A r u) (π none u * e u)).det.coeff k), fun t w => ?_⟩
  -- The same determinant for the errors v and v' has low degree.
  have hΔ := degLE_coeff_det_bordered (fun r => hπ (some r)) (hV · · t w) (hV' · t w)
    (fun r => (hπ (some r)).mul (hA r)) ((hπ none).mul he) k
  rw [hι] at hΔ
  refine (hΔ.linearMap (ρ p)).congr fun u => ?_
  beta_reduce
  set v : ι → ι → R := fun r s =>
    V r s u (w + B t u) + (A r u * Γ s t + if r = s then μ t u else 0) * π (some r) u
  set v' : ι → R := fun s => V' s u (w + B t u) + e u * Γ s t * π none u
  have hv : (V · · u (w + B t u)) =
      fun r s => v r s + (π (some r) u * A r u * Γ s t + if r = s then π (some r) u * μ t u else 0) := by
    ext r s
    have h := ZModModule.add_self ((A r u * Γ s t + if r = s then μ t u else 0) * π (some r) u)
    simp only [v]
    split_ifs at h ⊢ <;> linear_combination -h
  have hv' : (V' · u (w + B t u)) = fun s => v' s + π none u * e u * Γ s t := by
    ext s
    simp only [v']
    linear_combination -ZModModule.add_self (e u * Γ s t * π none u)
  -- Column operations show that the two differ by a shift of the variable by μ. In the coefficient k this adds only μ ^
  -- 2 ^ n times the leading coefficient, which ρ p sends to μ times the monomial.
  have htop : μ t u ^ 2 ^ n * (π none u * e u * ∏ r, π (some r) u) =
      (∏ i, monom (P i) u) • (μ t u ^ 2 ^ n * e u) := by
    rw [Algebra.smul_def, map_prod, Fintype.prod_option]
    ring
  have hmono : (∏ i, monom (P i) u) • (μ t u * algebraMap F2 R (u p)) = μ t u * algebraMap F2 R (monom S u) := by
    rw [Algebra.smul_def, mul_left_comm, ← map_mul, hprod, monom, Finset.prod_singleton]
  rw [hv, hv', det_bordered_shift, coeff_taylor_two_pow hk (hcard ▸ natDegree_det_bordered ..), ← hcard,
    coeff_det_bordered, map_add, htop, map_smul, hρ, hmono, add_add_cancel_right]

end Pke.NormalForm
