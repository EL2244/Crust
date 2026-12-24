import AESIndependence.Angles.Characters
import AESIndependence.Angles.CosineRules
import Shared.Probability.Uniform

/-!
# Orbits of characters

This is the toy of Section 3 in general form (Lemma 8.3), and the source of almost all small cosines. Take a random
subgroup of a group of commuting involutions. Suppose that every character is either untouched, being trivial on all
these subgroups, or escapes the random one with probability at most `p`. Then the average over the random subgroup keeps
at most a fraction `p` of the squared length, apart from the untouched components.
-/

noncomputable section
namespace AESIndependence
open Subgroup (normalizer)
open scoped RealInnerProductSpace

variable {A G H E ι κ : Type} [AddCommGroup A] [Finite A] [Group G] [Group H] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {X Y X' Y' U : Subgroup G} {p p' : ℝ} {f : E}

/-- The group that the conjugates of `X` by elements of `Y` generate. -/
def conjugates (X Y : Subgroup G) : Subgroup G := Subgroup.closure {g | ∃ x ∈ X, ∃ y ∈ Y, y⁻¹ * x * y = g}

theorem conj_mem_conjugates {x y : G} (hx : x ∈ X) (hy : y ∈ Y) : y⁻¹ * x * y ∈ conjugates X Y :=
  Subgroup.subset_closure ⟨x, hx, y, hy, rfl⟩

theorem conjugates_le : conjugates X Y ≤ U ↔ ∀ x ∈ X, ∀ y ∈ Y, y⁻¹ * x * y ∈ U :=
  ⟨fun h _ hx _ hy => h (conj_mem_conjugates hx hy),
    fun h => (Subgroup.closure_le _).2 (by rintro _ ⟨x, hx, y, hy, rfl⟩; exact h x hx y hy)⟩

theorem le_conjugates : X ≤ conjugates X Y := fun x hx => by simpa using conj_mem_conjugates hx Y.one_mem

theorem le_normalizer_of_conj (h : ∀ x ∈ X, ∀ y ∈ Y, y * x * y⁻¹ ∈ X) : Y ≤ normalizer X :=
  Subgroup.le_normalizer_iff.2 fun y hy x hx => h x hx y hy

theorem le_normalizer_conjugates : Y ≤ normalizer (conjugates X Y) := le_normalizer_of_conj fun g hg z hz =>
  (conjugates_le (U := (conjugates X Y).comap (MulAut.conj z).toMonoidHom)).2 (fun x hx y hy => by
    show z * _ * z⁻¹ ∈ conjugates X Y
    simpa [mul_assoc] using conj_mem_conjugates hx (mul_mem hy (inv_mem hz))) hg

variable [Finite G] [Finite H]

/-- **Lemma 8.3, for a random subgroup.** Suppose that each character that is not trivial on `B` is trivial on `X i`
with probability at most `p`. Then the average over `X i` does the work of that over `B`, up to the fraction `p`. -/
theorem OrthRep.ex_sq_norm_avg_le (ρ : OrthRep G E) (N : Involutions A G) (B : Set A) (μ : Law ι) (X : ι → Subgroup G)
    (escape : ∀ χ : Character A, (∃ a ∈ B, χ a ≠ 0) → (μ.pr fun i => ∀ a, N a ∈ X i → χ a = 0) ≤ p) (f : E) :
    (μ.ex fun i => ‖ρ.avg (X i) f‖ ^ 2) ≤ p * ‖f‖ ^ 2 + (1 - p) * ‖ρ.avg (N.span B) f‖ ^ 2 := by
  classical
  let _ := Fintype.ofFinite A
  calc (μ.ex fun i => ‖ρ.avg (X i) f‖ ^ 2)
      ≤ μ.ex fun i => ∑ χ : Character A, if ∀ a ∈ {a | N a ∈ X i}, χ a = 0 then ‖ρ.component N χ f‖ ^ 2 else 0 :=
        μ.ex_mono fun i => (ρ.sq_norm_avg_anti (N.span_le.2 fun _ h => h) f).trans
          (ρ.sq_norm_avg_span N {a | N a ∈ X i} f).le
    _ ≤ _ := by
      rw [μ.ex_sum, ρ.sq_norm_avg_span, ← ρ.sum_sq_norm_component N f, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun χ _ => ?_
      have weight := sq_nonneg ‖ρ.component N χ f‖
      rw [μ.ex_ite]
      split_ifs with untouched
      · linarith [mul_le_mul_of_nonneg_right (μ.pr_le_one fun i => ∀ a ∈ {a | N a ∈ X i}, χ a = 0) weight]
      · have rare : (μ.pr fun i => ∀ a ∈ {a | N a ∈ X i}, χ a = 0) ≤ p :=
          escape χ (by simpa using untouched)
        linarith [mul_le_mul_of_nonneg_right rare weight]

/-- The same for a random conjugate of `X`. -/
theorem OrthRep.ex_sq_norm_avg_map_le (ρ : OrthRep G E) (N : Involutions A G) (B : Set A) (μ : Law ι) (y : ι → G)
    (escape : ∀ χ : Character A, (∃ a ∈ B, χ a ≠ 0) → (μ.pr fun i => ∀ a, y i * N a * (y i)⁻¹ ∈ X → χ a = 0) ≤ p)
    (f : E) : (μ.ex fun i => ‖ρ.avg X (ρ (y i) f)‖ ^ 2) ≤ p * ‖f‖ ^ 2 + (1 - p) * ‖ρ.avg (N.span B) f‖ ^ 2 := by
  refine le_trans (μ.ex_congr fun i => ?_).le
    (ρ.ex_sq_norm_avg_le N B μ (fun i => X.comap (MulAut.conj (y i)).toMonoidHom) escape f)
  rw [ρ.avg_conj (X := X.comap (MulAut.conj (y i)).toMonoidHom) fun _ => Iff.rfl, ρ.norm_map]

/-- **Lemma 8.3, for a fixed vector.** Let the random element `y i` fix `f`. If `f` is almost fixed by `X`, then it is
almost fixed by the larger group over which the conjugates of `X` are spread. -/
theorem OrthRep.sq_norm_avg_le_of_characters (ρ : OrthRep G E) (N : Involutions A G) (B : Set A) (μ : Law ι) (y : ι → G)
    (escape : ∀ χ : Character A, (∃ a ∈ B, χ a ≠ 0) → (μ.pr fun i => ∀ a, y i * N a * (y i)⁻¹ ∈ X → χ a = 0) ≤ p)
    (fixed : ∀ i, ρ (y i) f = f) : ‖ρ.avg X f‖ ^ 2 ≤ p * ‖f‖ ^ 2 + (1 - p) * ‖ρ.avg (N.span B) f‖ ^ 2 := by
  simpa only [fixed, μ.ex_const] using ρ.ex_sq_norm_avg_map_le N B μ y escape f

/-- `Y` spreads `X` out. Apart from what all the `Y`-conjugates of `X` fix, the average over a random one of them keeps
at most a fraction `p` of the squared length. -/
def Spreads (X Y : Subgroup G) (p : ℝ) : Prop :=
  ∀ ⦃E : Type⦄ [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : OrthRep G E) (f : E), ρ.avg (conjugates X Y) f = 0 →
    ((unif Y).ex fun y => ‖ρ.avg X (ρ y f)‖ ^ 2) ≤ p * ‖f‖ ^ 2

namespace Spreads

theorem mono (h : Spreads X Y p) (hp : p ≤ p') : Spreads X Y p' := fun _ _ _ ρ f h0 => (h ρ f h0).trans (by gcongr)

/-- If some random element of `Y` spreads `X` out, then so does a uniform one. -/
theorem of_law (μ : Law ι) (y : ι → G) (mem : ∀ i, y i ∈ Y)
    (h : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : OrthRep G E) (f : E),
      ρ.avg (conjugates X Y) f = 0 → (μ.ex fun i => ‖ρ.avg X (ρ (y i) f)‖ ^ 2) ≤ p * ‖f‖ ^ 2) : Spreads X Y p := by
  intro E _ _ ρ f h0
  calc ((unif Y).ex fun z => ‖ρ.avg X (ρ z f)‖ ^ 2)
      = μ.ex fun i => (unif Y).ex fun z => ‖ρ.avg X (ρ (y i * z) f)‖ ^ 2 :=
        ((μ.ex_congr fun i => ex_unif_equiv (Equiv.mulLeft (⟨y i, mem i⟩ : Y))
          fun z : Y => ‖ρ.avg X (ρ z f)‖ ^ 2).trans (μ.ex_const _)).symm
    _ ≤ _ := by
      rw [Law.ex_comm]
      refine Law.ex_le_const _ fun z => ?_
      simpa only [ρ.mul_apply, ρ.norm_map] using
        h ρ (ρ z f) (by rw [ρ.avg_map_comm (le_normalizer_conjugates z.2), h0, map_zero])

theorem enlarge (h : Spreads X Y p) (hY : Y ≤ Y') (same : conjugates X Y' ≤ conjugates X Y) : Spreads X Y' p :=
  of_law (unif Y) (↑) (fun y => hY y.2) fun ρ f h0 => h ρ f (by rw [← ρ.avg_avg_of_ge same, h0, map_zero])

/-- **Lemma 8.3.** Let the `x k` be the elements of `X` and the `y i` those of `Y`, and let all the conjugates
`(y i)⁻¹ * x k * y i` be involutions `N (c i k)` of one commuting family. If every character is trivial either on all
the conjugates of `X` or on at most a fraction `p` of them, then `Y` spreads `X` out. -/
theorem of_characters (N : Involutions A G) (μ : Law ι) (x : κ → G) (y : ι → G) (c : ι → κ → A)
    (hX : ∀ g, g ∈ X ↔ ∃ k, x k = g) (hY : ∀ g, g ∈ Y ↔ ∃ i, y i = g) (conj : ∀ i k, x k * y i = y i * N (c i k))
    (escape : ∀ χ : Character A, (∃ i k, χ (c i k) ≠ 0) → (μ.pr fun i => ∀ k, χ (c i k) = 0) ≤ p) :
    Spreads X Y p := by
  refine of_law μ y (fun i => (hY _).2 ⟨i, rfl⟩) fun ρ f h0 => ?_
  have inside : conjugates X Y ≤ N.span {a | ∃ i k, c i k = a} := conjugates_le.2 fun _ hx _ hy => by
    obtain ⟨k, rfl⟩ := (hX _).1 hx
    obtain ⟨i, rfl⟩ := (hY _).1 hy
    rw [mul_assoc, conj, inv_mul_cancel_left]
    exact N.mem_span ⟨i, k, rfl⟩
  refine (ρ.ex_sq_norm_avg_map_le (p := p) N {a | ∃ i k, c i k = a} μ y ?_ f).trans ?_
  · rintro χ ⟨_, ⟨i, k, rfl⟩, ne⟩
    exact (μ.pr_mono fun i h k => h _ ((hX _).2 ⟨k, eq_mul_inv_of_mul_eq (conj i k)⟩)).trans (escape χ ⟨i, k, ne⟩)
  · rw [← ρ.avg_avg_of_ge inside, h0]
    simp

/-- Spreading bounds a cosine in every group in which `Y` acts on `X` as it does in `G`. -/
theorem cosLE_map (h : Spreads X Y p) (φ ψ : G →* H) (same : ∀ x y, ψ y * φ x * (ψ y)⁻¹ = φ (y * x * y⁻¹)) :
    CosLE (X.map φ ⊔ Y.map ψ) (X.map φ) (Y.map ψ) √p := by
  refine CosLE.symm <| .of_sq_norm_avg_le le_sup_right le_sup_left (Real.sqrt_nonneg p) fun ρ f hf h0 => ?_
  -- The average of `f` over the conjugates is fixed by both groups, and so is zero.
  have normal : Y.map ψ ≤ normalizer ((conjugates X Y).map φ) := le_normalizer_of_conj <| by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨_, (le_normalizer_conjugates hy x).1 hx, (same x y).symm⟩
  have zero : (ρ.comp φ).avg (conjugates X Y) f = 0 := by
    rw [ρ.avg_comp, ← hf.avg_eq, ← ρ.avg_sup normal,
      ← ρ.avg_avg_of_ge (sup_le_sup_right (Subgroup.map_mono le_conjugates) _), h0, map_zero]
  -- All conjugates of `X` keep the same share of `f`.
  have constant (y : Y) : ‖ρ.avg (X.map φ) (ρ (φ y) f)‖ = ‖ρ.avg (X.map φ) f‖ := by
    have central : φ y * ψ (y : G)⁻¹ ∈ Subgroup.centralizer (X.map φ : Set H) := by
      rintro _ ⟨x, -, rfl⟩
      rw [mul_assoc (φ y), eq_mul_of_mul_inv_eq (same x (y : G)⁻¹)]
      simp [mul_assoc]
    have := ρ.avg_map_comm (le_normalizer_of_commute (Y := .centralizer _) (fun x hx _ hy => hy x hx) central) f
    rw [ρ.mul_apply, hf _ ⟨_, inv_mem y.2, rfl⟩] at this
    rw [this, ρ.norm_map]
  have bound := h (ρ.comp φ) f zero
  simp only [ρ.avg_comp, ρ.comp_apply, constant, Law.ex_const] at bound
  refine bound.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rcases le_total p 0 with hp | hp
  exacts [hp.trans (sq_nonneg _), (Real.sq_sqrt hp).ge]

/-- **Lemma 8.3, as a cosine.** The squared cosine is at most the probability of escape. -/
theorem cosLE (h : Spreads X Y p) : CosLE (X ⊔ Y) X Y √p := by
  simpa only [Subgroup.map_id] using h.cosLE_map (.id G) (.id G) fun _ _ => rfl

end Spreads
end AESIndependence
