import LayoutProtocol.ShiftedPointTest
import LayoutProtocol.LayoutKnowledge
import LayoutProtocol.VerifierKnowsDefs
/-! Two joins. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
section
variable {F B K W L G V J I V' St Pt Ω : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype V'] [Fintype St] [Fintype Pt] [Fintype Ω] {s dd dl μ k₀ t : ℕ}
  (x : First B K W L G V s dd) (y : Layout F B J μ k₀) (n : Inner F K W J I V' dl)
  (τ : K →ₗ[B] B) (𝓘 : Finset W) (iM : W) (pt : St × Pt ↪ B) (draw : Ω → Coin7 St Pt t)
  (Xt N : K[X]) (Ys : Fin s → B[X])
lemma off_comap {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) {ε : ℝ} {P : β → Prop} (h : Off ε P) :
    Off ε fun a => P (e a) := off_iff.2 ((Pr_equiv e fun b => ¬ P b).trans_le (off_iff.1 h))
theorem knows_spec (h1 : Xt.Monic) (h2 : Xt.natDegree = s) (hN : N.Monic) (hs : s ≤ N.natDegree)
    (hY : ∀ j, (Ys j).degree = (N.natDegree - s + j : ℕ)) (hk : s ≤ μ * k₀) (hμ : 1 ≤ μ) {As p e : ℕ} {ε : ℕ → ℝ}
    (H : Knows x y n τ 𝓘 iM pt draw As p e ε) : KnowsS x y n τ 𝓘 iM pt draw Xt N Ys As p e ε := by
  intro U
  obtain ⟨e1, he1⟩ := LayerProofs.spec_mod x.Xb x.Xb_deg Xt h1 h2
  refine (off_comap (e1.prodCongr (Equiv.refl _)) (H U)).mono le_rfl fun o' H => ⟨(e1 o'.1, o'.2), he1 _, rfl, fun η hη => ?_⟩
  obtain ⟨w, H⟩ := H (AdjoinRoot.mk _ η)
  obtain ⟨e6, he6⟩ := LayerProofs.spec_gam (e1 o'.1) N hN hs Ys hY
  refine ⟨w, H.mono le_rfl fun l H P₁ => (H P₁).mono le_rfl fun r₁ H P₂ => (H P₂).mono le_rfl fun r₂ H P₃ =>
    (H P₃).mono le_rfl fun r₃ H v v₀ => ?_⟩
  obtain ⟨Y, H⟩ := H v v₀
  refine ⟨fun c => Y (c.1, c.2.1, e6 c.2.2) - piX τ (pol (e6 c.2.2) * η /ₘ Mod (e1 o'.1)),
    (off_comap (((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr e6)).prodCongr (Equiv.refl _)) H).mono le_rfl
      fun c H z 𝒜 hp => ?_⟩
  have E : ∀ a u, ST x y n τ 𝓘 iM N Ys (e1 o'.1, o'.2) η (r₁, r₂, r₃) c z a u ↔
      Agr x y n τ 𝓘 iM (e1 o'.1, o'.2) (AdjoinRoot.mk _ η) (r₁, r₂, r₃) ((c.1.1, c.1.2.1, e6 c.1.2.2), c.2)
        (z + shift τ (e1 o'.1) (e6 c.1.2.2) η (y.m c.1.1.1)) a u := fun a u =>
    LayerProofs.spec_test x (e1 o'.1, o'.2) τ hN _ η _ (he6 _) _ _ z a u
  obtain ⟨a1, a2, a3, a4⟩ := H (z + shift τ (e1 o'.1) (e6 c.1.2.2) η (y.m c.1.1.1)) 𝒜 (hp.trans_le (Pr_mono fun ω h =>
    ⟨(LayerProofs.spec_checks y n hk τ _ _ hη _ _ _ _ _ _ _ _ _ z).2 h.1, fun a ha => ⟨(h.2 a ha).1, (E _ _).1 (h.2 a ha).2⟩⟩))
  refine ⟨a1, a2.trans (card_le_card fun a ha => ?_), fun T hT u hu => a3 T hT u fun a ha => (E _ _).1 (hu a ha), ?_⟩
  · simp only [mem_filter] at ha ⊢
    exact ⟨ha.1, ha.2.1, (E _ _).2 ha.2.2⟩
  · have hm := (LayerProofs.theta_mult (K := K) y hμ).monic c.1.1
    have a5 : (z + shift τ (e1 o'.1) (e6 c.1.2.2) η (y.m c.1.1.1)) /ₘ y.m c.1.1.1 =
      Y (c.1.1, c.1.2.1, e6 c.1.2.2) + ∑ i : 𝓘, c.2 i • w i := a4
    rw [add_divByMonic, shift, mul_divByMonic_cancel_left _ hm] at a5
    linear_combination a5
end
variable {F B E : Type} [Field F] [Field B] [Algebra F B] [Fintype F] [Fintype B] [Fintype E] {μ k₀ : ℕ}
lemma cardLT (R : Type) [Field R] [Fintype R] (n : ℕ) : Nat.card (degreeLT R n) = Nat.card R ^ n := by
  rw [Nat.card_congr (degreeLTEquiv R n).toEquiv, Nat.card_fun, Nat.card_fin]
/-- Every tuple of bit rows of degree below k₀ is the tuple of components of a row of degree below μ * k₀. -/
theorem rows_onto (e : Basis E F B) (y : Layout F B (E × Fin μ) μ k₀)
    (hy : ∀ f : B[X], f = ∑ j : E × Fin μ, C (e j.1) * X ^ (j.2 : ℕ) * y.lift (y.cmp f j))
    (w : E × Fin μ → F[X]) (hw : ∀ j, (w j).degree < k₀) :
    ∃ f : B[X], f.degree < (μ * k₀ : ℕ) ∧ ∀ j, y.pr (y.cmp f j) = w j := by
  let g : degreeLT B (μ * k₀) → (E × Fin μ → degreeLT F k₀) := fun f j =>
    ⟨y.cmp f j, mem_degreeLT.2 (y.cmp_deg j f k₀ (mem_degreeLT.1 f.2))⟩
  have hi : Function.Injective g := fun a b h => Subtype.ext (by
    rw [hy a.1, hy b.1]
    exact sum_congr rfl fun j _ => by rw [show y.cmp a.1 j = y.cmp b.1 j from congrArg Subtype.val (congrFun h j)])
  have : Finite (degreeLT F k₀) := Finite.of_equiv _ (degreeLTEquiv F k₀).toEquiv.symm
  have hb := hi.bijective_of_nat_card_le (by
    rw [Nat.card_fun, cardLT, cardLT, Nat.card_congr e.equivFun.toEquiv, Nat.card_fun, Nat.card_prod, Nat.card_fin,
      ← pow_mul, ← pow_mul]
    exact le_of_eq (by congr 1; ring))
  obtain ⟨f, hf⟩ := hb.2 fun j => ⟨w j, mem_degreeLT.2 (hw j)⟩
  refine ⟨f, mem_degreeLT.1 f.2, fun j => ?_⟩
  have : y.cmp f.1 j = w j := congrArg Subtype.val (congrFun hf j)
  rw [this, y.pr_fix _ (hw j)]
end ClaimLayer.LayerProofs
