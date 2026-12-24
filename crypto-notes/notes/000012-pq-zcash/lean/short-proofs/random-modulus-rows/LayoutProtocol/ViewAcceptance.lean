import LayoutProtocol.TwoWitnessPlan
/-! The view is accepted; plain coins exist. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
variable {F B K W L G V J I V' N N' Sy Bx E : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype Sy] [Fintype Bx] [Fintype E] {s dd dl μ k₀ t' : ℕ}
variable {x : First B K W L G V s dd} {y : Layout F B J μ k₀} {a : Arith K W J I V' N N' Sy Bx dl}
  (P : Plan x y a E t')

theorem view_accepts (n : Inner F K W J I V' dl) (hn : a.Gives n) (τ : K →ₗ[B] B) (𝓘 : Finset W) (iM : W)
    (o : Coin1 K V s) (l : V' → K) (r : K × K × K) (c : Coin6 F B K 𝓘 s) (T : Finset B)
    (h1 : ∀ a ∈ T, (Mod o.1).eval (algebraMap B K a) ≠ 0)
    (f : W → B[X]) (hf : P.Holds n f) (M : P.Tape) :
    let v := fullView x y n τ 𝓘 iM o l r c T fun i => f i + pol (M.1 i)
    ∃ P₁ P₂ P₃ : K[X], v.1 = (fun z => P₁.eval z, fun z => P₂.eval z, fun z => P₃.eval z) ∧
      Checks y n l P₁ P₂ P₃ r v.2.1.1 v.2.1.2 c.1.1.1 c.1.2.1 v.2.2.2.1 ∧
      ∀ z : T, Agr x y n τ 𝓘 iM o v.2.2.1 r c v.2.2.2.1 z (v.2.2.2.2 z) := by
  obtain ⟨hd, hw, h0⟩ := honest_rows P n hn f hf M
  set g : W → B[X] := fun i => f i + pol (M.1 i)
  obtain ⟨P₁, d1, e1⟩ := sum_poly (n.D 1) fun b => sum_poly (n.D 2) fun c => n.deg0 (y.pp g) l b c
  obtain ⟨P₂, d2, e2⟩ := sum_poly (n.D 2) fun c => n.deg1 (y.pp g) l r.1 c
  obtain ⟨P₃, d3, e3⟩ := n.deg2 (y.pp g) l r.1 r.2.1
  obtain ⟨a1, a2⟩ := honest_agrees (t := AdjoinRoot.root (Mod o.1)) (ψ := x.ψ o) (m := y.m c.1.1.1)
    (δ := finrank F K * μ) g hd (by rw [Layout.m, lift_deg, c.1.1.2])
    (R'_deg y 𝓘 iM (n.γ r + c.1.2.1 • n.γ0 r) c.1.1 c.2) (piOf τ o.1 c.1.2.2)
  refine ⟨P₁, P₂, P₃, by simp only [fullView, e1, e2, e3], ⟨d1, d2, d3, comb_deg _ fun i j => y.pr_deg _,
    comb_deg _ fun i j => y.pr_deg _, a1, ?_, ?_, ?_, ?_, ?_⟩, fun z => a2 z ((free_iff _ _).2 (h1 z z.2))⟩
  · simp only [e1, n.grid, h0, zero_add, hw _]
  · simp only [e1, e2]
  · simp only [e2, e3]
  · rw [e3]; exact n.last _ l r
  · simp only [fullView, view]
    rw [zOf, rd_R, comb_lin, pp_eq y hd]

theorem coins_exist (κ : Basis L B K) (l₀ : L) (hq : 2 * Fintype.card B < Fintype.card K) (𝓘 : Finset W)
    (D : Fin 3 → Finset K) (hD : ∀ i, #(D i) < Fintype.card K) :
    ∃ (τ : K →ₗ[B] B) (κs : K) (o : Coin1 K V s) (r : K × K × K) (c : Coin6 F B K 𝓘 s),
      (∀ l, τ (κ l * κs) = if l = l₀ then 1 else 0) ∧ (∀ i, co r i ∉ D i) ∧ NoRoot B o.1 ∧
      CoprimeCoords κ τ κs o.1 c.1.2.2 := by
  have : Module.Finite F K := Module.Finite.of_finite
  have hκ : ∀ l, κ.coord l₀ (κ l * 1) = if l = l₀ then 1 else 0 := fun l => by
    simp [Finsupp.single_apply]
  have ex : ∀ {α : Type} [Fintype α] [Nonempty α] {p : α → Prop}, Pr (fun a => ¬ p a) < 1 → ∃ a, p a :=
    fun {α} _ _ p h => by
      by_contra hn
      simp [Pr, not_exists.1 hn] at h
  have hq' : (2 * Fintype.card B : ℝ) < Fintype.card K := by exact_mod_cast hq
  have hQ := Q_gt (B := B)
  obtain ⟨c, hc⟩ := ex ((plain_root (B := B) (K := K) (s := s)).trans_lt ((div_lt_one (by linarith)).2 (by linarith)))
  obtain ⟨π₀, hπ⟩ := ex ((plain_coprime κ _ l₀ 1 hκ (by omega) c).trans_lt
    ((div_lt_one (by linarith)).2 (by linarith)))
  choose r _ hr using fun i => exists_mem_notMem_of_card_lt_card (t := univ) (hD i)
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element_of_finite_top F K
  exact ⟨_, 1, (c, 0), (r 0, r 1, r 2), ((⟨θ, (Field.primitive_element_iff_minpoly_natDegree_eq F θ).1 hθ⟩, 0, π₀), 0),
    hκ, fun i => by fin_cases i <;> exact hr _, hc, hπ⟩

theorem zero_knowledge_sizes : ∀ r ∈ [(4, 20, 1624, 40, 640), (8, 16, 1620, 59, 860), (4, 20, 1624, 39, 639), (8, 16, 1620, 57, 895)],
    let (μ, t', k₀, t, s) := r
    t ≤ μ * t' ∧ t + 128 ≤ k₀ ∧ 2 * s + t ≤ μ * k₀ ∧ t' + 2 ≤ k₀ := by decide
end ClaimLayer.LayerProofs
