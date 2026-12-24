import LayoutProtocol.StrategyDefs
import LayoutProtocol.CertifiedRowKnowledge
import LayoutProtocol.MaskHiding
/-! Column knowledge, soundness and completeness for strategies. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
variable {F B K W L G V J I V' St Pt Ω : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype V'] [Fintype St] [Fintype Pt] [Fintype Ω] {s dd dl μ k₀ t : ℕ}

lemma Pr_guard {α : Type} [Fintype α] {ε : ℝ} (h0 : 0 ≤ ε) {P : α → Prop} :
    Pr (fun a => Off ε P ∧ ¬ P a) ≤ ε := by
  by_cases h : Off ε P
  · exact (Pr_mono fun _ h => h.2).trans (off_iff.1 h)
  · rwa [Pr_false fun _ h' => h h'.1]

lemma guard {α : Type} [Fintype α] {ε : ℝ} {P : α → Prop} (h : Off ε P) {a : α} (h' : ¬ (Off ε P ∧ ¬ P a)) :
    P a := by_contra fun c => h' ⟨h, c⟩

theorem knows_CK {x : First B K W L G V s dd} {y : Layout F B J μ k₀} {n : Inner F K W J I V' dl}
    {τ : K →ₗ[B] B} {𝓘 : Finset W} {iM : W} {pt : St × Pt ↪ B} {draw : Ω → Coin7 St Pt t} {As p e : ℕ}
    {ε : ℕ → ℝ} (h : Knows x y n τ 𝓘 iM pt draw As p e ε) (h0 : ∀ i, 0 ≤ ε i) (hΔ : Delta (μ * k₀) p e ≤ As) :
    CK x y n τ 𝓘 iM pt draw p e ε := by
  let G6 := fun U o η l P₁ r₁ P₂ r₂ P₃ r₃ v v₀ c => ∀ (z : B[X]) (𝒜 : Finset B),
    ε 7 < Pr (Acc x y n τ 𝓘 iM pt draw ⟨o, η, l, P₁, r₁, P₂, r₂, P₃, r₃, v, v₀, c, z⟩ U 𝒜) →
      n.Wit (Dec x y n τ 𝓘 iM pt p e ⟨o, η, l, P₁, r₁, P₂, r₂, P₃, r₃, v, v₀, c, z⟩ 𝒜 fun a => U a)
  let G5 := fun U o η l P₁ r₁ P₂ r₂ P₃ r₃ => ∀ v v₀, Off (ε 6) (G6 U o η l P₁ r₁ P₂ r₂ P₃ r₃ v v₀)
  let G4 := fun U o η l P₁ r₁ P₂ r₂ => ∀ P₃, Off (ε 5) (G5 U o η l P₁ r₁ P₂ r₂ P₃)
  let G3 := fun U o η l P₁ r₁ => ∀ P₂, Off (ε 4) (G4 U o η l P₁ r₁ P₂)
  let G2 := fun U o η l => ∀ P₁, Off (ε 3) (G3 U o η l P₁)
  let G1 := fun U o => ∀ η, Off (ε 2) (G2 U o η)
  have H : ∀ U, Off (ε 1) (G1 U) := fun U => (h U).mono le_rfl fun o h η => by
    obtain ⟨w, h⟩ := h η
    refine h.mono le_rfl fun l h P₁ => (h P₁).mono le_rfl fun r₁ h P₂ => (h P₂).mono le_rfl
      fun r₂ h P₃ => (h P₃).mono le_rfl fun r₃ h v v₀ => ?_
    obtain ⟨Y, h⟩ := h v v₀
    refine h.mono le_rfl fun c h z 𝒜 H => ?_
    obtain ⟨h1, h2, h3, -⟩ := h z 𝒜 H
    set u' : B → W → B := fun a => if h : a ∈ 𝒜 then U a else 0 with hu
    have e1 : ∀ a ∈ 𝒜, u' a = U a := fun a ha => dif_pos ha
    set T := {a ∈ univ.map pt | a ∈ 𝒜 ∧ Agr x y n τ 𝓘 iM o η (r₁, r₂, r₃) c z a (u' a)} with hT
    have d := h3 T (filter_subset _ _) u' (fun a ha => (mem_filter.1 ha).2.2) (by
      rw [filter_false_of_mem fun a ha => not_not.2 (e1 a (mem_filter.1 ha).2.1), card_empty, zero_add]
      refine (hΔ.trans h2).trans (card_le_card fun a ha => ?_)
      simp only [hT, mem_filter] at ha ⊢
      exact ⟨⟨ha.1, ha.2.1, (e1 a ha.2.1).symm ▸ ha.2.2⟩, e1 a ha.2.1⟩)
    have e2 : (fun i => solve (μ * k₀) (p + (e - 1) + (#T - Delta (μ * k₀) p e) / 2) T fun a => u' a i) = w :=
      funext fun i => by
        obtain ⟨⟨D, P, s1⟩, s2⟩ := d i
        have ex : ∃ a : B[X] × B[X], Sol _ _ T (fun a => u' a i) a.1 a.2 := ⟨(D, P), s1⟩
        rw [solve, dif_pos ex]
        exact s2 _ _ ex.choose_spec
    rw [← e2] at h1
    exact h1
  exact ⟨fun U a => Off (ε 1) (G1 U) ∧ ¬ G1 U a, fun U o η a => Off (ε 2) (G2 U o η) ∧ ¬ G2 U o η a,
    fun U o η l P₁ a => Off (ε 3) (G3 U o η l P₁) ∧ ¬ G3 U o η l P₁ a,
    fun U o η l P₁ r₁ P₂ a => Off (ε 4) (G4 U o η l P₁ r₁ P₂) ∧ ¬ G4 U o η l P₁ r₁ P₂ a,
    fun U o η l P₁ r₁ P₂ r₂ P₃ a => Off (ε 5) (G5 U o η l P₁ r₁ P₂ r₂ P₃) ∧ ¬ G5 U o η l P₁ r₁ P₂ r₂ P₃ a,
    fun U o η l P₁ r₁ P₂ r₂ P₃ r₃ v v₀ a => Off (ε 6) (G6 U o η l P₁ r₁ P₂ r₂ P₃ r₃ v v₀) ∧
      ¬ G6 U o η l P₁ r₁ P₂ r₂ P₃ r₃ v v₀ a,
    fun _ => Pr_guard (h0 _), fun _ _ _ => Pr_guard (h0 _), fun _ _ _ _ _ => Pr_guard (h0 _),
    fun _ _ _ _ _ _ _ => Pr_guard (h0 _), fun _ _ _ _ _ _ _ _ _ => Pr_guard (h0 _),
    fun _ _ _ _ _ _ _ _ _ _ _ _ => Pr_guard (h0 _), fun U c b1 b2 b3 b4 b5 b6 =>
      guard (guard (guard (guard (guard (guard (H U) b1 _) b2 _) b3 _) b4 _) b5 _ _) b6 c.z⟩

lemma off_step {α β : Type} [Fintype α] [Fintype β] {ε q : ℝ} {P : α → Prop} (h : Off ε P) (hq : 0 ≤ q)
    {E : α × β → Prop} (H : ∀ a, P a → Pr (fun b => E (a, b)) ≤ q) : Pr E ≤ ε + q :=
  (Pr_prod_le (Bad := fun a => ¬ P a) zero_le_one hq (fun _ _ => Pr_le_one _)
    fun a ha => H a (not_not.1 ha)).trans (by rw [mul_one]; exact add_le_add_left (off_iff.1 h) _)

theorem knows_sound {x : First B K W L G V s dd} {y : Layout F B J μ k₀} {n : Inner F K W J I V' dl}
    {τ : K →ₗ[B] B} {𝓘 : Finset W} {iM : W} {pt : St × Pt ↪ B} {draw : Ω → Coin7 St Pt t} {As p e : ℕ}
    {ε : ℕ → ℝ} (h : Knows x y n τ 𝓘 iM pt draw As p e ε) (h0 : ∀ i, 0 ≤ ε i) (hw : ∀ w, ¬ n.Wit w)
    (σ : Strat F B K W V V' s 𝓘) :
    wins x y n τ 𝓘 iM pt draw σ ≤ ε 1 + ε 2 + ε 3 + ε 4 + ε 5 + ε 6 + ε 7 := by
  have p7 := h0 7
  have p6 := add_nonneg (h0 6) p7
  have p5 := add_nonneg (h0 5) p6
  have p4 := add_nonneg (h0 4) p5
  have p3 := add_nonneg (h0 3) p4
  have p2 := add_nonneg (h0 2) p3
  simp only [add_assoc]
  refine off_step (h σ.U) p2 fun o h => ?_
  obtain ⟨w, h⟩ := h (σ.η o)
  refine off_step h p3 fun l h => off_step (h (σ.P₁ o l)) p4 fun r₁ h => off_step (h (σ.P₂ o l r₁)) p5
    fun r₂ h => off_step (h (σ.P₃ o l r₁ r₂)) p6 fun r₃ h => ?_
  obtain ⟨Y, h⟩ := h (σ.v o l r₁ r₂ r₃) (σ.v₀ o l r₁ r₂ r₃)
  exact off_step h p7 fun c h => not_lt.1 fun H => hw _ (h (σ.z o l r₁ r₂ r₃ c) univ H).1

lemma Pr_compl {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) : 1 - Pr (fun a => ¬ E a) ≤ Pr E := by
  have h := Pr_or_le E fun a => ¬ E a
  have : Pr (fun a => E a ∨ ¬ E a) = 1 := by
    rw [Pr_eq_sum]; simp [em]
  linarith

theorem honest_wins {x : First B K W L G V s dd} {y : Layout F B J μ k₀} {n : Inner F K W J I V' dl}
    {τ : K →ₗ[B] B} {𝓘 : Finset W} {iM : W} {pt : St × Pt ↪ B} {draw : Ω → Coin7 St Pt t} [Nonempty Ω]
    [Nonempty (Theta F K)] (hD : ∀ i, ∃ r, r ∉ n.D i) (hμ : 1 ≤ μ) (f : W → B[X])
    (hf : ∀ i, (f i).degree < (μ * k₀ : ℕ)) (hw : n.Wit (y.pp f)) (h0 : n.c0 (y.pp f) = 0) :
    ∃ σ, 1 - (Fintype.card B / Fintype.card K : ℝ) ≤ wins x y n τ 𝓘 iM pt draw σ := by
  choose η P₁ P₂ P₃ v v₀ z h1 h2 using complete x y n τ 𝓘 iM hμ f hf hw h0
  have : Nonempty (Coin1 K V s × (V' → K) × {r // r ∉ n.D 0} × {r // r ∉ n.D 1} × {r // r ∉ n.D 2} ×
      Coin6 F B K 𝓘 s × Ω) := ⟨(0, 0), 0, ⟨_, (hD 0).choose_spec⟩, ⟨_, (hD 1).choose_spec⟩,
    ⟨_, (hD 2).choose_spec⟩, ((Classical.arbitrary _, 0, 0), 0), Classical.arbitrary _⟩
  refine ⟨⟨fun a i => (f i).eval a, η, P₁, P₂, P₃, v, v₀, z⟩, ?_⟩
  have a : Off (Fintype.card B / Fintype.card K : ℝ) fun o : Coin1 K V s => NoRoot B o.1 := by
    refine off_iff.2 (Pr_fib (Equiv.prodComm _ _) (by positivity) fun _ => ?_)
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
    exact plain_root
  unfold wins
  refine le_trans (sub_le_sub_left ?_ _) (Pr_compl _)
  rw [← add_zero (_ / _ : ℝ)]
  refine off_step a le_rfl fun o ho => le_of_eq (Pr_false ?_)
  rintro ⟨l, r₁, r₂, r₃, c, ω⟩ H
  refine H ⟨h1 o l r₁ r₂ r₃ c, fun a _ => ⟨mem_univ _, ?_⟩⟩
  exact h2 o l r₁ r₂ r₃ c _ (ho _)
theorem CK_row (r : Row) (hr : r.Holds) (hF : Fintype.card F = 2) (hB : Fintype.card B = 2 ^ 16)
    (hK : Fintype.card K = 2 ^ 128) (x : First B K W L G V r.s r.dd) (y : Layout F B J r.μ r.k₀)
    (n : Inner F K W J I V' 8) {τ : K →ₗ[B] B} (hτ : τ ≠ 0) (𝓘 : Finset W) (iM : W) (pt : St × Pt ↪ B)
    (hℓ : Fintype.card (St × Pt) = r.ℓ) (draw : Ω → Coin7 St Pt r.t) (hd : Near draw (1 + 1 / 2 ^ r.fb)) :
    CK x y n τ 𝓘 iM pt draw 15 34 (r.errs n.dg fun i => #(n.D i)) := by
  refine knows_CK (modulus_row_knowledge_b16 r hr hF hB hK x y n hτ 𝓘 iM pt hℓ draw hd) (fun i => ?_) hr.sizes.hΔ
  have : ∀ i, (0 : ℝ) ≤ n.dg i / (2 ^ 128 - #(n.D i)) := fun i => div_nonneg (by positivity) (by
    have := card_le_univ (n.D i)
    rw [hK] at this
    rw [sub_nonneg]; exact_mod_cast this)
  unfold Row.errs bits
  split <;> first | exact this _ | positivity
end ClaimLayer.LayerProofs
