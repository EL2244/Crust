import RowLevels.NamingAndPinning
/-! Column knowledge in general form, and the early coin. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace RandModGeneral.GeneralFormProofs
open ClaimLayer
open PolyMultLevels (Split Table Realises S1 Proto)
variable {B₀ B K W L G V I O Ξ Ω : Type} [Field B₀] [Field B] [Field K] [Algebra B₀ B] [Algebra B₀ K]
  [Algebra B K] [IsScalarTower B₀ B K] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V] [Fintype I]
  [Fintype Ξ] [Fintype Ω] {s dd μ H As r j₀ β c k δ : ℕ}

lemma ends {Dom : Finset B} {pos : Ω → Finset B} {U : B → W → B} {p : ℕ} {cov : ℝ} (hcov : Cov Dom pos As cov)
    (h0 : 0 < As) {ok wit : Prop} {agr : B → (W → B) → Prop} {φ : Vec B W}
    (h : ok → As ≤ #{a ∈ Dom | agr a (U a)} → (φ.1 ≠ 0 ∧ φ.1.natDegree ≤ p ∧ ∀ i, (φ.2 i).natDegree ≤ k + p) ∧
      #{a ∈ Dom | agr a (U a) ∧ ¬ Fitted φ a (U a)} < j₀ ∧ wit) :
    Ends Dom pos U k p j₀ As cov ok agr (fun i => φ.2 i / φ.1) wit := by
  refine ⟨fun 𝒜 H => ⟨by_contra fun hc => ?_, by_contra fun hc => ?_⟩, fun a b => ?_⟩
  · rw [Pr_false fun _ h => hc h.1] at H
    exact absurd ((Pr_nonneg _).trans (hcov.2 ∅ h0)) (not_le.2 H)
  · exact absurd ((Pr_mono fun ω h a ha => mem_filter.2 ⟨hcov.1 ω ha, h.2 a ha⟩).trans
      (hcov.2 _ (not_le.1 hc))) (not_le.2 H)
  obtain ⟨⟨d0, d1, d2⟩, few, w⟩ := h a b
  refine ⟨w, fun T hT u hu hΔ => ClaimLayer.LayerProofs.decoder d0 d1 d2 U u T
    (lt_of_le_of_lt (card_le_card fun a ha => ?_) few) (by convert hΔ)⟩
  simp only [mem_filter] at ha ⊢
  exact ⟨hT ha.1, ha.2.1 ▸ hu a ha.1, ha.2.2⟩

lemma ite_max {b : Prop} [Decidable b] {x y z : ℝ} : x + (if b then y else z) ≤ x + max z y := by
  split_ifs <;> simp

lemma listed {Dom : Finset B} {U : B → W → B} {p : ℕ} {agr : B → Prop} {φ : Vec B W}
    (h : φ.1 ≠ 0 ∧ φ.1.natDegree ≤ p ∧ ∀ i, (φ.2 i).natDegree ≤ k + p) (hA : As ≤ #{a ∈ Dom | agr a})
    (few : #{a ∈ Dom | agr a ∧ ¬ Fitted φ a (U a)} < j₀) :
    ClaimLayer.LayerProofs.Listed Dom U k p (As - (j₀ - 1)) fun i => φ.2 i / φ.1 := by
  refine ⟨φ, h, rfl, ?_⟩
  have := (card_le_card (s := {a ∈ Dom | agr a}) (t := {a ∈ Dom | Fitted φ a (U a)} ∪
    {a ∈ Dom | agr a ∧ ¬ Fitted φ a (U a)}) fun a ha => by
      simp only [mem_filter, mem_union] at ha ⊢; tauto).trans (card_union_le _ _)
  omega

/-- both theorems, with soundness of Π asked for listed rows only -/
lemma core (x : First B K W L G V s dd) (σ : Split B₀ B I μ) (hβ : finrank B₀ B = β) (hc : finrank B K = c)
    (h2 : 2 ≤ c) (hk : k = μ * H) (hδ : δ = β * c * μ) (hA : k + δ + r + 2 * c ≤ As)
    (hΔ : Delta k (2 * c - 1) j₀ ≤ As) {ε' cov : ℝ} (hε : 0 < ε') {Dom : Finset B} {pos : Ω → Finset B}
    (hcov : Cov Dom pos As cov) {Rel : Table B₀ (W × I) H → Prop}
    {ω : O → W × I → K} {Adm : O → Set K[X]}
    {Φ : O → Ξ → Theta B₀ K → B[X] → K} {a : O → Ξ → Theta B₀ K → W → B[X]}
    (hR : ∀ e ξ ζ, Realises σ ζ.1 (ω e) δ (Φ e ξ ζ) (a e ξ ζ)) (U : B → W → B) :
    Off (epsLong (Fintype.card B) #Dom (k + δ) As r ε' (colN (Fintype.card K) dd s (k + δ + δ + 2 * r)))
    fun o : Coin1 K V s => ∀ y : Rg o.1, ∃ w : W → B[X], ∀ π : Proto O,
      (ClaimLayer.LayerProofs.Listed Dom U k (2 * c - 1) (As - (j₀ - 1)) w → ¬ Rel (arr σ H w) →
        π.RBR fun e => PolyMultLevels.fold (ω e) (fun j => (arr σ H w j : B₀[X])) ∉ Adm e) → π.RBR fun e => ∀ h : degreeLT K H,
      Off (eps2 (Fintype.card B) #Dom (k + δ) As r ε' +
        max (epsP (Fintype.card K) (k + δ) δ As r c ((β * c : ℕ) / Fintype.card (Theta B₀ K)))
          (epsM (Fintype.card B) #Dom j₀ + (H + β * (2 * c - 1) : ℕ) / Fintype.card (Theta B₀ K)))
      fun t : Ξ × Theta B₀ K × (Rg o.1 →ₗ[B] B) => ∀ z : B[X],
        Ends Dom pos U k (2 * c - 1) j₀ As cov
          (h.1 ∈ Adm e ∧ z.degree < (k + δ : ℕ) ∧ Φ e t.1 t.2.1 z = h.1.eval t.2.1.1)
          (Agrees (AdjoinRoot.root _) (x.ψ o) y (aeval σ.sg (minpoly B₀ t.2.1.1)) (a e t.1 t.2.1) t.2.2 z)
          w (Rel (arr σ H w)) := by
  refine (late x σ hβ hc h2 hk hδ hA (j₀ := j₀) (by unfold Delta at hΔ; omega) hε Dom U Ξ).mono le_rfl
    fun o ho y => ?_
  obtain ⟨φs, h1, h3⟩ := ho y
  set φ := φs.getD 0 with hφ
  refine ⟨fun i => φ.2 i / φ.1, fun π hπ => ?_⟩
  have s : π.RBR fun e => ClaimLayer.LayerProofs.Listed Dom U k (2 * c - 1) (As - (j₀ - 1)) (fun i => φ.2 i / φ.1) →
      PolyMultLevels.fold (ω e) (fun j => (arr σ H (fun i => φ.2 i / φ.1) j : B₀[X])) ∈ Adm e →
      Rel (arr σ H fun i => φ.2 i / φ.1) := by
    by_cases h : ClaimLayer.LayerProofs.Listed Dom U k (2 * c - 1) (As - (j₀ - 1)) (fun i => φ.2 i / φ.1) ∧
      ¬ Rel (arr σ H fun i => φ.2 i / φ.1)
    · exact (hπ h.1 h.2).mono fun e a _ b => absurd b a
    · exact Proto.rbr_of_forall (fun e a _ => by_contra fun b => h ⟨a, b⟩) _
  refine s.mono fun e he h => (h3 (fun _ => ω e) (fun _ => h.1) (Φ e) (a e) (fun _ => mem_degreeLT.1 h.2)
    (hR e)).mono ite_max fun t ht z => ends hcov (by omega) fun ok hA' => ?_
  obtain ⟨φ', p1, few, p2⟩ := ht z ok.2.1 ok.2.2 hA'
  obtain rfl : φ = φ' := by rw [hφ, Option.mem_def.1 p1]; rfl
  have n := h1 φ p1
  exact ⟨⟨n.monic.ne_zero, n.degD, n.degP⟩, few, he (listed ⟨n.monic.ne_zero, n.degD, n.degP⟩ hA' few) (p2 ▸ ok.1)⟩

theorem compiled_knowledge (x : First B K W L G V s dd) (σ : Split B₀ B I μ) (hβ : finrank B₀ B = β) (hc : finrank B K = c)
    (h2 : 2 ≤ c) (hk : k = μ * H) (hδ : δ = β * c * μ) (hA : k + δ + r + 2 * c ≤ As)
    (hΔ : Delta k (2 * c - 1) j₀ ≤ As) {ε' cov : ℝ} (hε : 0 < ε') {Dom : Finset B} {pos : Ω → Finset B}
    (hcov : Cov Dom pos As cov) {Rel : Table B₀ (W × I) H → Prop}
    {π : Proto O} {ω : O → W × I → K} {Adm : O → Set K[X]} (s1 : S1 Rel π ω Adm)
    {Φ : O → Ξ → Theta B₀ K → B[X] → K} {a : O → Ξ → Theta B₀ K → W → B[X]}
    (hR : ∀ e ξ ζ, Realises σ ζ.1 (ω e) δ (Φ e ξ ζ) (a e ξ ζ)) (U : B → W → B) :
    Off (epsLong (Fintype.card B) #Dom (k + δ) As r ε' (colN (Fintype.card K) dd s (k + δ + δ + 2 * r)))
    fun o : Coin1 K V s => ∀ y : Rg o.1, ∃ w : W → B[X], π.RBR fun e => ∀ h : degreeLT K H,
      Off (eps2 (Fintype.card B) #Dom (k + δ) As r ε' +
        max (epsP (Fintype.card K) (k + δ) δ As r c ((β * c : ℕ) / Fintype.card (Theta B₀ K)))
          (epsM (Fintype.card B) #Dom j₀ + (H + β * (2 * c - 1) : ℕ) / Fintype.card (Theta B₀ K)))
      fun t : Ξ × Theta B₀ K × (Rg o.1 →ₗ[B] B) => ∀ z : B[X],
        Ends Dom pos U k (2 * c - 1) j₀ As cov
          (h.1 ∈ Adm e ∧ z.degree < (k + δ : ℕ) ∧ Φ e t.1 t.2.1 z = h.1.eval t.2.1.1)
          (Agrees (AdjoinRoot.root _) (x.ψ o) y (aeval σ.sg (minpoly B₀ t.2.1.1)) (a e t.1 t.2.1) t.2.2 z)
          w (Rel (arr σ H w)) :=
  (core x σ hβ hc h2 hk hδ hA hΔ hε hcov hR U).mono le_rfl fun o ho y =>
    let ⟨w, h⟩ := ho y; ⟨w, h π fun _ hn => s1 _ hn⟩

theorem coin_first_knowledge (x : First B K W L G V s dd) (σ : Split B₀ B I μ) (hβ : finrank B₀ B = β) (hc : finrank B K = c)
    (h2 : 2 ≤ c) (hk : k = μ * H) (hδ : δ = β * c * μ) (hA : k + δ + r + 2 * c ≤ As)
    (hΔ : Delta k (2 * c - 1) j₀ ≤ As) {ε' cov : ℝ} (hε : 0 < ε') {Dom : Finset B} {pos : Ω → Finset B}
    (hcov : Cov Dom pos As cov) {Rel : Table B₀ (W × I) H → Prop}
    {Ch : Type} [Fintype Ch] {ε₀ : ℝ≥0} {next : Ch → Proto O} {ω : O → W × I → K} {Adm : O → Set K[X]}
    (s1 : S1 Rel (.coin ε₀ Ch next) ω Adm) (hJ : #Dom * (k + 2 * (2 * c - 1)) < (As - (j₀ - 1)) ^ 2)
    {Φ : O → Ξ → Theta B₀ K → B[X] → K} {a : O → Ξ → Theta B₀ K → W → B[X]}
    (hR : ∀ e ξ ζ, Realises σ ζ.1 (ω e) δ (Φ e ξ ζ) (a e ξ ζ)) (U : B → W → B) :
    Off (epsLong (Fintype.card B) #Dom (k + δ) As r ε' (colN (Fintype.card K) dd s (k + δ + δ + 2 * r)) +
      listL #Dom (As - (j₀ - 1)) (k + 2 * (2 * c - 1)) * ε₀)
    fun b : Coin1 K V s × Ch => ∀ y : Rg b.1.1, ∃ w : W → B[X], (next b.2).RBR fun e => ∀ h : degreeLT K H,
      Off (eps2 (Fintype.card B) #Dom (k + δ) As r ε' +
        max (epsP (Fintype.card K) (k + δ) δ As r c ((β * c : ℕ) / Fintype.card (Theta B₀ K)))
          (epsM (Fintype.card B) #Dom j₀ + (H + β * (2 * c - 1) : ℕ) / Fintype.card (Theta B₀ K)))
      fun t : Ξ × Theta B₀ K × (Rg b.1.1 →ₗ[B] B) => ∀ z : B[X],
        Ends Dom pos U k (2 * c - 1) j₀ As cov
          (h.1 ∈ Adm e ∧ z.degree < (k + δ : ℕ) ∧ Φ e t.1 t.2.1 z = h.1.eval t.2.1.1)
          (Agrees (AdjoinRoot.root _) (x.ψ b.1) y (aeval σ.sg (minpoly B₀ t.2.1.1)) (a e t.1 t.2.1) t.2.2 z)
          w (Rel (arr σ H w)) := by
  obtain ⟨B1, b1, g1⟩ := core x σ hβ hc h2 hk hδ hA hΔ hε hcov (Rel := Rel) (Adm := Adm) hR U
  have : ∀ w : W → B[X], ∃ b : Ch → Prop, Pr b ≤ ε₀ ∧ ∀ l, ¬ b l → ¬ Rel (arr σ H w) →
      (next l).RBR fun e => PolyMultLevels.fold (ω e) (fun j => (arr σ H w j : B₀[X])) ∉ Adm e := fun w => by
    by_cases h : Rel (arr σ H w)
    · exact ⟨fun _ => False, (Pr_false fun _ h => h).trans_le ε₀.2, fun _ _ h' => absurd h h'⟩
    · obtain ⟨b, p, g⟩ := s1 _ h
      exact ⟨b, p, fun l hl _ => g l hl⟩
  choose B2 b2 g2 using this
  set Li := ClaimLayer.LayerProofs.Listed Dom U k (2 * c - 1) (As - (j₀ - 1))
  have hb : Pr (fun l => ∃ w, Li w ∧ B2 w l) ≤ listL #Dom (As - (j₀ - 1)) (k + 2 * (2 * c - 1)) * (ε₀ : ℝ) := by
    have : ∀ l, ∃ w, (∃ w, Li w ∧ B2 w l) → Li w ∧ B2 w l := fun l => by
      by_cases h : ∃ w, Li w ∧ B2 w l
      · exact ⟨_, fun _ => h.choose_spec⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose f hf using this
    refine (union_le ((univ.image f).filter Li) B2 (fun w _ => b2 w) fun l hl =>
      ⟨f l, mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), (hf l hl).1⟩, (hf l hl).2⟩).trans ?_
    rw [sum_const, nsmul_eq_mul]
    gcongr
    exact ClaimLayer.LayerProofs.list_le hJ _ fun w hw => (mem_filter.1 hw).2
  refine ⟨fun b => B1 b.1 ∨ ∃ w, Li w ∧ B2 w b.2, (Pr_prod_le (Bad := B1) zero_le_one (by positivity)
    (fun _ _ => Pr_le_one _) fun o ho => (Pr_mono fun l h => h.resolve_left ho).trans hb).trans
      (by rw [mul_one]; exact add_le_add b1 le_rfl), fun b hb y => ?_⟩
  obtain ⟨w, h⟩ := g1 b.1 (fun h => hb (.inl h)) y
  exact ⟨w, h _ fun hl => g2 w b.2 fun h => hb (.inr ⟨w, hl, h⟩)⟩

theorem compiled_knowledge_pair (x : First B K W L G V s dd) (σ : Split B₀ B I μ) (hβ : finrank B₀ B = β) (hc : finrank B K = c)
    (h2 : 2 ≤ c) (hk : k = μ * H) (hδ : δ = β * c * μ) (hA : k + δ + r + 2 * c ≤ As)
    (hΔ : Delta k (2 * c - 1) j₀ ≤ As) {ε' cov : ℝ} (hε : 0 < ε') {Dom : Finset B} {pos : Ω → Finset B}
    (hcov : Cov Dom pos As cov) {Rel : Table B₀ (W × I) H → Prop}
    {π : Proto O} {ω ω' : O → W × I → K} {Adm : O → Set (K[X] × K[X])}
    (s1 : ∀ f, ¬ Rel f → π.RBR fun e =>
      (PolyMultLevels.fold (ω e) fun j => (f j : B₀[X]), PolyMultLevels.fold (ω' e) fun j => (f j : B₀[X])) ∉ Adm e)
    {Φ : O → K × Ξ → Theta B₀ K → B[X] → K} {a : O → K × Ξ → Theta B₀ K → W → B[X]}
    (hR : ∀ e ξ ζ, Realises σ ζ.1 (ω e + ξ.1 • ω' e) δ (Φ e ξ ζ) (a e ξ ζ)) (U : B → W → B) :
    Off (epsLong (Fintype.card B) #Dom (k + δ) As r ε' (colN (Fintype.card K) dd s (k + δ + δ + 2 * r)))
    fun o : Coin1 K V s => ∀ y : Rg o.1, ∃ w : W → B[X], π.RBR fun e => ∀ h h' : degreeLT K H,
      Off (eps2 (Fintype.card B) #Dom (k + δ) As r ε' +
        max (epsP (Fintype.card K) (k + δ) δ As r c ((β * c : ℕ) / Fintype.card (Theta B₀ K)))
          (epsM (Fintype.card B) #Dom j₀ + (H + β * (2 * c - 1) : ℕ) / Fintype.card (Theta B₀ K) +
            1 / Fintype.card K))
      fun t : (K × Ξ) × Theta B₀ K × (Rg o.1 →ₗ[B] B) => ∀ z : B[X],
        Ends Dom pos U k (2 * c - 1) j₀ As cov
          ((h.1, h'.1) ∈ Adm e ∧ z.degree < (k + δ : ℕ) ∧ Φ e t.1 t.2.1 z = (h.1 + C t.1.1 * h'.1).eval t.2.1.1)
          (Agrees (AdjoinRoot.root _) (x.ψ o) y (aeval σ.sg (minpoly B₀ t.2.1.1)) (a e t.1 t.2.1) t.2.2 z)
          w (Rel (arr σ H w)) := by
  refine (late x σ hβ hc h2 hk hδ hA (j₀ := j₀) (by unfold Delta at hΔ; omega) hε Dom U (K × Ξ)).mono le_rfl
    fun o ho y => ?_
  obtain ⟨φs, h1, h3⟩ := ho y
  set φ := φs.getD 0 with hφ
  set f := arr σ H fun i => φ.2 i / φ.1
  have s : π.RBR fun e => (PolyMultLevels.fold (ω e) fun j => (f j : B₀[X]), PolyMultLevels.fold (ω' e) fun j => (f j : B₀[X])) ∈ Adm e →
      Rel f := by
    by_cases h : Rel f
    · exact Proto.rbr_of_forall (fun _ _ => h) _
    · exact (s1 _ h).mono fun e a b => absurd b a
  refine ⟨fun i => φ.2 i / φ.1, s.mono fun e he h h' => ?_⟩
  obtain ⟨B1, b1, g1⟩ := h3 (fun ξ => ω e + ξ.1 • ω' e) (fun ξ => h.1 + C ξ.1 * h'.1) (Φ e) (a e)
    (fun _ => deg_add_lt (mem_degreeLT.1 h.2) (deg_mul_lt (d := 0) (natDegree_C _).le (mem_degreeLT.1 h'.2) le_rfl))
    (hR e)
  set A0 := h.1 - PolyMultLevels.fold (ω e) fun j => (f j : B₀[X])
  set A1 := h'.1 - PolyMultLevels.fold (ω' e) fun j => (f j : B₀[X])
  have b2 : Pr (fun t : (K × Ξ) × Theta B₀ K × (Rg o.1 →ₗ[B] B) => φs.isSome ∧ A1 ≠ 0 ∧ A0 + C t.1.1 * A1 = 0) ≤
      if φs.isSome then ((1 : ℕ) / Fintype.card K : ℝ) else 0 := by
    by_cases q : φs.isSome
    · rw [if_pos q]
      refine ClaimLayer.LayerProofs.Pr_fib ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _).symm) (by positivity) fun b => ?_
      refine Pr_le_of_card (card_le_one.2 fun u hu v hv => ?_)
      simp only [mem_filter] at hu hv
      exact C_injective (mul_right_cancel₀ hu.2.2.1 (add_left_cancel (hu.2.2.2.trans hv.2.2.2.symm)))
    · rw [if_neg q, Pr_false fun _ h => q (And.left h)]
  refine ⟨_, (Pr_or_le _ _).trans ((add_le_add b1 b2).trans ?_), fun t ht z => ends hcov (by omega) fun ok hA' => ?_⟩
  · rw [add_assoc]
    split_ifs <;> simp
  obtain ⟨φ', p1, few, p2⟩ := g1 t (fun h => ht (.inl h)) z ok.2.1 ok.2.2 hA'
  obtain rfl : φ = φ' := by rw [hφ, Option.mem_def.1 p1]; rfl
  have n := h1 φ p1
  have z0 : A0 + C t.1.1 * A1 = 0 := by
    simp only [PolyMultLevels.fold, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, add_mul, sum_add_distrib,
      mul_assoc, ← mul_sum] at p2
    simp only [A0, A1, PolyMultLevels.fold]
    linear_combination p2
  have z1 : A1 = 0 := by_contra fun hn => ht (.inr ⟨by rw [Option.mem_def.1 p1]; rfl, hn, z0⟩)
  rw [z1, mul_zero, add_zero] at z0
  exact ⟨⟨n.monic.ne_zero, n.degD, n.degP⟩, few, he (by rw [← sub_eq_zero.1 z0, ← sub_eq_zero.1 z1]; exact ok.1)⟩
end RandModGeneral.GeneralFormProofs
