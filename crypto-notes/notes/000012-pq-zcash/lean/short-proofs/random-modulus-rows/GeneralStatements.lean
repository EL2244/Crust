import RowLevels.ColumnKnowledge
import RowLevels.ViewUniformity
import RowLevels.HypothesesRealised
import RowLevels.WideRows
/-! # The statements in their general form. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace RandModGeneral
open ClaimLayer
open PolyMultLevels (Split Table Realises S1 Proto)
variable {B₀ B K W L G V I O Ξ Ω : Type} [Field B₀] [Field B] [Field K] [Algebra B₀ B] [Algebra B₀ K]
  [Algebra B K] [IsScalarTower B₀ B K] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V] [Fintype I]
  [Fintype Ξ] [Fintype Ω] {s dd μ H As r j₀ β c k δ : ℕ}

/-- **Naming by a random modulus**, general form. φs = none covers the case that none is named or p ≥ 2c; Ξ is Xi in zOf. -/
theorem long_sample_names {Θ : Type} [Fintype Θ] (x : First B K W L G V s dd) (hc : finrank B K = c) (h2 : 2 ≤ c)
    (Dom : Finset B) (U : B → W → B) {m : Θ → B[X]} {γ ε' : ℝ} (hm : Family m δ c γ) (hγ : 0 ≤ γ)
    (hA : k + δ + r + 2 * c ≤ As) (hj : j₀ ≤ As) (hε : 0 < ε') :
    Off (epsLong (Fintype.card B) #Dom (k + δ) As r ε' (colN (Fintype.card K) dd s (k + δ + δ + 2 * r)))
    fun o : Coin1 K V s => ∀ y : Rg o.1, ∃ φs : Option (Vec B W),
      (∀ φ ∈ φs, Named (AdjoinRoot.root _) (x.ψ o) y k (2 * c - 1) φ) ∧
      ∀ a : Θ → W → B[X], (∀ θ i, (a θ i).natDegree ≤ δ) →
      Off (eps2 (Fintype.card B) #Dom (k + δ) As r ε' + if φs.isSome then epsM (Fintype.card B) #Dom j₀ else
          epsP (Fintype.card K) (k + δ) δ As r c γ)
        fun t : Θ × (Rg o.1 →ₗ[B] B) =>
          Pins (AdjoinRoot.root _) (x.ψ o) y Dom U (k + δ) As j₀ φs (m t.1) (a t.1) t.2 := by
  apply GeneralFormProofs.long_sample_names <;> assumption

/-- **Column knowledge** for any inner protocol sound for arrays. Ξ holds further coins drawn with ζ, which Φ and a may read (the read symbols). -/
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
          w (Rel (arr σ H w)) := by
  apply GeneralFormProofs.compiled_knowledge <;> assumption

/-- compiled_knowledge for a pair (h, h'), merged by ξ = t.1.1. -/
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
  apply GeneralFormProofs.compiled_knowledge_pair <;> assumption

/-- **Early coin**: the first coin of the inner protocol is drawn with the sample and charged once for each list member. -/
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
  apply GeneralFormProofs.coin_first_knowledge <;> assumption

/-- Completeness off the roots of M. -/
theorem compiled_knowledge_complete (x : First B K W L G V s dd) (σ : Split B₀ B I μ)
    (hδ : δ = finrank B₀ B * finrank B K * μ) {π : Proto O} {ω : O → W × I → K} {Adm : O → Set K[X]}
    {Φ : O → Ξ → Theta B₀ K → B[X] → K} {a : O → Ξ → Theta B₀ K → W → B[X]}
    (hR : ∀ e ξ ζ, Realises σ ζ.1 (ω e) δ (Φ e ξ ζ) (a e ξ ζ)) (f : Table B₀ (W × I) H)
    (hπ : π.Complete fun e => PolyMultLevels.fold (ω e) (fun j => (f j : B₀[X])) ∈ Adm e) (o : Coin1 K V s) :
    ∃ y : Rg o.1, π.Complete fun e => ∃ h : degreeLT K H, ∀ t : Ξ × Theta B₀ K × (Rg o.1 →ₗ[B] B), ∃ z : B[X],
      (h.1 ∈ Adm e ∧ z.degree < (μ * H + δ : ℕ) ∧ Φ e t.1 t.2.1 z = h.1.eval t.2.1.1) ∧
      ∀ b, (Mod o.1).eval (algebraMap B K b) ≠ 0 →
        Agrees (AdjoinRoot.root _) (x.ψ o) y (aeval σ.sg (minpoly B₀ t.2.1.1)) (a e t.1 t.2.1) t.2.2 z b
          fun i => (σ.asm fun u => f (i, u)).eval b := by
  apply GeneralFormProofs.compiled_knowledge_complete <;> assumption

/-- Φ and a exist for any weights; multiples of m may be added. -/
theorem realise_exists (σ : Split B₀ B I μ) (ζ : Theta B₀ K) (ω : W × I → K) :
    ∃ (Φ : B[X] → K) (a : W → B[X]), ∀ u : W → B, Realises σ ζ.1 ω (finrank B₀ B * finrank B K * μ) Φ
      fun i => a i + aeval σ.sg (minpoly B₀ ζ.1) * C (u i) := by
  apply GeneralFormProofs.realise_exists <;> assumption

/-- σ may be any monic polynomial over B. -/
theorem split_exists (sg : B[X]) (h1 : sg.Monic) (h2 : sg.natDegree = μ) (h3 : 0 < μ) :
    ∃ σ : Split B₀ B (Fin (finrank B₀ (degreeLT B μ))) μ, σ.sg = sg := by
  apply GeneralFormProofs.split_exists <;> assumption

/-- Strata of points give cov. -/
theorem cov_strata {St Pt : Type} [Fintype St] [Fintype Pt] {t : ℕ} (pt : St × Pt ↪ B) :
    Cov (univ.map pt) (fun c : Coin7 St Pt t => c.1.1.image fun a => pt (a, c.2 a)) As
      (eps7 (Fintype.card (St × Pt)) As t) := by
  apply GeneralFormProofs.cov_strata <;> assumption

/-- The view always meets Tests, and all values that meet Tests are equally likely. -/
theorem view_uniform_tests (x : First B K W L G V s dd) (hx : ∀ l, ∃ i, x.num i = (none, l)) (τ : K →ₗ[B] B) (l₀ : L)
    (κs : K) (hκ : ∀ l, τ (x.κ l * κs) = if l = l₀ then 1 else 0) (o : Coin1 K V s) (π₀ : Fin s → K)
    (T : Finset B) (h1 : ∀ b ∈ T, (Mod o.1).eval (algebraMap B K b) ≠ 0) (h2 : CoprimeCoords x.κ τ κs o.1 π₀)
    (hk : 2 * s + #T ≤ k) (m : B[X]) (hm0 : m ≠ 0) (hm : ∀ b ∈ T, m.eval b ≠ 0) (a : W → B[X])
    (ha : ∀ i, (a i).natDegree ≤ m.natDegree) (hM : ∀ i l, x.num i = (none, l) → a i = if l = l₀ then m else 0)
    (f : W → B[X]) (hf : ∀ i, (f i).degree < k) :
    (∀ M : L → Fin k → B, Tests x o m a (piOf τ o.1 π₀) k T f
      (view (AdjoinRoot.root _) (x.ψ o) m a (piOf τ o.1 π₀) T (x.rows f M))) ∧
    ∀ v v', Tests x o m a (piOf τ o.1 π₀) k T f v → Tests x o m a (piOf τ o.1 π₀) k T f v' →
      Pr (fun M : L → Fin k → B => view (AdjoinRoot.root _) (x.ψ o) m a (piOf τ o.1 π₀) T (x.rows f M) = v) =
      Pr (fun M : L → Fin k → B => view (AdjoinRoot.root _) (x.ψ o) m a (piOf τ o.1 π₀) T (x.rows f M) = v') := by
  apply GeneralFormProofs.view_uniform_tests <;> assumption

/-- M has a root in the domain with chance at most n/q. -/
theorem root_in_domain (Dom : Finset B) :
    Pr (fun c : Fin s → K => ∃ b ∈ Dom, (Mod c).eval (algebraMap B K b) = 0) ≤ #Dom / Fintype.card K := by
  apply GeneralFormProofs.root_in_domain <;> assumption

/-- One equation with a hint in ker τ; the hint is unique. -/
theorem one_equation {τ : K →ₗ[B] B} (h1 : τ 1 = 1) (z e m : B) (w : K) :
    (z = e + m * τ w ↔ ∃ h, τ h = 0 ∧ algebraMap B K (z - e) + h = m • w) ∧
      ∀ h h', algebraMap B K (z - e) + h = m • w → algebraMap B K (z - e) + h' = m • w → h = h' := by
  apply GeneralFormProofs.one_equation <;> assumption

/-- Points in distinct cosets of a subgroup that holds the kernel of an additive σ have distinct images. -/
theorem coset_images {σ : B[X]} (hσ : ∀ a b, σ.eval (a + b) = σ.eval a + σ.eval b) (S : AddSubgroup B)
    (hS : ∀ a, σ.eval a = 0 → a ∈ S) (T : Finset B) (hT : ∀ a ∈ T, ∀ b ∈ T, a - b ∈ S → a = b) :
    Set.InjOn (fun a => σ.eval a) T := by
  apply GeneralFormProofs.coset_images <;> assumption

/-- The rows rowsLong hold; ClaimLayer.modulus_row_knowledge_b32 applies. -/
theorem rowsLong_hold : ∀ r ∈ rowsLong, r.Holds32 := GeneralFormProofs.rowsLong_hold
/-- So does the row of the prototype on 2^17 points. -/
theorem rowBuilt_holds : rowBuilt.Holds32 := GeneralFormProofs.rowBuilt_holds
end RandModGeneral
#print axioms RandModGeneral.long_sample_names
#print axioms RandModGeneral.compiled_knowledge
#print axioms RandModGeneral.compiled_knowledge_pair
#print axioms RandModGeneral.coin_first_knowledge
#print axioms RandModGeneral.compiled_knowledge_complete
#print axioms RandModGeneral.realise_exists
#print axioms RandModGeneral.split_exists
#print axioms RandModGeneral.cov_strata
#print axioms RandModGeneral.view_uniform_tests
#print axioms RandModGeneral.root_in_domain
#print axioms RandModGeneral.one_equation
#print axioms RandModGeneral.coset_images
#print axioms RandModGeneral.rowsLong_hold
#print axioms RandModGeneral.rowBuilt_holds
