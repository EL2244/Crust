import LayoutProtocol.CertifiedRowKnowledge
import LayoutProtocol.Certificates
import LayoutProtocol.MaskHiding
import LayoutProtocol.HonestLayout
import LayoutProtocol.Instances
import LayoutProtocol.ClaimLayerKnowledge
import LayoutProtocol.LinearReading
import LayoutProtocol.SmallNumbers
import LayoutProtocol.LastStageExtraction
import LayoutProtocol.InnerArithmetisation
import LayoutProtocol.ShiftedPointTest
import LayoutProtocol.DrawFactor
import LayoutProtocol.MeanEntropyBound
import LayoutProtocol.TestJoins
import LayoutProtocol.ViewAcceptance
import LayoutProtocol.WideRows
/-!
# modulus_row_knowledge and strata_cover: the statements
-/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer

/-! ## The base, high-cost and whole-set steps -/
section
variable {B W R : Type} [Field B] [Fintype B] [Fintype W] [CommRing R] [Algebra B R] [Finite R]
  {t : R} {ψ : W → R} {η : R} {U : B → W → B} {d : ℕ} {m : B[X]} {R' : W → B[X]} {S : Finset B}

/-- Σ D m qu / Z'_S = -Z_S⁻¹ ∂D. -/
theorem lagrange_identity (hS : ∀ x ∈ S, Free t x) {D : B[X]} (h : (D * m).degree < #S) :
    aeval t (Lagrange.nodal S id) * ∑ x ∈ S, (D.eval x * m.eval x * Lagrange.nodalWeight S id x) •
      qu t ψ η x (U x) = - del t ψ η U m S D := by
  apply LayerProofs.lagrange_identity <;> assumption

/-- A set passes with chance at most Q^(-cost), whatever R'. -/
theorem set_pass_chance (hm : m.natDegree ≤ d) (hd : d ≤ #S) :
    Pr (fun π : R →ₗ[B] B => Passes t ψ η U d m R' π S) ≤ 1 / (Fintype.card B : ℝ) ^ cost t ψ η U d m S := by
  apply LayerProofs.set_pass_chance <;> assumption

/-- Any d points lie in a subset of size d + ν and cost ν. -/
theorem low_cost_subset (hS : ∀ x ∈ S, Free t x) (hm : m.natDegree ≤ d) {S₀ : Finset B} (h : S₀ ⊆ S) (hd : #S₀ = d)
    {ν : ℕ} (hν : ν ≤ cost t ψ η U d m S) : ∃ T ⊆ S, S₀ ⊆ T ∧ #T = d + ν ∧ cost t ψ η U d m T = ν := by
  apply LayerProofs.low_cost_subset <;> assumption

/-- Deletion. -/
theorem deletion_count (Good : Finset B → Prop) {l : ℕ} (hS : Good S) (up : ∀ T T', T ⊆ T' → T' ⊆ S → Good T → Good T')
    (ex : ∀ E ⊆ S, Good E → ∀ S₀ ⊆ E, #S₀ = d → ∃ T ⊆ E, S₀ ⊆ T ∧ #T ≤ d + l ∧ Good T) (h : d + l ≤ #S) :
    (#S - l).choose d ≤ #{T ∈ powersetCard (d + l) S | Good T} := by
  apply LayerProofs.deletion_count <;> assumption

/-- High cost. -/
theorem high_cost_chance (hm : m.natDegree ≤ d) (Dom : Finset B) {As ρ : ℕ} (h : d + ρ ≤ As) :
    Pr (fun π : R →ₗ[B] B => ∃ S ⊆ Dom, #S = As ∧ ρ ≤ cost t ψ η U d m S ∧ Passes t ψ η U d m R' π S) ≤
      bb #Dom d As ρ / (Fintype.card B : ℝ) ^ ρ := by
  apply LayerProofs.high_cost_chance <;> assumption

/-- The cost of a whole set, with p = max(deg D*, deg P* - k) and m_1 = gcd(m, D*). -/
theorem whole_set_cost {k : ℕ} (hS : ∀ x ∈ S, Free t x) (hm : m.Monic) (hd : d = k + m.natDegree) (hc : d ≤ #S)
    (hr : ∀ x ∈ S, m.eval x ≠ 0) {φ : Vec B W} (h0 : φ.1 ≠ 0)
    (whole : ∀ D, Ker t ψ η U d m S D → ∃ f : B[X], frac U m S D = f • φ) :
    min (#S - d) (max φ.1.natDegree (univ.sup fun i => (φ.2 i).natDegree - k) +
      #{x ∈ S | ¬ Fitted φ x (U x)} - (EuclideanDomain.gcd m φ.1).natDegree) ≤ cost t ψ η U d m S := by
  apply LayerProofs.whole_set_cost <;> assumption

/-- The identity (∗), D z = zOf, from more than d + p fitted agreeing points. -/
theorem star_identity {k p : ℕ} {φ : Vec B W} (hφ : Named t ψ η k p φ) {δ : ℕ} (hm : m.natDegree ≤ δ)
    (hR : ∀ i, (R' i).natDegree ≤ δ) {π : R →ₗ[B] B} {z : B[X]} (hz : z.degree < (k + δ : ℕ))
    (hS : ∀ x ∈ S, Fitted φ x (U x) ∧ Agrees t ψ η m R' π z x (U x)) (hc : k + δ + p < #S) :
    φ.1 * z = zOf t ψ η m R' π φ := by
  apply LayerProofs.star_identity <;> assumption

/-- Under (∗), z agrees at all fitted points. -/
theorem star_agrees {k p : ℕ} {φ : Vec B W} (hφ : Named t ψ η k p φ) {π : R →ₗ[B] B} {z : B[X]}
    (h : φ.1 * z = zOf t ψ η m R' π φ) {x : B} {u : W → B} (hx : Free t x) (hu : Fitted φ x u) :
    Agrees t ψ η m R' π z x u := by
  apply LayerProofs.star_agrees <;> assumption

/-- Honest rows pass the point test at every point that is no root of 𝓜. -/
theorem honest_agrees {k δ : ℕ} (f : W → B[X]) (hf : ∀ i, (f i).degree < k) (hm : m.natDegree ≤ δ)
    (hR : ∀ i, (R' i).natDegree ≤ δ) (π : R →ₗ[B] B) :
    (zOf t ψ (dot t ψ f) m R' π (1, f)).degree < (k + δ : ℕ) ∧ ∀ x, Free t x →
      Agrees t ψ (dot t ψ f) m R' π (zOf t ψ (dot t ψ f) m R' π (1, f)) x fun i => (f i).eval x := by
  apply LayerProofs.honest_agrees <;> assumption

end

/-! ## Naming, the test, the points, the decoder -/
section

/-- Naming. Off first coins of density ε_1, η names at most one φ; sets of cost at most 𝗆 with a kernel
vector of another fraction pass with chance at most ε' over (θ, π). -/
theorem naming_chance {B W Ω Θ : Type} [Field B] [Fintype B] [Fintype W] [Fintype Ω] [Fintype Θ]
    {R : Ω → Type} [∀ o, CommRing (R o)] [∀ o, Algebra B (R o)] [∀ o, Finite (R o)]
    (t : ∀ o, R o) (ψ : ∀ o, W → R o) (Dom : Finset B) (U : B → W → B) {k δ As mm : ℕ} (m : Θ → B[X])
    (hm : ∀ θ, m θ ≠ 0 ∧ (m θ).natDegree ≤ δ) (hA : k + δ + mm < As) {ε' col : ℝ} (hε : 0 < ε')
    (h0 : 0 ≤ col) (hcol : ∀ N : W → B[X], N ≠ 0 → (∀ i, (N i).natDegree ≤ k + 2 * δ + 2 * mm) →
      Pr (fun o => dot (t o) (ψ o) N = 0) ≤ col) :
    Off (epsLong (Fintype.card B) #Dom (k + δ) As mm ε' col) fun o => ∀ η : R o, ∃ φs : Option (Vec B W),
      (∀ φ ∈ φs, Named (t o) (ψ o) η k (mm + δ) φ) ∧ ∀ R' : Θ → W → B[X],
      Pr (fun c : Θ × (R o →ₗ[B] B) => ∃ S ⊆ Dom, #S = As ∧
        cost (t o) (ψ o) η U (k + δ) (m c.1) S ≤ mm ∧ Passes (t o) (ψ o) η U (k + δ) (m c.1) (R' c.1) c.2 S ∧
        ∃ D ≠ 0, Ker (t o) (ψ o) η U (k + δ) (m c.1) S D ∧
          ∀ φ ∈ φs, ¬ ∃ f : B[X], frac U (m c.1) S D = f • φ) ≤ ε' := by
  apply LayerProofs.naming_chance <;> assumption

/-- Rounds 1 and 6 of modulus_row_knowledge up to (∗), for any family of rings and any multipliers. -/
theorem test_theorem {B W Ω Θ : Type} [Field B] [Fintype B] [Fintype W] [Fintype Ω] [Fintype Θ]
    {R : Ω → Type} [∀ o, CommRing (R o)] [∀ o, Algebra B (R o)] [∀ o, Finite (R o)]
    (t : ∀ o, R o) (ψ : ∀ o, W → R o) (Dom : Finset B) (U : B → W → B) {k δ As mm g c e : ℕ}
    {m : Θ → B[X]} (hm : Mult m δ g c) (hg : 2 ≤ g) (hA : k + δ + mm + 2 * g ≤ As) (he : e ≤ As)
    {ε' col : ℝ} (hε : 0 < ε') (h0 : 0 ≤ col)
    (hcol : ∀ N : W → B[X], N ≠ 0 → (∀ i, (N i).natDegree ≤ k + 2 * δ + 2 * mm) →
      Pr (fun o => dot (t o) (ψ o) N = 0) ≤ col) :
    Off (epsLong (Fintype.card B) #Dom (k + δ) As mm ε' col) fun o => ∀ η : R o, ∃ φs : Option (Vec B W),
      (∀ φ ∈ φs, Named (t o) (ψ o) η k (2 * g - 1) φ) ∧
      ∀ R' : Θ → W → B[X], (∀ θ i, (R' θ i).natDegree ≤ δ) →
      Off (bb #Dom (k + δ) As (mm + 1) / (Fintype.card B : ℝ) ^ (mm + 1) + ε' +
        if φs.isSome then (#Dom).choose e / (Fintype.card B : ℝ) ^ e else
          1 / (Fintype.card B : ℝ) ^ g + (c * badCls (k + δ) δ As mm g : ℕ) / Fintype.card Θ)
        fun a : Θ × (R o →ₗ[B] B) => Pins (t o) (ψ o) η Dom U (k + δ) As e φs (m a.1) (R' a.1) a.2 := by
  apply LayerProofs.test_theorem <;> assumption

/-- t of the strata, a point each. -/
theorem strata_cover {B St Pt Ω : Type} [Fintype St] [Fintype Pt] [Fintype Ω] {t : ℕ} (pt : St × Pt ↪ B)
    (draw : Ω → Coin7 St Pt t) {fac : ℝ} (h0 : 0 ≤ fac) (h : Near draw fac) (G : B → Prop) :
    Pr (fun ω => Opens pt (draw ω) G) ≤
      fac * (#{a ∈ univ.map pt | G a} / Fintype.card (St × Pt) : ℝ) ^ t := by
  apply LayerProofs.strata_cover <;> assumption

/-- The decoder. -/
theorem decoder {B W : Type} [Field B] {k p e : ℕ} {φ : Vec B W} (h0 : φ.1 ≠ 0) (hD : φ.1.natDegree ≤ p)
    (hP : ∀ i, (φ.2 i).natDegree ≤ k + p) (U u : B → W → B) (T : Finset B)
    (he : #{a ∈ T | u a = U a ∧ ¬ Fitted φ a (U a)} < e)
    (hΔ : #{a ∈ T | u a ≠ U a} + Delta k p e ≤ #{a ∈ T | u a = U a}) :
    Decodes k p e T u fun i => φ.2 i / φ.1 := by
  apply LayerProofs.decoder <;> assumption

end

/-! ## Roots, forms and masks -/
section
variable {B K W L G V : Type} [Field B] [Field K] [Algebra B K] [Fintype B] [Fintype K] [Fintype W]
  [Fintype L] [Fintype V] {s dd : ℕ}

/-- Schwartz-Zippel for distinct nonconstant monomials. -/
theorem monos_root [Fintype G] {mon : G → V →₀ ℕ} (h : Monos mon dd) (c₀ : K) {c : G → K} (hc : c ≠ 0) :
    Pr (fun a : V → K => c₀ + ∑ g, monv (mon g) a * c g = 0) ≤ dd / Fintype.card K := by
  apply LayerProofs.monos_root <;> assumption

theorem dot_root_le (x : First B K W L G V s dd) {J : ℕ} (N : W → B[X]) (h0 : N ≠ 0) (hN : ∀ i, (N i).natDegree ≤ J) :
    Pr (fun o : Coin1 K V s => dot (AdjoinRoot.root _) (x.ψ o) N = 0) ≤ colN (Fintype.card K) dd s J := by
  apply LayerProofs.dot_root_le <;> assumption

/-- Free means 𝓜(x) ≠ 0. -/
theorem free_iff (c : Fin s → K) (x : B) :
    Free (AdjoinRoot.root (Mod c)) x ↔ (Mod c).eval (algebraMap B K x) ≠ 0 := by
  apply LayerProofs.free_iff <;> assumption

/-- The coefficient vectors give each monic polynomial of degree s once. -/
theorem mod_bijective :
    Set.BijOn (Mod : (Fin s → K) → K[X]) Set.univ {M | M.Monic ∧ M.natDegree = s} := by
  apply LayerProofs.mod_bijective <;> assumption

/-- A uniform π_0 gives a uniform form π. -/
theorem pi_bijective {τ : K →ₗ[B] B} (hτ : τ ≠ 0) (c : Fin s → K) : Function.Bijective (piOf τ c) := by
  apply LayerProofs.pi_bijective <;> assumption

/-- As linear algebra: the masks reach every (η, openings, quotient of z) that meets the tests on T. -/
theorem mask_onto_form (κ : Basis L B K) (τ : K →ₗ[B] B) (l₀ : L) (κs : K)
    (hκ : ∀ l, τ (κ l * κs) = if l = l₀ then 1 else 0) (c π₀ : Fin s → K) (hc : CoprimeCoords κ τ κs c π₀)
    (T : Finset B) (hT : ∀ x ∈ T, Free (AdjoinRoot.root (Mod c)) x) {k : ℕ} (hk : 2 * s + #T ≤ k)
    (η : Rg c) (o : B → L → B) (y : B[X]) (hy : y.degree < k)
    (test : ∀ x ∈ T, y.eval x = o x l₀ +
      piOf τ c π₀ (qu (AdjoinRoot.root _) (fun l => algebraMap K (Rg c) (κ l)) η x (o x))) :
    ∃ M : L → B[X], (∀ l, (M l).degree < k) ∧
      dot (AdjoinRoot.root _) (fun l => algebraMap K (Rg c) (κ l)) M = η ∧
      (∀ x ∈ T, ∀ l, (M l).eval x = o x l) ∧
      M l₀ + piX (piOf τ c π₀) (Xi (AdjoinRoot.root _) (fun l => algebraMap K (Rg c) (κ l)) η (1, M)) = y := by
  apply LayerProofs.mask_rows_onto <;> assumption

/-- Rows with the same openings on T and the same z mod m give the same law of
(η, z, openings), over uniform masks. -/
theorem mask_hiding (x : First B K W L G V s dd) (hx : ∀ l, ∃ i, x.num i = (none, l)) (τ : K →ₗ[B] B) (l₀ : L)
    (κs : K) (hκ : ∀ l, τ (x.κ l * κs) = if l = l₀ then 1 else 0) (o : Coin1 K V s) (π₀ : Fin s → K)
    (T : Finset B) (h1 : ∀ a ∈ T, (Mod o.1).eval (algebraMap B K a) ≠ 0)
    (h2 : CoprimeCoords x.κ τ κs o.1 π₀) {k : ℕ} (hk : 2 * s + #T ≤ k)
    (m : B[X]) (hm0 : m ≠ 0) (hm : ∀ a ∈ T, m.eval a ≠ 0) (R' : W → B[X]) (hR : ∀ i, (R' i).degree ≤ m.degree)
    (hM : ∀ i l, x.num i = (none, l) → R' i = if l = l₀ then m else 0)
    (f f' : W → B[X]) (hf : ∀ i, (f i).degree < k ∧ (f' i).degree < k)
    (same : ∀ a ∈ T, ∀ i, (x.num i).1 ≠ none → (f i).eval a = (f' i).eval a)
    (upg_form : m ∣ ∑ i, R' i * (f i - f' i)) (E : Rg o.1 × B[X] × (T → W → B) → Prop) :
    Pr (fun M : L → Fin k → B => E (view (AdjoinRoot.root _) (x.ψ o) m R' (piOf τ o.1 π₀) T (x.rows f M))) =
    Pr (fun M : L → Fin k → B => E (view (AdjoinRoot.root _) (x.ψ o) m R' (piOf τ o.1 π₀) T (x.rows f' M))) := by
  apply LayerProofs.mask_rows_hiding <;> assumption

/-- 𝓜 has a root in B with chance at most Q/q. -/
theorem plain_root :
    Pr (fun c : Fin s → K => ¬ NoRoot B c) ≤ Fintype.card B / Fintype.card K := by
  apply LayerProofs.plain_root <;> assumption

/-- Given any 𝓜, the coordinates have a common factor with chance at most Q/(q - Q). -/
theorem plain_coprime (κ : Basis L B K) (τ : K →ₗ[B] B) (l₀ : L) (κs : K)
    (hκ : ∀ l, τ (κ l * κs) = if l = l₀ then 1 else 0) (hq : Fintype.card B < Fintype.card K) (c : Fin s → K) :
    Pr (fun π₀ : Fin s → K => ¬ CoprimeCoords κ τ κs c π₀) ≤
      Fintype.card B / (Fintype.card K - Fintype.card B : ℝ) := by
  apply LayerProofs.plain_coprime <;> assumption

end

/-! ## Column knowledge -/
section
variable {F B K W L G V J I V' St Pt Ω : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype V'] [Fintype St] [Fintype Pt] [Fintype Ω] {s dd dl μ k₀ t : ℕ}

/-- The m_θ(σ) have the four properties. -/
theorem theta_mult (y : Layout F B J μ k₀) (hμ : 1 ≤ μ) :
    Mult (fun θ : Theta F K => y.m θ.1) (finrank F B * finrank B K * μ) (finrank B K) (finrank F B * finrank B K) := by
  apply LayerProofs.theta_mult <;> assumption

/-- For degree 2^(a+1) at least q - √q elements have full degree. -/
theorem theta_card {a : ℕ} (h : finrank F K = 2 ^ (a + 1)) :
    Fintype.card K ≤ Fintype.card (Theta F K) + Fintype.card F ^ 2 ^ a := by
  apply LayerProofs.theta_card <;> assumption

/-- A layout exists for each monic σ and basis e. -/
theorem layout_exists {E : Type} [Fintype E] (e : Basis E F B) (σ : F[X]) (h1 : σ.Monic) (h2 : σ.natDegree = μ)
    (hμ : 1 ≤ μ) : ∃ y : Layout F B (E × Fin μ) μ k₀, y.σ = σ ∧ (∀ g, y.pr g = g %ₘ X ^ k₀) ∧
      ∀ f : B[X], f = ∑ j : E × Fin μ, C (e j.1) * X ^ (j.2 : ℕ) * y.lift (y.cmp f j) := by
  apply LayerProofs.layout_exists <;> assumption

/-- **Column knowledge** for any layout and inner argument. -/
theorem modulus_row_knowledge (x : First B K W L G V s dd) (y : Layout F B J μ k₀) (n : Inner F K W J I V' dl)
    {τ : K →ₗ[B] B} (hτ : τ ≠ 0) (𝓘 : Finset W) (iM : W) (pt : St × Pt ↪ B) (draw : Ω → Coin7 St Pt t)
    {As mm e : ℕ} {ε' nθ fac : ℝ} (hε : 0 < ε') (h0 : 0 < nθ) (hθ : nθ ≤ Fintype.card (Theta F K))
    (h1 : 0 ≤ fac) (hd : Near draw fac)
    (h : Sizes (Fintype.card B) (Fintype.card K) (Fintype.card (St × Pt)) (finrank F B) (finrank B K)
      μ k₀ As mm e) :
    Knows x y n τ 𝓘 iM pt draw As (2 * finrank B K - 1) e
      (errs (Fintype.card B) (Fintype.card K) (Fintype.card (St × Pt)) (finrank F B) (finrank B K)
        s dd dl μ k₀ t As mm n.dg (fun i => #(n.D i)) ε' nθ fac) := by
  apply LayerProofs.modulus_row_knowledge <;> assumption

/-- Completeness: for honest rows whose grid sum of Ψ is 0, honest messages pass the checks, and the point test at every
point that is no root of 𝓜. -/
theorem complete (x : First B K W L G V s dd) (y : Layout F B J μ k₀) (n : Inner F K W J I V' dl)
    (τ : K →ₗ[B] B) (𝓘 : Finset W) (iM : W) (hμ : 1 ≤ μ) (f : W → B[X])
    (hf : ∀ i, (f i).degree < (μ * k₀ : ℕ)) (hw : n.Wit (y.pp f)) (h0 : n.c0 (y.pp f) = 0) :
    ∀ o : Coin1 K V s, ∃ η : Rg o.1, ∀ l, ∃ P₁, ∀ r₁, ∃ P₂, ∀ r₂, ∃ P₃, ∀ r₃, ∃ v v₀,
      ∀ c : Coin6 F B K 𝓘 s, ∃ z, Checks y n l P₁ P₂ P₃ (r₁, r₂, r₃) v v₀ c.1.1.1 c.1.2.1 z ∧
        ∀ a, (Mod o.1).eval (algebraMap B K a) ≠ 0 →
          Agr x y n τ 𝓘 iM o η (r₁, r₂, r₃) c z a fun i => (f i).eval a := by
  apply LayerProofs.complete <;> assumption

/-- modulus_row_knowledge at a certified row: p = 15, e = 34, Δ = k + 97. -/
theorem modulus_row_knowledge_b16 (r : Row) (hr : r.Holds) (hF : Fintype.card F = 2) (hB : Fintype.card B = 2 ^ 16)
    (hK : Fintype.card K = 2 ^ 128) (x : First B K W L G V r.s r.dd) (y : Layout F B J r.μ r.k₀)
    (n : Inner F K W J I V' 8) {τ : K →ₗ[B] B} (hτ : τ ≠ 0) (𝓘 : Finset W) (iM : W) (pt : St × Pt ↪ B)
    (hℓ : Fintype.card (St × Pt) = r.ℓ) (draw : Ω → Coin7 St Pt r.t) (hd : Near draw (1 + 1 / 2 ^ r.fb)) :
    Knows x y n τ 𝓘 iM pt draw r.As 15 34 (r.errs n.dg fun i => #(n.D i)) := by
  apply LayerProofs.modulus_row_knowledge_b16 <;> assumption

end

/-! ## Certificates -/
theorem rows_hold : ∀ r ∈ rowsMain ++ rowsMore ++ rowsByRounds ++ rowsAllStrata, r.Holds := LayerProofs.rows_hold

theorem plain_bits : (2 ^ 16 / 2 ^ 128 : ℝ) = 1 / 2 ^ 112 ∧ (2 ^ 16 / (2 ^ 128 - 2 ^ 16) : ℝ) ≤ bits 111900 :=
  LayerProofs.plain_bits

/-- Control: the checker refuses a μ = 4 set at k_0 = 1624. -/
theorem control : LayerProofs.check ⟨4, 1624, 256, 40, 9493, 2388, 638, 1956712, 119500, 116000, 111500, 65536, 19⟩ = false :=
  LayerProofs.control

/-! ## Knowledge soundness, strategies, instances -/
section
variable {F B K W L G V J I V' St Pt Ω : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype V'] [Fintype St] [Fintype Pt] [Fintype Ω] {s dd dl μ k₀ t : ℕ}

/-- Knowledge soundness, with a decoder that reads only the columns of 𝒜. -/
theorem knows_CK {x : First B K W L G V s dd} {y : Layout F B J μ k₀} {n : Inner F K W J I V' dl}
    {τ : K →ₗ[B] B} {𝓘 : Finset W} {iM : W} {pt : St × Pt ↪ B} {draw : Ω → Coin7 St Pt t} {As p e : ℕ}
    {ε : ℕ → ℝ} (h : Knows x y n τ 𝓘 iM pt draw As p e ε) (h0 : ∀ i, 0 ≤ ε i) (hΔ : Delta (μ * k₀) p e ≤ As) :
    CK x y n τ 𝓘 iM pt draw p e ε := by
  apply LayerProofs.knows_CK <;> assumption

/-- With no witness, every prover wins with chance at most the sum of the errors. -/
theorem knows_sound {x : First B K W L G V s dd} {y : Layout F B J μ k₀} {n : Inner F K W J I V' dl}
    {τ : K →ₗ[B] B} {𝓘 : Finset W} {iM : W} {pt : St × Pt ↪ B} {draw : Ω → Coin7 St Pt t} {As p e : ℕ}
    {ε : ℕ → ℝ} (h : Knows x y n τ 𝓘 iM pt draw As p e ε) (h0 : ∀ i, 0 ≤ ε i) (hw : ∀ w, ¬ n.Wit w)
    (σ : Strat F B K W V V' s 𝓘) :
    wins x y n τ 𝓘 iM pt draw σ ≤ ε 1 + ε 2 + ε 3 + ε 4 + ε 5 + ε 6 + ε 7 := by
  apply LayerProofs.knows_sound <;> assumption

/-- The honest prover, with no test of coins, wins with chance at least 1 - Q/q. -/
theorem honest_wins {x : First B K W L G V s dd} {y : Layout F B J μ k₀} {n : Inner F K W J I V' dl}
    {τ : K →ₗ[B] B} {𝓘 : Finset W} {iM : W} {pt : St × Pt ↪ B} {draw : Ω → Coin7 St Pt t} [Nonempty Ω]
    [Nonempty (Theta F K)] (hD : ∀ i, ∃ r, r ∉ n.D i) (hμ : 1 ≤ μ) (f : W → B[X])
    (hf : ∀ i, (f i).degree < (μ * k₀ : ℕ)) (hw : n.Wit (y.pp f)) (h0 : n.c0 (y.pp f) = 0) :
    ∃ σ, 1 - (Fintype.card B / Fintype.card K : ℝ) ≤ wins x y n τ 𝓘 iM pt draw σ := by
  apply LayerProofs.honest_wins <;> assumption

/-- Knowledge soundness at a certified row. -/
theorem CK_row (r : Row) (hr : r.Holds) (hF : Fintype.card F = 2) (hB : Fintype.card B = 2 ^ 16)
    (hK : Fintype.card K = 2 ^ 128) (x : First B K W L G V r.s r.dd) (y : Layout F B J r.μ r.k₀)
    (n : Inner F K W J I V' 8) {τ : K →ₗ[B] B} (hτ : τ ≠ 0) (𝓘 : Finset W) (iM : W) (pt : St × Pt ↪ B)
    (hℓ : Fintype.card (St × Pt) = r.ℓ) (draw : Ω → Coin7 St Pt r.t) (hd : Near draw (1 + 1 / 2 ^ r.fb)) :
    CK x y n τ 𝓘 iM pt draw 15 34 (r.errs n.dg fun i => #(n.D i)) := by
  apply LayerProofs.CK_row <;> assumption
end

/-- Non-vacuity at the sets of rowsMain: 64 strata of 1,024 points, 256 groups of 8 rows. -/
theorem instance_real : ∀ r ∈ rowsMain,
    Instance 16 8 r.μ r.k₀ r.dd r.t r.s 64 1024 (1 - 1 / 2 ^ 112) (1 / 2 ^ 107) :=
  LayerProofs.instance_real

/-- Non-vacuity on F_2 ⊂ F_256 ⊂ F_65536: μ = 2, k_0 = 30, 𝗌 = 18, 24 of 32 strata (A = 180, 𝗆 = 11, e = 8). -/
theorem instance_tiny : Instance 8 2 2 30 4 24 18 32 8 (1 - 1 / 256) (1 / 128) :=
  LayerProofs.instance_tiny

/-- The form L (pp, then one entry of the components of one phase) is B-linear, so it can be applied
to the last clause of Knows. -/
theorem read_linear {F B E : Type} [Field F] [Field B] [Algebra F B] [Fintype E] {μ k₀ : ℕ} (e : Basis E F B)
    (y : Layout F B (E × Fin μ) μ k₀)
    (hy : ∀ f : B[X], f = ∑ j : E × Fin μ, C (e j.1) * X ^ (j.2 : ℕ) * y.lift (y.cmp f j))
    (p : Fin μ) (ent : F[X] →ₗ[F] F) :
    ∃ Lr : B[X] →ₗ[B] B, ∀ f, Lr f = ∑ u, ent (y.pr (y.cmp f (u, p))) • e u :=
  LayerProofs.read_linear e y hy p ent

/-! ## The claim layer; six rounds -/
section
variable {F B K W L G V J I V' St Pt Ω : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype V'] [Fintype St] [Fintype Pt] [Fintype Ω] {s dd dl μ k₀ t : ℕ}

/-- Rounds 1 and 6 with the claims v, v₀, for any weights and any domain. -/
theorem claims (x : First B K W L G V s dd) (y : Layout F B J μ k₀) {τ : K →ₗ[B] B} (hτ : τ ≠ 0)
    (𝓘 : Finset W) (iM : W) (Dom : Finset B) {As mm e : ℕ} {ε' nθ : ℝ} (hε : 0 < ε') (h0 : 0 < nθ)
    (hθ : nθ ≤ Fintype.card (Theta F K))
    (h : Sizes (Fintype.card B) (Fintype.card K) #Dom (finrank F B) (finrank B K) μ k₀ As mm e) :
    Claims x y τ 𝓘 iM Dom As (2 * finrank B K - 1) e
      (epsLong (Fintype.card B) #Dom (μ * k₀ + finrank F B * finrank B K * μ) As mm ε'
        (colN (Fintype.card K) dd s (μ * k₀ + 2 * (finrank F B * finrank B K * μ) + 2 * mm)))
      (eps6 (Fintype.card B) (Fintype.card K) #Dom k₀ μ As mm (finrank F B) (finrank B K) ε' nθ) := by
  apply LayerProofs.claims <;> assumption

theorem combined_protocol (x : First B K W L G V s dd) (y : Layout F B J μ k₀) (n : Inner F K W J I V' dl)
    {τ : K →ₗ[B] B} (hτ : τ ≠ 0) (𝓘 : Finset W) (iM : W) (pt : St × Pt ↪ B) (draw : Ω → Coin7 St Pt t)
    {As mm e : ℕ} {ε' nθ fac : ℝ} (hε : 0 < ε') (h0 : 0 < nθ) (hθ : nθ ≤ Fintype.card (Theta F K))
    (h1 : 0 ≤ fac) (hd : Near draw fac)
    (h : Sizes (Fintype.card B) (Fintype.card K) (Fintype.card (St × Pt)) (finrank F B) (finrank B K)
      μ k₀ As mm e)
    (hJ : Fintype.card (St × Pt) * (μ * k₀ + 2 * (2 * finrank B K - 1)) < (As - (e - 1)) ^ 2) :
    KnowsClaimLayer x y n τ 𝓘 iM pt draw As (2 * finrank B K - 1) e fun i =>
      errs (Fintype.card B) (Fintype.card K) (Fintype.card (St × Pt)) (finrank F B) (finrank B K)
        s dd dl μ k₀ t As mm n.dg (fun i => #(n.D i)) ε' nθ fac i +
      if i = 1 then listL (Fintype.card (St × Pt)) (As - (e - 1)) (μ * k₀ + 2 * (2 * finrank B K - 1)) *
        (dl / Fintype.card K : ℝ) else 0 := by
  apply LayerProofs.claim_layer_knowledge <;> assumption
end

/-- The list sizes of the two six-round sets of rowsByRounds. -/
theorem six_lists : (2 ^ 16 * (8 * 1616 + 30) < (29415 - 33) ^ 2 ∧ listL (2 ^ 16) (29415 - 33) (8 * 1616 + 30) = 76) ∧
    2 ^ 16 * (4 * 1621 + 30) < (20796 - 33) ^ 2 ∧ listL (2 ^ 16) (20796 - 33) (4 * 1621 + 30) = 222 :=
  LayerProofs.six_lists

/-- ε_1 + 8L/q of the two six-round sets of rowsByRounds. -/
theorem six_bits : (1 / 2 ^ 149 + 76 * (8 / 2 ^ 128) : ℝ) ≤ bits 118700 ∧
    (1 / 2 ^ 140 + 222 * (8 / 2 ^ 128) : ℝ) ≤ bits 117200 :=
  LayerProofs.six_bits

/-- d_i/(q - m_i) at m_i = 64, 32, 1081. -/
theorem round_bits : (5 * 63 / (2 ^ 128 - 64) : ℝ) ≤ bits 119700 ∧ (5 * 31 / (2 ^ 128 - 32) : ℝ) ≤ bits 120700 ∧
    (5 * 1080 / (2 ^ 128 - 1081) : ℝ) ≤ bits 115600 :=
  LayerProofs.round_bits

/-! ## The test on sample points, for Theorem L of notes/short-proofs/folded-row-per-level.md -/
/-- For ζ uniform on any set Z of elements of full degree, any form Φ and weights R' that read the fold ω.
The last two clauses are the extractor. -/
theorem fold_weights_extract {F B K J Θ : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K] [Algebra B K]
    [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype J] [Fintype Θ] {μ k₀ ℓ w As r δ d : ℕ}
    (y : Layout F B J μ k₀) (hμ : 1 ≤ μ) (hg : 2 ≤ finrank B K) {τ : K →ₗ[B] B} (hτ : τ ≠ 0)
    (hδ : δ = finrank F K * μ) (hd : d = μ * k₀ - 1 + δ) (hA : d + r < As) {ε nθ : ℝ} (hε : 0 < ε)
    (h0 : 0 < nθ) (Z : Θ ↪ Theta F K) (hθ : nθ ≤ Fintype.card Θ) (Dom : Finset B) (U : B → Fin w → B) :
    Off (epsLong (Fintype.card B) #Dom d As r ε (((d + δ + 2 * r + w : ℕ) / Fintype.card K : ℝ) ^ ℓ))
    fun o : Fin ℓ → K × K => ∀ v : Fin ℓ → K, ∃ φs : Option (Vec B (Fin w)),
    ∀ (ω : Fin w → J → K) (h : K[X]) (Φ : Θ → B[X] →+ K) (R' : Θ → Fin w → B[X]),
      h.degree < k₀ → (∀ ζ i, (R' ζ i).natDegree ≤ δ) →
      (∀ ζ g f, Φ ζ (y.lift g * f) = aeval (Z ζ).1 g * Φ ζ f) →
      (∀ ζ i f, Φ ζ (R' ζ i * f) = ∑ j, ω i j * aeval (Z ζ).1 (y.cmp f j)) →
    Off (bb #Dom d As (r + 1) / (Fintype.card B : ℝ) ^ (r + 1) + ε + (k₀ + 2 * (finrank F B * (r + δ)) : ℕ) / nθ)
    fun c : Θ × (Fin ℓ → K) => ∀ z : B[X], z.degree < d → Φ c.1 z = h.eval (Z c.1).1 →
      ∀ S ⊆ Dom, #S = As → (∀ x ∈ S, AgrL τ o v c.2 (y.m (Z c.1).1) (R' c.1) z x (U x)) →
      ∃ φ ∈ φs, h = comb ω (y.pp fun i => φ.2 i / φ.1) ∧ #{x ∈ S | ¬ Fitted φ x (U x)} ≤ r ∧
        (∃ D ≠ 0, Ker (fun j => (o j).1) (fun (i : Fin w) j => (o j).2 ^ (i : ℕ)) v U d (y.m (Z c.1).1) S D) ∧
        ∀ D ≠ 0, Ker (fun j => (o j).1) (fun (i : Fin w) j => (o j).2 ^ (i : ℕ)) v U d (y.m (Z c.1).1) S D →
          ∀ i, (frac U (y.m (Z c.1).1) S D).2 i / (frac U (y.m (Z c.1).1) S D).1 = φ.2 i / φ.1 := by
  apply LayerProofs.last_layer_knowledge <;> assumption

/-- Such Φ, R' exist for all weights, and honest rows pass. -/
theorem fold_weights_complete {F B K J : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
    [Algebra B K] [Fintype B] [Fintype K] [Fintype J] {μ k₀ ℓ w : ℕ} (y : Layout F B J μ k₀)
    (hk : 1 ≤ μ * k₀) (τ : K →ₗ[B] B) (ω : Fin w → J → K) :
    ∃ (Φ : Theta F K → B[X] →+ K) (R' : Theta F K → Fin w → B[X]),
      (∀ ζ i, (R' ζ i).natDegree ≤ finrank F K * μ) ∧ (∀ ζ g f, Φ ζ (y.lift g * f) = aeval ζ.1 g * Φ ζ f) ∧
      (∀ ζ i f, Φ ζ (R' ζ i * f) = ∑ j, ω i j * aeval ζ.1 (y.cmp f j)) ∧
      ∀ f : Fin w → B[X], (∀ i, (f i).degree < (μ * k₀ : ℕ)) → ∀ (o : Fin ℓ → K × K) ζ γ, ∃ z : B[X],
        z.degree < (μ * k₀ - 1 + finrank F K * μ : ℕ) ∧ Φ ζ z = (comb ω (y.pp f)).eval ζ.1 ∧
        ∀ x, (∀ j, algebraMap B K x ≠ (o j).1) → AgrL τ o (fun j => ∑ i : Fin w, (o j).2 ^ (i : ℕ) *
          aeval (o j).1 (f i)) γ (y.m ζ.1) (R' ζ) z x fun i => (f i).eval x :=
  LayerProofs.last_layer_complete y hk τ ω

/-! ## The arithmetisation, the test, the draw -/
section
variable {F K W J I V N N' Sy Bx : Type} [Field F] [Field K] [Algebra F K] [Fintype W] [Fintype J]
  [Fintype I] [Fintype Sy] [Fintype Bx] {dl : ℕ}
/-- The arithmetisation gives an inner argument: Φ has degree at most 5(m_i - 1) in Z_i,
the grid sum and the checks are as Inner asks, and a witness is a solution of the equations. -/
theorem arith_inner (a : Arith K W J I V N N' Sy Bx dl) : ∃ n : Inner F K W J I V dl, a.Gives n ∧
    (∀ w, n.Wit w ↔ ∀ ι, ∑ p ∈ a.cells, ∑ s, a.Γ ι p s * a.sym (a.cellRow w p) (a.c p) s = a.y ι) ∧
    ∀ r (w : W → J → F[X]), comb (n.γ r) w = a.wZ w r ∧ comb (n.γ0 r) w = a.w0Z w r :=
  LayerProofs.arith_inner a

/-- Arith is inhabited: one equation, entry 0 of a bit row equals y; it has a witness iff y lies in F. -/
theorem arith_exists [Fintype K] (hK : 3 ≤ Fintype.card K) (hd : 1 ≤ dl) (i : W) (j : J) (y : K) :
    ∃ a : Arith K W J Unit Unit Unit Unit Unit Empty dl, (∀ i, #(a.D i) = 3) ∧ a.y () = y ∧
      (∀ w : W → J → F[X], a.lhs () w = algebraMap F K ((w i j).coeff 0)) ∧
      ∀ r (w : W → J → F[X]), a.Ψ r (a.w0Z w r) = 0 :=
  LayerProofs.arith_exists hK hd i j y
end

section
variable {B K W L G V : Type} [Field B] [Field K] [Algebra B K] [Fintype B] [Fintype K] [Fintype W]
  [Fintype L] [Fintype V] {s dd : ℕ}
/-- The computed test: M = X_s + Σ M_j X_j is a uniform monic polynomial. -/
theorem spec_mod (Xs : Fin s → B[X]) (hX : ∀ j, (Xs j).degree = (j : ℕ)) (Xt : K[X]) (h1 : Xt.Monic)
    (h2 : Xt.natDegree = s) : ∃ e : (Fin s → K) ≃ (Fin s → K), ∀ c, Mod (e c) = Xt + grad Xs c :=
  LayerProofs.spec_mod Xs hX Xt h1 h2

/-- The computed test: gam = hi(M S^) is a bijection of S, so π_0 = gam is uniform. -/
theorem spec_gam (c : Fin s → K) (N : K[X]) (h1 : N.Monic) (h2 : s ≤ N.natDegree) (Xs : Fin s → B[X])
    (hX : ∀ j, (Xs j).degree = (N.natDegree - s + j : ℕ)) :
    ∃ e : (Fin s → K) ≃ (Fin s → K), ∀ S, pol (e S) = Mod c * grad Xs S /ₘ N :=
  LayerProofs.spec_gam c N h1 h2 Xs hX

/-- The computed test is the point test for z shifted by m τ pp(y π_0/𝓜). -/
theorem spec_test (x : First B K W L G V s dd) (o : Coin1 K V s) (τ : K →ₗ[B] B) {N : K[X]} (hN : N.Monic)
    (Sh y : K[X]) (π₀ : Fin s → K) (h : pol π₀ = Mod o.1 * Sh /ₘ N) (m : B[X]) (R' : W → B[X]) (z : B[X])
    (a : B) (u : W → B) :
    SpecTest x o τ N Sh y m R' z a u ↔ Agrees (AdjoinRoot.root _) (x.ψ o) (AdjoinRoot.mk _ y) m R'
      (piOf τ o.1 π₀) (z + shift τ o.1 π₀ y m) a u :=
  LayerProofs.spec_test x o τ hN Sh y π₀ h m R' z a u
end

section
variable {F B K W L G V J I V' St Pt Ω : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype V'] [Fintype St] [Fintype Pt] [Fintype Ω] {s dd dl μ k₀ t : ℕ}
/-- The other checks do not see the shift. -/
theorem spec_checks (y : Layout F B J μ k₀) (n : Inner F K W J I V' dl) (hs : s ≤ μ * k₀) (τ : K →ₗ[B] B)
    (c π₀ : Fin s → K) {η : K[X]} (hη : η.degree < s) (l : V' → K) (P₁ P₂ P₃ : K[X]) (r : K × K × K)
    (v v₀ : K[X]) (θ ξ : K) (z : B[X]) :
    Checks y n l P₁ P₂ P₃ r v v₀ θ ξ (z + shift τ c π₀ η (y.m θ)) ↔ Checks y n l P₁ P₂ P₃ r v v₀ θ ξ z :=
  LayerProofs.spec_checks y n hs τ c π₀ hη l P₁ P₂ P₃ r v v₀ θ ξ z
end

section
variable {St Pt Wd : Type} [Fintype St] [Fintype Pt] [Fintype Wd]
/-- The uniform draw has factor 1. -/
theorem near_id {α : Type} [Fintype α] : Near (id : α → α) 1 :=
  LayerProofs.near_id

/-- Choosing the u unopened strata one by one costs the factor f^u. -/
theorem draw_near {step : List St → Wd → St} {f : ℝ} (h0 : 0 ≤ f) (h : Picks step f) {u t : ℕ}
    (hu : u + t = Fintype.card St) : ∃ draw : (Fin u → Wd) × (St → Pt) → Coin7 St Pt t,
      (∀ ω, (draw ω).1.1 = (chosen step u ω.1).toFinsetᶜ ∧ (draw ω).2 = ω.2) ∧ Near draw (f ^ u) :=
  LayerProofs.draw_near h0 h hu

/-- A word reduced modulo the number of strata left. -/
theorem picks_mod {en : List St → ℕ → St} (h : Lists en) {N : ℕ} (hN : 0 < N) :
    Picks (fun h (w : Fin N) => en h (w % (Fintype.card St - h.length))) (1 + Fintype.card St / N) :=
  LayerProofs.picks_mod h hN

/-- A word reduced by multiply and shift. -/
theorem picks_shift {en : List St → ℕ → St} (h : Lists en) {N : ℕ} (hN : 0 < N) :
    Picks (fun h (w : Fin N) => en h (w * (Fintype.card St - h.length) / N)) (1 + Fintype.card St / N) :=
  LayerProofs.picks_shift h hN

/-- Lists is satisfiable. -/
theorem lists_exist [Nonempty St] : ∃ en : List St → ℕ → St, Lists en :=
  LayerProofs.lists_exist

/-- The factor for 32-bit words. -/
theorem draw_factor {n u : ℕ} (hn : n ≤ 128) (hu : u ≤ 63) :
    (1 + n / (2 ^ 32 : ℕ) : ℝ) ^ u ≤ 1 + 1 / 2 ^ 19 :=
  LayerProofs.draw_factor hn hu

/-- The draw factor: at most 63 draws on 32-bit words from at most 128 strata, points exact. -/
theorem draw_words {en : List St → ℕ → St} (h : Lists en) (hn : Fintype.card St ≤ 128) {u t : ℕ} (hu : u ≤ 63)
    (ht : u + t = Fintype.card St) : ∃ draw : (Fin u → Fin (2 ^ 32)) × (St → Pt) → Coin7 St Pt t,
      (∀ ω, (draw ω).1.1 = (chosen (fun h (w : Fin (2 ^ 32)) => en h (w % (Fintype.card St - h.length)))
        u ω.1).toFinsetᶜ ∧ (draw ω).2 = ω.2) ∧ Near draw (1 + 1 / 2 ^ 19) :=
  LayerProofs.draw_words h hn hu ht

/-- The same for multiply and shift. -/
theorem draw_words_shift {en : List St → ℕ → St} (h : Lists en) (hn : Fintype.card St ≤ 128) {u t : ℕ} (hu : u ≤ 63)
    (ht : u + t = Fintype.card St) : ∃ draw : (Fin u → Fin (2 ^ 32)) × (St → Pt) → Coin7 St Pt t,
      (∀ ω, (draw ω).1.1 = (chosen (fun h (w : Fin (2 ^ 32)) => en h (w * (Fintype.card St - h.length) / 2 ^ 32))
        u ω.1).toFinsetᶜ ∧ (draw ω).2 = ω.2) ∧ Near draw (1 + 1 / 2 ^ 19) :=
  LayerProofs.draw_words_shift h hn hu ht
end

/-! ## L5 of notes/short-proofs/proof-codecs-split-merge.md, which uses it at |E| = 2^512, m = 7, |D| = 2^256 -/
/-- For any function h and any additive onto cut, the mean relative entropy is at most m|D|/|E|. -/
theorem keyed_entropy_bound {E V D : Type} [Field E] [Fintype E] [AddCommGroup V] [Fintype V] [Fintype D] {m : ℕ}
    (h : E × V → D) (cut : (Fin m → E) →+ V) (hc : Function.Surjective cut) :
    (∑ a, KL (keyed h cut a) fun d => (∑ a, keyed h cut a d) / Fintype.card (E × V)) / Fintype.card (E × V) ≤
      m * Fintype.card D / Fintype.card E :=
  LayerProofs.keyed_hash_divergence h cut hc

/-! ## Two joins -/
section
variable {F B K W L G V J I V' St Pt Ω : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype V'] [Fintype St] [Fintype Pt] [Fintype Ω] {s dd dl μ k₀ t : ℕ}
  (x : First B K W L G V s dd) (y : Layout F B J μ k₀) (n : Inner F K W J I V' dl)
  (τ : K →ₗ[B] B) (𝓘 : Finset W) (iM : W) (pt : St × Pt ↪ B) (draw : Ω → Coin7 St Pt t)
  (Xt N : K[X]) (Ys : Fin s → B[X])
/-- Knows carries to the raw coins and the computed test. -/
theorem knows_spec (h1 : Xt.Monic) (h2 : Xt.natDegree = s) (hN : N.Monic) (hs : s ≤ N.natDegree)
    (hY : ∀ j, (Ys j).degree = (N.natDegree - s + j : ℕ)) (hk : s ≤ μ * k₀) (hμ : 1 ≤ μ) {As p e : ℕ} {ε : ℕ → ℝ}
    (H : Knows x y n τ 𝓘 iM pt draw As p e ε) : KnowsS x y n τ 𝓘 iM pt draw Xt N Ys As p e ε := by
  apply LayerProofs.knows_spec <;> assumption
end

section
variable {F B E : Type} [Field F] [Field B] [Algebra F B] [Fintype F] [Fintype B] [Fintype E] {μ k₀ : ℕ}
/-- Every tuple of bit rows of degree below k₀ is the tuple of components of a row of degree below μ * k₀. -/
theorem rows_onto (e : Basis E F B) (y : Layout F B (E × Fin μ) μ k₀)
    (hy : ∀ f : B[X], f = ∑ j : E × Fin μ, C (e j.1) * X ^ (j.2 : ℕ) * y.lift (y.cmp f j))
    (w : E × Fin μ → F[X]) (hw : ∀ j, (w j).degree < k₀) :
    ∃ f : B[X], f.degree < (μ * k₀ : ℕ) ∧ ∀ j, y.pr (y.cmp f j) = w j :=
  LayerProofs.rows_onto e y hy w hw
end

/-! ## Hiding for the protocol -/
section
variable {F B K W L G V J I V' N N' Sy Bx E : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype Sy] [Fintype Bx] [Fintype E] {s dd dl μ k₀ t' : ℕ}
variable {x : First B K W L G V s dd} {y : Layout F B J μ k₀} {a : Arith K W J I V' N N' Sy Bx dl}
  (P : Plan x y a E t')

/-- **Hiding on plain coins.** For all coins that are plain, two witnesses give the same law of all messages and
opened columns, over the prover's tape. -/
theorem plain_coins_hiding (n : Inner F K W J I V' dl) (hn : a.Gives n) (hμ : 1 ≤ μ) (hg : 2 ≤ finrank B K)
    (τ : K →ₗ[B] B) (l₀ : L) (κs : K) (hκ : ∀ l, τ (x.κ l * κs) = if l = l₀ then 1 else 0)
    (𝓘 : Finset W) (h𝓘 : ∀ i ∈ 𝓘, P.kind i = .cell) (iM : W) (hM : x.num iM = (none, l₀))
    (o : Coin1 K V s) (l : V' → K) (r : K × K × K) (hr : ∀ i, co r i ∉ n.D i) (c : Coin6 F B K 𝓘 s)
    (T : Finset B) (h1 : ∀ a ∈ T, (Mod o.1).eval (algebraMap B K a) ≠ 0)
    (h2 : CoprimeCoords x.κ τ κs o.1 c.1.2.2)
    (hT : Set.InjOn (fun z : B => aeval z y.σ) T) (t1 : #T ≤ μ * t')
    (t2 : #T + finrank F K ≤ k₀) (t3 : 2 * s + #T ≤ μ * k₀)
    (f f' : W → B[X]) (hf : P.Holds n f) (hf' : P.Holds n f')
    (Ev : ((K → K) × (K → K) × (K → K)) × (K[X] × K[X]) × (Rg o.1 × B[X] × (T → W → B)) → Prop) :
    Pr (fun M : P.Tape => Ev (fullView x y n τ 𝓘 iM o l r c T fun i => f i + pol (M.1 i))) =
    Pr (fun M : P.Tape => Ev (fullView x y n τ 𝓘 iM o l r c T fun i => f' i + pol (M.1 i))) := by
  apply LayerProofs.zero_knowledge_form <;> assumption

/-- Hiding, simulator form: the honest law is the law from any rows f' that meet Starts, which asks no witness. -/
theorem plain_coins_sim (n : Inner F K W J I V' dl) (hn : a.Gives n) (hμ : 1 ≤ μ) (hg : 2 ≤ finrank B K)
    (τ : K →ₗ[B] B) (l₀ : L) (κs : K) (hκ : ∀ l, τ (x.κ l * κs) = if l = l₀ then 1 else 0)
    (𝓘 : Finset W) (h𝓘 : ∀ i ∈ 𝓘, P.kind i = .cell) (iM : W) (hM : x.num iM = (none, l₀))
    (o : Coin1 K V s) (l : V' → K) (r : K × K × K) (hr : ∀ i, co r i ∉ n.D i) (c : Coin6 F B K 𝓘 s)
    (T : Finset B) (h1 : ∀ a ∈ T, (Mod o.1).eval (algebraMap B K a) ≠ 0)
    (h2 : CoprimeCoords x.κ τ κs o.1 c.1.2.2)
    (hT : Set.InjOn (fun z : B => aeval z y.σ) T) (t1 : #T ≤ μ * t')
    (t2 : #T + finrank F K ≤ k₀) (t3 : 2 * s + #T ≤ μ * k₀)
    (f f' : W → B[X]) (hf : P.Holds n f) (hf' : P.Starts n l r f')
    (Ev : ((K → K) × (K → K) × (K → K)) × (K[X] × K[X]) × (Rg o.1 × B[X] × (T → W → B)) → Prop) :
    Pr (fun M : P.Tape => Ev (fullView x y n τ 𝓘 iM o l r c T fun i => f i + pol (M.1 i))) =
    Pr (fun M : P.Tape => Ev (fullView x y n τ 𝓘 iM o l r c T fun i => f' i + pol (M.1 i))) := by
  apply LayerProofs.zero_knowledge_sim <;> assumption

/-- Such rows exist for every instance, with no cells and w(Z) = 0. -/
theorem sim_exists (n : Inner F K W J I V' dl) (hn : a.Gives n) (l : V' → K) (r : K × K × K)
    (hr : r.1 ∉ n.D 0) : ∃ g, P.Starts n l r g ∧ (∀ i, P.kind i = .cell → g i = 0) ∧
      ∀ Z, comb (n.γ Z) (y.pp g) = 0 := by
  apply LayerProofs.sim_exists <;> assumption

/-- Honest rows keep the witness and have grid sum 0, so complete applies. -/
theorem honest_rows (n : Inner F K W J I V' dl) (hn : a.Gives n) (f : W → B[X]) (hf : P.Holds n f) (M : P.Tape) :
    (∀ i, (f i + pol (M.1 i)).degree < (μ * k₀ : ℕ)) ∧ n.Wit (y.pp fun i => f i + pol (M.1 i)) ∧
      n.c0 (y.pp fun i => f i + pol (M.1 i)) = 0 := by
  apply LayerProofs.honest_rows <;> assumption

/-- fullView is a transcript that passes the checks and the point test. -/
theorem view_accepts (n : Inner F K W J I V' dl) (hn : a.Gives n) (τ : K →ₗ[B] B) (𝓘 : Finset W) (iM : W)
    (o : Coin1 K V s) (l : V' → K) (r : K × K × K) (c : Coin6 F B K 𝓘 s) (T : Finset B)
    (h1 : ∀ a ∈ T, (Mod o.1).eval (algebraMap B K a) ≠ 0)
    (f : W → B[X]) (hf : P.Holds n f) (M : P.Tape) :
    let v := fullView x y n τ 𝓘 iM o l r c T fun i => f i + pol (M.1 i)
    ∃ P₁ P₂ P₃ : K[X], v.1 = (fun z => P₁.eval z, fun z => P₂.eval z, fun z => P₃.eval z) ∧
      Checks y n l P₁ P₂ P₃ r v.2.1.1 v.2.1.2 c.1.1.1 c.1.2.1 v.2.2.2.1 ∧
      ∀ z : T, Agr x y n τ 𝓘 iM o v.2.2.1 r c v.2.2.2.1 z (v.2.2.2.2 z) := by
  apply LayerProofs.view_accepts <;> assumption

/-- Plan is satisfiable for every monic σ of degree μ ≥ 2, with two witnesses that differ at an entry that a
symbol reads (one equation: the product of entries t', t' + 1 of one cell is 0). -/
theorem plan_exists (e : Basis E F B) (κ : Basis L B K) (ζ : Basis Bx F K) (σ : F[X]) (h1 : σ.Monic)
    (h2 : σ.natDegree = μ) (hμ : 2 ≤ μ) (hk : t' + 2 ≤ k₀) (h6 : 6 ≤ k₀) (hK : 3 ≤ Fintype.card K) (hd : 1 ≤ dd)
    (hl : 1 ≤ dl) : ∃ (G : Type) (_ : Fintype G) (x : First B K (Option G × L) L G G s dd)
      (y : Layout F B (E × Fin μ) μ k₀) (a : Arith K (Option G × L) (E × Fin μ) Unit Unit (Fin 2) Unit Unit Bx dl)
      (P : Plan x y a E t') (n : Inner F K (Option G × L) (E × Fin μ) Unit Unit dl),
      y.σ = σ ∧ x.κ = κ ∧ (∀ i, x.num i = i) ∧ a.Gives n ∧ (∀ i, #(n.D i) = 3) ∧ (∃ w, ¬ n.Wit w) ∧
      ∃ f f', P.Holds n f ∧ P.Holds n f' ∧
        ∃ p ∈ a.cells, a.ent 0 (a.cellRow (y.pp f) p) ≠ a.ent 0 (a.cellRow (y.pp f') p) := by
  apply LayerProofs.plan_exists <;> assumption

/-- The hypotheses of the hiding theorem on τ and on the coins are satisfiable together. -/
theorem coins_exist (κ : Basis L B K) (l₀ : L) (hq : 2 * Fintype.card B < Fintype.card K) (𝓘 : Finset W)
    (D : Fin 3 → Finset K) (hD : ∀ i, #(D i) < Fintype.card K) :
    ∃ (τ : K →ₗ[B] B) (κs : K) (o : Coin1 K V s) (r : K × K × K) (c : Coin6 F B K 𝓘 s),
      (∀ l, τ (κ l * κs) = if l = l₀ then 1 else 0) ∧ (∀ i, co r i ∉ D i) ∧ NoRoot B o.1 ∧
      CoprimeCoords κ τ κs o.1 c.1.2.2 := by
  apply LayerProofs.coins_exist <;> assumption

/-- For σ = X^(2^j) in characteristic 2 all points have distinct images. -/
theorem points_exist [CharP B 2] (j : ℕ) : Function.Injective fun z : B => aeval z (X ^ 2 ^ j : F[X]) := by
  apply LayerProofs.points_exist <;> assumption

end

/-- The sizes (μ, t', k_0, t, 𝗌) of rowsMain meet those of the hiding theorem and plan_exists. -/
theorem plain_coins_sizes : ∀ r ∈ [(4, 20, 1624, 40, 640), (8, 16, 1620, 59, 860), (4, 20, 1624, 39, 639), (8, 16, 1620, 57, 895)],
    let (μ, t', k₀, t, s) := r
    t ≤ μ * t' ∧ t + 128 ≤ k₀ ∧ 2 * s + t ≤ μ * k₀ ∧ t' + 2 ≤ k₀ :=
  LayerProofs.zero_knowledge_sizes

/-! ## Rows over F_(2^32) -/
theorem rows32_hold : ∀ r ∈ rowsWide, r.Holds32 := LayerProofs.rows32_hold

section
variable {F B K W L G V J I V' St Pt Ω : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype V'] [Fintype St] [Fintype Pt] [Fintype Ω] {s dd dl μ k₀ t : ℕ}
/-- modulus_row_knowledge at such a row: p = 7, e = 8. -/
theorem modulus_row_knowledge_b32 (r : Row) (hr : r.Holds32) (hF : Fintype.card F = 2) (hB : Fintype.card B = 2 ^ 32)
    (hK : Fintype.card K = 2 ^ 128) (x : First B K W L G V r.s r.dd) (y : Layout F B J r.μ r.k₀)
    (n : Inner F K W J I V' 8) {τ : K →ₗ[B] B} (hτ : τ ≠ 0) (𝓘 : Finset W) (iM : W) (pt : St × Pt ↪ B)
    (hℓ : Fintype.card (St × Pt) = r.ℓ) (draw : Ω → Coin7 St Pt r.t) (hd : Near draw (1 + 1 / 2 ^ r.fb)) :
    Knows x y n τ 𝓘 iM pt draw r.As 7 8 (r.errs n.dg fun i => #(n.D i)) := by
  apply LayerProofs.modulus_row_knowledge_b32 <;> assumption
end
end ClaimLayer
