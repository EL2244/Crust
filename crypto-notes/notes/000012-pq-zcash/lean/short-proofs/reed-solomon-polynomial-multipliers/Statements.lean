import PolyMultipliers.TestTightness
import PolyMultipliers.RelationLemma
import PolyMultipliers.ReadingClosedForm
import PolyMultipliers.IntegerStrataCount
import PolyMultipliers.LevelSumchecks
import PolyMultipliers.CompilerVariants
import PolyMultipliers.SubspaceUnionStep
import PolyMultipliers.WiderForms
import PolyMultipliers.HypothesisInstances
import PolyMultipliers.FalseClaimSlack
import PolyMultipliers.CompilerLimits
import PolyMultipliers.PolynomialCommitment
import PolyMultipliers.ExampleArgument
/-!
# Testing Reed-Solomon rows with polynomial multipliers: the statements

The main theorems, each proved from the modules of `PolyMultipliers`; the parameter rows are checked in `LayerCertificates`. Read with the definitions that the statements use.
-/
open Polynomial Finset Module
open scoped Classical NNReal
namespace PolyMultLevels

/-! ## The basic theorem -/
section Basic
variable {B K Ω W : Type} [Field B] [Field K] [Fintype K] [Field Ω] [Algebra B K] [Algebra K Ω]
  [Algebra B Ω] [IsScalarTower B K Ω] [Infinite Ω] [Fintype W] [Nonempty W] {Dom : Finset B}
  {k r w As : ℕ} {Xb : Fin (r + 1) → K[X]}

/-- **The basic theorem, powers**: `z_i = ∑_j ξ_j α_j^i X_j` for `i = 0..w-1`, with `(ξ_j, α_j) = χ j` uniform.
`Ω` is any infinite extension of `K`, for example an algebraic closure. -/
theorem basic_powers_form (hk : 1 ≤ k) (hw : 1 ≤ w) (hX : IsBasis Xb) (hA : k + 2 * r + 1 ≤ As)
    (U₀ : Dom → K) (U : Fin w → Dom → B) :
    Pr (fun χ : Fin (r + 1) → K × K => ¬ Basic Ω k r As U₀ U
      (fun i => ∑ j, C ((χ j).1 * (χ j).2 ^ (i : ℕ)) * Xb j) (IsLagrange Xb ∨ k + 3 * r ≤ As)) ≤
      (w / Fintype.card K) ^ (r + 1) * (#Dom).choose (k + 2 * r + 1) /
        (As - (r + 1)).choose (k + r) := basic_powers Ω hk hw hX hA U₀ U

/-- **The basic theorem, uniform**: `z_i = ∑_j c_(i,j) X_j` with `c` uniform. -/
theorem basic_uniform_form (hk : 1 ≤ k) (hX : IsBasis Xb) (hA : k + 2 * r + 1 ≤ As)
    (U₀ : Dom → K) (U : W → Dom → B) :
    Pr (fun c : W → Fin (r + 1) → K => ¬ Basic Ω k r As U₀ U (fun i => ∑ j, C (c i j) * Xb j) True) ≤
      (1 / Fintype.card K) ^ (r + 1) * (#Dom).choose (k + 2 * r + 1) /
        (As - (r + 1)).choose (k + r) := basic_uniform Ω hk hX hA U₀ U

/-- For uniform multipliers in a large enough field, the threshold need not grow with `n`:
if `Q ≥ (3n/k)³`, then `r = k + j`, `A = 3k + 2j + 1` has `ε₁ ≤ 3^(-j-2)`. -/
theorem basic_linear_agree {n j : ℕ} {Q : ℝ} (hk : 1 ≤ k) (hQ : (3 * n / k) ^ 3 ≤ Q) :
    (1 / Q) ^ (k + j + 1) * n.choose (k + 2 * (k + j) + 1) ≤ (1 / 3) ^ (j + 2) := eps_small hk hQ
end Basic

/-! ## The general theorem: any challenge -/
section
variable {B K Ω W M Γ Ch : Type} [Field B] [Field K] [Field Ω] [Algebra B K] [Algebra K Ω]
  [Algebra B Ω] [IsScalarTower B K Ω] [Fintype W] [Nonempty W] [Fintype M] [Nonempty M] [Fintype Γ]
  [Fintype Ch] {Dom : Finset B} {k e r s κ ν As : ℕ} {Xb : Fin e → K[X]} {cls : Fin e → Γ}

/-- **The general theorem.** The challenge is `z`, the splitting is `grp Xb cls`, and `p ν` bounds `𝗉(ν)`. -/
theorem split_general [Infinite Ω] (hk : 1 ≤ k) (he : 1 ≤ e) (hκ : 1 ≤ κ) (hX : IsBasis Xb)
    {z : Ch → Fin s → W → K[X]} (hz : ∀ χ a i, (z χ a i).degree < e) {p : ℕ → ℝ}
    (hp : ∀ ν, ν = r + 1 ∨ (e ≤ ν ∧ ν ≤ r) → SpreadBound B z Xb cls κ ν (p ν))
    (hr : r ≤ 2 * e - 2) (hA : k + e + r ≤ As) (U₀ : Fin s → M → Dom → K) (U : W → M → Dom → B)
    (short : e ≤ r → U₀ = 0 ∧ IsCoprimeSplitting Xb cls ∧
      (Fintype.card M + 1 ≤ κ ∨ 2 ≤ κ ∧ ∀ j j', cls j = cls j')) :
    Pr (fun χ => ¬ ForAllResponses (k + e - 1) As U₀ U (z χ) fun S =>
      EachDenom Ω k r U S ∧
      (IsCoprimeSplitting Xb cls ∨ k + 3 * r ≤ #S → CommonDenom k r U S ∧ UniqueFrac k r U S))
      ≤ epsLong #Dom As k e r p :=
  spread_bound_coprime Ω hk he hκ hX hz hp hr hA U₀ U short

/-- The general theorem holds with the weaker property `Nested` in place of "coprime". -/
theorem split_general_nested [Infinite Ω] (hk : 1 ≤ k) (he : 1 ≤ e) (hκ : 1 ≤ κ) (hX : IsBasis Xb)
    {z : Ch → Fin s → W → K[X]} (hz : ∀ χ a i, (z χ a i).degree < e) {p : ℕ → ℝ}
    (hp : ∀ ν, ν = r + 1 ∨ (e ≤ ν ∧ ν ≤ r) → SpreadBound B z Xb cls κ ν (p ν))
    (hr : r ≤ 2 * e - 2) (hA : k + e + r ≤ As) (U₀ : Fin s → M → Dom → K) (U : W → M → Dom → B)
    (short : e ≤ r → U₀ = 0 ∧ Nested Xb cls ∧ 2 ≤ κ ∧
      (Fintype.card M + 1 ≤ κ ∨ ∀ j j', cls j = cls j')) :
    Pr (fun χ => ¬ ForAllResponses (k + e - 1) As U₀ U (z χ) fun S =>
      EachDenom Ω k r U S ∧
      (Nested Xb cls ∨ k + 3 * r ≤ #S → CommonDenom k r U S ∧ UniqueFrac k r U S))
      ≤ epsLong #Dom As k e r p :=
  test_bound Ω hk he hκ hX cls hz p hp hr hA short

/-- Every splitting is of the form `grp Xb cls`, with `d_γ` the size of class `γ`. -/
theorem splitting_has_basis (𝒳 : Γ → Submodule K K[X]) (h : iSupIndep 𝒳)
    (hs : ⨆ γ, 𝒳 γ = degreeLT K e) : ∃ (Xb : Fin e → K[X]) (cls : Fin e → Γ), IsBasis Xb ∧
      ∀ γ, grp Xb cls γ = 𝒳 γ ∧ #{j | cls j = γ} = finrank K (𝒳 γ) := splitting_basis 𝒳 h hs

/-- One group is coprime; so are the lines of a Lagrange basis, with nodes anywhere in `K`. -/
theorem coprime_examples : (IsBasis Xb → IsCoprimeSplitting Xb fun _ => ()) ∧
    (IsLagrange Xb → IsBasis Xb ∧ IsCoprimeSplitting Xb id) :=
  ⟨coprime_one, fun h => ⟨h.isBasis, h.coprime⟩⟩

/-- *Candidate columns.* Point `x` carries the columns `cand x`, fixed before `z`; `cnt j` bounds the
number of `j`-sets with a choice. Each `g` and `S` fix ONE tuple `φ` for all choices `σ` that fit. -/
theorem variant_candidates {Col : Type} (cand : Dom → Finset Col) (off : Col → Fin s → M → K)
    (row : Col → W → M → B) {cnt : ℕ → ℝ} (hcnt : ∀ j, choices cand j ≤ cnt j) (hk : 1 ≤ k)
    (he : 1 ≤ e) (hκ : 1 ≤ κ) (hX : IsBasis Xb) {z : Ch → Fin s → W → K[X]}
    (hz : ∀ χ a i, (z χ a i).degree < e) {p : ℕ → ℝ}
    (hp : ∀ ν, ν = r + 1 ∨ (e ≤ ν ∧ ν ≤ r) → SpreadBound B z Xb cls κ ν (p ν))
    (hr : r ≤ 2 * e - 2) (hA : k + e + r ≤ As) (short : e ≤ r → off = 0 ∧ IsCoprimeSplitting Xb cls ∧
      (Fintype.card M + 1 ≤ κ ∨ 2 ≤ κ ∧ ∀ j j', cls j = cls j'))
    (hb : IsCoprimeSplitting Xb cls ∨ k + 3 * r ≤ As) :
    Pr (fun χ => ¬ ∀ g : Fin s → M → K[X], (∀ a c, (g a c).degree < (k + e - 1 : ℕ)) →
      ∀ S : Finset Dom, As ≤ #S → ∃ φ : W → M → RatFunc B, ∀ σ : Dom → Col, (∀ x ∈ S, σ x ∈ cand x) →
        S ⊆ agree (fun a c x => off (σ x) a c) (fun i c x => row (σ x) i c) (z χ) g →
        CommonDenom k r (fun i c x => row (σ x) i c) S ∧ ∀ D (P : W → M → B[X]),
          (∀ i, Frac k r S (fun c x => row (σ x) i c) D (P i)) → ∀ i c, φ i c = rat (P i c) / rat D)
      ≤ eps1c cnt As k e r p :=
  candidates cand off row hcnt hk he hκ hX hz hp hr hA short hb

/-- With `n*` candidates in all, the count is at most `(n*/n)^j C(n, j)` (Maclaurin) and `C(n*, j)`. -/
theorem candidates_count {Col : Type} (cand : Dom → Finset Col) (j : ℕ) :
    (choices cand j : ℝ) ≤ ((∑ x, #(cand x) : ℕ) / #Dom) ^ j * (#Dom).choose j ∧
      choices cand j ≤ (∑ x, #(cand x)).choose j := choices_le cand j

section
variable {w : ℕ} (U₀ : Fin s → M → Dom → K)

/-- The powers form in characteristic 2: `deg X_j = j` over `B`, and `ξ_j`, `α_j` are words of `b`
bits, at any positions `pos` of ONE uniform bit string, read on independent elements `θ` of `K`. -/
theorem basic_powers_bits [Algebra (ZMod 2) K] {b : ℕ} (hw : 1 ≤ w) (hk : 1 ≤ k) {θ : Fin b → K}
    (hθ : LinearIndependent (ZMod 2) θ) {Pos : Type} [Fintype Pos]
    {pos : (Fin s × Fin (r + 1)) × Bool × Fin b → Pos} (hpos : pos.Injective) {Xb : ℕ → B[X]}
    (hX : ∀ j, (Xb j).degree = j) (U : Fin w → M → Dom → B) (hA : max (k + 3 * r) (k + 1) ≤ As) :
    Pr (fun ans : Pos → ZMod 2 =>
      let word := fun q h => ∑ l, ans (pos (q, h, l)) • θ l
      ¬ ForAllResponses (k + r) As U₀ U (fun a i => ∑ j : Fin (r + 1),
        C (word (a, j) false * word (a, j) true ^ (i : ℕ)) * (Xb j).map (algebraMap B K))
      fun S => CommonDenom k r U S ∧ UniqueFrac k r U S) ≤
      (w / 2 ^ b) ^ (s * (r + 1)) * bin #Dom As (k + r) (r + 1) :=
  seeded_bits hw hk hθ hpos hX hA
end

section
variable {V Blk : Type} [AddCommGroup V] [Module K V] [Fintype Blk] {I : Blk → Type}
  [∀ l, Fintype (I l)] {Y : Finset K} (hY : Y.Nonempty) (γ : ∀ l, Gen K (I l))
  (pos : ∀ l, I l → (Fin s × Fin e) × W) (L : (W → K[X]) →ₗ[K] V) {ψ : Fin ν → W → K[X]}
  {g : Fin ν → Γ} (hψ : ∀ ι i, ψ ι i ∈ grp Xb cls (g ι)) (hL : LinearIndependent K fun ι => L (ψ ι))
  {η : Blk → ℝ} (h0 : ∀ l, 0 ≤ η l) (v : Fin s → V)
include hY hψ hL h0

/-- **Lemma (seeds).** `z` is the sum of the blocks `γ l`, and the pair `(a, ι)` is given to block `asg (a, ι)`. -/
theorem lemma_seeds (asg : Fin s × Fin ν → Blk) (hc : ∀ q, Covers (pos (asg q)) cls q.1 (g q.2))
    (hη : ∀ l, (γ l).Eta Y (Nat.card {q // asg q = l}) (η l)) :
    Pr (fun χ : ∀ l, (γ l).Coins Y =>
      ∀ a, L (mult Xb (∑ l, place (pos l) ((γ l).vec (χ l))) a) = v a) ≤ ∏ l, η l :=
  cover_coin_bound L hY γ pos hψ hL asg hc η h0 hη v

/-- The same with one more block, `none`, that is any random vector `c₀`. -/
theorem lemma_seeds_free {Z I₀ : Type} [Fintype Z] [Fintype I₀] (c₀ : Z → I₀ → K)
    (pos₀ : I₀ → (Fin s × Fin e) × W) (asg : Fin s × Fin ν → Option Blk)
    (hc : ∀ q l, asg q = some l → Covers (pos l) cls q.1 (g q.2))
    (hc₀ : ∀ q, asg q = none → Covers pos₀ cls q.1 (g q.2))
    (hη : ∀ l, (γ l).Eta Y (Nat.card {q // asg q = some l}) (η l))
    {η₀ : ℝ} (h0' : 0 ≤ η₀) (hη₀ : Hit c₀ (Nat.card {q // asg q = none}) η₀) :
    Pr (fun χ : (∀ l, (γ l).Coins Y) × Z => ∀ a,
      L (mult Xb (∑ l, place (pos l) ((γ l).vec (χ.1 l)) + place pos₀ (c₀ χ.2)) a) = v a) ≤
      (∏ l, η l) * η₀ :=
  cover_coin_bound_free L hY γ pos hψ hL c₀ pos₀ asg hc hc₀ η h0 hη h0' hη₀ v
end

section Table
variable {I : Type} [Fintype I] {γ : Gen K I} {δ p : ℝ} {Y Al : Finset K}

/-- `η(1) ≤ δ + (1 - δ)/|Y|`. -/
theorem eta_rank_one (hY : Y.Nonempty) (h : γ.Delta δ) : γ.Eta Y 1 (δ + (1 - δ) / #Y) := eta_one hY h

/-- `η(ν) ≤ Q^(-ν) + δ` if `Y = K`. -/
theorem eta_whole_field [Fintype K] [Nonempty I] (h : γ.Delta δ) :
    γ.Eta univ ν ((1 / Fintype.card K) ^ ν + δ) := eta_univ h h.nonneg ν

/-- The values of `δ` for three challenges: powers, tensor and multilinear. -/
theorem delta_values [Nonempty Al] (w l : ℕ) (I₁ I₂ : Type) [Fintype I₁] [Fintype I₂] :
    (Gen.powers w Al).Delta ((w - 1 : ℕ) / #Al) ∧ (Gen.tensor I₁ I₂ Al).Delta (1 / #Al) ∧
    (Gen.multilinear l Al).Delta (l / #Al) := ⟨delta_powers w, delta_tensor _ _, delta_multilinear l⟩

/-- Blocks: a block over a field `F`, mapped `K`-linearly onto `K^D`, keeps its `δ`. -/
theorem delta_field {F D D' : Type} [Field F] [Algebra K F] [Fintype D] [Fintype D'] {γ : Gen F I}
    (b : Basis D' K F) {pr : F →ₗ[K] D → K} (hpr : Function.Surjective pr) (h : γ.Delta δ) :
    (γ.restrict b pr).Delta δ ∧ ∀ (c : (γ.restrict b pr).Coins Y) x i, (γ.restrict b pr).vec c (x, i) =
      pr (γ.shift c.1 i + ∑ t, γ.G c.1 i t * ∑ x', (c.2 (x', t) : K) • b x') x :=
  ⟨delta_restrict b hpr h, vec_restrict b⟩

/-- A matrix shared by the repetitions keeps its `δ`. -/
theorem delta_shared_matrix (A : Type) [Fintype A] (h : γ.Delta δ) : (γ.shared A).Delta δ :=
  delta_shared A h

/-- Uniform coefficients in `Y`; any groups and any `κ`. -/
theorem row_uniform (hY : Y.Nonempty) :
    SpreadBound B (fun y : (Fin s × Fin e) × W → Y => mult Xb fun q i => y (q, i)) Xb cls κ ν
      ((1 / #Y) ^ (s * ν)) := bound_uniform hY

/-- The groups are lines, with `κ` blocks on each. -/
theorem row_lines (hY : Y.Nonempty) (γ : (Fin s × Fin e) × Fin κ → Gen K W) {η : ℝ} (h0 : 0 ≤ η)
    (hη : ∀ l, (γ l).Eta Y 1 η) :
    SpreadBound B (fun χ : ∀ l, (γ l).Coins Y => mult Xb fun q => ∑ σ, (γ (q, σ)).vec (χ (q, σ)))
      Xb id κ ν (η ^ (s * ν)) := bound_lines hY γ h0 hη

/-- Blocks that partition the indices `(a, j)` and respect the groups; `κ = 1`, `ν = e`. -/
theorem row_blocks {Blk : Type} [Fintype Blk] (hY : Y.Nonempty) (blk : Fin s × Fin e → Blk)
    (hb : ∀ a j j', cls j = cls j' → blk (a, j) = blk (a, j')) (γ : ∀ l, Gen K (Block blk l × W))
    {η : Blk → ℝ} (h0 : ∀ l, 0 ≤ η l) (hη : ∀ l, (γ l).Eta Y (Nat.card (Block blk l)) (η l)) :
    SpreadBound B (fun χ : ∀ l, (γ l).Coins Y => mult Xb (coeffs γ χ)) Xb cls 1 e (∏ l, η l) :=
  bound_blocks hY blk hb γ η h0 hη

/-- One field block for everything; any groups, `κ` and `ν`, so also `r ≥ e`. -/
theorem row_field [Fintype K] {F : Type} [Field F] [Fintype F] [Algebra K F] {γ : Gen F W}
    (h : γ.Delta δ) {pr : F →ₗ[K] Fin s × Fin e → K} (hpr : Function.Surjective pr) :
    SpreadBound B (fun χ : γ.Coins univ => mult Xb fun q i => pr (γ.vec χ i) q) Xb cls κ ν
      ((1 / Fintype.card K) ^ (s * ν) + δ) := bound_field h.nonneg h hpr

/-- Any law of the coefficients. -/
theorem row_any {c : Ch → (Fin s × Fin e) × W → K} (hp : 0 ≤ p) (h : Hit c (s * ν) p) :
    SpreadBound B (fun χ => mult Xb fun q i => c χ (q, i)) Xb cls κ ν p := bound_hit hp h

/-- Small character bias. -/
theorem row_bias [Fintype K] [Nonempty Ch] {c : Ch → I → K} (h : Bias c δ) (h0 : 0 ≤ δ) :
    Hit c ν ((1 / Fintype.card K) ^ ν + δ) := hit_of_bias h h0 ν

/-- Independent sets of whole repetitions multiply their `𝗉`. -/
theorem row_product {Ch' : Type} [Fintype Ch'] {s' : ℕ} {z : Ch → Fin s → W → K[X]}
    {z' : Ch' → Fin s' → W → K[X]} {p' : ℝ} (h : SpreadBound B z Xb cls κ ν p)
    (h' : SpreadBound B z' Xb cls κ ν p') :
    SpreadBound B (fun χ : Ch × Ch' => Fin.append (z χ.1) (z' χ.2)) Xb cls κ ν (p * p') :=
  bound_append h h'

/-- Unscaled powers `α^i`, `i = 1..w`, for `e = 1`. -/
theorem row_unscaled [Nonempty Al] (w : ℕ) :
    SpreadBound B (fun (α : Fin s → Al) a (i : Fin w) => C ((α a : K) ^ ((i : ℕ) + 1)))
      (fun _ : Fin 1 => 1) id κ 1 ((w / #Al) ^ s) := bound_unscaled w
end Table
end

/-! ## Lemmas and remarks -/
section Lemmas
variable {B E W M : Type} [Field B] [Field E] [Algebra B E] [Fintype W] [Fintype M] {Dom : Finset B}
  {S : Finset Dom} {k r : ℕ}

/-- **Lemma (many witnesses).** -/
theorem lemma_witnesses {d ν : ℕ} {u : Fin ν → M → Dom → E} (hS : d + ν ≤ #S)
    (h : ∀ c : Fin ν → E, Fits d S (∑ t, c t • u t) → c = 0) : (#S - ν).choose d ≤
      #{T ∈ powersetCard (d + ν) S | ∀ c : Fin ν → E, Fits d T (∑ t, c t • u t) → c = 0} :=
  many_indep hS h

/-- **Lemma (growth).** `𝒦 * degreeLT E l` is the span of the products. -/
theorem lemma_growth {ρ l : ℕ} {𝒦 : Submodule E E[X]} (h𝒦 : 𝒦 ≤ degreeLT E ρ)
    (h : ρ - l < finrank E 𝒦) : ∃ D : E[X], D ≠ 0 ∧ D.degree < l ∧
      ∀ p : E[X], p.degree < ρ → D * p ∈ 𝒦 * degreeLT E l := growth h𝒦 h

/-- **Lemma (relations)**, with `e' = t + 1`; a codimension `ν` reads `dim R_d + ν = w (d + 1)`. -/
theorem lemma_relations [Infinite E] {V : W → M → Dom → E} {t ν : ℕ} (hk : 1 ≤ k)
    {R : ℕ → Submodule E (W → E[X])} (hR : ∀ d ψ, ψ ∈ R d ↔ (∀ i, (ψ i).degree ≤ d) ∧
      Fits (k + d) S fun c x => ∑ i, ev (ψ i) x * V i c x)
    (hν : finrank E (R t) + ν = Fintype.card W * (t + 1)) (hS : k + (t + 1) + ν ≤ #S) :
    ∃ ℓ : ℕ → ℕ, Antitone ℓ ∧
    (∀ d ≤ t, finrank E (R d) + ∑ i ∈ range (d + 1), ℓ i = Fintype.card W * (d + 1)) ∧
    (∀ d < t, ℓ (d + 1) = ℓ d → ∀ ψ ∈ R (d + 1), ∃ a ∈ R d, ∃ b ∈ R d, ψ = a + (X : E[X]) • b) ∧
    (ℓ t = 0 → ∃ Γ : Matrix W W E[X], (∀ l, Γ l ∈ R t) ∧ Γ.det ≠ 0 ∧ Γ.det.natDegree ≤ ν ∧
      ∀ i, Fits (k + ν) S fun c x => ev Γ.det x * V i c x) ∧
    ∀ j, Fintype.card W * (t + j + 1) ≤ finrank E (R (t + j)) + ν + j * ℓ t := relations hk hR hν hS

/-- Rado's theorem with defect. -/
theorem rado_with_defect {V ι : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Fintype ι]
    (𝓕 : ι → Set V) {θ : ℕ}
    (h : ∀ J : Finset ι, #J ≤ finrank E (Submodule.span E (⋃ j ∈ J, 𝓕 j)) + θ) :
    ∃ J : Finset ι, Fintype.card ι ≤ #J + θ ∧ ∃ u : ι → V, (∀ j ∈ J, u j ∈ 𝓕 j) ∧
      LinearIndepOn E u J := rado_defect 𝓕 h

/-- For `r = 0`, `CommonDenom` and uniqueness hold on any `k` points. -/
theorem any_k_points {U : W → M → Dom → B} (h : #S = k) : CommonDenom k 0 U S ∧ UniqueFrac k 0 U S :=
  k_points_interpolate h

/-- A row `V` with values in the smaller field `B` has its fraction over `B`. -/
theorem subfield_row {V : M → Dom → B} {D : E[X]} {P : M → E[X]} (hS : k + 2 * r ≤ #S)
    (h : Frac k r S (fun c x => algebraMap B E (V c x)) D P) : ∃ D' P', Frac k r S V D' P' ∧
      ∀ c, D * (P' c).map (algebraMap B E) = D'.map (algebraMap B E) * P c := fraction_over_subfield hS h

/-- **Lemma (agreement within half the distance)**, over any field and for vector words. -/
theorem lemma_curves {d r' : ℕ} (u : Fin (d + 1) → M → Dom → E) (hS : k + 2 * r' ≤ #S) :
    ∃ bad : Finset E, #bad ≤ #S * d ∧ ∀ θ ∉ bad, ∀ T ⊆ S, #S ≤ #T + r' →
      Fits k T (∑ j : Fin (d + 1), θ ^ (j : ℕ) • u j) → ∀ j, Fits k T (u j) := curves u hS
end Lemmas

/-! ## The direct proof, step by step (no use of the general theorem or Rado's theorem)

`chk T V f` is `∑_(x ∈ T) f(x) V(x) / Z_T'(x)` and `KJ` is `𝒦_J`. -/
section Direct
variable {B K Ω W : Type} [Field B] [Field K] [Field Ω] [Algebra B K] [Algebra B Ω] [Fintype W]
  {Dom : Finset B} {T : Finset Dom} {k r w As : ℕ} {Xb : Fin (r + 1) → K[X]} {U : W → Dom → B}

/-- Parity checks, denominators and consistency on a set of size `A₀`. -/
theorem stepDenominator_checks (hT : #T = k + 2 * r + 1) (V : Dom → Ω) (D : Polynomial Ω) (U₀ : Dom → K)
    (z : W → K[X]) :
    (Fits (k + r) T (fun _ : Unit => V) ↔
      ∀ f : Polynomial Ω, f.degree < (r + 1 : ℕ) → chk T V f = 0) ∧
    (Denom k r T (fun _ : Unit => V) D ↔
      D ≠ 0 ∧ D.natDegree ≤ r ∧ ∀ f : Polynomial Ω, f.degree < (r + 1 : ℕ) → chk T V (D * f) = 0) ∧
    (Consistent (k + r) U₀ U z T ↔ ∀ f : K[X], f.degree < (r + 1 : ℕ) →
      ∑ i, chk T (fun x => algebraMap B K (U i x)) (z i * f) = -chk T U₀ f) :=
  ⟨parity_checks (by omega), denom_checks hT, consistent_checks hT⟩

/-- `dim 𝒦_J ≤ ρ - |J|` if some `V_λ` has no denominator, or in the Lagrange case if the rows
have no common one. -/
theorem stepDenominator_dimension [Algebra K Ω] [IsScalarTower B K Ω] (hT : #T = k + 2 * r + 1) (hX : IsBasis Xb)
    (h : ¬ EachDenom Ω k r (fun i (_ : Unit) => U i) T ∨
      IsLagrange Xb ∧ ¬ CommonDenom k r (fun i (_ : Unit) => U i) T) (J : Finset (Fin (r + 1))) :
    finrank K (KJ (fun i => chk T fun x => algebraMap B K (U i x)) Xb J) + #J ≤ r + 1 :=
  h.elim (fun h => (not_forall.1 h).elim fun _ h => dim_of_each hT hX h J)
    fun h => dim_of_lagrange hT h.1 h.2 J

/-- A common denominator by the direct argument (linearity, generator of the ideal, finite union of subspaces). -/
theorem stepCommon_common [Infinite Ω] {M : Type} (hT : k + 3 * r ≤ #T) (V : (W → Ω) →ₗ[Ω] M → Dom → Ω)
    (h : ∀ l, ∃ D, Denom k r T (V l) D) : ∃ D, ∀ l, Denom k r T (V l) D := stepCommon_union hT V h

variable [Fintype K]
/-- Dimensions, uniform `z`. -/
theorem stepDenominator_uniform (hT : #T = k + 2 * r + 1) (hX : IsBasis Xb) (U₀ : Dom → K)
    (h : ¬ CommonDenom k r (fun i (_ : Unit) => U i) T) :
    Pr (fun c : W → Fin (r + 1) → K => Consistent (k + r) U₀ U (fun i => ∑ j, C (c i j) * Xb j) T) ≤
      (1 / Fintype.card K) ^ (r + 1) := one_uniform hT hX U₀ h

/-- Dimensions, powers: the bound on dimensions gives `η^ρ`, for any linear forms `Λ_i`. -/
theorem stepDenominator_powers (hw : 1 ≤ w) (Λ : Fin w → K[X] →ₗ[K] K) (Λ₀ : K[X] → K)
    (h : ∀ J, finrank K (KJ Λ Xb J) + #J ≤ r + 1) :
    Pr (fun χ : Fin (r + 1) → K × K => ∀ f : K[X], f.degree < (r + 1 : ℕ) →
      ∑ i, Λ i ((∑ j, C ((χ j).1 * (χ j).2 ^ (i : ℕ)) * Xb j) * f) = Λ₀ f) ≤
      (w / Fintype.card K) ^ (r + 1) := one_powers hw Λ Λ₀ h

/-- **The basic theorem, powers**, by the direct proof; `k ≥ 1` is not needed. -/
theorem basic_powers_direct [Algebra K Ω] [IsScalarTower B K Ω] [Infinite Ω] (hw : 1 ≤ w)
    (hX : IsBasis Xb) (hA : k + 2 * r + 1 ≤ As) (U₀ : Dom → K) (U : Fin w → Dom → B) :
    Pr (fun χ : Fin (r + 1) → K × K => ¬ Basic Ω k r As U₀ U
      (fun i => ∑ j, C ((χ j).1 * (χ j).2 ^ (i : ℕ)) * Xb j) (IsLagrange Xb ∨ k + 3 * r ≤ As)) ≤
      (w / Fintype.card K) ^ (r + 1) * (#Dom).choose (k + 2 * r + 1) /
        (As - (r + 1)).choose (k + r) := direct_powers Ω hw hX hA U₀ U

/-- **The basic theorem, uniform**, by the direct proof; `Ω` is any extension of `B`. -/
theorem basic_uniform_direct [Nonempty W] (hX : IsBasis Xb) (hA : k + 2 * r + 1 ≤ As)
    (U₀ : Dom → K) (U : W → Dom → B) :
    Pr (fun c : W → Fin (r + 1) → K => ¬ Basic Ω k r As U₀ U (fun i => ∑ j, C (c i j) * Xb j) True) ≤
      (1 / Fintype.card K) ^ (r + 1) * (#Dom).choose (k + 2 * r + 1) /
        (As - (r + 1)).choose (k + r) := direct_uniform Ω hX hA U₀ U
end Direct

/-! ## The general theorem as the first round of the compiler -/
section FirstRound
variable {B K W M Γ Ch : Type} [Field B] [Field K] [Algebra B K] [Fintype W] [Nonempty W] [Fintype M]
  [Nonempty M] [Fintype Γ] [Fintype Ch] {Dom : Finset B} {k e r s κ As : ℕ} {Xb : Fin e → K[X]}
  {cls : Fin e → Γ} {z : Ch → Fin s → W → K[X]} {p : ℕ → ℝ} {Off : Set (Fin s → M → Dom → K)}
  (hk : 1 ≤ k) (he : 1 ≤ e) (hκ : 1 ≤ κ) (hX : IsBasis Xb) (hz : ∀ χ a i, (z χ a i).degree < e)
  (hp : ∀ ν, ν = r + 1 ∨ (e ≤ ν ∧ ν ≤ r) → SpreadBound B z Xb cls κ ν (p ν))
  (hr : r ≤ 2 * e - 2) (hA : k + e + r ≤ As) (short : e ≤ r → Off ⊆ {0} ∧
    IsCoprimeSplitting Xb cls ∧ (Fintype.card M + 1 ≤ κ ∨ 2 ≤ κ ∧ ∀ j j', cls j = cls j'))
include hk he hκ hX hz hp hr hA short

theorem first_round_each_denom (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra B Ω] [IsScalarTower B K Ω]
    [Infinite Ω] : FirstRound Off z (k + e - 1) As (EachDenom Ω k r) (epsLong #Dom As k e r p) :=
  FirstRound.imp (fun U₀ h U => split_general (Ω := Ω) hk he hκ hX hz hp hr hA U₀ U
    fun q => (short q).imp_left (· h)) (fun _ _ _ h => h.1) le_rfl

theorem first_round_common_denom (hb : IsCoprimeSplitting Xb cls ∨ k + 3 * r ≤ As) :
    FirstRound Off z (k + e - 1) As (fun U S => CommonDenom k r U S ∧ UniqueFrac k r U S)
      (epsLong #Dom As k e r p) :=
  FirstRound.imp (fun U₀ h U => split_general (Ω := AlgebraicClosure K) hk he hκ hX hz hp hr hA U₀ U
    fun q => (short q).imp_left (· h)) (fun _ _ hS h => h.2 (hb.imp_right (·.trans hS))) le_rfl

omit hk he hκ hX hz hp hr hA short in
/-- For `r = 0` the threshold `A = k + 1` counts as `k`. -/
theorem variant_k_points {N : ℕ} {ε : ℝ} (h : FirstRound Off z N (k + 1) (CommonDenom k 0) ε) :
    FirstRound Off z N k (fun U S => CommonDenom k 0 U S ∧ UniqueFrac k 0 U S) ε := first_round_k h
end FirstRound

/-- One point in each of `t` disjoint strata, with the integer count: `a = ⌊Θ/t⌋`, `b = Θ mod t`. -/
theorem points_strata_integer {B : Type} [Field B] {Dom : Finset B} {t : ℕ} (str : Fin t → Finset Dom)
    (hd : Pairwise fun q q' => Disjoint (str q) (str q')) {Θ : ℕ} (h : 1 ≤ Θ / t) :
    let a : ℝ := (Θ / t : ℕ)
    LastRound (stratified str) Θ (a ^ t * ((a + 1) / a) ^ (Θ % t) / ∏ q, (#(str q) : ℝ)) :=
  lastRound_integer str hd h

section
variable {B₀ B K F L I W M R Ch Q O St Wit : Type} [Field B₀] [Field B] [Field K] [Field F] [Field L]
  [Algebra B K] [Algebra B L] [Fintype I] [Fintype W] [Fintype M] [Fintype R] [Fintype Ch] [Fintype Q]
  {Dom : Finset B} {s t μ N k r As Θ : ℕ} {Off : Set (Fin s → M → Dom → K)} {ε₁ εq : ℝ≥0}
  {z : Ch → Fin s → W → K[X]} {pts : Q → Set Dom}

/-! ## The compiler

`As` stands for `A`, `Θ` bounds the weights `wt(E_l)`, `εq` bounds `q(max(A - 1, Θ))`.
The errors of the rounds are the labels in the protocol trees. -/
section Compiler
variable {π : Ch → St → Proto (Final (W × M) L)} {Rd : (W × M → RatFunc B) → Option Wit}
  {Rel : St → Wit → Prop}

/-- **The compiler theorem, first part**: every set of columns. The statement is sent with `g`. -/
theorem compiler_columns {εq : ℝ}
    (h₁ : FirstRound Off z N As (fun U S => CommonDenom k r U S ∧ UniqueFrac k r U S) ε₁)
    (hπ : ∀ χ st, SoundForFractions k r Θ Rd (Rel st) (π χ st))
    (hq : LastRound pts (max (As - 1) Θ) εq) :
    (commit Off ε₁ z N π).RBR fun p => p.Columns k r Rd Rel εq pts :=
  commit_columns' h₁ hπ hq

/-- **The compiler theorem, second part**: round-by-round knowledge, for every solver of the linear system. -/
theorem compiler_rbr_knowledge (A : Solver k r Dom W M) (h₁ : FirstRound Off z N As (CommonDenom k r) ε₁)
    (hπ : ∀ χ st, SoundForFractions k r Θ Rd (Rel st) (π χ st))
    (hq : LastRound pts (max (As - 1) Θ) εq) :
    (compile Off ε₁ z N π εq pts fun U S => Rd (A.fracs U S)).Knowledge Rel :=
  compile_knowledge' A h₁ hπ hq

/-- Bad sets and doomed prefixes give the same notion. -/
theorem knowledge_iff_doomed {ext : (W → M → Dom → B) → Finset Dom → Option Wit} :
    (compile Off ε₁ z N π εq pts ext).Knowledge Rel ↔
      (compile Off ε₁ z N π εq pts ext).Doomed Rel := compile_doomed

/-- They agree for every protocol in which statement and extracted value are fixed before some coin. -/
theorem knowledge_iff_doomed_settled {π : Proto O} {ε : O → ℝ≥0} {st : O → St} {ext : O → Option Wit}
    {rest : O → Q → Proto (Outcome St Wit)}
    (h : ∀ p q, (rest p q).All fun o => o.st = st p ∧ o.extracted = ext p) :
    (π.bind fun p => .coin (ε p) Q (rest p)).Knowledge Rel ↔
      (π.bind fun p => .coin (ε p) Q (rest p)).Doomed Rel := settled_doomed h

/-- A deterministic prover breaks `good` with probability at most the sum of the errors. -/
theorem rbr_sum {π : Proto O} {good : O → Prop} (h : π.RBR good) {e : ℝ} (he : π.Total e)
    (p : π.Prover) : π.failure good p ≤ e := Proto.failure_le h he p

/-- A solver exists, and its fractions depend on `(U, S)` only. -/
theorem extractor_well_defined : Nonempty (Solver k r Dom W M) ∧
    ∀ (A A' : Solver k r Dom W M) U S, CommonDenom k r U S → k + 2 * r ≤ #S →
      A.fracs U S = A'.fracs U S :=
  ⟨solver_exists k r, fun A A' U S h hS => funext ((A.spec U S h).fracs_eq (A'.spec U S h) hS)⟩

/-- Completeness: rows `f`, offsets `f₀`, multipliers of degree at most `e`. -/
theorem compiler_complete {e : ℕ} {ext : (W → M → Dom → B) → Finset Dom → Option Wit}
    (hz : ∀ χ a i, (z χ a i).natDegree ≤ e) (hN : k + e ≤ N)
    (f₀ : Fin s → M → K[X]) (h₀ : ∀ a c, (f₀ a c).degree < N) (hOff : (fun a c => ev (f₀ a c)) ∈ Off)
    (f : W × M → B[X]) (hf : ∀ i, (f i).degree < k) (st : St)
    (hπ : ∀ χ, (π χ st).Complete fun o =>
      o.ok ∧ ∀ E ∈ o.eqs, ∀ x : Dom, atPoint E x (fun i => ev (f i) x) = 0) :
    (compile Off ε₁ z N π εq pts ext).Complete fun o => o.st = st ∧ o.accept :=
  compile_complete hz hN f₀ h₀ hOff f hf st hπ

/-- *Points*: `t` independent points. -/
theorem points_independent (t Θ : ℕ) :
    LastRound (fun x : Fin t → Dom => Set.range x) Θ (((Θ : ℝ) / #Dom) ^ t) :=
  lastRound_independent t Θ

/-- *Points*: `c_q` distinct points in stratum `q`. -/
theorem points_strata_distinct (str : Fin t → Finset Dom) (c : Fin t → ℕ)
    (hd : Pairwise fun q q' => Disjoint (str q) (str q')) (Θ : ℕ) {ε : ℝ}
    (h : ∀ θ : Fin t → ℕ, (∀ q, θ q ≤ #(str q)) → ∑ q, θ q ≤ Θ →
      ∏ q, ((θ q).choose (c q) : ℝ) / (#(str q)).choose (c q) ≤ ε) :
    LastRound (fun x : ∀ q, powersetCard (c q) (str q) => ⋃ q, ((x q).1 : Set Dom)) Θ ε :=
  lastRound_strata_distinct str c hd Θ h

/-- *Points*: one point in each of `t` disjoint strata of any sizes. -/
theorem points_strata (str : Fin t → Finset Dom)
    (hd : Pairwise fun q q' => Disjoint (str q) (str q')) (Θ : ℕ) :
    LastRound (stratified str) Θ (((Θ : ℝ) / t) ^ t / ∏ q, (#(str q) : ℝ)) :=
  lastRound_strata str hd Θ

/-- *Points*: `t` distinct points. -/
theorem points_distinct (t Θ : ℕ) :
    LastRound (fun x : powersetCard t (univ : Finset Dom) => (x.1 : Set Dom)) Θ
      ((Θ.choose t : ℝ) / (#Dom).choose t) := lastRound_distinct t Θ

/-- *Partial tests*: `π` ends in checks `ok` and equations `E_l`; `E_l` is tested on `part o l q` only. -/
theorem variant_partial {Λ : Type} {π : Ch → St → Proto O} {ok : O → Prop}
    {E : O → Λ → MvPolynomial (W × M) L[X]} (A : Solver k r Dom W M)
    (h₁ : FirstRound Off z N As (CommonDenom k r) ε₁) (hπ : ∀ χ st, SoundForFractions k r Θ Rd (Rel st)
      ((π χ st).bind fun o => .done ⟨ok o, Set.range (E o)⟩))
    {part : O → Λ → Q → Set Dom} (hp : ∀ o l q, part o l q ⊆ pts q) (hq : LastRound pts (As - 1) εq)
    (hq' : ∀ o l, wt k r (E o l) ≤ Θ → LastRound (part o l) (wt k r (E o l)) εq) :
    (Proto.send (Off × (W → M → Dom → B)) fun U => .coin ε₁ Ch fun χ =>
      .send (Fin s → M → degreeLT K N) fun g => .send St fun st => (π χ st).bind fun o =>
      let S := agree U.1.1 U.2 (z χ) fun a c => g a c
      .coin εq Q fun q => .done ⟨st, ok o ∧ pts q ⊆ S ∧
        ∀ l, ∀ x ∈ part o l q, atPoint (E o l) x (fun i => U.2 i.1 i.2 x) = 0,
        Rd (A.fracs U.2 S)⟩).Knowledge Rel :=
  partial_tests A h₁ hπ hp hq hq'

/-- *Statement*: if a protocol that sends a table in clear is knowledge sound, then off the bad sets
of the past the rest of it is sound for fixed tables. So the compiled proof can replace the table. -/
theorem variant_statement [Algebra B₀ F] {H : ℕ} {past : Proto St} {rest : St → Proto O}
    {y : O → R → F} {Adm : O → Set F[X]} {Rel : St → Table B₀ R H → Prop}
    (h : (past.bind fun p => .send (Table B₀ R H) fun f => (rest p).bind fun o =>
      .done ⟨p, fold (y o) (fun j => (f j : B₀[X])) ∈ Adm o, some f⟩).Knowledge Rel) :
    past.RBR fun p => S1 (Rel p) (rest p) y Adm := clear_table h

/-- The composed protocol: `past` (earlier rounds, oracles included) ends in `a`, which is the
statement of the compiled proof that follows. -/
theorem variant_statement_composed {past : Proto St} {π : St → Ch → Proto (Final (W × M) L)}
    {Rd : St → (W × M → RatFunc B) → Option Wit} (A : Solver k r Dom W M)
    (h₁ : FirstRound Off z N As (CommonDenom k r) ε₁)
    (hπ : past.RBR fun a => ∀ χ, SoundForFractions k r Θ (Rd a) (Rel a) (π a χ))
    (hq : LastRound pts (max (As - 1) Θ) εq) :
    (past.bind fun a => (compile Off ε₁ z N (fun χ (_ : Unit) => π a χ) εq pts
      fun U S => Rd a (A.fracs U S)).bind fun o => .done ⟨a, o.accept, o.extracted⟩).Knowledge Rel :=
  composed A h₁ hπ hq

/-- *Merged checks*: a coin drawn with the points merges all checks with error `ε'`, and `later`
rounds prove the merged equation. -/
theorem variant_merged {Γ : Type} [Fintype Γ] {ε' : ℝ≥0} (A : Solver k r Dom W M)
    (h₁ : FirstRound Off z N As (CommonDenom k r) ε₁)
    (hπ : ∀ χ st, SoundForFractions k r Θ Rd (Rel st) (π χ st))
    (hq : LastRound pts (max (As - 1) Θ) εq) {merged : State St W M L Dom → Q → Γ → Prop}
    (hm : ∀ p q, ¬ p.accepts (pts q) → Pr (merged p q) ≤ ε')
    {later : State St W M L Dom → Q × Γ → Proto Prop}
    (hl : ∀ p c, ¬ merged p c.1 c.2 → (later p c).RBR Not) :
    ((commit Off ε₁ z N π).bind fun p => .coin (εq + ε') (Q × Γ) fun c =>
      (later p c).bind fun acc => .done ⟨p.st, acc, Rd (A.fracs p.U p.S)⟩).Knowledge Rel :=
  merged_checks A h₁ hπ hq hm hl

/-- A coin used twice adds its bad sets. -/
theorem variant_coin_twice {π π' π'' : Proto O} {good good' : O → Prop} (h : π.Sum π' π'')
    (h₁ : π.RBR good) (h₂ : π'.RBR good') : π''.RBR fun o => good o ∧ good' o := h.rbr h₁ h₂

/-- Two coins in one draw add their errors. -/
theorem variant_two_coins {ε ε' : ℝ≥0} {next : Ch → Q → Proto O} {good : O → Prop}
    (h : (Proto.coin ε Ch fun a => .coin ε' Q (next a)).RBR good) :
    (Proto.coin (ε + ε') (Ch × Q) fun c => next c.1 c.2).RBR good := two_coins h

/-- *Errors*: from at most `j` wrong columns and `k + 2r + j` true ones, solve with `r + j` for `r`. -/
theorem variant_errors {S S' T : Finset Dom} {V V' : M → Dom → L} {D : L[X]} {P : M → L[X]}
    {j : ℕ} (h : Frac k r S V D P) (hS : T ⊆ S) (hS' : T ⊆ S') (hV : ∀ c, ∀ x ∈ T, V' c x = V c x)
    (hj : #(S' \ T) ≤ j) (hT : k + 2 * r + j ≤ #T) : (∃ D', Denom k (r + j) S' V' D') ∧
      ∀ D' P', Frac k (r + j) S' V' D' P' → ∀ c, rat (P' c) / rat D' = rat (P c) / rat D :=
  wrong_columns h hS hS' hV hj hT

/-- *Packed rows* `∑_a θ_a U_(i,a)` over `L ⊇ B`: the basic theorem over `L` gives a first round for the
components `U_(i,a)` over `B`, with `[L : B] r` for `r`. -/
theorem variant_packed [Algebra L K] [IsScalarTower B L K] (θ : Basis I B L) {Dom' : Finset L}
    (e : Dom ≃ Dom') (he : ∀ x, (e x : L) = algebraMap B L x) {ε : ℝ}
    {Off' : Set (Fin s → M → Dom' → K)} (hO : ∀ U₀ ∈ Off, (fun a c x => U₀ a c (e.symm x)) ∈ Off')
    (h₁ : FirstRound Off' z N As (CommonDenom k r) ε) :
    FirstRound Off (fun χ a (i : W × I) => C (algebraMap L K (θ i.2)) * z χ a i.1) N As
      (CommonDenom k (finrank B L * r)) ε := packed_first_round θ e he hO h₁

/-- Solve over `L`: the fractions `P_i / D`, unique by the basic theorem over `L`, are `∑_a θ_a φ_(i,a)` for
fractions `φ` over `B` that explain the components, with `[L : B] r` for `r`. -/
theorem variant_packed_solve (θ : Basis I B L) {S : Finset Dom} {U : R → I → Dom → B} {D : L[X]}
    {P : R → L[X]} (h : Frac k r S (fun i x => ∑ a, U i a x • θ a) D P) :
    ∃ (D₀ : B[X]) (P₀ : R × I → B[X]), Frac k (finrank B L * r) S (fun j => U j.1 j.2) D₀ P₀ ∧
      ∀ i, rat (P i) / rat D = foldRat θ fun a => rat (P₀ (i, a)) / rat D₀ := packed_unique θ h

/-- The compiler theorem for packed rows: solve over `F ⊇ B` on any set `𝒜` of columns, take components `φ`. -/
theorem variant_packed_columns [Algebra B F] [Algebra F K] [IsScalarTower B F K] (θ : Basis I B F)
    {Dom' : Finset F} (e : Dom ≃ Dom') (he : ∀ x, (e x : F) = algebraMap B F x) {εq : ℝ}
    {Off' : Set (Fin s → M → Dom' → K)} (hO : ∀ U₀ ∈ Off, (fun a c x => U₀ a c (e.symm x)) ∈ Off')
    {π : Ch → St → Proto (Final ((W × I) × M) L)} {Rd : ((W × I) × M → RatFunc B) → Option Wit}
    (h₁ : FirstRound Off' z N As (fun U S => CommonDenom k r U S ∧ UniqueFrac k r U S) ε₁)
    (hπ : ∀ χ st, SoundForFractions k (finrank B F * r) Θ Rd (Rel st) (π χ st))
    (hq : LastRound pts (max (As - 1) Θ) εq) :
    (commit Off ε₁ (fun χ a (i : W × I) => C (algebraMap F K (θ i.2)) * z χ a i.1) N π).RBR fun p =>
      let V := fun (i : W × M) x => ∑ a, p.U (i.1, a) i.2 x • θ a
      ∀ 𝒜 : Finset Dom, εq < Pr (fun q => p.accepts (pts q) ∧ pts q ⊆ 𝒜) →
        (∃ D P, Frac k r (p.S ∩ 𝒜) V D P) ∧ ∀ D P, Frac k r (p.S ∩ 𝒜) V D P →
          ∀ φ, (∀ i, rat (P i) / rat D = foldRat θ fun a => φ ((i.1, a), i.2)) →
            ∃ w ∈ Rd φ, Rel p.st w := packed_columns θ e he hO h₁ hπ hq

/-- *Several provers*, one `D` each: `m ε`. -/
theorem variant_provers_each {ε : ℝ} {Concl : (W → Unit → Dom → B) → Finset Dom → Prop}
    (h₁ : FirstRound (M := Unit) (Dom := Dom) Set.univ z N As Concl ε)
    (U₀ : Fin s → M → Dom → K) (U : W → M → Dom → B) :
    Pr (fun χ => ∃ p : M, ¬ ForAllResponses N As (fun a (_ : Unit) => U₀ a p) (fun i _ => U i p)
      (z χ) (Concl fun i _ => U i p)) ≤ Fintype.card M * ε :=
  first_round_each h₁ U₀ U

/-- The same through the last round: any prover `p`, chosen after `z`, answers. -/
theorem variant_provers_each_knowledge {ε : ℝ≥0} {π : M → St → Proto (Final (W × Unit) L)}
    {Rd : M → (W × Unit → RatFunc B) → Option Wit} (A : Solver k r Dom W Unit)
    (h₁ : FirstRound (M := Unit) (Dom := Dom) Set.univ z N As (CommonDenom k r) ε)
    (hπ : ∀ p st, SoundForFractions k r Θ (Rd p) (Rel st) (π p st))
    (hq : LastRound pts (max (As - 1) Θ) εq) :
    (Proto.send ((Fin s → M → Dom → K) × (W → M → Dom → B)) fun U =>
      .coin (Fintype.card M * ε) Ch fun χ => .send M fun p =>
      (respond (fun a _ => U.1 a p) (fun i _ => U.2 i p) (z χ) N (π p)).bind
        (points εq pts fun U S => Rd p (A.fracs U S))).Knowledge Rel := each_knowledge A h₁ hπ hq

/-- Provers that share the points and may still drop out: the last round pays `m`. -/
theorem variant_provers_dropout {Rel : M → St → Wit → Prop} (p : M → State St W Unit L Dom)
    {ext : M → (W → Unit → Dom → B) → Finset Dom → Option Wit}
    (h : ∀ j, (points εq pts (ext j) (p j)).Knowledge (Rel j)) :
    Pr (fun q => ∃ j, (p j).accepts (pts q) ∧ ¬ ∃ w ∈ ext j (p j).U (p j).S, Rel j (p j).st w) ≤
      Fintype.card M * εq := shared_points p h

/-- *Several provers*, any subset answers, one `D` for all: `∑_(j=1..ρ) C(m, j) ε`. -/
theorem variant_provers_common {ε : ℝ≥0} {π : ∀ J : Finset M, St → Proto (Final (W × J) L)}
    {Rd : ∀ J : Finset M, (W × J → RatFunc B) → Option Wit} (A : ∀ J : Finset M, Solver k r Dom W J)
    (h₁ : ∀ J : Finset M, FirstRound (M := J) (Dom := Dom) Set.univ z N As (CommonDenom k r) ε)
    (hπ : ∀ J st, SoundForFractions k r Θ (Rd J) (Rel st) (π J st))
    (hq : LastRound pts (max (As - 1) Θ) εq) :
    (compileSubset ((∑ j ∈ Icc 1 (r + 1), (Fintype.card M).choose j : ℕ) * ε) z N π εq pts
      fun J U S => Rd J ((A J).fracs U S)).Knowledge Rel :=
  subset_knowledge A h₁ (fun J st => (hπ J st).mono (le_max_right _ _)) (le_max_left _ _) hq

/-- *Early coin*: the first coin of the inner protocol is drawn with `z`; `st` holds the statement and
the prefix of that protocol, sent with the oracle. -/
theorem variant_early_coin {Co : Type} [Fintype Co] {ε₂ : ℝ≥0} {ℓ : ℕ}
    {next : St → Co → Proto (Final (W × M) L)} (A : Solver k r Dom W M)
    (h₁ : FirstRound Off z N As (CommonDenom k r) ε₁)
    (hπ : ∀ st, SoundForFractions k r Θ Rd (Rel st) (.coin ε₂ Co (next st)))
    (hℓ : ∀ U : W × M → Dom → B, (fracList k r As U).encard ≤ ℓ)
    (hq : LastRound pts (max (As - 1) Θ) εq) :
    (Proto.send St fun st => (compile Off (ε₁ + ℓ * ε₂) (fun c : Ch × Co => z c.1) N
      (fun c (_ : Unit) => next st c.2) εq pts fun U S => Rd (A.fracs U S)).bind
        fun o => .done ⟨st, o.accept, o.extracted⟩).Knowledge Rel := early_statement A h₁ hπ hℓ hq

/-- The list has at most `ℓ` members if `ℓ + 1` breaks the packing bound or Johnson's bound. -/
theorem list_size (U : R → Dom → B) {ℓ : ℕ}
    (h : (#Dom).choose (k + 2 * r) < (ℓ + 1) * As.choose (k + 2 * r) ∨
      (#Dom : ℤ) * (As - (k + 2 * r - 1 : ℕ)) < (ℓ + 1) * (As ^ 2 - #Dom * (k + 2 * r - 1 : ℕ))) :
    (fracList k r As U).encard ≤ ℓ := h.elim (list_packing U) (list_johnson U)

/-- Through a fixed `j`-set: Johnson's bound `ℓ'` for `n - j, A - j, k⁺ - j`, times `C(n,j)/C(A,j)`. -/
theorem list_size_through (U : R → Dom → B) {ℓ ℓ' j : ℕ} (hj : j ≤ k + 2 * r - 1)
    (h : (#Dom - j : ℤ) * (As - (k + 2 * r - 1 : ℕ)) <
      (ℓ' + 1) * ((As - j) ^ 2 - (#Dom - j) * ((k + 2 * r - 1 : ℕ) - j)))
    (h' : (#Dom).choose j * ℓ' < (ℓ + 1) * As.choose j) : (fracList k r As U).encard ≤ ℓ :=
  list_through U hj h h'
end Compiler

/-! ## Three ways to be sound for fractions

`β = finrank B₀ B`, `c = finrank B₀ F`, `k = μ * H`, `k₂ = k + d`; `Adm` is `𝒞`, `Z` is `F°`,
`foldRat y φ` is `h*`. -/

/-- The polynomial part modulo `Y^H` (the map pp) is a projection. -/
theorem polynomial_part (B₀ : Type) [Field B₀] (H : ℕ) : ∃ pr : Projection B₀ H,
    ∀ φ, (pr.pr φ : B₀[X]) = (φ.num /ₘ φ.denom) %ₘ X ^ H := projection_at_infinity B₀ H

/-- So are the first `H` digits of the expansion at `Y = 0`. -/
theorem expansion_at_zero (B₀ : Type) [Field B₀] (H : ℕ) : ∃ pr : Projection B₀ H, ∀ φ,
    (pr.pr φ : B₀[X]) = ∑ a ∈ range H, monomial a ((φ : LaurentSeries B₀).coeff a) :=
  projection_at_zero B₀ H

/-- The equation `linEq` at a point is the pointwise test. -/
theorem linEq_at_point (g : L[X]) (Mu : R → L[X]) (x : Dom) (v : R → B) :
    atPoint (linEq g Mu) x v = 0 ↔ ev g x = ∑ i, ev (Mu i) x * algebraMap B L (v i) :=
  atPoint_linEq g Mu x v

section Direct
variable [Algebra B F] {Adm : O → Set F[X]}

/-- **Direct test.** No property of the weights is used; weight `k + r - 1`. -/
theorem direct_sound (hk : 0 < k) (pr : Projection B k) {π : Proto O} {y : O → R → F}
    {Rel : Table B R k → Prop} (s1 : S1 Rel π y Adm) :
    SoundForFractions k r (k + r - 1) (fun φ => some fun i => pr.pr (φ i)) Rel (direct π y Adm k) :=
  direct_projected hk le_rfl pr s1

/-- With bad sets against `⟨y, v⟩ = 0` the fractions themselves are the table. -/
theorem direct_sound_S2 (hk : 0 < k) {π : Proto O} {y : O → R → F} {Rel : Table B R k → Prop}
    (s1 : S1 Rel π y Adm) (s2 : S2 B π y) :
    SoundForFractions k r (k + r - 1) (polys k) Rel (direct π y Adm k) :=
  direct_fractions hk le_rfl s1 s2

/-- **Direct test**, from `EachDenom` only, with bad sets against `⟨y, v⟩ = 0`; `Θ = A - 1`. -/
theorem direct_from_each {Ω : Type} [Field Ω] [Algebra F Ω] [Algebra B Ω] [IsScalarTower B F Ω]
    {π : St → Proto O} {Off : Set (Fin s → Unit → Dom → K)} {y : O → W × Unit → F}
    {Rel : St → Table B (W × Unit) k → Prop} (hA : k + 2 * r ≤ As)
    (h₁ : FirstRound Off z N As (EachDenom Ω k r) ε₁)
    (s1 : ∀ st, S1 (Rel st) (π st) y Adm) (s2 : ∀ st, S2 B (π st) y)
    (hq : LastRound pts (As - 1) εq) :
    (compile Off ε₁ z N (fun _ st => direct (π st) y Adm k) εq pts
      fun U S => decode k r (fun i => U i.1 i.2) S).Knowledge Rel :=
  direct_knowledge_each hA h₁ s1 s2 hq
end Direct

/-- What `decode` returns. -/
theorem decode_correct {S : Finset Dom} {U : R → Dom → B} (hS : k + 2 * r ≤ #S) {f : Table B R k} :
    decode k r U S = some f ↔ ∀ i, #{x ∈ S | ev (f i : B[X]) x ≠ U i x} ≤ r := decode_eq hS

/-- Berlekamp-Welch: decoding is solving the linear system and dividing. -/
theorem decode_by_solving {S : Finset Dom} {V : M → Dom → L} {f : M → L[X]} (hS : k + 2 * r ≤ #S)
    (hf : ∀ c, (f c).degree < k) (he : #{x ∈ S | ∃ c, ev (f c) x ≠ V c x} ≤ r) :
    (∃ D, Denom k r S V D) ∧ ∀ D P, Frac k r S V D P → ∀ c, P c = D * f c :=
  berlekamp_welch hS hf (by convert he)

/-- Fractions that are polynomials agree with the rows, jointly, off at most `r` points of `S`. -/
theorem polynomial_fractions_agree {S : Finset Dom} {V : M → Dom → L} {D : L[X]} {P f : M → L[X]}
    (h : Frac k r S V D P) (hf : ∀ c, rat (P c) / rat D = rat (f c)) :
    #{x ∈ S | ∃ c, ev (f c) x ≠ V c x} ≤ r := by convert h.agree_of_poly hf

section Second
variable [Algebra B₀ B] [Algebra B₀ F] [FiniteDimensional B₀ B] (σ : Split B₀ B I μ) {H d : ℕ}
  {Adm : O → Set F[X]} {Z : Finset F}

/-- Every polynomial is uniquely `∑_u b_u f_u(σ)`, and `deg < μ H` iff all `deg f_u < H`. -/
theorem components_poly : Function.Bijective σ.asm ∧
    ∀ (H : ℕ) (f : I → B₀[X]), (σ.asm f).degree < (μ * H : ℕ) ↔ ∀ u, (f u).degree < H :=
  ⟨⟨σ.asm_inj, σ.asm_surj⟩, fun _ f => ⟨fun h u => σ.cmp_asm f ▸ σ.cmp_deg h u, σ.asm_deg⟩⟩

/-- Every fraction is uniquely `∑_u b_u φ_u(σ)` with `φ_u ∈ B₀(Y)`. -/
theorem components_frac : Function.Bijective σ.asmRat := ⟨σ.asmRat_inj, σ.asmRat_surj⟩

/-- The reading map in closed form: `pp φ_u` is the component `u` of `(P div D) mod σ^H`. -/
theorem reading_formula (H : ℕ) (P : B[X]) {D : B[X]} (hD : D ≠ 0) (u : I) :
    let φ := σ.cmpRat (rat P / rat D) u
    (φ.num /ₘ φ.denom) %ₘ X ^ H = σ.cmp ((P / D) %ₘ σ.sg ^ H) u := reading_closed σ H P hD u

/-- If `h ≠ h*`, then off `H + β r - 1` values of `ζ`, for ANY choice `(Φ, M)`, no `g₂`
that meets the clear check equals `∑ M_i P_i / D`. -/
theorem clear_check_defect {D : B[X]} {P : R → B[X]} (hD : D ≠ 0) (hr : D.natDegree ≤ r)
    (hP : ∀ i, (P i).degree < (μ * H + r : ℕ))
    {φ : R × I → RatFunc B₀} (hφ : ∀ i, rat (P i) / rat D = σ.asmRat fun u => φ (i, u))
    (y : R × I → F) {h : F[X]} (hh : h.degree < H) (hne : rat h ≠ foldRat y φ) :
    ∃ bad : Finset F, #bad ≤ H + finrank B₀ B * r - 1 ∧ ∀ ζ ∉ bad, ∀ d Φ Mu,
      Realises σ ζ y d Φ Mu → ∀ g₂, Φ g₂ = h.eval ζ →
        rat g₂ ≠ ∑ i, rat (Mu i) * (rat (P i) / rat D) :=
  second_sound σ hD hr hP hφ y hh hne

/-- The same check: the honest prover passes. -/
theorem clear_check_complete {ζ : F} {y : R × I → F} {Φ : B[X] → F} {Mu : R → B[X]}
    (hR : Realises σ ζ y d Φ Mu) {f : R → B[X]} (hf : ∀ i, (f i).degree < (μ * H : ℕ))
    (S : Finset Dom) :
    let h := fold y fun j => σ.cmp (f j.1) j.2
    let g₂ := ∑ i, Mu i * f i
    h.degree < H ∧ g₂.degree < (μ * H + d : ℕ) ∧ Φ g₂ = h.eval ζ ∧
      passing S (fun i => ev (f i)) Mu g₂ = S :=
  second_complete hR hf S

/-- **A second polynomial.** No property of the weights is used; weight `k₂ + r - 1`. -/
theorem second_polynomial_sound (hH : 0 < H) (pr : Projection B₀ H) {π : Proto O} {y : O → R × I → F}
    {Φ : O → F → B[X] → F} {Mu : O → F → R → B[X]}
    (hR : ∀ o, ∀ ζ ∈ Z, Realises σ ζ (y o) d (Φ o ζ) (Mu o ζ))
    {Rel : Table B₀ (R × I) H → Prop} (s1 : S1 Rel π y Adm) :
    SoundForFractions (μ * H) r (μ * H + d + r - 1)
      (fun φ => some fun j => pr.pr (σ.cmpRat (φ j.1) j.2)) Rel
      (second π Adm H ((H + finrank B₀ B * r - 1 : ℕ) / #Z) Z (μ * H + d) Φ Mu) :=
  second_projected σ hH hR le_rfl pr s1

/-- The same when `(Φ, M)` also depends on `h`. -/
theorem second_polynomial_after_h (hH : 0 < H) (pr : Projection B₀ H) {π : Proto O}
    {y : O → R × I → F} {Φ : O → F[X] → F → B[X] → F} {Mu : O → F[X] → F → R → B[X]}
    (hR : ∀ o h, ∀ ζ ∈ Z, Realises σ ζ (y o) d (Φ o h ζ) (Mu o h ζ))
    {Rel : Table B₀ (R × I) H → Prop} (s1 : S1 Rel π y Adm) :
    SoundForFractions (μ * H) r (μ * H + d + r - 1)
      (fun φ => some fun j => pr.pr (σ.cmpRat (φ j.1) j.2)) Rel
      (π.bind fun o => .send (degreeLT F H) fun h =>
        .coin ((H + finrank B₀ B * r - 1 : ℕ) / #Z) Z fun ζ => .send (degreeLT B (μ * H + d)) fun g₂ =>
        .done ⟨h.1 ∈ Adm o ∧ Φ o h ζ g₂ = h.1.eval ζ.1, {linEq g₂ (Mu o h ζ)}⟩) :=
  second_after_h σ hH pr hR s1

/-- With bad sets against `⟨y, v⟩ = 0` the denominator is removed: the fractions are the rows of the table. -/
theorem second_polynomial_sound_S2 (hH : 0 < H) {π : Proto O} {y : O → R × I → F}
    {Φ : O → F → B[X] → F} {Mu : O → F → R → B[X]}
    (hR : ∀ o, ∀ ζ ∈ Z, Realises σ ζ (y o) d (Φ o ζ) (Mu o ζ))
    {Rel : Table B₀ (R × I) H → Prop} (s1 : S1 Rel π y Adm) (s2 : S2 B₀ π y) :
    SoundForFractions (μ * H) r (μ * H + d + r - 1) (σ.table H) Rel
      (second π Adm H ((H + finrank B₀ B * r - 1 : ℕ) / #Z) Z (μ * H + d) Φ Mu) :=
  second_fractions σ hH hR le_rfl s1 s2

/-- What `table` returns. -/
theorem table_correct {φ : R → RatFunc B} {f : Table B₀ (R × I) H} :
    σ.table H φ = some f ↔ ∀ i, φ i = rat (σ.asm fun u => f (i, u)) := σ.table_eq

variable [FiniteDimensional B₀ F]

/-- For a generator `ζ`, `[y]` is the polynomial of degree below `c` with value `y` at `ζ`. -/
theorem rep_correct {ζ : F} (hζ : IsGenerator B₀ ζ) (y : F) (q : B₀[X]) :
    q = rep B₀ ζ y ↔ q.degree < finrank B₀ F ∧ aeval ζ q = y :=
  ⟨fun e => e ▸ rep_spec hζ y, fun h => h.2 ▸ (rep_unique hζ h.1).symm⟩

/-- *Product weights* `y_(i,u) = v_i κ_u`: `k₂ = k + (c - 1) μ`. -/
theorem realisation_product {ζ : F} (hζ : IsGenerator B₀ ζ) (v : R → F) (κ : I → F) :
    Realises σ ζ (fun j => v j.1 * κ j.2) ((finrank B₀ F - 1) * μ)
      (fun p => ∑ u, κ u * aeval ζ (σ.cmp p u)) (fun i => aeval σ.sg (rep B₀ ζ (v i))) :=
  realises_product σ hζ v κ

/-- The digits in `lam` are those of the expansion in powers of `σ`. -/
theorem digits (p : B[X]) : p = ∑ a ∈ range (p.natDegree + 1), digit σ.sg a p * σ.sg ^ a ∧
    ∀ a, (digit σ.sg a p).degree < μ :=
  ⟨σ.digit_sum _ p (σ.deg_lt_mul p (Nat.lt_succ_self _)), fun a => σ.digit_deg a p⟩

/-- The dual basis exists. -/
theorem dual_basis {τ : B →ₗ[B₀] B₀} (hτ : τ ≠ 0) : ∃ bs, σ.IsDual τ bs := exists_dual σ hτ

/-- *Any weights*: `Φ = λ(·)(ζ)`, `k₂ = k + c μ - 1`. -/
theorem realisation_dual {ζ : F} (hζ : IsGenerator B₀ ζ) {τ : B →ₗ[B₀] B₀} {bs : I → B[X]}
    (hb : σ.IsDual τ bs) (y : R × I → F) :
    Realises σ ζ y (finrank B₀ F * μ - 1) (fun p => aeval ζ (σ.lam τ p)) (σ.multiplier bs y ζ) :=
  realises_dual σ hζ hb y

/-- *Mask rows* `R'`: multiplier the minimal polynomial of `ζ` at `σ`, weight 0, `k₂ = k + c μ`. -/
theorem realisation_mask {ζ : F} {y : R × I → F} {Φ : B[X] → F} {Mu : R → B[X]}
    (hR : Realises σ ζ y d Φ Mu) (hd : d ≤ finrank B₀ F * μ) (R' : Type) [Fintype R'] :
    Realises (R := R ⊕ R') σ ζ (fun j => Sum.elim (fun i => y (i, j.2)) (fun _ => 0) j.1)
      (finrank B₀ F * μ) Φ (Sum.elim Mu fun _ => aeval σ.sg (minpoly B₀ ζ)) :=
  realises_mask hR hd R'

variable {π : St → Proto O} {y : O → (W × M) × I → F} {Rel : St → Table B₀ ((W × M) × I) H → Prop}

/-- The compiler theorem and the check on `h` put together, any weights, strata: errors `ε₁`, those of `π`,
`(H + β r - 1)/|F°|` and `(Θ/t)^t / ∏ n_q`. -/
theorem second_knowledge {τ : B →ₗ[B₀] B₀} {bs : I → B[X]} (hb : σ.IsDual τ bs)
    (hZ : ∀ ζ ∈ Z, IsGenerator B₀ ζ) (A : Solver (μ * H) r Dom W M) (pr : Projection B₀ H)
    (hH : 0 < H) (h₁ : FirstRound Off z N As (CommonDenom (μ * H) r) ε₁)
    (s1 : ∀ st, S1 (Rel st) (π st) y Adm)
    {str : Fin t → Finset Dom} (hd : Pairwise fun q q' => Disjoint (str q) (str q')) :
    let k₂ := μ * H + finrank B₀ F * μ - 1
    let Th : ℕ := max As (k₂ + r) - 1
    (compile Off ε₁ z N
      (fun _ st => second (π st) Adm H ((H + finrank B₀ B * r - 1 : ℕ) / #Z) Z k₂
        (fun _ ζ p => aeval ζ (σ.lam τ p)) fun o => σ.multiplier bs (y o))
      ((Th / t) ^ t / ∏ q, (#(str q) : ℝ≥0)) (stratified str)
      fun U S => some fun j : (W × M) × I => pr.pr (σ.cmpRat (A.fracs U S j.1) j.2)).Knowledge Rel :=
  dual_projected σ hb hZ A pr hH h₁ s1 (lastRound_strata' hd _)

/-- The same protocol is complete for a table that `π` accepts. -/
theorem second_completeness {e : ℕ} {εζ : ℝ≥0} {Φ : O → F → B[X] → F} {Mu : O → F → W × M → B[X]}
    {ext : (W → M → Dom → B) → Finset Dom → Option Wit}
    (hR : ∀ o, ∀ ζ ∈ Z, Realises σ ζ (y o) d (Φ o ζ) (Mu o ζ))
    (hz : ∀ χ a i, (z χ a i).natDegree ≤ e) (hN : μ * H + e ≤ N)
    (f₀ : Fin s → M → K[X]) (h₀ : ∀ a c, (f₀ a c).degree < N) (hOff : (fun a c => ev (f₀ a c)) ∈ Off)
    (st : St) (f : Table B₀ ((W × M) × I) H)
    (hπ : (π st).Complete fun o => fold (y o) (fun j => (f j : B₀[X])) ∈ Adm o) :
    (compile Off ε₁ z N (fun _ st => second (π st) Adm H εζ Z (μ * H + d) Φ Mu) εq pts
      ext).Complete fun o => o.st = st ∧ o.accept :=
  second_all_complete σ hR hz hN f₀ h₀ hOff st f hπ
end Second

/-- **Reading modulo a fixed polynomial** (`d = k - 1` gives weight `2k + r - 2`). -/
theorem reading_sound {d : ℕ} (hk : 0 < k) {sg : B[X]} {Rel : (R → AdjoinRoot sg) → Prop}
    {π : Proto O} {Mu : O → R → B[X]} {Adm : O → Set (AdjoinRoot sg)}
    (hM : ∀ o i, (Mu o i).natDegree ≤ d)
    (s1 : ∀ f, ¬ Rel f → π.RBR fun o => ∑ i, .mk sg (Mu o i) * f i ∉ Adm o)
    (s2 : ∀ p : B[X], Irreducible p → p ∣ sg → ∀ P : R → B[X], (∃ i, ¬ p ∣ P i) →
      π.RBR fun o => ¬ p ∣ ∑ i, Mu o i * P i) :
    SoundForFractions k r (k + d + r - 1) (modulo sg) Rel (reading sg π Mu Adm (k + d)) :=
  reading_fractions hk hM s1 s2

/-- `σ = X^μ`, `b_u = X^u` is a splitting. -/
theorem monomial_split (hμ : 0 < μ) :
    ∃ σ : Split B B (Fin μ) μ, σ.sg = X ^ μ ∧ ∀ u, (σ.b u : B[X]) = X ^ (u : ℕ) :=
  split_monomial B hμ

/-- **Example: a polynomial commitment.** The statement `(χ, v)` is sent after `g`; the extractor
does not read it; the extracted rows satisfy `∑_i χ^(k i) f_i(χ) = v`. -/
theorem polynomial_commitment [Algebra B F] [FiniteDimensional B F] (σ : Split B B I μ) {H w : ℕ}
    {Off : Set (Fin s → Unit → Dom → K)} {z : Ch → Fin s → Fin w → K[X]} {Z : Finset F}
    (hZ : ∀ ζ ∈ Z, IsGenerator B ζ) (A : Solver (μ * H) r Dom (Fin w) Unit) (pr : Projection B H)
    (hH : 0 < H) (h₁ : FirstRound Off z N As (CommonDenom (μ * H) r) ε₁) :
    let k := μ * H
    let k₂ := k + (finrank B F - 1) * μ
    LastRound pts (max As (k₂ + r) - 1) εq →
    (compile Off ε₁ z N (fun _ (st : F × F) => second (.done st)
      (fun st => {h | h.eval (aeval st.1 σ.sg) = st.2}) H ((H + r - 1 : ℕ) / #Z) Z k₂
      (fun st ζ p => ∑ u, aeval st.1 (σ.b u : B[X]) * aeval ζ (σ.cmp p u))
      fun st ζ i => aeval σ.sg (rep B ζ (st.1 ^ (k * i.1)))) εq pts
      fun U S => some fun j : (Fin w × Unit) × I => pr.pr (σ.cmpRat (A.fracs U S j.1) j.2)).Knowledge
      fun st f => ∑ i, st.1 ^ (k * i.1) * aeval st.1 (σ.asm fun u => f (i, u)) = st.2 :=
  commitment_knowledge σ hZ A pr hH h₁

/-! ## Limits of the compiler -/

/-- *Several provers*: with uniform `z` and rows `(X^N, -θ_p X^N)`, some prover answers everywhere,
though `X^N` has no denominator, with probability at least `m (Q^ρ - 1) / Q^(2ρ)`. -/
theorem limit_provers_each [Fintype B] {θ : M → B} (hθ : θ.Injective)
    (hn : k + 2 * r + 1 ≤ #Dom) (hA : As ≤ #Dom) :
    (Fintype.card M * (Fintype.card B ^ (r + 1) - 1) : ℝ) / Fintype.card B ^ (2 * (r + 1)) ≤
      Pr fun c : Fin 2 → Fin (r + 1) → B => ∃ p : M, ¬ ForAllResponses (Dom := Dom) (k + r) As
        (0 : Fin 1 → Unit → Dom → B) (fun i _ x => ![1, -θ p] i * x ^ (k + r))
        (fun _ i => ∑ j, C (c i j) * X ^ (j : ℕ))
        fun S => ∃ D, Denom k r S (fun (_ : Unit) x => (x : B) ^ (k + r)) D :=
  provers_each_needed hθ hn hA

/-- *Several provers*: with uniform `z`, rows `1/(X - θ_p)` and offsets `-θ_p^ρ/(X - θ_p)`, some subset
answers everywhere without a common denominator with probability at least `C(m, ρ) Q^(-ρ)`. -/
theorem limit_provers [Fintype B] {θ : M → B} (hθ : θ.Injective) (hD : ∀ p, θ p ∉ Dom)
    (hn : k + r + 1 ≤ #Dom) (hA : As ≤ #Dom) :
    ((Fintype.card M).choose (r + 1) : ℝ) / Fintype.card B ^ (r + 1) ≤
      Pr fun c : Fin (r + 1) → B => ∃ J : Finset M, ¬ ForAllResponses (Dom := Dom) (k + r) As
        (fun (_ : Fin 1) (p : J) x => -θ p ^ (r + 1) / (x - θ p))
        (fun (_ : Unit) (p : J) x => 1 / (x - θ p)) (fun _ _ => ∑ j, C (c j) * X ^ (j : ℕ))
        (CommonDenom k r fun (_ : Unit) (p : J) x => 1 / (x - θ p)) :=
  provers_needed hθ hD hn hA

section
variable [Algebra B₀ B] [Algebra B₀ F] [FiniteDimensional B₀ F] (σ : Split B₀ B I μ)

/-- *The last round*: let `Φ` map `B[X]_{<k₂}` onto `F`. For any rows, any value `v` of the check and
any set `T` of `k₂` points, some `g₂` meets the check and passes at all but `c` points of `T`. -/
theorem limit_last_round {ζ : F} {y : R × I → F} {d : ℕ} {Φ : B[X] → F} {Mu : R → B[X]}
    (hR : Realises σ ζ y d Φ Mu) {T : Finset Dom} (onto : ∀ v, ∃ p : B[X], p.degree < #T ∧ Φ p = v)
    (U : R → Dom → B) (v : F) :
    ∃ g₂ : B[X], g₂.degree < #T ∧ Φ g₂ = v ∧ #T - finrank B₀ F ≤ #(passing T U Mu g₂) :=
  slack hR onto U v

/-- The same for the dual realisation, which is onto. -/
theorem limit_last_round_dual {τ : B →ₗ[B₀] B₀} {bs : I → B[X]} (hb : σ.IsDual τ bs) {ζ : F}
    (hζ : IsGenerator B₀ ζ) (y : R × I → F) {H : ℕ} (hH : 0 < H) (U : R → Dom → B) (v : F) :
    let k₂ := μ * H + finrank B₀ F * μ - 1
    ∀ T : Finset Dom, #T = k₂ → ∃ g₂ : B[X], g₂.degree < k₂ ∧ aeval ζ (σ.lam τ g₂) = v ∧
      k₂ - finrank B₀ F ≤ #(passing T U (σ.multiplier bs y ζ) g₂) :=
  fun _ hT => slack_dual σ hb hζ y hH hT U v

/-- The points cannot be chosen freely: if `T` is a union of fibres of `σ` and `k₂ ≤ |T| + μ - 1`,
two polynomials of degree below `k₂` that agree on `T` give the same value to the check. -/
theorem limit_fibres (τ : B →ₗ[B₀] B₀) {T : Finset Dom} {q : B[X]}
    (hT : ∏ x ∈ T, (X - C (x : B)) = q.comp σ.sg) {g g' : B[X]} (hg : g.degree < (#T + (μ - 1) : ℕ))
    (hg' : g'.degree < (#T + (μ - 1) : ℕ)) (h : ∀ x ∈ T, ev g x = ev g' x) :
    σ.lam τ g = σ.lam τ g' := fibres_fixed σ τ hT hg hg' h
end

/-- *No binding before `g`*: tables `f j` on disjoint sets `T j`; each can be opened after `z`, and it
is then the only one that the extractor can find. -/
theorem limit_binding {J : Type} {e : ℕ} (T : J → Finset Dom)
    (hd : Pairwise fun j j' => Disjoint (T j) (T j')) (hT : ∀ j, k + r ≤ #(T j))
    (f : J → W → M → B[X]) (hf : ∀ j i c, (f j i c).degree < k) (hN : k + e ≤ N) :
    ∃ U : W → M → Dom → B, ∀ z : Fin s → W → K[X], (∀ a i, (z a i).natDegree ≤ e) → ∀ j,
      ∃ g : Fin s → M → K[X], (∀ a c, (g a c).degree < N) ∧ T j ⊆ agree 0 U z g ∧
        ∀ i D P, Frac k r (agree 0 U z g) (U i) D P → P = fun c => D * f j i c :=
  many_tables T hd hT f hf hN

/-! ## Short agreement sets

`(As + k) / 2` is `⌈(A - 1 + k)/2⌉`; `π'` is `π` with the raised errors (see `FoldsAfter`). -/
section Short
variable [Algebra B F] {Adm : O → Set F[X]} {π π' : Ch → St → Proto O}

/-- **Short agreement sets.** A round of degree `δ` gains `(A - 1) δ` bad values. The polynomials behind the
weights may depend on `z`, on the statement and on everything before `θ₁`. -/
theorem short_agreement_sets {y : O → W × M → F} {Rel : St → Table B (W × M) k → Prop}
    (A : Solver k r Dom W M) (pr : Projection B k) (hk : 0 < k)
    (h₁ : FirstRound Off z N As (CommonDenom k r) ε₁) (s1 : ∀ χ st, S1 (Rel st) (π χ st) y Adm)
    (hP : ∀ χ st, FoldsAfter B (As - 1) y (π χ st) (π' χ st))
    (hq : LastRound pts (max (k + r) ((As + k) / 2) - 1) εq) :
    (compile Off ε₁ z N (fun χ st => direct (π' χ st) y Adm k) εq pts fun U S =>
      if As ≤ #S then some fun i => pr.pr (A.fracs U S i)
      else decode k ((#S - k) / 2) (fun i => U i.1 i.2) S).Knowledge Rel :=
  half_common A pr hk h₁ s1 hP hq

/-- The same from `EachDenom` only: a round of degree `δ` gains `n δ` bad values. -/
theorem short_agreement_weak {Ω : Type} [Field Ω] [Algebra F Ω] [Algebra B Ω] [IsScalarTower B F Ω]
    {Off : Set (Fin s → Unit → Dom → K)} {y : O → W × Unit → F}
    {Rel : St → Table B (W × Unit) k → Prop} (hA : k + 2 * r ≤ As)
    (h₁ : FirstRound Off z N As (EachDenom Ω k r) ε₁) (s1 : ∀ χ st, S1 (Rel st) (π χ st) y Adm)
    (hP : ∀ χ st, FoldsAfter B #Dom y (π χ st) (π' χ st))
    (hq : LastRound pts (max (k + r) ((As + k) / 2) - 1) εq) :
    (compile Off ε₁ z N (fun χ st => direct (π' χ st) y Adm k) εq pts fun U S =>
      decode k (if As ≤ #S then r else (#S - k) / 2) (fun i => U i.1 i.2) S).Knowledge Rel :=
  half_each hA h₁ s1 hP hq

/-- One round of powers `y_i = ξ^i` meets the hypothesis, with `δ = w - 1`. -/
theorem short_agreement_powers (a w : ℕ) (ε : ℝ≥0) (Al : Finset F) :
    FoldsAfter B a (fun (ξ : Al) (i : Fin w) => (ξ : F) ^ (i : ℕ)) (.coin ε Al .done)
      (.coin (ε + a * (w - 1 : ℕ) / #Al) Al .done) :=
  .start (folds_powers (B₀ := B) a w ε Al).2 (folds_powers (B₀ := B) a w ε Al).1
end Short

/-! ## The non-interactive argument -/

/-- **Non-interactive argument.** `H` is a uniform function; `adv` is adversary and verifier together, with at most
`n` queries; `ε` bounds all `2^(-g_i) ε_i`; `|Lab| = 2^L`. The event: the query list holds a proof
that the verifier accepts, and the oracle read off the list gives no witness. -/
theorem noninteractive_arg {Col Lab Ext Str : Type} [Fintype Lab] [Fintype Ext] [Inhabited Col] {ε : ℝ}
    {π : Ch → St → Proto (Final (W × M) L)} {ext : (W → M → Dom → B) → Finset Dom → Option Wit}
    {Rel : St → Wit → Prop} (h : (compile Off ε₁ z N π εq pts ext).Knowledge Rel)
    (off : Col → Fin s → M → K) (row : Col → W → M → B)
    (hOff : ∀ cols : Dom → Col, (fun a c x => off (cols x) a c) ∈ Off)
    (fmt : (clear K s N ε₁ π εq Q).Format Str (Lab × Ext)) (hε : Proto.Ground ε _ fmt)
    (path : Dom → List Bool) {Inp : Type} [Fintype Inp] (tag : Inp → Query Col Lab Str)
    {n : ℕ} {adv : Prog Inp (Lab × Ext)} (hn : adv.Bound n) :
    Pr (fun H : Inp → Lab × Ext =>
      let log := adv.run tag H []
      ∃ root tr, Accepts log ⟨_, fmt⟩ path (fun tr => pts tr.q)
          (fun tr cols => (tr.state z off row cols).accepts (pts tr.q)) root tr ∧
        let p := tr.state z off row (descent log path root)
        ¬ ∃ w ∈ ext p.U p.S, Rel p.st w) ≤ n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) :=
  compile_oracle h off row hOff fmt hε path tag hn

/-! ## From a parameter row to the general theorem -/
section Rows
variable [Fintype K] [Nonempty M] {x : Shape} (h : x.Holds) (hK : Fintype.card K = x.Q)
  (hn : #Dom = x.n) {Xb : Fin x.e → K[X]} (hX : IsBasis Xb)
include h hK hn hX

/-- For a row with powers, the first round has an error that meets its target. -/
theorem row_meets_powers (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra B Ω] [IsScalarTower B K Ω]
    [Infinite Ω] (hl : x.law = .powers) : ∃ ε, x.first.Holds ε ∧
    FirstRound (Set.univ : Set (Fin x.s → M → Dom → K)) (fun (χ : Fin x.s × Fin x.e → K × K) a
      (i : Fin x.w) => ∑ j, C ((χ (a, j)).1 * (χ (a, j)).2 ^ (i : ℕ)) * Xb j) (x.k + x.e - 1) x.As
      (fun U S => EachDenom Ω x.k x.r U S ∧
        (x.clause = .large → CommonDenom x.k x.r U S ∧ UniqueFrac x.k x.r U S)) ε :=
  row_first_powers h hK hn hX Ω hl

/-- The same for a uniform challenge, short multipliers included. -/
theorem row_meets_uniform [Nonempty W] (hl : x.law = .uniform) : ∃ ε, x.first.Holds ε ∧
    FirstRound {U₀ : Fin x.s → M → Dom → K | x.offsets ∨ U₀ = 0}
      (fun (c : (Fin x.s × Fin x.e) × W → (univ : Finset K)) a i => ∑ j, C (c ((a, j), i) : K) * Xb j)
      (x.k + x.e - 1) x.As (fun U S => CommonDenom x.k x.r U S ∧ UniqueFrac x.k x.r U S) ε :=
  row_first_uniform h hK hn hX hl
end Rows

/-- For a row with strata of the listed sizes, the last round has an error that meets its target. -/
theorem row_meets_strata {x : Shape} (h : x.Holds) {l : List (ℕ × ℕ)} (hl : x.pts = .strata l)
    (str : Fin t → Finset Dom) (hd : Pairwise fun q q' => Disjoint (str q) (str q'))
    (ht : t = (l.map (·.2)).sum) (hs : ∏ q, #(str q) = (l.map fun p => p.1 ^ p.2).prod) :
    ∃ ε, x.last.Holds ε ∧ LastRound (stratified str) x.Θ ε := row_last_strata h hl str hd ht hs
end

/-! ## Any oracle proof, one Merkle root a message -/
section Trees
variable {Tr Col Lab Ext Str Pos Inp : Type} [Fintype Lab] [Fintype Ext] [Fintype Inp] [Inhabited Col]
  {ε : ℝ} {n : ℕ} {adv : Prog Inp (Lab × Ext)}

/-- **Non-interactive argument, any protocol, one tree.** `π` is the clear part. It may start with messages (a statement
sent with the root); its last move is a challenge (else use `noninteractive_trees`). For each oracle
`U` it has bad sets off which acceptance gives `good`. The verifier reads `U` at `reads tr` only. -/
theorem noninteractive_general {π : Proto Tr} {reads : Tr → Set Pos} {acc : Tr → (Pos → Col) → Prop}
    {good : (Pos → Col) → Tr → Prop}
    (loc : ∀ tr U U', (∀ x ∈ reads tr, U x = U' x) → acc tr U → acc tr U')
    (h : ∀ U, π.RBR fun tr => acc tr U → good U tr)
    (fmt : π.Format Str (Lab × Ext)) (hε : 0 ≤ ε) (hg : π.Ground ε fmt) (path : Pos → List Bool)
    (tag : Inp → Query Col Lab Str) (hn : adv.Bound n) :
    Pr (fun H : Inp → Lab × Ext =>
      let log := adv.run tag H []
      ∃ root tr, Accepts log ⟨π, fmt⟩ path reads acc root tr ∧ ¬ good (descent log path root) tr) ≤
      n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) :=
  oracle_knowledge (start := ⟨π, fmt⟩) hε hg loc h hn

/-- **Non-interactive argument, several trees.** The interactive proof `π.full []` has bad sets off which acceptance
gives `good`. The extractor reads oracle `j` off the query list, below root `j`; it may do so at the
query that carries the root (`Settled`). -/
theorem noninteractive_trees {π : IOP Tr} {reads : Tr → Set (ℕ × Pos)} {acc : Tr → (ℕ → Pos → Col) → Prop}
    {good : Tr → List (Pos → Col) → Prop}
    (loc : ∀ tr U U', (∀ q ∈ reads tr, U q.1 q.2 = U' q.1 q.2) → acc tr U → acc tr U')
    (h : (π.full []).RBR fun o => acc o.1 (o.2.getD · default) → good o.1 o.2)
    (fmt : π.clear.Format Str (Lab × Ext)) (hε : 0 ≤ ε) (hg : π.clear.Ground ε fmt)
    (root : Str → Lab) (path : Pos → List Bool) (tag : Inp → Query Col Lab Str) (hn : adv.Bound n) :
    Pr (fun H : Inp → Lab × Ext =>
      let log := adv.run tag H []
      ¬ Settled log root path ∨ ∃ roots tr, AcceptsTrees log root ⟨π, fmt, []⟩ path reads acc roots tr ∧
        ¬ good tr (roots.map (descent log path))) ≤
      n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) :=
  trees_knowledge loc h fmt hε hg root path tag hn

/-- **The same with the verifier as a program.** `adv` outputs a proof string, `verify` recomputes chain
and paths, and the two make at most `n` queries together. -/
theorem noninteractive_program {π : IOP Tr} {reads : Tr → List (ℕ × Pos)}
    {acc : Tr → (ℕ → Pos → Col) → Prop} {good : Tr → List (Pos → Col) → Prop}
    (loc : ∀ tr U U', (∀ q ∈ reads tr, U q.1 q.2 = U' q.1 q.2) → acc tr U → acc tr U')
    (h : (π.full []).RBR fun o => acc o.1 (o.2.getD · default) → good o.1 o.2)
    (fmt : π.clear.Format Str (Lab × Ext)) (hε : 0 ≤ ε) (hg : π.clear.Ground ε fmt)
    (root : Str → Lab) (path : Pos → List Bool) (tag : Inp → Query Col Lab Str)
    (adv : Alg Inp (Lab × Ext) (Argument Tr Str Col Lab Pos)) :
    let game := adv.bind (verify root ⟨π, fmt, []⟩ tag path reads acc)
    game.prog.Bound n → Pr (fun H : Inp → Lab × Ext => ∃ roots tr, game.out H = some (roots, tr) ∧
      ¬ good tr (roots.map (descent (game.prog.run tag H []) path))) ≤
      n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) :=
  program_knowledge loc h fmt hε hg root path tag adv

/-- The program rejects nothing that the predicate accepts in a list `log` of true answers of `H`. -/
theorem verifier_accepts {log : Log Col Lab Ext Str} {tag : Inp → Query Col Lab Str} {H : Inp → Lab × Ext}
    (hlog : ∀ e ∈ log, (∃ y, tag y = e.1) ∧ ∀ y, tag y = e.1 → H y = e.2) {root : Str → Lab}
    {start : Place Tr Str (Lab × Ext) Lab} {path : Pos → List Bool} {reads : Tr → List (ℕ × Pos)}
    {acc : Tr → (ℕ → Pos → Col) → Prop} {roots : List Lab} {tr : Tr}
    (h : AcceptsTrees log root start path (fun tr => {q | q ∈ reads tr}) acc roots tr) :
    ∃ pf, (verify root start tag path reads acc pf).out H = some (roots, tr) := verify_accepts hlog h

/-- What the interactive proof is for a last level on top of any `past`: one more word, then `last`. -/
theorem trees_last_level {Pa Ch Word : Type} [Fintype Ch] (past : IOP Pa) (ε : ℝ≥0)
    (last : Pa → Ch → Proto Tr) (Us : List Word) :
    (past.bind fun a => .coin true ε Ch fun c => (last a c).plain).full Us =
      (past.full Us).bind fun o => .send Word fun U => .coin ε Ch fun c =>
        (last o.1 c).bind fun tr => .done (tr, o.2 ++ [U]) := full_last past ε last Us

/-- **Knowledge soundness of the compiled proof after earlier rounds**, verifier as a program. `past` sends `idx` oracles and a part of
the statement; the final checks `fin` read them at `old`; off the bad sets of `past` the compiled proof is
knowledge sound for a relation that may mention them. With `past = send St₀ done` this gives the compiled proof with a
statement sent before the first challenge. -/
theorem noninteractive_stacked {B K L W M Ch Q St Wit Pa O : Type} [Field B] [Field K] [Field L]
    [Algebra B K] [Algebra B L] [Fintype W] [Fintype M] [Fintype Ch] [Fintype Q] {Dom : Finset B}
    {s N : ℕ} {Off : Set (Fin s → M → Dom → K)} {ε₁ εq : ℝ≥0} {z : Ch → Fin s → W → K[X]}
    {pts : Q → Set Dom} {ext : (W → M → Dom → B) → Finset Dom → Option Wit} {past : IOP Pa}
    {π : Pa → Ch → St → Proto O} {idx : Pa → ℕ} {old : Pa → O → List (ℕ × Pos)}
    {fin : Pa → O → (ℕ → Pos → Col) → Final (W × M) L} {Rel : Pa → List (Pos → Col) → St → Wit → Prop}
    (hold : ∀ a o, ∀ q ∈ old a o, q.1 < idx a)
    (loc : ∀ a o U U', (∀ q ∈ old a o, U q.1 q.2 = U' q.1 q.2) → fin a o U = fin a o U')
    (h : (past.full []).RBR fun p => p.2.length = idx p.1 ∧ (compile Off ε₁ z N (fun χ st =>
      (π p.1 χ st).bind fun o => .done (fin p.1 o (p.2.getD · default))) εq pts ext).Knowledge
        (Rel p.1 p.2))
    (off : Col → Fin s → M → K) (row : Col → W → M → B)
    (hOff : ∀ cols : Dom → Col, (fun a c x => off (cols x) a c) ∈ Off) (pos : Dom → Pos)
    {list : Q → List Dom} (hl : ∀ q, ∀ x ∈ pts q, x ∈ list q)
    (fmt : (stacked K M s N past ε₁ π εq Q).clear.Format Str (Lab × Ext)) (hε : 0 ≤ ε)
    (hg : Proto.Ground ε _ fmt) (root : Str → Lab) (path : Pos → List Bool)
    (tag : Inp → Query Col Lab Str) (adv : Alg Inp (Lab × Ext) (Argument _ Str Col Lab Pos)) :
    let game := adv.bind (verify root ⟨_, fmt, []⟩ tag path
      (fun tr => old tr.past tr.out ++ (list tr.q).map fun x => (idx tr.past, pos x))
      fun tr U => (tr.state z off row idx pos fin U).accepts (pts tr.q))
    game.prog.Bound n → Pr (fun H : Inp → Lab × Ext => ∃ roots tr, game.out H = some (roots, tr) ∧
      let Us := roots.map (descent (game.prog.run tag H []) path)
      let p := tr.state z off row idx pos fin (Us.getD · default)
      ¬ ∃ w ∈ ext p.U p.S, Rel tr.past Us.dropLast p.st w) ≤
      n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) :=
  stacked_knowledge hold loc h off row hOff pos hl fmt hε hg root path tag adv

/-- The hypothesis `h` of `noninteractive_stacked` when the past is a statement `a` sent with the root
(`idx = 0`, `old = []`, `fin a o U = o`). -/
theorem stacked_early_statement {B K L W M Ch Q St Wit Pa : Type} [Field B] [Field K] [Field L]
    [Algebra B K] [Algebra B L] [Fintype W] [Fintype M] [Fintype Ch] [Fintype Q] {Dom : Finset B}
    {s N : ℕ} {Off : Set (Fin s → M → Dom → K)} {ε₁ εq : ℝ≥0} {z : Ch → Fin s → W → K[X]}
    {pts : Q → Set Dom} {ext : (W → M → Dom → B) → Finset Dom → Option Wit}
    {π : Pa → Ch → St → Proto (Final (W × M) L)} {Rel : Pa → St → Wit → Prop}
    (h : ∀ a, (compile Off ε₁ z N (π a) εq pts ext).Knowledge (Rel a)) :
    ((IOP.send Pa .done).full ([] : List (Pos → Col))).RBR fun p => p.2.length = 0 ∧
      (compile Off ε₁ z N (fun χ st => (π p.1 χ st).bind fun o => .done o) εq pts ext).Knowledge
        (Rel p.1) := fun a => ⟨rfl, by simpa only [Proto.bind_done] using h a⟩
end Trees

/-! ## Candidate columns and several provers through the compiler; block layouts -/
section
variable {B K L W M Ch Q O St Wit : Type} [Field B] [Field K] [Field L] [Algebra B K] [Algebra B L]
  [Fintype W] [Fintype M] [Fintype Ch] [Fintype Q] {Dom : Finset B} {s N k r As Θ : ℕ} {ε₁ εq : ℝ≥0}
  {z : Ch → Fin s → W → K[X]} {pts : Q → Set Dom}

/-- *Candidate columns*: errors `ε₁` with `cnt j` for `C(n, j)`, those of `π`, `q(Θ)`. -/
theorem variant_candidates_knowledge [Nonempty W] [Nonempty M] {Γ Col : Type} [Fintype Γ] {e κ n' : ℕ}
    {Xb : Fin e → K[X]} {cls : Fin e → Γ} (off : Col → Fin s → M → K) (row : Col → W → M → B)
    (hk : 1 ≤ k) (he : 1 ≤ e) (hκ : 1 ≤ κ) (hX : IsBasis Xb) (hz : ∀ χ a i, (z χ a i).degree < e)
    {p : ℕ → ℝ} (hp : ∀ ν, ν = r + 1 ∨ (e ≤ ν ∧ ν ≤ r) → SpreadBound B z Xb cls κ ν (p ν))
    (hr : r ≤ 2 * e - 2) (hA : k + e + r ≤ As) (short : e ≤ r → off = 0 ∧ IsCoprimeSplitting Xb cls ∧
      (Fintype.card M + 1 ≤ κ ∨ 2 ≤ κ ∧ ∀ j j', cls j = cls j'))
    (hb : IsCoprimeSplitting Xb cls ∨ k + 3 * r ≤ As) {cnt : ℕ → ℝ}
    (hcnt : ∀ j, (n' / #Dom) ^ j * (#Dom).choose j ≤ cnt j ∨ n'.choose j ≤ cnt j)
    (h₁ : eps1c cnt As k e r p ≤ ε₁) {π : Ch → St → Proto (Final (W × M) L)}
    {Rd : (W × M → RatFunc B) → Option Wit} {Rel : St → Wit → Prop}
    (hπ : ∀ χ st, SoundForFractions k r Θ Rd (Rel st) (π χ st))
    (hq : LastRound pts (max (As - 1) Θ) εq) {pick : Finset Col → Col}
    (hpick : ∀ T, T.Nonempty → pick T ∈ T) (A : Solver k r Dom W M) :
    (compileCand off row n' ε₁ z (k + e - 1) π εq pts pick fun U S => Rd (A.fracs U S)).Knowledge Rel :=
  cand_knowledge off row hk he hκ hX hz hp hr hA short hb hcnt h₁ hπ hq hpick A

/-- An honest column among the candidates passes. -/
theorem variant_candidates_complete {Col : Type} {off : Col → Fin s → M → K} {row : Col → W → M → B}
    {n' e : ℕ} {π : Ch → St → Proto (Final (W × M) L)} {pick : Finset Col → Col}
    {ext : (W → M → Dom → B) → Finset Dom → Option Wit} (hz : ∀ χ a i, (z χ a i).natDegree ≤ e)
    (hN : k + e ≤ N) {cand : Dom → Finset Col} (hc : ∑ x, #(cand x) ≤ n') {τ : Dom → Col}
    (hτ : ∀ x, τ x ∈ cand x) (f₀ : Fin s → M → K[X]) (h₀ : ∀ a c, (f₀ a c).degree < N)
    (f : W × M → B[X]) (hf : ∀ i, (f i).degree < k) (e₀ : ∀ x a c, off (τ x) a c = ev (f₀ a c) x)
    (e₁ : ∀ x i c, row (τ x) i c = ev (f (i, c)) x) (st : St) (hπ : ∀ χ, (π χ st).Complete fun o =>
      o.ok ∧ ∀ E ∈ o.eqs, ∀ x : Dom, atPoint E x (fun i => ev (f i) x) = 0) :
    (compileCand off row n' ε₁ z N π εq pts pick ext).Complete fun o => o.st = st ∧ o.accept :=
  cand_complete hz hN hc hτ f₀ h₀ f hf e₀ e₁ st hπ

/-- *Several provers*, one `E` each, dropouts at any time: every round pays `m`, and every prover
that is accepted at the end has a witness. -/
theorem variant_provers_dropouts {π : Ch → St → Proto O} {fin : M → O → Final (W × Unit) L}
    {Rd : M → (W × Unit → RatFunc B) → Option Wit} {Rel : M → St → Wit → Prop}
    (A : Solver k r Dom W Unit)
    (h₁ : FirstRound (M := Unit) (Dom := Dom) Set.univ z N As (CommonDenom k r) ε₁) (hπ : ∀ j χ st,
      SoundForFractions k r Θ (Rd j) (Rel j st) ((π χ st).bind fun o => .done (fin j o)))
    (hq : LastRound pts (max (As - 1) Θ) εq) :
    ((compileEach ε₁ z N π fin εq pts fun j U S => Rd j (A.fracs U S)).scale (Fintype.card M)).RBR
      fun out => ∀ j, (out j).accept → ∃ w ∈ (out j).extracted, Rel j (out j).st w :=
  each_dropout A h₁ hπ hq

/-- The same from ANY knowledge bound for one prover. If the set `J`
is named with `g` and all of it must pass, only the first round pays `m`. -/
theorem variant_provers_any {π : Ch → St → Proto O} {fin : M → O → Final (W × Unit) L}
    {ext : M → (W → Unit → Dom → B) → Finset Dom → Option Wit} {Rel : M → St → Wit → Prop}
    (h : ∀ j, (compile Set.univ ε₁ z N (fun χ st => (π χ st).bind fun o => .done (fin j o)) εq pts
      (ext j)).Knowledge (Rel j)) (J : St → Finset M) :
    ((compileEach (Fintype.card M * ε₁) z N π fin εq pts ext).RBR fun out => ∀ j, j ∈ J (out j).st →
      (∀ j' ∈ J (out j).st, (out j').accept) → ∃ w ∈ (out j).extracted, Rel j (out j).st w) ∧
    ((compileEach ε₁ z N π fin εq pts ext).scale (Fintype.card M)).RBR
      fun out => ∀ j, (out j).accept → ∃ w ∈ (out j).extracted, Rel j (out j).st w :=
  each_any h J

/-- One `h` a prover: the hypothesis of `variant_provers_any` from a bound for the direct test. -/
theorem variant_provers_direct {π : Ch → St → Proto O} {y : O → W × Unit → L} {Adm : O → Set L[X]}
    {ext : (W → Unit → Dom → B) → Finset Dom → Option Wit} {Rel : St → Wit → Prop} (j : M)
    (h : (compile Set.univ ε₁ z N (fun χ st => direct (π χ st) y Adm k) εq pts ext).Knowledge Rel) :
    (compile Set.univ ε₁ z N (fun χ st => ((π χ st).bind fun o => .send (M → degreeLT L k) fun h =>
      .done (o, h)).bind fun o => .done ⟨(o.2 j).1 ∈ Adm o.1, {linEq (o.2 j) fun i => C (y o.1 i)}⟩)
      εq pts ext).Knowledge Rel :=
  direct_joint j h

/-- *Several provers*, one `D` each and equations over all of them: `m ε`, and `|J| r` for `r`. -/
theorem variant_provers_product {ε : ℝ≥0} {π : ∀ J : Finset M, St → Proto (Final (W × J) L)}
    {Rd : ∀ J : Finset M, (W × J → RatFunc B) → Option Wit} {Rel : St → Wit → Prop}
    (A : ∀ J : Finset M, Solver k (#J * r) Dom W J)
    (h₁ : FirstRound (M := Unit) (Dom := Dom) Set.univ z N As (CommonDenom k r) ε)
    (hπ : ∀ J st, SoundForFractions k (#J * r) Θ (Rd J) (Rel st) (π J st))
    (hq : LastRound pts (max (As - 1) Θ) εq) :
    (compileSubset (Fintype.card M * ε) z N π εq pts fun J U S => Rd J ((A J).fracs U S)).Knowledge Rel :=
  product_knowledge A h₁ hπ hq

variable {Γ Blk : Type} [Fintype Blk] {e κ ν : ℕ} {Y : Finset K} {Xb : Fin e → K[X]} {cls : Fin e → Γ}
  {p : ℝ}

/-- A bound on `𝗉(ν)` for seeds: any blocks, `κ` and `ν`, given an assignment for each quota. -/
theorem row_cover {I : Blk → Type} [∀ l, Fintype (I l)] (hY : Y.Nonempty) (γ : ∀ l, Gen K (I l))
    (pos : ∀ l, I l → (Fin s × Fin e) × W) {η : Blk → ℕ → ℝ} (h0 : ∀ l d, 0 ≤ η l d)
    (hη : ∀ l d, (γ l).Eta Y d (η l d)) (hp : 0 ≤ p)
    (h : ∀ g : Fin ν → Γ, (∀ c, #{ι | g ι = c} ≤ κ * #{j | cls j = c}) → ∃ asg : Fin s × Fin ν → Blk,
      (∀ q, Covers (pos (asg q)) cls q.1 (g q.2)) ∧ ∏ l, η l (Nat.card {q // asg q = l}) ≤ p) :
    SpreadBound B (fun χ : ∀ l, (γ l).Coins Y => mult Xb (∑ l, place (pos l) ((γ l).vec (χ l))))
      Xb cls κ ν p := bound_cover hY γ pos h0 hη hp h

/-- Blocks that partition the indices and respect the groups, for any `κ` and `ν`. -/
theorem row_blocks_any (hY : Y.Nonempty) (blk : Fin s × Fin e → Blk)
    (hb : ∀ a j j', cls j = cls j' → blk (a, j) = blk (a, j')) (γ : ∀ l, Gen K (Block blk l × W))
    {η : Blk → ℕ → ℝ} (h0 : ∀ l d, 0 ≤ η l d) (hη : ∀ l d, (γ l).Eta Y d (η l d)) (hp : 0 ≤ p)
    (h : ∀ d : Blk → ℕ, ∑ l, d l = s * ν → (∀ l, d l ≤ κ * Nat.card (Block blk l)) →
      ∏ l, η l (d l) ≤ p) :
    SpreadBound B (fun χ : ∀ l, (γ l).Coins Y => mult Xb (coeffs γ χ)) Xb cls κ ν p :=
  bound_blocks_any hY blk hb γ h0 hη hp h

/-- One block for each line and all repetitions (with `delta_field`: one seed, `s` small responses). -/
theorem row_projected (hY : Y.Nonempty) (γ : Fin e → Gen K (Fin s × W)) {η : ℝ} (h0 : 0 ≤ η)
    (hη : ∀ j, (γ j).Eta Y s η) : SpreadBound B (fun χ : ∀ j, (γ j).Coins Y =>
      mult Xb fun q i => (γ q.2).vec (χ q.2) (q.1, i)) Xb id 1 ν (η ^ ν) :=
  bound_projected hY γ h0 hη

/-- One field block from two elements; `w / Q^ρ` if `s = 1` and `[F : K] = ν = ρ`. -/
theorem row_field_powers [Fintype K] {F : Type} [Field F] [Fintype F] [Algebra K F] {w : ℕ}
    {pr : F →ₗ[K] Fin s × Fin e → K} (hpr : Function.Surjective pr) :
    SpreadBound B (fun χ : F × F => mult Xb fun q (i : Fin w) => pr (χ.1 * χ.2 ^ (i : ℕ)) q) Xb cls κ ν
      ((1 / Fintype.card K) ^ (s * ν) + (w - 1 : ℕ) / Fintype.card F) :=
  bound_field_powers hpr
end

/-! ## Tightness of the test (examples with `B = K`, `Q = |K|`) -/
section Tightness
variable {K W : Type} [Field K] [Fintype K] [Fintype W] {Dom : Finset K} {S : Finset Dom} {k r : ℕ}

/-- *`ε₁` is tight at `A₀`*: for some offset, the common denominator fails with probability `≥ ε₁/(ε₁ + exp(n²/4Q))`. -/
theorem tight_eps (Xb : Fin (r + 1) → K[X]) :
    let ε := (1 / Fintype.card K : ℝ) ^ (r + 1) * (#Dom).choose (k + 2 * r + 1)
    ∃ U₀ : Dom → K, ε / (ε + Real.exp (#Dom ^ 2 / (4 * Fintype.card K))) ≤
      Pr fun c : Fin (r + 1) → K => ∃ S : Finset Dom, k + 2 * r + 1 ≤ #S ∧ Consistent (k + r) U₀
        (fun (_ : Unit) x => (x : K) ^ (k + r)) (fun _ => ∑ j, C (c j) * Xb j) S ∧
        ¬ ∃ D P, Frac k r S (fun (_ : Unit) x => (x : K) ^ (k + r)) D P := eps_tight Xb

/-- *Denominators occur*: `1/D₀` passes everywhere with probability `Q^(-deg D₀)`, and `D₀` is needed. -/
theorem tight_poles {Xb : Fin (r + 1) → K[X]} (hX : IsBasis Xb) (hk : 1 ≤ k) {D₀ : K[X]}
    (h0 : ∀ x : Dom, ev D₀ x ≠ 0) (hd : D₀.natDegree ≤ r + 1) (hn : k + r + D₀.natDegree ≤ #Dom) :
    let U := fun (_ : Unit) (x : Dom) => 1 / ev D₀ x
    Pr (fun c : Fin (r + 1) → K => Consistent (k + r) 0 U (fun _ => ∑ j, C (c j) * Xb j) univ) =
      (1 / Fintype.card K) ^ D₀.natDegree ∧ ∀ D P, Frac k r univ U D P → D₀ ∣ D :=
  poles_occur hX hk h0 hd hn

/-- A pole of order `d` at infinity, powers on monomials: with the roots `Rt` of `∑ π_i α^i` and
`δ = |Rt|/Q`, it passes with probability at least `(δ + (1 - δ)/Q)^d`. -/
theorem tight_infinity {d w : ℕ} (hk : 1 ≤ k) (hd : d ≤ r + 1) (hn : k + r + d ≤ #Dom) (π : Fin w → K)
    {Rt : Finset K} (hR : ∀ α ∈ Rt, ∑ i, π i * α ^ (i : ℕ) = 0) :
    let U := fun i (x : Dom) => π i * (x : K) ^ (k - 1 + d)
    let δ : ℝ := #Rt / Fintype.card K
    (∀ i D P, π i ≠ 0 → Frac k r univ U D P → D.natDegree + d ≤ r) ∧
    (δ + (1 - δ) / Fintype.card K) ^ d ≤ Pr fun χ : Fin (r + 1) → K × K => Consistent (k + r) 0 U
      (fun i => ∑ j, C ((χ j).1 * (χ j).2 ^ (i : ℕ)) * X ^ (j : ℕ)) univ :=
  ⟨fun _ _ _ hi => infinity_deg hk hi hn, pole_at_infinity hk hd π hR⟩

/-- *Thresholds*: on `A₀ - 1` points the common denominator fails for a uniform challenge with probability `≥ Q^(-r)`. -/
theorem tight_two (Xb : Fin (r + 1) → K[X]) (hk : 1 ≤ k) (hr : 1 ≤ r) (h0 : (0 : K) ∉ Dom)
    (hS : #S = k + 2 * r) : let U := ![fun x : Dom => 1 / (x : K) ^ r, fun x => x ^ (k + r - 1)]
    (¬ ∃ D P, Frac k r S U D P) ∧ (1 / Fintype.card K) ^ r ≤ Pr fun c : Fin 2 → Fin (r + 1) → K =>
      Consistent (k + r) 0 U (fun i => ∑ j, C (c i j) * Xb j) S := threshold_two Xb hk hr h0 hS

/-- *Thresholds*: on `k + 3r - 1` points `EachDenom` holds, the common denominator fails, and powers on monomials pass with
probability `≥ Q^(-r)`. -/
theorem tight_three (Ω : Type) [Field Ω] [Algebra K Ω] (hk : 1 ≤ k) (hr : 1 ≤ r) (h0 : (0 : K) ∉ Dom)
    (hS : #S + 1 = k + 3 * r) : ∃ U : Fin 2 → Dom → K,
    EachDenom Ω k r (fun i (_ : Unit) => U i) S ∧ (¬ ∃ D P, Frac k r S U D P) ∧
    (1 / Fintype.card K) ^ r ≤ Pr fun χ : Fin (r + 1) → K × K => Consistent (k + r) 0 U
      (fun i => ∑ j, C ((χ j).1 * (χ j).2 ^ (i : ℕ)) * X ^ (j : ℕ)) S := threshold_three Ω hk hr h0 hS

/-- *Seeds*: without the scaling, half the exponent is lost (`ρ = 2d`). -/
theorem tight_unscaled {d : ℕ} {θ : K} (hθ : θ ≠ 0) (hθ' : θ ≠ 1) (hk : 1 ≤ k) (hr : r + 1 = d + d)
    (h0 : ∀ (i : Fin 2) (x : Dom), 1 + θ ^ ((i : ℕ) + 1) * x ^ d ≠ 0) (hn : k + r + d ≤ #Dom) :
    let U := fun (i : Fin 2) (x : Dom) => 1 / (1 + θ ^ ((i : ℕ) + 1) * x ^ d)
    (¬ ∃ D P, Frac k r univ U D P) ∧ (1 / Fintype.card K) ^ d ≤ Pr fun α : Fin (d + d) → K =>
      Consistent (k + r) 0 U (fun i => ∑ j, C (α j ^ ((i : ℕ) + 1)) * X ^ (j : ℕ)) univ :=
  unscaled_half hθ hθ' hk hr h0 hn

/-- *Seeds*: in characteristic 2 one condition buys the poles of the rows `U_(2^j)`, `j < l`. -/
theorem tight_frobenius [CharP K 2] {l : ℕ} {θ : K}
    (ht : Function.Injective fun j : Fin l => θ ^ 2 ^ (j : ℕ))
    (h0 : ∀ j : Fin l, θ ^ 2 ^ (j : ℕ) ∉ Dom) (hk : 1 ≤ k) (hn : k + r + 1 ≤ #Dom) :
    let U := fun (j : Fin l) (x : Dom) => 1 / (x - θ ^ 2 ^ (j : ℕ))
    (r < l → ¬ ∃ D P, Frac k r univ U D P) ∧ 1 / Fintype.card K ≤ Pr fun α : Fin (r + 1) → K =>
      Consistent (k + r) 0 U (fun j => ∑ t, C (α t ^ 2 ^ (j : ℕ)) * X ^ (t : ℕ)) univ :=
  frobenius ht h0 hk hn

/-- *Seeds*: shifts of one polynomial keep one factor. -/
theorem tight_shifts {t : W → K} (ht : t.Injective) {θ : K} (h0 : ∀ i, θ - t i ∉ Dom) (hk : 1 ≤ k)
    (hw : r < Fintype.card W) (hn : k + r + 1 ≤ #Dom) :
    let U := fun i (x : Dom) => 1 / (x - (θ - t i))
    (¬ ∃ D P, Frac k r univ U D P) ∧ 1 / Fintype.card K ≤ Pr fun c : Fin (r + 1) → K =>
      Consistent (k + r) 0 U (fun i => (∑ j, C (c j) * X ^ (j : ℕ)).comp (X + C (t i))) univ :=
  shifts ht h0 hk hw hn

/-- Short multipliers need zero offsets: `k = 1`, `e = r = 3`, `A = 7`, `U₀ = X^8`, `U₁ = X^4`. -/
theorem tight_offsets {Q : ℕ} [CharP K Q] (hK : Fintype.card K = Q) (hQ : 4 ^ 10 < Q) :
    ∃ Dom : Finset K, epsLong #Dom 7 1 3 3 (fun ν => (1 / Q) ^ ν) <
      Pr fun c : Fin 3 → K => ∃ S : Finset Dom, 7 ≤ #S ∧ Consistent 3 (fun x => (x : K) ^ 8)
        (fun (_ : Unit) x => (x : K) ^ 4) (fun _ => ∑ j, C (c j) * X ^ (j : ℕ)) S ∧
        ¬ ∃ D P, Frac 1 3 S (fun (_ : Unit) x => (x : K) ^ 4) D P := offsets_needed hK hQ
end Tightness

/-- The running example, `n = 230685`, `k = 414`, `w = 211`, `Q = 2^64`: powers on monomials, on a
Lagrange basis, one field block, uniform, a field block of degree `r + 2`, two seeds a node. -/
theorem running_example : let Q : ℝ := 2 ^ 64; let η : ℝ := 210 / Q + (1 - 210 / Q) / Q
    epsLong 230685 729 414 106 105 (fun ν => (211 / Q) ^ ν) ≤ 1 / 2 ^ 141 ∧
    epsLong 230685 645 414 116 115 (fun ν => (211 / Q) ^ ν) ≤ 1 / 2 ^ 133 ∧
    epsLong 230685 607 414 97 96 (fun ν => 211 / Q ^ ν) ≤ 1 / 2 ^ 129 ∧
    epsLong 230685 607 414 97 96 (fun ν => 1 / Q ^ ν) ≤ 1 / 2 ^ 137 ∧
    epsLong 230685 569 414 63 91 (fun ν => 1 / Q ^ ν + 210 / Q ^ 93) ≤ 1 / 2 ^ 129 ∧
    epsLong 230685 592 414 71 107 (fun ν => η ^ ν) ≤ 1 / 2 ^ 134 := running

/-! ## Closed instances -/
section Closed
variable {B₀ B K F L I W M Ch Q O St Wit : Type} [Field B₀] [Field B] [Field K] [Field F] [Field L]
  [Fintype I] [Fintype W] [Fintype M] [Fintype Ch] [Fintype Q] {s t μ N k r As Θ H w : ℕ}
section
variable [Algebra B K] {Dom : Finset B}

/-- *Merged checks*, reading everything: `merged` and `later` see `U₀, U, z, g`, the statement and the
record of the inner protocol, which may itself read `z` and `g`. -/
theorem variant_merged_all [Algebra B L] {Γ : Type} [Fintype Γ] {Off : Set (Fin s → M → Dom → K)}
    {ε₁ εq ε' : ℝ≥0} {z : Ch → Fin s → W → K[X]} {π : Ch → (Fin s → M → K[X]) → St → Proto O}
    {fin : O → Final (W × M) L} {Rd : (W × M → RatFunc B) → Option Wit} {Rel : St → Wit → Prop}
    {pts : Q → Set Dom} (A : Solver k r Dom W M) (h₁ : FirstRound Off z N As (CommonDenom k r) ε₁)
    (hπ : ∀ χ g st, SoundForFractions k r Θ Rd (Rel st) ((π χ g st).bind fun o => .done (fin o)))
    (hq : LastRound pts (max (As - 1) Θ) εq) {merged : Run K W M Ch St O Dom s → Q → Γ → Prop}
    (hm : ∀ p q, ¬ (p.state z fin).accepts (pts q) → Pr (merged p q) ≤ ε')
    {later : Run K W M Ch St O Dom s → Q × Γ → Proto Prop}
    (hl : ∀ p c, ¬ merged p c.1 c.2 → (later p c).RBR Not) :
    ((commitAll Off ε₁ N π).bind fun p => .coin (εq + ε') (Q × Γ) fun c => (later p c).bind fun acc =>
      .done ⟨p.st, acc, Rd (A.fracs p.U (p.state z fin).S)⟩).Knowledge Rel :=
  merged_all A h₁ hπ hq hm hl

/-- **The implemented form**: powers in any basis, `A ≥ k + 3r`, dual form, strata. The only
hypothesis on `π` is soundness for fixed arrays. -/
theorem implemented_form [Fintype K] [Algebra B₀ B] [Algebra B₀ F] [FiniteDimensional B₀ B]
    [FiniteDimensional B₀ F] (σ : Split B₀ B I μ) (hH : 0 < H) (hw : 1 ≤ w) {Xb : Fin (r + 1) → K[X]}
    (hX : IsBasis Xb) (hA : max (μ * H + 3 * r) (μ * H + 1) ≤ As) {τ : B →ₗ[B₀] B₀} {bs : I → B[X]}
    (hb : σ.IsDual τ bs) {Z : Finset F} (hZ : ∀ ζ ∈ Z, IsGenerator B₀ ζ) {str : Fin t → Finset Dom}
    (hd : Pairwise fun q q' => Disjoint (str q) (str q')) (A : Solver (μ * H) r Dom (Fin w) M)
    (pr : Projection B₀ H) {π : St → Proto O} {y : O → (Fin w × M) × I → F} {Adm : O → Set F[X]}
    {Rel : St → Table B₀ ((Fin w × M) × I) H → Prop} (s1 : ∀ st, S1 (Rel st) (π st) y Adm) :
    let k := μ * H
    let k₂ := k + finrank B₀ F * μ - 1
    let Th : ℕ := max As (k₂ + r) - 1
    (compile Set.univ ((w / Fintype.card K) ^ (s * (r + 1)) * (#Dom).choose (k + 2 * r + 1) /
        (As - (r + 1)).choose (k + r))
      (fun (χ : Fin s × Fin (r + 1) → K × K) a (i : Fin w) =>
        ∑ j, C ((χ (a, j)).1 * (χ (a, j)).2 ^ (i : ℕ)) * Xb j) (k + r)
      (fun _ st => second (π st) Adm H ((H + finrank B₀ B * r - 1 : ℕ) / #Z) Z k₂
        (fun _ ζ p => aeval ζ (σ.lam τ p)) fun o => σ.multiplier bs (y o))
      ((Th / t) ^ t / ∏ q, (#(str q) : ℝ≥0)) (stratified str) fun U S =>
        some fun j : (Fin w × M) × I => pr.pr (σ.cmpRat (A.fracs U S j.1) j.2)).Knowledge Rel :=
  implemented σ hH hw hX hA hb hZ hd A pr s1

/-- **The worked example with its numbers**: errors `2^-141`, `127/|F°|` and `2^-108`. -/
theorem example_numbers [Fintype K] [Algebra B F] (hK : Fintype.card K = 2 ^ 64)
    (hF : finrank B F = 4) (hn : #Dom = 230685) (σ : Split B B I 18) {Xb : Fin 106 → K[X]}
    (hX : IsBasis Xb) {Z : Finset F} (hZ : ∀ ζ ∈ Z, IsGenerator B ζ)
    (A : Solver 414 105 Dom (Fin 211) Unit) (pr : Projection B 23) :
    (compile Set.univ (1 / 2 ^ 141) (fun (χ : Fin 1 × Fin 106 → K × K) a (i : Fin 211) =>
        ∑ j, C ((χ (a, j)).1 * (χ (a, j)).2 ^ (i : ℕ)) * Xb j) 519
      (fun _ (st : F × F) => second (.done st) (fun st => {h | h.eval (aeval st.1 σ.sg) = st.2}) 23
        (127 / #Z) Z 468 (fun st ζ p => ∑ u, aeval st.1 (σ.b u : B[X]) * aeval ζ (σ.cmp p u))
        fun st ζ i => aeval σ.sg (rep B ζ (st.1 ^ (414 * i.1 : ℕ))))
      (1 / 2 ^ 108) (fun x : Fin 13 → Dom => Set.range x) fun U S => some fun j : (Fin 211 × Unit) × I =>
        pr.pr (σ.cmpRat (A.fracs U S j.1) j.2)).Knowledge
      fun st f => ∑ i, st.1 ^ (414 * i.1 : ℕ) * aeval st.1 (σ.asm fun u => f (i, u)) = st.2 :=
  example_closed hK hF hn σ hX hZ A pr

/-- **The worked example, non-interactive**, in the concrete format `exampleFormat` with 256-bit labels: no
grinding for the seeds, at least 7 bits for `ζ` and 20 for the points. The array that is read off the query list
has the claimed value, except with this probability. -/
theorem example_noninteractive [Fintype K] [Algebra B F] {Lab : Type} [Fintype Lab]
    (hK : Fintype.card K = 2 ^ 64) (hF : finrank B F = 4) (hn : #Dom = 230685)
    (hL : Fintype.card Lab = 2 ^ 256) (σ : Split B B I 18) {Xb : Fin 106 → K[X]} (hX : IsBasis Xb)
    {Z : Finset F} (hZ : ∀ ζ ∈ Z, IsGenerator B ζ) (A : Solver 414 105 Dom (Fin 211) Unit)
    (pr : Projection B 23) (path : Dom → List Bool) {Inp : Type} [Fintype Inp]
    (tag : Inp → Query (ExampleColumn B K) Lab (ExampleString B K F))
    {n : ℕ} {adv : Prog Inp (Lab × ExampleBits)} (hq : adv.Bound n) :
    letI : Inhabited (ExampleColumn B K) := ⟨0⟩
    Pr (fun H : Inp → Lab × ExampleBits =>
      let log := adv.run tag H []
      ∃ root tr, ExampleAccepts σ Z Xb path log root tr ∧
        let p := tr.state (exampleSeeds Xb) Prod.fst Prod.snd (descent log path root)
        ¬ ExampleValue σ tr.st fun j => pr.pr (σ.cmpRat (A.fracs p.U p.S j.1) j.2)) ≤
      n / 2 ^ 128 + 3 * n ^ 2 / 2 ^ 257 :=
  example_argument_sound hK hF hn hL σ hX hZ A pr path tag hq

/-- A uniform answer decodes with probability `|Ch| / 2^b`. -/
theorem example_decoding {b : ℕ} {Ch : Type} [Fintype Ch] (h : Fintype.card Ch ≤ 2 ^ b) :
    Pr (fun x => (decodeBits b Ch x).isSome) = Fintype.card Ch / 2 ^ b := decodeBits_success h
end

/-- Sumchecks have bad sets for each fixed summand `P` of degree at most `d` in every variable. -/
theorem sumcheck_sound [Fintype F] {d n : ℕ} {P : (Fin n → F) → F} {c : F}
    (hP : ∀ i x, ∃ q : F[X], q.natDegree ≤ d ∧ ∀ a, P (Function.update x i a) = q.eval a)
    (h : ∑ b : Fin n → Bool, P (fun i => bif b i then 1 else 0) ≠ c) :
    (sumcheck d n).RBR fun o => ¬ o.2 c (P o.1) := sumcheck_rbr hP h

/-- `coef` gives the unique coefficients. -/
theorem coef_correct {m : ℕ} {p : F[X]} (hp : p.degree < (2 ^ m : ℕ)) (c : (Fin m → Bool) → F) :
    coef m p = c ↔ p = ∑ a, C (c a) * ∏ j, bif a j then tower F j else 1 := coef_iff hp c

/-- The dual basis of `(X_u)` is `b*_v = ∏_(j ∉ v) (1 + σ_j)`, and in characteristic 2
`∑_v eq(θ, v) b*_v = ∏_j (1 + (1 + θ_j) σ_j)`. -/
theorem tower_basis {l : ℕ} {σ : Split K K (Fin l → Bool) (2 ^ l)} (hσ : σ.sg = tower K l)
    (hb : ∀ u, (σ.b u : K[X]) = ∏ j, bif u j then tower K j else 1) {R : Type} [CommRing R]
    [CharP R 2] (θ a : Fin l → R) :
    (σ.IsDual LinearMap.id fun v => ∏ j, bif v j then 1 else 1 + tower K j) ∧
    ∑ v : Fin l → Bool, (∏ j, bif v j then θ j else 1 + θ j) * ∏ j, (bif v j then 1 else 1 + a j) =
      ∏ j, (1 + (1 + θ j) * a j) := ⟨tower_dual hσ hb, tower_weights θ a⟩

variable {Pos : Type} [Algebra K F] [Algebra (ZMod 2) K] [Fintype K] [Fintype F] [CharP F 2]
  [Fintype Pos] {Dom : Finset K} (Λ : Level K F Pos Dom) (h3 : finrank K F = 3)
include h3

/-- The honest prover passes the level unless some `θ_j = 1`. -/
theorem familyLast_complete {Off : Set (Dom → K)} (h0 : 0 ∈ Off) (ε₁ εζ εq : ℝ≥0) {π : Proto O}
    {cl : O → Claim F Λ.w Λ.l} (f : Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H)
    (hπ : π.Complete fun o => (cl o).err (fold (cl o).weight fun j => (f j : K[X])) = 0) :
    (Λ.proto Off ε₁ εζ εq π).Complete fun p =>
      p.Short ∧ ((∀ j, (cl p.o).θ j ≠ 1) → p.clear (cl p.o) ∧ p.merged (cl p.o)) :=
  Λ.complete h3 h0 ε₁ εζ εq f hπ

/-- Levels of every shape exist. -/
theorem familyLast_exists (hK : Fintype.card K = 2 ^ 64) (w l H r t m : ℕ) (h : t * m ≤ 2 ^ 64) :
    ∃ (Dom : Finset K) (Λ : Level K F (Fin (r + 1) × Bool × Fin 64) Dom),
      (Λ.b, Λ.w, Λ.l, Λ.H, Λ.r, Λ.t) = (64, w, l, H, r, t) ∧ #Dom = t * m ∧ ∀ q, #(Λ.str q) = m :=
  Level.exists hK h3 w l H r t m h

section
variable {past : Proto St} {π : St → Proto O} {cl : St → O → Claim F Λ.w Λ.l}
  {ext : St → Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H → Option Wit} {Rel : St → Wit → Prop}
  (hc : (Λ.inClear past π cl ext).Knowledge Rel) {later : St → Λ.View O → Proto Prop}
  (hl : ∀ a p, p.Short → ¬ p.merged (cl a p.o) → (later a p).RBR Not) (Off : Set (Dom → K))
  (A : Solver (2 ^ Λ.l * Λ.H) Λ.r Dom (Fin Λ.w) Unit) (pr : Projection K Λ.H)
include hc hl

/-- **The last level of a folding scheme.** If the scheme that sends the array in clear is
knowledge sound (`hc`) and the later rounds prove the merged equation (`hl`), then so is the full scheme,
with the same errors in the earlier rounds and `ε₁, εζ, εq` in the three rounds of the level. -/
theorem familyLast (hw : 1 ≤ Λ.w) (hH : 0 < Λ.H) {ε₁ εζ εq : ℝ≥0} :
    let k := 2 ^ Λ.l * Λ.H
    let k₂ := k + (3 * 2 ^ Λ.l - 1)
    let Th : ℕ := max As (k₂ + Λ.r) - 1
    let Q : ℝ := Fintype.card K
    max (k + 3 * Λ.r) (k + 1) ≤ As →
    (Λ.w / 2 ^ Λ.b) ^ (Λ.r + 1) * bin #Dom As (k + Λ.r) (Λ.r + 1) ≤ ε₁ →
    (Λ.H + Λ.r - 1 : ℕ) / (Q ^ 3 - Q ^ 2) ≤ εζ →
    (Th / Λ.t) ^ Λ.t / ∏ q, (#(Λ.str q) : ℝ) + Λ.t / Q ^ 3 ≤ εq →
    (Λ.concreteLevel past π cl ext Off ε₁ εζ εq later A pr).Knowledge Rel :=
  fun hA h₁ hζ hq => Λ.knowledge h3 hw hH hA h₁ hζ hq hc hl Off A pr

/-- A certified row of this form is a theorem about the protocol: each error of the level, times the row's
grinding factor, is below the row's target. `level_rows` counts such rows. -/
theorem familyLast_row (hK : Fintype.card K = 2 ^ 64) {x : Shape} (hx : x.Holds) {m : ℕ}
    (h : x.IsLevel Λ.l Λ.H m Λ.t) (e : (Λ.b, Λ.w, Λ.r, #Dom) = (64, x.w, x.r, x.n))
    (hm : ∀ q, #(Λ.str q) = m) :
    ∃ ε₁ εζ εq : ℝ≥0, Below (ε₁ * x.first.mul.val) x.first.target ∧
      Below (εζ * x.second.mul.val) x.second.target ∧ Below (εq * x.last.mul.val) x.last.target ∧
      (Λ.concreteLevel past π cl ext Off ε₁ εζ εq later A pr).Knowledge Rel :=
  Λ.row hK h3 hc hl Off A pr hx h e hm
end

omit h3 in
/-- The final sumchecks meet `hl` and are complete, if `m` and `l + n` bits hold the rows and
the indices. -/
theorem familyLast_final {m n : ℕ} (p : Λ.View O) (c : Linear F Λ.w Λ.l n) (hm : Λ.w ≤ 2 ^ m)
    (hn : 2 ^ Λ.l * Λ.H + max Λ.r (3 * 2 ^ Λ.l - 1) ≤ 2 ^ (Λ.l + n)) (hH : 0 < Λ.H) (hp : p.Short) :
    (¬ p.merged c.claim → (p.final m c).RBR Not) ∧ (p.merged c.claim → (p.final m c).Complete id) :=
  ⟨Level.final_sound p c hm hn hH hp, Level.final_complete p c hm hn hH hp⟩

section
variable (hK : Fintype.card K = 2 ^ 64) {past : Proto St} {π : St → Proto O} {Rel : St → Wit → Prop}
  {ext : St → Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H → Option Wit} (Off : Set (Dom → K))
  (A : Solver (2 ^ Λ.l * Λ.H) Λ.r Dom (Fin Λ.w) Unit) (pr : Projection K Λ.H)
include hK

/-- **The parameter set with `A = 325`**, final sumchecks included: only the scheme in clear is assumed.
18 bits of grinding bring the error of the points below `2^-132`. -/
theorem familyLast_setSmall (e : (Λ.b, Λ.w, Λ.l, Λ.H, Λ.r, Λ.t) = (64, 24, 3, 25, 37, 17)) (hn : #Dom = 34816)
    (hm : ∀ q, #(Λ.str q) = 2048) {cl : St → O → Linear F Λ.w Λ.l 5}
    (hc : (Λ.inClear past π (fun a o => (cl a o).claim) ext).Knowledge Rel) :
    (Λ.concreteLevel past π (fun a o => (cl a o).claim) ext Off (1 / 2 ^ 134) (1 / 2 ^ 186) (1 / 2 ^ 114)
      (fun a p => p.final 5 (cl a p.o)) A pr).Knowledge Rel :=
  Λ.setSmall hK h3 hc (fun _ p => Level.final_of p _ e (by decide)) Off A pr e hn hm

/-- **The parameter set with `A = 781`**, with 14 bits of grinding. -/
theorem familyLast_setLarge (e : (Λ.b, Λ.w, Λ.l, Λ.H, Λ.r, Λ.t) = (64, 48, 4, 28, 92, 16)) (hn : #Dom = 131072)
    (hm : ∀ q, #(Λ.str q) = 8192) {cl : St → O → Linear F Λ.w Λ.l 6}
    (hc : (Λ.inClear past π (fun a o => (cl a o).claim) ext).Knowledge Rel) :
    (Λ.concreteLevel past π (fun a o => (cl a o).claim) ext Off (1 / 2 ^ 169) (1 / 2 ^ 185) (1 / 2 ^ 118)
      (fun a p => p.final 6 (cl a p.o)) A pr).Knowledge Rel :=
  Λ.setLarge hK h3 hc (fun _ p => Level.final_of p _ e (by decide)) Off A pr e hn hm
end

omit h3 in
/-- **The non-interactive argument.** `h` is the conclusion of the theorems above for a past with `idx`
oracles, which the claim reads at `seen`. The last oracle has columns `(off, row)` at `pos x`. `ε`
bounds each error times its grinding factor, and `q` the queries of adversary and verifier. -/
theorem familyLast_noninteractive {Pa Col At Lab Ext Str Inp : Type} [Fintype Lab] [Fintype Ext]
    [Fintype Inp] [Inhabited Col] {m n : ℕ} {past : IOP Pa} {idx : Pa → ℕ} (hidx : past.Count idx 0)
    {π : Pa → Proto O} {cl : Pa → (ℕ → At → Col) → O → Linear F Λ.w Λ.l n}
    {seen : Pa → O → List (ℕ × At)}
    (loc : ∀ a o U U', (∀ q ∈ seen a o, U q.1 q.2 = U' q.1 q.2) → cl a U o = cl a U' o)
    {ext : Pa × List (At → Col) → Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H → Option Wit}
    {Rel : Pa × List (At → Col) → Wit → Prop} {Off : Set (Dom → K)} {ε₁ εζ εq : ℝ≥0}
    {A : Solver (2 ^ Λ.l * Λ.H) Λ.r Dom (Fin Λ.w) Unit} {pr : Projection K Λ.H}
    (h : (Λ.concreteLevel (past.full []) (fun a => π a.1) (fun a o => (cl a.1 (a.2.getD · default) o).claim)
      ext Off ε₁ εζ εq (fun a p => p.final m (cl a.1 (a.2.getD · default) p.o)) A pr).Knowledge Rel)
    (off : Col → K) (row : Col → Fin Λ.w → K) (hOff : ∀ cols : Dom → Col, off ∘ cols ∈ Off)
    (pos : Dom → At) (fmt : (Λ.iop past π ε₁ εζ εq fun _ _ => sumcheck 2 (m + n)).clear.Format Str
      (Lab × Ext)) {ε : ℝ} (hε : 0 ≤ ε) (hg : Proto.Ground ε _ fmt) (root : Str → Lab)
    (path : At → List Bool) (tag : Inp → Query Col Lab Str) {q : ℕ}
    (adv : Alg Inp (Lab × Ext) (Argument _ Str Col Lab At)) :
    let view := fun (a : Pa) (p : Λ.View O) (U : ℕ → At → Col) => {p with
      U₀ := fun x => off (U (idx a) (pos x)), U := fun i x => row (U (idx a) (pos x)) i}
    let game := adv.bind (verify root ⟨_, fmt, []⟩ tag path
      (fun tr => seen tr.1 tr.2.1.o ++ List.ofFn fun j => (idx tr.1, pos (tr.2.1.x j))) fun tr U =>
        let c := cl tr.1 (fun j => if j < idx tr.1 then U j else default) tr.2.1.o
        tr.2.1.clear c.claim ∧ (view tr.1 tr.2.1 U).ends c tr.2.2)
    game.prog.Bound q → Pr (fun H : Inp → Lab × Ext => ∃ roots tr, game.out H = some (roots, tr) ∧
      let Us := roots.map (descent (game.prog.run tag H []) path)
      ¬ ∃ w ∈ ext (tr.1, Us.dropLast) ((view tr.1 tr.2.1 (Us.getD · default)).array A pr),
        Rel (tr.1, Us.dropLast) w) ≤ q * ε + 3 * q ^ 2 / (2 * Fintype.card Lab) :=
  Λ.argument hidx loc h off row hOff pos fmt hε hg root path tag adv
end Closed
end PolyMultLevels
