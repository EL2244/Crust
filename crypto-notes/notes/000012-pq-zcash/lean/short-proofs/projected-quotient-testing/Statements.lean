import ProjectedQuotients.SmallFacts
import ProjectedQuotients.ShortSampleInstances
import ProjectedQuotients.ThicknessStatement
import ProjectedQuotients.RankGrowth
import ProjectedQuotients.CheatingProver
import ProjectedQuotients.NonInteractiveMasks
import ProjectedQuotients.RejectedSampleCoins
import ProjectedQuotients.StaggeredBindingCompleteness
import ProjectedQuotients.CommitOnce
/-!
# Statements: Testing Reed-Solomon rows with projected quotients
The results on the test, the compiler and the rows, each with a short proof from the underlying lemmas. The staggered test is in `StaggeredStatements`.
-/

section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex IsGenerator)

section
variable {B K W : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W]

/-- **Main theorem** (the one-sample theorem at `s = 2`), written without modules; see `Finds`.
`M` need not be monic; `B[X]/M` is finite for every monic `M` (`quotient_finite`). -/
theorem main_theorem (Dom : Finset B) (U : Dom → W → B) {k r As c' : ℕ} {ε : ℝ} (hn : 2 * As ≤ #Dom)
    (hk : 2 ≤ k) (hc : 2 ≤ c') (hε : 0 < ε) (hr : 1 ≤ r) (hA : k + r < As) (he : r < finrank B K) :
    Pr (fun o : gens B K × (W → K) => ¬ ∀ v : K, ∃ φs, ∀ (M : B[X]) [Finite (AdjoinRoot M)],
      (∀ p, Irreducible p → p ∣ M → c' ≤ p.natDegree) → ∀ ψ' v',
      Pr (fun γ : K × AdjoinRoot M →ₗ[B] Fin 2 → B => ¬ Finds k U o.1.1 o.2 v ψ' v' As r c' φs γ) ≤
        bb #Dom (k - 1) As (r + 1) / Fintype.card B ^ (2 * r + 2) + 2 * ε + 1.3 / Fintype.card B ^ (2 * c')) ≤
      (k + 2 * r) / #(gens B K) * (7 * (r + 1) / ε * ((#Dom).choose k / As.choose k)) ^ 2 +
        2 * (r + 1) * bb #Dom (k - 1) As (r + 2) / (ε * Fintype.card B ^ finrank B K) :=
  main_thm U hn hA hk hc hr he hε

theorem quotient_finite {M : B[X]} (hM : M.Monic) : Finite (AdjoinRoot M) :=
  have := (AdjoinRoot.powerBasis hM.ne_zero).finite
  Module.finite_of_finite B
end

section
variable {B W : Type} [Field B] [Fintype W]
  {R : Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R] [Finite R]
  {R' : Type} [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R']

/-- With gap `c ≥ 2`, `x - X` is invertible, and `inv` is its inverse. -/
theorem gap_invertible {c : ℕ} (hc : 2 ≤ c) (h : Gap B R c) (a : B) (v : R) :
    (C a - X : B[X]) • inv (C a - X : B[X]) v = v ∧ inv (C a - X : B[X]) ((C a - X : B[X]) • v) = v :=
  ⟨smul_inv ((h.mono hc).lin' a) v, inv_smul ((h.mono hc).lin' a) v⟩

/-- The order is 0 for `v = 0`, at least `c` otherwise, and subadditive. -/
theorem order_facts {c : ℕ} (h : Gap B R c) (f f' : B[X]) (v v' : R) :
    ord B (0 : R) = 0 ∧ (v ≠ 0 → c ≤ ord B v) ∧ ord B (f • v + f' • v') ≤ ord B v + ord B v' :=
  ⟨ord_eq_zero.2 rfl, h.le_ord, ord_comb_le ..⟩

/-- On `ℛ ⊕ ℛ'` the defect is `(∂, ∂')` and the quotient word is the pair of quotient words. -/
theorem two_claims (h : Gap B R 2) (h' : Gap B R' 2) (ψ : W → R) (v : R) (ψ' : W → R') (v' : R') :
    Gap B (R × R') 2 ∧ (∀ φ, defect (fun i => (ψ i, ψ' i)) (v, v') φ = (defect (B := B) ψ v φ, defect ψ' v' φ)) ∧
      ∀ (a : B) u, quo (fun i => (ψ i, ψ' i)) (v, v') a u = (quo ψ v a u, quo ψ' v' a u) :=
  ⟨h.prod h', defect_pair, quo_pair h h' ψ v ψ' v'⟩

/-- For `K = B(ξ)`: the gap is `[K : B]`, the claim is `∑ ψ_i f_i(ξ) = v` and the word is
`(∑ ψ_i U_i(x) - v)/(x - ξ)`. -/
theorem field_claim {K : Type} [Field K] [Algebra B K] [Fintype K] (he : 2 ≤ finrank B K) {ξ : K}
    (h : IsGenerator B ξ) (ψ : W → K) (v : K) : Gap B (AEval B K ξ) (finrank B K) ∧
    (∀ f : W → B[X], ∑ i, f i • AEval.of B K ξ (ψ i) = AEval.of B K ξ (∑ i, aeval ξ (f i) * ψ i)) ∧
    ∀ (a : B) u, quo (fun i => AEval.of B K ξ (ψ i)) (AEval.of B K ξ v) a u =
      AEval.of B K ξ ((∑ i, u i • ψ i - v) / (algebraMap B K a - ξ)) :=
  ⟨gap_field h, sum_field ξ ψ, fun a u => by
    rw [quo_alg ((gap_field h).mono he), Ring.inverse_eq_inv', div_eq_mul_inv]⟩

/-- Completeness of the test: for honest rows (mask rows of degree below `d`) and true claims, every `γ` has
a response that agrees at all points. -/
theorem honest_passes {ι : Type} [Fintype ι] {d s : ℕ} (x : ι → B) (h : Gap B R 2) (O : Finset W) (ψ : W → R)
    {f : W → B[X]} (hf : ∀ i, (f i).degree < (d + 1 : ℕ)) (hO : ∀ i ∈ O, (f i).degree < d)
    (γ : R × (O → B) →ₗ[B] Fin s → B) :
    ∃ g, ∀ p, Agrees d x (fun p i => (f i).eval (x p)) O ψ (∑ i, f i • ψ i) γ g p := honest h hf hO γ
end

section
variable {B K W : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W]

/-- **One long sample.** The sample is `(ξ, y)`, uniform in `𝒜 × Ψ`, and `ψ = ψ y`. -/
theorem long_sample_names [Nonempty W] (Dom : Finset B) (U : Dom → W → B) {k s r r₀ As c' : ℕ} {ε' ε'' δ : ℝ}
    (hk : 2 ≤ k) (hA : k + r ≤ As) (hc' : 2 ≤ c') (h1 : 0 < ε') (h2 : 0 < ε'') (he : max r 1 < finrank B K)
    (𝒜 : Finset K) (h𝒜 : ∀ ξ ∈ 𝒜, IsGenerator B ξ) {Ψ : Type} [Fintype Ψ] (ψ : Ψ → W → K)
    (hδ : ∀ b : W → K, b ≠ 0 → Pr (fun y => ∑ i, b i * ψ y i = 0) ≤ δ) :
    Names (R := fun o : 𝒜 × Ψ => AEval B K o.1.1) (k - 1) Subtype.val U (fun o i => AEval.of B K _ (ψ o.2 i))
      s As r r₀ c' ∅ (epsLong (Fintype.card B) #Dom (k - 1) s As r ε' ε'' #𝒜 δ)
      (epsG (Fintype.card B) #Dom (k - 1) s As r r₀ c' ε' ε'') :=
  long_sample ∅ (by simp) (by omega) hc' he h𝒜 ((PolyMultLevels.Pr_nonneg _).trans (hδ 1 one_ne_zero)) hδ h1 h2

/-- The one-long-sample theorem with columns and masks (the case `ℓ = 1`, `c = e`, cap `ε'` of the general-sample theorem). -/
theorem long_sample_columns {ι : Type} [Fintype ι] (x : ι → B) (U : ι → W → B) (O : Finset W)
    {n d s r r₀ As c' : ℕ} {ε' ε'' δ : ℝ} (hn : Fintype.card ι ≤ n) (hA : d + 1 + r ≤ As) (hc' : 2 ≤ c')
    (h1 : 0 < ε') (h2 : 0 < ε'') (he : max r 1 < finrank B K) (𝒜 : Finset K) (h𝒜 : ∀ ξ ∈ 𝒜, IsGenerator B ξ)
    {Ψ : Type} [Fintype Ψ] (ψ : Ψ → W → K) (h0 : 0 ≤ δ)
    (hδ : ∀ b : W → K, b ≠ 0 → Pr (fun y => ∑ i, b i * ψ y i = 0) ≤ δ) :
    Names (R := fun o : 𝒜 × Ψ => AEval B K o.1.1) d x U (fun o i => AEval.of B K _ (ψ o.2 i))
      s As r r₀ c' O (epsLong (Fintype.card B) n d s As r ε' ε'' #𝒜 δ)
      (epsG (Fintype.card B) n d s As r r₀ c' ε' ε'') :=
  long_sample O hn hA hc' he h𝒜 h0 hδ h1 h2

/-- Uniform `ψ` has `δ = 1/|K|`; powers have `δ = (w-1)/|K|`. -/
theorem delta_values {w : ℕ} :
    (∀ b : W → K, b ≠ 0 → Pr (fun ψ : W → K => ∑ i, b i * ψ i = 0) ≤ 1 / Fintype.card K) ∧
    ∀ b : Fin w → K, b ≠ 0 → Pr (fun α : K => ∑ i, b i * α ^ (i : ℕ) = 0) ≤ (w - 1 : ℕ) / Fintype.card K :=
  ⟨delta_unif, delta_pow⟩

/-- For `s = 2`: `𝖫_* ≤ 7 ρ C(n,k)/C(A,k)`. -/
theorem closed_form {Q n d As r : ℕ} (h4 : 4 ≤ n) (hn : n ≤ Q) (hAn : As ≤ n) (hA : d + 1 + r ≤ As) {ε' : ℝ}
    (h : 0 < ε') :
    ∑ t ∈ types r, Lw Q n d 2 As ε' t ≤ 7 * (r + 1) * (n.choose (d + 1) / As.choose (d + 1)) :=
  Lstar_le (h4.trans hn) hn hAn hA h.le
end

/-! The lemmas are stated with columns and masks; `M` is `ℛ ⊕ ℛ'`. -/
section
variable {B W ι : Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] {d j : ℕ} {x : ι → B} {U : ι → W → B}
  {M : Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
  (O : Finset W) (ψ : W → M) (v : M) {S T : Finset ι}

theorem agree_space_dim (hM : Gap B M 2) (hS : Tr x S) (hj : #S = d + j) :
    Set.BijOn Prod.fst (VS d x U S : Set (Vec B W)) (degreeLT B j) ∧
      cost d x U O ψ v S + finrank B (NS d x U O ψ v S) = j :=
  (show #S - d = j by omega) ▸ ⟨VS_bij hS (by omega), cost_add hM hS (by omega)⟩

theorem agree_space_kernel (hM : Gap B M 2) (hS : Tr x S) (hj : #S = d + j) (s : ℕ) :
    (∀ γ : M × (O → B) →ₗ[B] Fin s → B,
      (∃ g, ∀ p ∈ S, Agrees d x U O ψ v γ g p) ↔ ∀ a ∈ IS d x U O ψ v S, γ a = 0) ∧
    Pr (fun γ : M × (O → B) →ₗ[B] Fin s → B => ∀ a ∈ IS d x U O ψ v S, γ a = 0) =
      1 / (Fintype.card B : ℝ) ^ (s * cost d x U O ψ v S) :=
  ⟨agrees_iff hM hS (by omega), Pr_kills _ s⟩

theorem agree_space_mono (hM : Gap B M 2) (hS : Tr x S) (h : T ⊆ S) (hj : #T = d + j) :
    (∀ φ ∈ VS d x U T, Z x (S \ T) • φ ∈ VS d x U S) ∧
    (∀ φ ∈ NS d x U O ψ v T, Z x (S \ T) • φ ∈ NS d x U O ψ v S) ∧ IS d x U O ψ v T ≤ IS d x U O ψ v S :=
  ⟨fun _ => VS_up hS h (by omega), fun _ => NS_up hM hS h (by omega), IS_mono hM hS h (by omega)⟩

theorem agree_space_cost (hM : Gap B M 2) (hS : Tr x S) {ν : ℕ} (hν : ν ≤ cost d x U O ψ v S) {S₀ : Finset ι}
    (h : S₀ ⊆ S) (hd : #S₀ = d) : ∃ T ⊆ S, S₀ ⊆ T ∧ #T = d + ν ∧ cost d x U O ψ v T = ν :=
  cost_base hM hS h hd hν

/-- **Deletion.** -/
theorem deletionProperty (Good : Finset ι → Prop) {As l : ℕ} (hA : #S = As) (hS : Good S)
    (up : ∀ T T', T ⊆ T' → T' ⊆ S → Good T → Good T')
    (ex : ∀ E ⊆ S, Good E → ∀ S₀ ⊆ E, #S₀ = d → ∃ T ⊆ E, S₀ ⊆ T ∧ #T ≤ d + l ∧ Good T)
    (h1 : l ≤ j) (h2 : d + j ≤ As) :
    (As - l).choose (As - d - j) ≤ #{T ∈ powersetCard (d + j) S | Good T} :=
  hA ▸ deletion Good hS up ex h1 (hA ▸ h2)

theorem rank_two_count {n As r i u : ℕ} (hn : Fintype.card ι ≤ n) (hA : d + 1 + r ≤ As) (h : i + u ≤ r)
    (P : Finset (Vec B W)) (hP : ∀ φ ∈ P, IsFrac φ ∧ nrm d φ = i ∧ miss x U As φ = u) :
    (#P : ℝ) ≤ LL (Fintype.card B) n d As i u :=
  cand_count hn (by omega) P fun φ h => ⟨(hP φ h).1, (hP φ h).2.1.le, (hP φ h).2.2.le⟩

/-- A whole set (kernel nonzero, rank below 2) has a fraction. -/
theorem whole_has_fraction (hS : Tr x S) (hj : #S = d + j) (h0 : NS d x U O ψ v S ≠ ⊥)
    (h1 : ¬ Rank2 (NS d x U O ψ v S)) : ∃ φ, IsFrac φ ∧ ∀ χ ∈ NS d x U O ψ v S, ∃ f : B[X], χ = f • φ :=
  whole_frac hS (by omega) NS_le h0 h1

/-- **Whole sets.** -/
theorem whole_sets (hM : Gap B M 2) {φ : Vec B W} (hφ : IsFrac φ) (hS : Tr x S) (hd : d ≤ #S)
    (h0 : NS d x U O ψ v S ≠ ⊥) (h : ∀ χ ∈ NS d x U O ψ v S, ∃ f : B[X], χ = f • φ) :
    nrm d φ + #{p ∈ S | ¬ Fits x U φ p} + ord B (defect ψ v φ) ≤ cost d x U O ψ v S ∧
    ∀ S', Tr x S' → d ≤ #S' → NS d x U O ψ v S' ≠ ⊥ → (∀ χ ∈ NS d x U O ψ v S', ∃ f : B[X], χ = f • φ) →
      {p ∈ S' | ¬ Fits x U φ p} = {p ∈ S | ¬ Fits x U φ p} → IS d x U O ψ v S' = IS d x U O ψ v S :=
  ⟨(whole_cost hM hS hd hφ h0 h).1, fun _ a b c e f => le_antisymm
    (whole_image hM hS hd hφ h0 h a b fun _ p q => filter_subset _ _ (f ▸ mem_filter.2 ⟨p, q⟩))
    (whole_image hM a b hφ c e hS hd fun _ p q => filter_subset _ _ (f ▸ mem_filter.2 ⟨p, q⟩))⟩

/-- Split sets: a split set of cost `ν` holds `C(A-ν-2, Ā-j)` good sets of size `d + j`. -/
theorem split_sets (hM : Gap B M 2) (hS : Tr x S) {ν : ℕ} (c : cost d x U O ψ v S = ν)
    (r : Rank2 (NS d x U O ψ v S)) (h1 : ν + 2 ≤ j) (h2 : d + j ≤ #S) :
    (#S - ν - 2).choose (#S - d - j) ≤ #{T ∈ powersetCard (d + j) S |
      d ≤ #T ∧ cost d x U O ψ v T = ν ∧ Rank2 (NS d x U O ψ v T)} := split_count hM hS c r h1 h2
end

section
variable {B W ι Ω : Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] [Fintype Ω]
  {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, Module B[X] (R o)]
  [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)]
  (x : ι → B) (U : ι → W → B) (O : Finset W) (ψ : ∀ o, W → R o) {n d s r r₀ As c c' : ℕ}

/-- **General samples.** The sample `(ℛ, ψ) = (R o, ψ o)` has any law, for `o` uniform in `Ω`. -/
theorem general_sample_names_form {ε' ε'' cap ω : ℝ} {col sp : ℕ → ℝ} {j : ℕ → ℕ} (hn : Fintype.card ι ≤ n)
    (hnQ : n ≤ Fintype.card B ^ s) (hA : d + 1 + r ≤ As) (hc : 2 ≤ c) (hc' : 2 ≤ c') (hgap : ∀ o, Gap B (R o) c)
    (h1 : 0 < ε') (h2 : 0 < ε'') (h3 : ε' ≤ cap) (h4 : cap ≤ w0 (Fintype.card B) n s)
    (hω : (ω = omega (Fintype.card B) n s c cap ∧ ω ≤ 1) ∨ (ω = 0 ∧ r < c))
    (hcol : ∀ db, Col B ψ db ω (col db))
    (hsp : ∀ ν ∈ costs d As r, ν + 2 ≤ j ν ∧ d + j ν ≤ As ∧ Sp d x U ψ (j ν) ν (sp ν)) :
    Names d x U ψ s As r r₀ c' O (epsLongG (Fintype.card B) n d s As r ε' ε'' cap col j sp)
      (epsG (Fintype.card B) n d s As r r₀ c' ε' ε'') :=
  general_sample_names O hn hA hc hc' hgap h1 h2 h3 (hω.elim (fun h => h.1 ▸ omega_nonneg (h1.trans_le h3)) fun h => h.1.ge)
    (hω.elim And.right fun h => h.1.trans_le zero_le_one)
    (hω.elim (fun h => .inr ⟨hnQ, h4, h.1 ▸ (omega_spec Fintype.card_pos (by omega) (h1.trans_le h3)).ge⟩)
      fun h => .inl h.2) (fun _ _ _ _ => hcol _) hsp

/-- For general samples one may take `𝗌𝗉(j,ν) = (Q^(ν+1)/(Q-1))² 𝖼(j-2, 0)`. -/
theorem general_sample_sp (hgap : ∀ o, Gap B (R o) 2) {j : ℕ} {col : ℝ} (h : Col B ψ (j - 2) 0 col) (ν : ℕ) :
    Sp d x U ψ j ν (sp1 (Fintype.card B) ν col) := sp_one hgap h ν

/-- Adding `𝗐(0, r₀+1)` to `ε_γ` bounds the norm plus the number of points not fitted by `r₀`. -/
theorem general_sample_fit {ε₁ εγ : ℝ} (h : Names d x U ψ s As r r₀ c' O ε₁ εγ) (hn : Fintype.card ι ≤ n)
    (hA : d + 1 + r ≤ As) (hc' : 2 ≤ c') (hgap : ∀ o, Gap B (R o) 2) :
    NamesFit d x U ψ s As r r₀ r₀ c' O ε₁ (εγ + wt (Fintype.card B) n s 0 (r₀ + 1)) := h.fit hn hA hc' hgap

/-- Samples outside a set `good` (non-generators): their chance is added. -/
theorem other_samples (good : Ω → Prop) {ε₁ εγ : ℝ}
    (h : Names (R := fun o : {o // good o} => R o.1) d x U (fun o => ψ o.1) s As r r₀ c' O ε₁ εγ) :
    Names d x U ψ s As r r₀ c' O (ε₁ + Pr fun o => ¬ good o) εγ := h.of_good good
end
end ProjQuotientTest
end

section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex IsGenerator)

section
variable {B K W ι Ω : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  [Fintype Ω] {d j : ℕ} {x : ι → B} {U : ι → W → B} {T : Finset ι}
  {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, Module B[X] (R o)]
  [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)] {ψ : ∀ o, W → R o}

/-- A finite-dimensional `J` of rank at least 2 has `dim(J + XJ) ≥ dim J + 2`. -/
theorem rank_two_grow (J : Submodule B (Vec B W)) [FiniteDimensional B J] (h : Rank2 J) :
    finrank B J + 2 ≤
      finrank B (J ⊔ J.map (Algebra.lsmul B B (Vec B W) (X : B[X])) : Submodule B (Vec B W)) := grow_two J h

/-- For `φ₁, φ₂ ∈ 𝒱_T` of rank 2, `b = (D₁P₂ - D₂P₁)/Z_T` is an exact quotient, nonzero, of
degree at most `j - 2`, and `Z_T ∑ b_i ψ_i = D₁ ∂φ₂ - D₂ ∂φ₁`. -/
theorem rank_two_quotient {M : Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M]
    (ψ : W → M) (v : M) (hT : Tr x T) (hc : #T = d + j) {φ₁ φ₂ : Vec B W} (h₁ : φ₁ ∈ VS d x U T)
    (h₂ : φ₂ ∈ VS d x U T) (h : LinearIndependent B[X] ![φ₁, φ₂]) :
    (∀ i, Z x T * bvec x T φ₁ φ₂ i = φ₁.1 * φ₂.2 i - φ₂.1 * φ₁.2 i) ∧ bvec x T φ₁ φ₂ ≠ 0 ∧
      2 ≤ j ∧ (∀ i, (bvec x T φ₁ φ₂ i).natDegree ≤ j - 2) ∧
      Z x T • ∑ i, bvec x T φ₁ φ₂ i • ψ i = φ₁.1 • defect ψ v φ₂ - φ₂.1 • defect ψ v φ₁ :=
  bvec_all ψ v hT hc h₁ h₂ h

/-- Given `φ₁ ≠ 0` in `𝒲 ⊆ 𝒱_T`, a fixed list of `Q^(ν+1)/(Q-1)` vectors holds the `b` of some
`φ₂ ∈ J`, for every `J ⊆ 𝒲` of rank at least 2 and codimension at most `ν`. -/
theorem rank_two_list (hT : Tr x T) (hc : #T = d + j) {𝒲 : Submodule B (Vec B W)} (hW : 𝒲 ≤ VS d x U T)
    {φ₁ : Vec B W} (h₁ : φ₁ ∈ 𝒲) (h0 : φ₁ ≠ 0) (ν : ℕ) : ∃ L : Finset (W → B[X]),
    (#L : ℝ) ≤ Fintype.card B ^ (ν + 1) / (Fintype.card B - 1) ∧
    ∀ J ≤ 𝒲, Rank2 J → finrank B 𝒲 ≤ finrank B J + ν →
      ∃ φ₂ ∈ J, LinearIndependent B[X] ![φ₁, φ₂] ∧ bvec x T φ₁ φ₂ ∈ L := fixed_list' hT hc hW h₁ h0 ν

/-- A subspace of rank 1 has dimension at most the height. -/
theorem rank_one_le_height (hT : Tr x T) (hc : #T = d + j) {N : Submodule B[X] (Vec B W)}
    {J : Submodule B (Vec B W)} (hJ : J ≤ Part d x U T N) (h : ¬ Rank2 J) :
    finrank B J ≤ ht d j (Part d x U T N) := rank1_le_ht hT hc hJ h

/-- **The end lemma,** for any law of modules. -/
theorem end_bound (hg : ∀ o, Gap B (R o) 2) (hT : Tr x T) (hc : #T = d + j) (N : Submodule B[X] (Vec B W))
    (ν : ℕ) {η : ℕ} (hη : 1 ≤ η) {col : ℝ} (h : Col B ψ (j - 2) (1 / Fintype.card B) col) :
    Pr (fun o => ∃ v : R o,
      finrank B (Part d x U T N) ≤ finrank B (kerOn (ψ o) v (Part d x U T N)) + ν ∧
      Rank2 (kerOn (ψ o) v (Part d x U T N)) ∧ η ≤ ht d j (kerOn (ψ o) v (Part d x U T N))) ≤
    (ν + 2) * (Fintype.card B / (Fintype.card B - 1)) ^ 2 *
      Fintype.card B ^ max ν (2 * ν + 1 - η) * col := end_lemma hg hT hc N ν hη h

variable {ℓ w' : ℕ} (𝒮 : Short B K W ℓ w')

/-- Short samples have gap `c = [K : B]`. -/
theorem short_gap (o : 𝒮.Coins) : Gap B (𝒮.Mod o) (finrank B K) := 𝒮.gap o

/-- The defect of short samples, coordinate by coordinate. -/
theorem short_defect (o : 𝒮.Coins) (v : Fin ℓ → K) (φ : Vec B W) :
    defect (𝒮.psi o) (AEval.of B _ _ v) φ = AEval.of B _ _ fun l =>
      ∑ i, (o l).2 ^ 𝒮.a i * 𝒮.lam i * aeval (o l).1.1 (φ.2 i) - aeval (o l).1.1 φ.1 * v l := 𝒮.defect_eq o v φ

/-- **Classes.** -/
theorem column_bound_classes (h : 𝒮.Classes) (db : ℕ) {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 1) :
    Col B 𝒮.psi db ω (Ecl (fun l => #(𝒮.A l)) db ((w' - 1 : ℕ) / Fintype.card K + ω ^ finrank B K)) :=
  𝒮.col_classes h db h0 h1

/-- **One set** (it is enough that the sets have one size `a`). -/
theorem column_bound_one_set {a : ℕ} (h : ∀ l, #(𝒮.A l) = a) (db : ℕ) {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 1) :
    Col B 𝒮.psi db ω (Eone ℓ (finrank B K) a db ((w' - 1 : ℕ) / Fintype.card K + ω ^ finrank B K)) :=
  𝒮.col_one h db h0 h1

variable (h2 : 2 ≤ finrank B K) (hw : 0 < w')
include h2 hw
/-- **Step, unpacked:** every generator `ξ` conjugate to no earlier one. -/
theorem gen_step_unpacked (hT : Tr x T) (hc : #T = d + j) (hu : 𝒮.Unpacked) (E : Finset (K × K))
    (L : K × K → Submodule K (K × K)) (h : Thick d x U (2 * finrank B K - 2) T (cut 𝒮.a 𝒮.lam E L))
    {ξ : K} (hξ : IsGenerator B ξ) (hf : ∀ p ∈ E, minpoly B p.1 ≠ minpoly B ξ) :
    Ex (fun α : K => (1 / Fintype.card B : ℝ) ^ nuo 𝒮.a 𝒮.lam ξ α (Part d x U T (cut 𝒮.a 𝒮.lam E L))) ≤
      w' / Fintype.card K :=
  step_unpacked 𝒮 h2 hw hT hc hu h (cut_at _ _ E L) hξ (forall_mem_image.2 hf)

/-- **Step, packed:** all but `j` generators, for any thick slice. -/
theorem gen_step_packed (hT : Tr x T) (hc : #T = d + j) {N : Submodule B[X] (Vec B W)}
    (h : Thick d x U (2 * finrank B K ^ 2 - 2 * finrank B K) T N) : ∃ Bad : Finset K, #Bad ≤ j ∧
    ∀ ξ ∉ Bad, IsGenerator B ξ → Ex (fun α : K =>
      (1 / Fintype.card B : ℝ) ^ nuo 𝒮.a 𝒮.lam ξ α (Part d x U T N)) ≤ w' / Fintype.card K :=
  step_packed 𝒮 h2 hw hT hc h

/-- **Sp for unpacked classes:** `κ = 2c - 2`. -/
theorem spread_classes_unpacked (hcl : 𝒮.Classes) (hu : 𝒮.Unpacked) (ν : ℕ) : Sp d x U 𝒮.psi j ν
    (spFine (Fintype.card B) ℓ (2 * finrank B K - 2) j ν
      (Ecl (fun l => #(𝒮.A l)) (j - 2) (w' / Fintype.card K))) := spFine_classes_unpacked 𝒮 h2 hw hcl hu ν

/-- **Sp for packed classes:** `κ = 2c² - 2c`. -/
theorem spread_classes_packed (hcl : 𝒮.Classes) (ν : ℕ) : Sp d x U 𝒮.psi j ν
    (spFine (Fintype.card B) ℓ (2 * finrank B K ^ 2 - 2 * finrank B K) j ν
      (Epk (fun l => #(𝒮.A l)) j (w' / Fintype.card K))) := spFine_classes_packed 𝒮 h2 hw hcl ν

/-- **Sp for one set, unpacked.** -/
theorem spread_one_set_unpacked {a : ℕ} (ha : ∀ l, #(𝒮.A l) = a) (hu : 𝒮.Unpacked) (ν : ℕ) :
    Sp d x U 𝒮.psi j ν (spFine (Fintype.card B) ℓ (2 * finrank B K - 2) j ν
      (Eone ℓ (finrank B K) a j (w' / Fintype.card K))) := spFine_one_unpacked 𝒮 h2 hw ha hu ν

/-- **Sp for one set, packed.** -/
theorem spread_one_set_packed {a : ℕ} (ha : ∀ l, #(𝒮.A l) = a) (ν : ℕ) :
    Sp d x U 𝒮.psi j ν (spFine (Fintype.card B) ℓ (2 * finrank B K ^ 2 - 2 * finrank B K) j ν
      (Eone ℓ (finrank B K) a j (w' / Fintype.card K))) := spFine_one_packed 𝒮 h2 hw ha ν
end
end ProjQuotientTest
end

section
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto Split IsGenerator LastRound Query Prog Accepts descent)

/-! ## The compiler and the block fold -/
section
variable {B K W : Type} [Field B] [Field K] [Algebra B K] [Finite K] [Fintype W] {M : K[X]} (hM : M.Monic)

/-- The `B`-linear functionals on `K[X]/M` are the maps `τ top(γ₀ ·)`, each for one `γ₀`. -/
theorem trace_functionals {τ : K →ₗ[B] B} (hτ : τ ≠ 0) :
    (∀ γ₀, ∃ L : AdjoinRoot M →ₗ[B] B, ∀ v, L v = τ (top hM (γ₀ * v))) ∧
    ∀ L : AdjoinRoot M →ₗ[B] B, ∃! γ₀, ∀ v, L v = τ (top hM (γ₀ * v)) := functionals hM hτ

/-- `top(γ₀ qu(a)) = (∑ {γ₀ψ_i}(a) u_i - {γ₀v}(a)) / M(a)` at a column `(a, u)`. -/
theorem trace_residue {a : B} (ha : M.eval (algebraMap B K a) ≠ 0) (ψ : W → AdjoinRoot M)
    (v γ₀ : AdjoinRoot M) (u : W → B) :
    let of := AEval.of B (AdjoinRoot M) (AdjoinRoot.root M)
    let rep := fun z => (AdjoinRoot.modByMonicHom hM z).eval (algebraMap B K a)
    top hM (γ₀ * of.symm (quo (fun i => of (ψ i)) (of v) a u)) =
      (∑ i, rep (γ₀ * ψ i) * algebraMap B K (u i) - rep (γ₀ * v)) / M.eval (algebraMap B K a) :=
  residue hM ha ψ v γ₀ u
end

section
variable {B W ι Ω Out St Wit Or Qs : Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] [Fintype Ω]
  [Fintype Qs] {Dom : Finset B}
  {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, Module B[X] (R o)]
  [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)]
  {R' : Out → Type} [∀ o, AddCommGroup (R' o)] [∀ o, Module B (R' o)] [∀ o, Module B[X] (R' o)]
  [∀ o, IsScalarTower B B[X] (R' o)] [∀ o, Finite (R' o)]
  {d s As r r₀ c' : ℕ} {O : Finset W} {ψ : ∀ o, W → R o} {E : Ends W R'} {π : ∀ o, R o → St → Proto Out}
  {ε₁ εγ εq : ℝ≥0} {Rd : Vec B W → Option Wit} {Rel : St → Wit → Prop} {pts : Qs → Set Dom}

/-- **The compiler.** The compiled IOP is round-by-round knowledge sound with errors `ε₁`, those of `Π`, `ε_γ`
and `q(A-1)`. `Names` is the conclusion of the one-sample or general-sample theorem (any columns, masks, sample law). -/
theorem compiled_knowledge {x : Or → ι → B} {U : Or → ι → W → B}
    (h1 : ∀ a, Names d (x a) (U a) ψ s As r r₀ c' O ε₁ εγ) (hgap : ∀ o', Gap B (R' o') c')
    (hπ : ∀ o v st, SoundFF d r₀ E Rd (Rel st) (π o v st)) (hq : LastRound pts (As - 1) εq) :
    ((commit d s O x U ψ E π ε₁ εγ).bind (points As Rd εq pts)).Knowledge Rel :=
  compiled_knowledge_form h1 hgap hπ hq

/-- **The compiler**, the extractor: any `A` agreeing points, inside any set `𝒟'` of columns that carries
acceptance above `q(A-1)`, and any nonzero element of the kernel give a witness. -/
theorem compiled_extractor {x : Or → ι → B} {U : Or → ι → W → B}
    (h1 : ∀ a, Names d (x a) (U a) ψ s As r r₀ c' O ε₁ εγ) (hgap : ∀ o', Gap B (R' o') c')
    (hπ : ∀ o v st, SoundFF d r₀ E Rd (Rel st) (π o v st)) (hq : LastRound pts (As - 1) εq) :
    (commit d s O x U ψ E π ε₁ εγ).RBR fun p => p.Columns As Rd Rel εq pts := compiled_rbr h1 hgap hπ hq

/-- **The compiler**, binding: off the bad samples, `v` fixes the extracted value for all statements. -/
theorem compiled_fixed_form {x : ι → B} {U : ι → W → B} {ε₁ : ℝ}
    (h1 : Names d x U ψ s As r r₀ c' O ε₁ εγ) (hgap : ∀ o', Gap B (R' o') c')
    (hπ : ∀ o v st, SoundFF d r₀ E Rd (Rel st) (π o v st)) (hq : LastRound pts (As - 1) εq) :
    Pr (fun o => ¬ ∀ v : R o, ∃ w₀ : Option Wit, ∀ st,
      ((opening d s O x U ψ E (π o v st) εγ v st).bind (points As Rd εq pts)).RBR
        fun out => out.accept → out.extracted = w₀ ∧ ∃ w ∈ w₀, Rel st w) ≤ ε₁ := compiled_fixed h1 hgap hπ hq

/-- **The compiler**, completeness: the table of honest rows `f` and their answer, fixed before the statement, are
accepted on every statement for which `Π` can end in passed checks and a true claim. -/
theorem compiled_complete_form {x : ι → B} {o : Ω} (hg : Gap B (R o) 2) (hg' : ∀ o', Gap B (R' o') 2) {f : W → B[X]}
    (hf : ∀ i, (f i).degree < (d + 1 : ℕ)) (hO : ∀ i ∈ O, (f i).degree < d) (hx : ∀ q, ∀ b ∈ pts q, ∃ p, x p = b)
    (st : St) {π : Proto Out} (hπ : π.Complete fun o' => E.ok o' ∧ ∑ i, f i • E.ψ o' i = E.v o') :
    ((opening d s O x (fun p i => (f i).eval (x p)) ψ E π εγ (∑ i, f i • ψ o i) st).bind
      (points As Rd εq pts)).Complete fun out => out.accept := opening_complete hg hg' hf hO hx st hπ

/-- *Non-interactive form*: one Merkle tree over `Dom`, a uniform function `H`, at
most `n` queries by adversary and verifier; `ε` bounds all `2^(-g_l) ε_l`. -/
theorem compiled_noninteractive {Lab Ext Str Inp : Type} [Fintype Lab] [Fintype Ext] [Fintype Inp] [Inhabited B]
    (h : ((commit d s O (fun _ : Dom → W → B => Subtype.val) id ψ E π ε₁ εγ).bind
      (points As Rd εq pts)).Knowledge Rel) {ε : ℝ}
    (fmt : (clear B d s O R' π ε₁ εγ εq Qs).Format Str (Lab × Ext)) (hε : Proto.Ground ε _ fmt)
    (path : Dom → List Bool) (tag : Inp → Query (W → B) Lab Str) {n : ℕ} {adv : Prog Inp (Lab × Ext)}
    (hn : adv.Bound n) :
    Pr (fun H : Inp → Lab × Ext =>
      let log := adv.run tag H []
      ∃ root tr, Accepts log ⟨_, fmt⟩ path (fun tr => pts tr.q)
          (fun tr U => (state Subtype.val U ψ E tr.v tr.st tr.γ tr.g).accepts univ (pts tr.q)) root tr ∧
        ¬ ∃ w ∈ (state Subtype.val (descent log path root) ψ E tr.v tr.st tr.γ tr.g).extract As Rd,
          Rel tr.st w) ≤ n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) := compiled_knowledge_oracle h fmt hε path tag hn

/-- The same bound if long challenges are expanded by queries `(expand, label, counter)` to one oracle with
answers in `Lab` (`runX`); `n` counts these queries too. -/
theorem compiled_expanded {Lab Ctr Str Inp : Type} [Fintype Lab] [Fintype Ctr] [Fintype Inp] [Inhabited B]
    (h : ((commit d s O (fun _ : Dom → W → B => Subtype.val) id ψ E π ε₁ εγ).bind
      (points As Rd εq pts)).Knowledge Rel) {ε : ℝ}
    (fmt : (clear B d s O R' π ε₁ εγ εq Qs).Format Str (Lab × (Ctr → Lab))) (hε : Proto.Ground ε _ fmt)
    (path : Dom → List Bool) (tag : Inp → Query (W → B) Lab Str) {n : ℕ} {adv : Prog (Inp ⊕ Lab × Ctr) Lab}
    (hn : adv.Bound n) :
    Pr (fun H : Inp ⊕ Lab × Ctr → Lab =>
      let log := runX tag H adv []
      ∃ root tr, Accepts log ⟨_, fmt⟩ path (fun tr => pts tr.q)
          (fun tr U => (state Subtype.val U ψ E tr.v tr.st tr.γ tr.g).accepts univ (pts tr.q)) root tr ∧
        ¬ ∃ w ∈ (state Subtype.val (descent log path root) ψ E tr.v tr.st tr.γ tr.g).extract As Rd,
          Rel tr.st w) ≤ n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) := compiled_knowledge_oracleX h fmt hε path tag hn

variable {F : Type} [Field F] [Algebra B F] [Fintype F] {μ H : ℕ} [NeZero μ] {Zs : Finset F}
  (hk : d + 1 = μ * H) (hZ : ∀ ζ ∈ Zs, IsGenerator B ζ)
include hk hZ

/-- **Example: a polynomial commitment.** The round of `ζ` has `H - 1 + r₀` bad values; `c' = [F : B]`. -/
theorem commitment_sound (h1 : ∀ U : Dom → W → B, Names d Subtype.val U ψ s As r r₀ (finrank B F) ∅ ε₁ εγ)
    (hq : LastRound pts (As - 1) εq) : (pcs μ H Zs d s As r₀ ψ ε₁ εγ εq pts).Knowledge (Opens H) :=
  pcs_sound hk hZ h1 hq

/-- All openings concern one array, fixed with `v`. -/
theorem commitment_binding {x : ι → B} {U : ι → W → B} {ε₁ : ℝ}
    (h1 : Names d x U ψ s As r r₀ (finrank B F) O ε₁ εγ) (hq : LastRound pts (As - 1) εq) :
    Pr (fun o => ¬ ∀ v : R o, ∃ f : W × Fin μ → B[X], ∀ st : Claim F W,
      ((opening d s O x U ψ (openEnds B μ H Zs) (openRound B μ H Zs r₀ st) εγ v st).bind
        (points As (readPart (monomials B μ) H) εq pts)).RBR
        fun out => out.accept → out.extracted = some f ∧ Opens H st f) ≤ ε₁ := pcs_binding hk hZ h1 hq

/-- One table and one answer, those of `f`, open every claim that is true of `f`. -/
theorem commitment_complete (hF : 2 ≤ finrank B F) (hg : ∀ o, Gap B (R o) 2) {f : W × Fin μ → B[X]} (o : Ω)
    (st : Claim F W) (hf : Opens H st f) :
    (honestOpen H Zs d s As r₀ ψ εγ εq pts f o st).Complete fun out => out.accept := commit_once hk hZ hF hg o st hf

/-- After an honest commitment to `f`, the array that binding fixes meets every claim that `f` meets. -/
theorem commitment_committed (hF : 2 ≤ finrank B F) (hg : ∀ o, Gap B (R o) 2) {ε₁ : ℝ} {f : W × Fin μ → B[X]}
    (h1 : Names d Subtype.val (fun (p : Dom) i => (rows μ f i).eval p.1) ψ s As r r₀ (finrank B F) ∅ ε₁ εγ)
    (hq : LastRound pts (As - 1) εq) [Nonempty Qs] (hZ0 : H - 1 + r₀ < #Zs) (hγ : εγ < 1) (hq1 : εq < 1) :
    Pr (fun o => ¬ ∃ f', (∀ st, (honestOpen H Zs d s As r₀ ψ εγ εq pts f o st).RBR
      fun out => out.accept → out.extracted = some f' ∧ Opens H st f') ∧
      ∀ st : Claim F W, Opens H st f → Opens H st f') ≤ ε₁ := bound_is_committed hk hZ hF hg h1 hq hZ0 hγ hq1
end

section
variable {B₀ B F L I W : Type} [Field B₀] [Field B] [Field F] [Field L] [Algebra B₀ B] [Algebra B₀ F]
  [FiniteDimensional B₀ B] [Fintype B] [Fintype F] [Finite L] [Algebra B L] [Algebra F L] [Fintype I] [Fintype W]
  {μ d r₀ H e : ℕ} {σ : Split B₀ B I μ} {ζ : F}

/-- `P̃_i = Δ(σ) P_i / D` is a polynomial, with components of degree at most `⌊d/μ⌋ + β r₀`. -/
theorem fold_components {φ : Vec B W} (hD : φ.1.Monic) (h : nrm d φ ≤ r₀) :
    φ.1 ∣ aeval σ.sg (Delta σ hD) ∧ ∀ j, (Ptil σ hD j).natDegree ≤ d / μ + finrank B₀ B * r₀ :=
  ⟨(Delta_spec σ hD).2.2, Ptil_deg σ hD h⟩

/-- `Φ` is defined on `ℛ'`. -/
theorem fold_defined {y : W × I → F[X]} {Φ : B[X] → F} {Mu : W → B[X]} (hF : Folding σ ζ y Φ Mu) {g g' : B[X]}
    (h : (Ideal.Quotient.mk _ g : FoldMod σ ζ) = Ideal.Quotient.mk _ g') : Φ g = Φ g' := hF.congr h

/-- The product form: for `y_(i,u)(ζ) = y'_i y''_u`, `Φ(f) = ∑ y''_u f_u(ζ)` and `ψ'_i = f_i(σ)`, `f_i(ζ) = y'_i`. -/
theorem fold_product {y : W × I → F[X]} {f : W → B₀[X]} {y'' : I → F}
    (h : ∀ i u, (y (i, u)).eval ζ = aeval ζ (f i) * y'' u) :
    Folding σ ζ y (fun p => ∑ u, y'' u * aeval ζ (σ.cmp p u)) fun i => aeval σ.sg (f i) := folding_product h

/-- A form exists for any weights. -/
theorem fold_exists (hζ : IsGenerator B₀ ζ) (y : W × I → F[X]) : ∃ Φ Mu, Folding σ ζ y Φ Mu :=
  folding_exists hζ y

/-- **The block fold.** The claim has gap `[BF : B]`; `L` is the compositum `BF`. -/
theorem block_fold_gap (hL : Algebra.adjoin B (Set.range (algebraMap F L)) = ⊤) (hζ : IsGenerator B₀ ζ) :
    Gap B (FoldMod σ ζ) (finrank B L) := fold_gap hL hζ

/-- **The block fold.** Off the roots of `Ψ` the check gives `∂'φ ≠ 0`; `g` is any representative of `v'`. -/
theorem block_fold_defect {y : W × I → F[X]} {Φ : B[X] → F} {Mu : W → B[X]} (hF : Folding σ ζ y Φ Mu) {φ : Vec B W}
    (hD : φ.1.Monic) {h : F[X]} (hΨ : (Psi σ hD h y).eval ζ ≠ 0) {g : B[X]} (hg : Φ g = h.eval ζ) :
    defect (R := FoldMod σ ζ) (fun i => Ideal.Quotient.mk _ (Mu i)) (Ideal.Quotient.mk _ g) φ ≠ 0 :=
  fold_sound hF hD hΨ hg

/-- **The block fold.** The error is `(β r₀ + max(deg h, deg y + ⌊d/μ⌋)) / |F°|`. -/
theorem block_fold_error {φ : Vec B W} (hD : φ.1.Monic) (hn : nrm d φ ≤ r₀) {h : F[X]} {y : W × I → F[X]}
    (hy : ∀ j, (y j).natDegree ≤ e) (hΨ : Psi σ hD h y ≠ 0) (Zs : Finset F) :
    Pr (fun ζ : Zs => (Psi σ hD h y).eval ζ.1 = 0) ≤
      (finrank B₀ B * r₀ + max h.natDegree (e + d / μ) : ℕ) / #Zs :=
  fold_error hΨ (Psi_deg σ hD hn le_rfl hy)

/-- The gap is `2c'` if `M_ζ(σ)` has no root in `BF`. -/
theorem block_fold_gap_double (hL : Algebra.adjoin B (Set.range (algebraMap F L)) = ⊤) (hζ : IsGenerator B₀ ζ)
    (hr : ∀ θ : L, aeval θ (aeval σ.sg (minpoly B₀ ζ)) ≠ 0) : Gap B (FoldMod σ ζ) (2 * finrank B L) :=
  fold_gap_two hL hζ hr

/-- For example `σ = σ₁² + σ₁`, `B ⊆ F`, and `ζ` of absolute trace 1 in characteristic 2. -/
theorem block_fold_gap_trace [Algebra B F] [IsScalarTower B₀ B F] [Algebra (ZMod 2) F] {σ₁ : B[X]}
    (hσ : σ.sg = σ₁ ^ 2 + σ₁) (hζ : IsGenerator B₀ ζ) (ht : Algebra.trace (ZMod 2) F ζ = 1) :
    Gap B (FoldMod σ ζ) (2 * finrank B F) := fold_gap_two (by simp) hζ (no_root hσ ht)

/-- *Fixed modulus*: `Δ` is prime to `M₀`. -/
theorem reading_coprime {D : B[X]} (hD : D.Monic) (hr : D.natDegree ≤ r₀) {M₀ : B₀[X]}
    (hM : ∀ p, Irreducible p → p ∣ aeval σ.sg M₀ → r₀ < p.natDegree) : IsCoprime (Delta σ hD) M₀ :=
  Delta_coprime hD hr hM

variable {O Wit : Type} {Zs : Finset F} {π₀ : Proto O} {ok : O → Prop} {h : O → F[X]}
  {Φ : O → F → B[X] → F} {Mu : O → F → W → B[X]} {εζ : ℝ≥0}

/-- **The block fold** as a round: if `Π₀` gives `Ψ ≠ 0`, the fold is sound for fractions. -/
theorem block_fold_round {y : O → W × I → F[X]} {Rd : Vec B W → Option Wit} {Rel : Wit → Prop}
    (hF : ∀ o, ∀ ζ ∈ Zs, Folding σ ζ (y o) (Φ o ζ) (Mu o ζ)) (hh : ∀ o, (h o).natDegree ≤ H)
    (hy : ∀ o j, (y o j).natDegree ≤ e) (hε : ((finrank B₀ B * r₀ + max H (e + d / μ) : ℕ) : ℝ) / #Zs ≤ εζ)
    (h0 : ∀ φ (hφ : IsFrac φ), nrm d φ ≤ r₀ → (¬ ∃ w ∈ Rd φ, Rel w) →
      π₀.RBR fun o => ¬ ok o ∨ Psi σ hφ.1 (h o) (y o) ≠ 0) :
    SoundFF d r₀ (foldEnds σ Zs ok h Φ Mu) Rd Rel (foldRound σ Zs π₀ εζ) := fold_round hF hh hy hε h0

/-- *Polynomial part*: soundness for fixed arrays gives soundness for fractions (the fold of `f` by `y` is `∑ y f`). -/
theorem reading_part {y : O → W × I → F} {Rel : (W × I → B₀[X]) → Prop} (hk : d + 1 = μ * H)
    (hF : ∀ o, ∀ ζ ∈ Zs, Folding σ ζ (fun j => C (y o j)) (Φ o ζ) (Mu o ζ)) (hh : ∀ o, (h o).degree < H)
    (hε : ((finrank B₀ B * r₀ + (H - 1) : ℕ) : ℝ) / #Zs ≤ εζ)
    (h0 : ∀ f : W × I → B₀[X], (∀ j, (f j).degree < H) → ¬ Rel f →
      π₀.RBR fun o => ok o → h o ≠ PolyMultLevels.fold (y o) f) :
    SoundFF d r₀ (foldEnds σ Zs ok h Φ Mu) (readPart σ H) Rel (foldRound σ Zs π₀ εζ) :=
  sound_part hk hF hh hε h0

/-- *Fixed modulus*: arrays, `h` and `P̃/Δ` are read modulo `M₀`. -/
theorem reading_modulus {y : O → W × I → F[X]} {M₀ : B₀[X]} {Rel : (W × I → AdjoinRoot M₀) → Prop}
    (hM : ∀ p, Irreducible p → p ∣ aeval σ.sg M₀ → r₀ < p.natDegree)
    (hF : ∀ o, ∀ ζ ∈ Zs, Folding σ ζ (y o) (Φ o ζ) (Mu o ζ)) (hh : ∀ o, (h o).natDegree ≤ H)
    (hy : ∀ o j, (y o j).natDegree ≤ e) (hε : ((finrank B₀ B * r₀ + max H (e + d / μ) : ℕ) : ℝ) / #Zs ≤ εζ)
    (h0 : ∀ f : W × I → B₀[X], ¬ Rel (fun j => .mk M₀ (f j)) → π₀.RBR fun o => ok o →
      ¬ M₀.map (algebraMap B₀ F) ∣ h o - ∑ j, y o j * (f j).map (algebraMap B₀ F)) :
    SoundFF d r₀ (foldEnds σ Zs ok h Φ Mu) (readMod σ M₀) Rel (foldRound σ Zs π₀ εζ) :=
  sound_mod hM hF hh hy hε h0

/-- The honest prover passes the fold with a true final claim. -/
theorem block_fold_complete {y : O → W × I → F[X]} (hF : ∀ o, ∀ ζ ∈ Zs, Folding σ ζ (y o) (Φ o ζ) (Mu o ζ))
    {f : W → B[X]} (h0 : π₀.Complete fun o => ok o ∧
      h o = ∑ j, y o j * (σ.cmp (f j.1) j.2).map (algebraMap B₀ F)) :
    (foldRound σ Zs π₀ εζ).Complete fun t => (foldEnds σ Zs ok h Φ Mu).ok t ∧
      ∑ i, f i • (foldEnds σ Zs ok h Φ Mu).ψ t i = (foldEnds σ Zs ok h Φ Mu).v t := fold_complete hF h0
end

/-! ## From a parameter row to the theorems -/
section Rows
variable {B K W ι : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  {x : ι → B} {U : ι → W → B}

/-- At most `2 Q^⌊e/2⌋` elements of `K` lie in a smaller field. -/
theorem non_generators : #{ξ : K | ¬ IsGenerator B ξ} ≤ 2 * Fintype.card B ^ (finrank B K / 2) := nongen_card

/-- **One long sample** with `ξ` uniform in all of `K`: the chance of a non-generator is added. -/
theorem long_sample_field_form {Ψ : Type} [Fintype Ψ] {ψ : Ψ → W → K} {δ ε' ε'' : ℝ} {d n s As r r₀ c' : ℕ}
    (O : Finset W) (hn : Fintype.card ι ≤ n) (hA : d + 1 + r ≤ As) (hc' : 2 ≤ c') (he : max r 1 < finrank B K)
    (h0 : 0 ≤ δ) (hδ : ∀ b : W → K, b ≠ 0 → Pr (fun y => ∑ i, b i * ψ y i = 0) ≤ δ) (h1 : 0 < ε')
    (h2 : 0 < ε'') :
    Names (R := fun o : K × Ψ => AEval B K o.1) d x U (fun o i => AEval.of B K o.1 (ψ o.2 i)) s As r r₀ c' O
      (epsLong (Fintype.card B) n d s As r ε' ε'' #{ξ : K | IsGenerator B ξ} δ +
        2 * Fintype.card B ^ (finrank B K / 2) / Fintype.card B ^ finrank B K)
      (epsG (Fintype.card B) n d s As r r₀ c' ε' ε'') := long_sample_field O hn hA hc' he h0 hδ h1 h2

section
variable {ρ : Row} (h : ρ.Holds) (hQ : Fintype.card B = ρ.Q) (hn : Fintype.card ι ≤ ρ.n) (O : Finset W)
  (hK : finrank B K = ρ.c)
include h hQ hn hK

/-- A row with a long sample: `ξ` uniform in `K`, any `ψ` with `δ = c₀/|K|`. -/
theorem row_long {c₀ : ℕ} (hl : ρ.law = .long c₀) {Ψ : Type} [Fintype Ψ] {ψ : Ψ → W → K}
    (hδ : ∀ b : W → K, b ≠ 0 → Pr (fun y => ∑ i, b i * ψ y i = 0) ≤ c₀ / Fintype.card K) :
    Names (R := fun o : K × Ψ => AEval B K o.1) ρ.d x U (fun o i => AEval.of B K o.1 (ψ o.2 i))
      ρ.s ρ.A ρ.r ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ) := Row.long h hQ hn O hl hK hδ

variable {ℓ w' : ℕ} (𝒮 : Short B K W ℓ w')
/-- A row with classes, by the general-sample theorem and the bound for classes. -/
theorem row_classes {tot prod : ℕ} (hl : ρ.law = .classes ℓ w' tot prod) (hc : 𝒮.Classes)
    (h1 : ∑ l, #(𝒮.A l) ≤ tot) (h2 : prod ≤ ∏ l, #(𝒮.A l)) :
    Names ρ.d x U 𝒮.psi ρ.s ρ.A ρ.r ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ) := Row.classes h hQ hn O hK 𝒮 hl hc h1 h2

/-- A row with unpacked classes (the running example), with the bound `Sp`. -/
theorem row_unpacked {tot prod : ℕ} (hl : ρ.law = .unpacked ℓ w' tot prod) (hw : 0 < w') (hc : 𝒮.Classes)
    (hu : 𝒮.Unpacked) (h1 : ∑ l, #(𝒮.A l) ≤ tot) (h2 : prod ≤ ∏ l, #(𝒮.A l)) :
    Names ρ.d x U 𝒮.psi ρ.s ρ.A ρ.r ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ) :=
  Row.unpacked h hQ hn O hK 𝒮 hl hw hc hu h1 h2

/-- A row with one set, packed, with the bound `Sp`. -/
theorem row_one_set {a₀ a : ℕ} (hl : ρ.law = .one ℓ w' a₀) (hw : 0 < w') (ha : ∀ l, #(𝒮.A l) = a)
    (h1 : a₀ ≤ a) : Names ρ.d x U 𝒮.psi ρ.s ρ.A ρ.r ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ) :=
  Row.one h hQ hn O hK 𝒮 hl hw ha h1
end

/-- The points of a row: independent, distinct, or one in each stratum. -/
theorem row_points {ρ : Row} (h : ρ.Holds) {Dom : Finset B} {t : ℕ} :
    (ρ.pts = .independent #Dom t → LastRound (fun x : Fin t → Dom => Set.range x) (ρ.A - 1) (dy ρ.tq)) ∧
    (ρ.pts = .distinct #Dom t →
      LastRound (fun x : powersetCard t (univ : Finset Dom) => (x.1 : Set Dom)) (ρ.A - 1) (dy ρ.tq)) ∧
    ∀ l (str : Fin t → Finset Dom), ρ.pts = .strata l → (Pairwise fun q q' => Disjoint (str q) (str q')) →
      t = (l.map (·.2)).sum → ∏ q, #(str q) = (l.map fun p => p.1 ^ p.2).prod →
      LastRound (PolyMultLevels.stratified str) (ρ.A - 1) (dy ρ.tq) :=
  ⟨Row.independent h, Row.distinct h, fun _ str hp => Row.strata h hp str⟩

/-- Independent points drawn from more values than the domain has. A value in `X` names no point; the verifier
here then tests every point, and so accepts whatever a verifier that refuses the proof accepts. -/
theorem row_points_refused {ρ : Row} (h : ρ.Holds) {Dom : Finset B} {t : ℕ} {X : Type} [Fintype X]
    (hp : ρ.pts = .independent (#Dom + Fintype.card X) t) (hA : ρ.A - 1 < #Dom) :
    LastRound (fun x : Fin t → Dom ⊕ X => {p | ∃ q, x q = .inl p ∨ (x q).isRight}) (ρ.A - 1) (dy ρ.tq) :=
  Row.refused h hp hA

/-- Packing exists: `c` rows for each exponent. -/
theorem packing_exists (w' : ℕ) : ∃ lam : Fin w' × Fin (finrank B K) → K,
    ∀ t, LinearIndependent B fun i : {i : Fin w' × Fin (finrank B K) // (i.1 : ℕ) = t} => lam i.1 := packing w'

section
variable {ℓ w' : ℕ} {a : W → ℕ} (ha : ∀ i, a i < w') {lam : W → K}
  (hl : ∀ t, LinearIndependent B fun i : {i // a i = t} => lam i.1)
include ha hl
/-- One set exists, of size at least `Q^c - 2Q^⌊c/2⌋`. -/
theorem one_set_exists : ∃ 𝒮 : Short B K W ℓ w', 𝒮.a = a ∧ 𝒮.lam = lam ∧ ∃ m, (∀ l, #(𝒮.A l) = m) ∧
    Fintype.card B ^ finrank B K ≤ m + 2 * Fintype.card B ^ (finrank B K / 2) := one_exists ha hl

/-- Classes exist in characteristic 2 for a degree `2^c`, of any sizes `m_l |K|/Q` with `∑ m_l < Q`. -/
theorem classes_exists [CharP B 2] {c : ℕ} (hK : finrank B K = 2 ^ c) (m : Fin ℓ → ℕ) (h0 : ∀ l, 0 < m l)
    (hm : ∑ l, m l < Fintype.card B) : ∃ 𝒮 : Short B K W ℓ w', 𝒮.a = a ∧ 𝒮.lam = lam ∧ 𝒮.Classes ∧
      ∀ l, #(𝒮.A l) = m l * (Fintype.card K / Fintype.card B) := classes_exist ha hl hK m h0 hm
end

variable {F : Type} [Field F] [Algebra B F] [Fintype F] {Dom : Finset B}
/-- **The running example**, 73 unpacked classes of degree 4. -/
theorem running_example_short (hB : Fintype.card B = 2 ^ 32) (hF : finrank B F = 4) (hn : #Dom = 230685)
    (hK : finrank B K = 4) (𝒮 : Short B K (Fin 211) 73 211) (hc : 𝒮.Classes) (hu : 𝒮.Unpacked)
    (hs : ∀ l, #(𝒮.A l) = 58040098 * 2 ^ 96) : Example (F := F) (Dom := Dom) 𝒮.psi :=
  example_short hB hF hn hK 𝒮 hc hu hs

/-- **The running example**: binding, and the bound array is the committed one. -/
theorem running_example_binding (hB : Fintype.card B = 2 ^ 32)
    (hF : finrank B F = 4) (hn : #Dom = 230685) (hK : finrank B K = 4) (𝒮 : Short B K (Fin 211) 73 211)
    (hc : 𝒮.Classes) (hu : 𝒮.Unpacked) (hs : ∀ l, #(𝒮.A l) = 58040098 * 2 ^ 96) (f : Fin 211 × Fin 18 → B[X]) :
    Pr (fun o => ¬ ∃ f', (∀ st, (honestOpen 23 ({ζ : F | IsGenerator B ζ} : Finset F) 413 1 729 3 𝒮.psi (1 / 2 ^ 125)
      (1 / 2 ^ 108) (fun x : Fin 13 → Dom => Set.range x) f o st).RBR
      fun out => out.accept → out.extracted = some f' ∧ Opens 23 st f') ∧
      ∀ st : Claim F (Fin 211), Opens 23 st f → Opens 23 st f') ≤ 1 / 2 ^ 128 :=
  example_binding hB hF hn hK 𝒮 hc hu hs f

/-- **The running example**, one sample of degree 354 with powers. -/
theorem running_example_long (hB : Fintype.card B = 2 ^ 32) (hF : finrank B F = 4) (hn : #Dom = 230685)
    (hK : finrank B K = 354) : Example (F := F) (Dom := Dom)
      (R := fun o : ({ξ | IsGenerator B ξ} : Finset K) × K => AEval B K o.1.1)
      fun o (i : Fin 211) => AEval.of B K o.1.1 (o.2 ^ (i : ℕ)) := example_long hB hF hn hK

/-- **Non-vacuity**: fields, domain and classes exist, so the example holds with no hypothesis. -/
theorem running_example_exists : ∃ (B K : Type) (_ : Field B) (_ : Fintype B) (_ : Field K) (_ : Fintype K)
    (_ : Algebra B K) (Dom : Finset B) (𝒮 : Short B K (Fin 211) 73 211), Fintype.card B = 2 ^ 32 ∧
      finrank B K = 4 ∧ #Dom = 230685 ∧ Nonempty 𝒮.Coins ∧ 𝒮.Classes ∧ 𝒮.Unpacked ∧
      (∀ l, #(𝒮.A l) = 58040098 * 2 ^ 96) ∧ Example (F := K) (Dom := Dom) 𝒮.psi := example_exists
end Rows
end ProjQuotientTest
end

section
/-! Tightness and limits. `M` is `ℛ ⊕ ℛ'` (in `tight_length`, `ℛ'`); no masks except in `tight_points`. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex)

section
variable {B W ι : Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] {d s : ℕ} {x : ι → B} {U : ι → W → B}
  {S : Finset ι} {M : Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
  {ψ : W → M} {v : M}

/-- **Points.** A response can interpolate any `k - 1` points, whatever the claim. -/
theorem tight_points (O : Finset W) (hS : Tr x S) (hc : #S ≤ d) (γ : M × (O → B) →ₗ[B] Fin s → B) :
    ∃ g, ∀ p ∈ S, Agrees d x U O ψ v γ g p := interp_points O hS hc γ

/-- The whole-set cost bound is attained on fitted points: the cost is at most norm plus order. -/
theorem tight_cost (hM : Gap B M 2) (hS : Tr x S) (hd : d ≤ #S) {φ : Vec B W} (h0 : φ.1 ≠ 0)
    (hf : ∀ p ∈ S, Fits x U φ p) : cost d x U ∅ ψ v S ≤ nrm d φ + ord B (defect ψ v φ) :=
  cost_le_fit hM hS hd h0 hf

/-- **False claims.** With honest rows, a value that is off by `v₀` passes on all points with probability
at least `Q^(-s ord v₀)`. Take `v₀` in `ℛ'` for a false claim and in `ℛ` for a false sample value. -/
theorem tight_false_claim (hM : Gap B M 2) (hS : Tr x S) {f : W → B[X]} (hf : ∀ i, (f i).natDegree ≤ d)
    (hU : ∀ p ∈ S, ∀ i, U p i = (f i).eval (x p)) (v₀ : M) :
    1 / (Fintype.card B : ℝ) ^ (s * ord B v₀) ≤ Pr fun γ : M × ((∅ : Finset W) → B) →ₗ[B] Fin s → B =>
      ∃ g, ∀ p ∈ S, Agrees d x U ∅ ψ (∑ i, f i • ψ i + v₀) γ g p := false_claim hM hS hf hU v₀

/-- **Poles.** Rows `P/(X-θ)`, `deg P ≤ k`, with true values pass off `θ` with probability at least `Q^(-s)`. -/
theorem tight_pole (hM : Gap B M 2) (hS : Tr x S) {θ : B} {P : W → B[X]} (hP : ∀ i, (P i).natDegree ≤ d + 1)
    (hθ : ∀ p ∈ S, x p ≠ θ) (hU : ∀ p ∈ S, ∀ i, U p i = (P i).eval (x p) / (x p - θ))
    (hv : (X - C θ : B[X]) • v = ∑ i, P i • ψ i) :
    1 / (Fintype.card B : ℝ) ^ s ≤ Pr fun γ : M × ((∅ : Finset W) → B) →ₗ[B] Fin s → B =>
      ∃ g, ∀ p ∈ S, Agrees d x U ∅ ψ v γ g p := pole hM hS hP hθ hU hv

/-- **Length of the sample.** If more than `|ℛ|` polynomial tuples fit `A` points each, two share a value
`v`, and both pass, each with its own true final claim, for every `γ`. -/
theorem tight_length {R : Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R]
    [Finite R] (hR : Gap B R 2) (ψ : W → R) {As : ℕ} (F : Finset (W → B[X])) (hF : Nat.card R < #F)
    (h : ∀ f ∈ F, (∀ i, (f i).natDegree ≤ d) ∧ ∃ S, Tr x S ∧ #S = As ∧ ∀ p ∈ S, ∀ i, U p i = (f i).eval (x p)) :
    ∃ v : R, ∃ f₁ ∈ F, ∃ f₂ ∈ F, f₁ ≠ f₂ ∧ ∀ f ∈ ({f₁, f₂} : Set (W → B[X])), Gap B M 2 → ∀ ψ' : W → M,
      ∀ γ : (R × M) × ((∅ : Finset W) → B) →ₗ[B] Fin s → B, ∃ g S, Tr x S ∧ #S = As ∧
        ∀ p ∈ S, Fits x U (1, f) p ∧ Agrees d x U ∅ (fun i => (ψ i, ψ' i)) (v, ∑ i, f i • ψ' i) γ g p :=
  long_list hR ψ F hF h
end
end ProjQuotientTest
end

section
/-! The example, honest rows, mask coefficients and sample values. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr IsGenerator Proto LastRound)
section
variable {B K W ι Ω : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  [Fintype Ω] {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, Module B[X] (R o)]
  [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)] {n d s r r₀ As c c' : ℕ}

/-- The main theorem at the running example: `r = 70`, `e = 242`, both errors at most `2^-128`. -/
theorem main_theorem_example (Dom : Finset B) (U : Dom → W → B) (hB : Fintype.card B = 2 ^ 32)
    (hn : #Dom = 230685) (hK : finrank B K = 242) :
    Pr (fun o : gens B K × (W → K) => ¬ ∀ v : K, ∃ φs, ∀ (M : B[X]) [Finite (AdjoinRoot M)],
      (∀ p, Irreducible p → p ∣ M → 4 ≤ p.natDegree) → ∀ ψ' v',
      Pr (fun γ : K × AdjoinRoot M →ₗ[B] Fin 2 → B => ¬ Finds 414 U o.1.1 o.2 v ψ' v' 729 70 4 φs γ) ≤
        1 / 2 ^ 128) ≤ 1 / 2 ^ 128 := main_ex Dom U hB hn hK

/-- For honest rows and a true `v`, the named fraction is `(1, f)`, if `ε_γ < 1` and there are `A` points. -/
theorem honest_is_named {R R' : Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R]
    [Finite R] [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R']
    (hR : Gap B R 2) (hR' : Gap B R' 2) {x : ι → B} {ψ : W → R} {ψ' : W → R'} {f : W → B[X]}
    (hf : ∀ i, (f i).degree < (d + 1 : ℕ)) {S : Finset ι} (hS : Tr x S) (hd : d < #S) {φs : Option (Vec B W)}
    (hφ : ∀ φ ∈ φs, IsFrac φ)
    (h : Pr (fun γ : (R × R') × ((∅ : Finset W) → B) →ₗ[B] Fin s → B => ¬ Found d x (fun p i => (f i).eval (x p))
      #S r r₀ ∅ ψ (∑ i, f i • ψ i) ψ' (∑ i, f i • ψ' i) φs γ) < 1) : φs = some (1, f) :=
  honest_name hR hR' hf hS hd hφ h

/-- **Other mask coefficients**: the general-sample theorem with any linear map on the mask values (`NamesM`). -/
theorem general_sample_names_masked_form (x : ι → B) (U : ι → W → B) (O : Finset W) (ψ : ∀ o, W → R o) {ε' ε'' cap ω : ℝ}
    {col sp : ℕ → ℝ} {j : ℕ → ℕ} (hn : Fintype.card ι ≤ n)
    (hnQ : n ≤ Fintype.card B ^ s) (hA : d + 1 + r ≤ As) (hc : 2 ≤ c) (hc' : 2 ≤ c') (hgap : ∀ o, Gap B (R o) c)
    (h1 : 0 < ε') (h2 : 0 < ε'') (h3 : ε' ≤ cap) (h4 : cap ≤ w0 (Fintype.card B) n s)
    (hω : (ω = omega (Fintype.card B) n s c cap ∧ ω ≤ 1) ∨ (ω = 0 ∧ r < c))
    (hcol : ∀ db, Col B ψ db ω (col db))
    (hsp : ∀ ν ∈ costs d As r, ν + 2 ≤ j ν ∧ d + j ν ≤ As ∧ Sp d x U ψ (j ν) ν (sp ν)) :
    NamesM d x U ψ s As r r₀ c' O (epsLongG (Fintype.card B) n d s As r ε' ε'' cap col j sp)
      (epsG (Fintype.card B) n d s As r r₀ c' ε' ε'') :=
  general_sample_names_masked O hn hA hc hc' hgap h1 h2 h3 (hω.elim (fun h => h.1 ▸ omega_nonneg (h1.trans_le h3)) fun h => h.1.ge)
    (hω.elim And.right fun h => h.1.trans_le zero_le_one)
    (hω.elim (fun h => .inr ⟨hnQ, h4, h.1 ▸ (omega_spec Fintype.card_pos (by omega) (h1.trans_le h3)).ge⟩)
      fun h => .inl h.2) (fun _ _ _ _ => hcol _) hsp

/-- The same for a row with a long sample. -/
theorem row_long_masks {x : ι → B} {U : ι → W → B} {ρ : Row} (h : ρ.Holds) (hQ : Fintype.card B = ρ.Q)
    (hn : Fintype.card ι ≤ ρ.n) (O : Finset W) (hK : finrank B K = ρ.c) {c₀ : ℕ} (hl : ρ.law = .long c₀)
    {Ψ : Type} [Fintype Ψ] {ψ : Ψ → W → K}
    (hδ : ∀ b : W → K, b ≠ 0 → Pr (fun y => ∑ i, b i * ψ y i = 0) ≤ c₀ / Fintype.card K) :
    NamesM (R := fun o : K × Ψ => AEval B K o.1) ρ.d x U (fun o i => AEval.of B K o.1 (ψ o.2 i))
      ρ.s ρ.A ρ.r ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ) := Row.longM h hQ hn O hl hK hδ

/-- The compiler for these masks. -/
theorem compiled_knowledge_masked_form {Out St Wit Or Qs : Type} [Fintype Qs] {Dom : Finset B}
    {R' : Out → Type} [∀ o, AddCommGroup (R' o)] [∀ o, Module B (R' o)] [∀ o, Module B[X] (R' o)]
    [∀ o, IsScalarTower B B[X] (R' o)] [∀ o, Finite (R' o)] {O : Finset W} {ψ : ∀ o, W → R o} {E : Ends W R'}
    {π : ∀ o, R o → St → Proto Out} {ε₁ εγ εq : ℝ≥0} {Rd : Vec B W → Option Wit} {Rel : St → Wit → Prop}
    {pts : Qs → Set Dom} {x : Or → ι → B} {U : Or → ι → W → B} (γO : Out → (O → B) →ₗ[B] Fin s → B)
    (h1 : ∀ a, NamesM d (x a) (U a) ψ s As r r₀ c' O ε₁ εγ) (hgap : ∀ o', Gap B (R' o') c')
    (hπ : ∀ o v st, SoundFF d r₀ E Rd (Rel st) (π o v st)) (hq : LastRound pts (As - 1) εq) :
    ((commitM d s O x U ψ E γO π ε₁ εγ).bind (points As Rd εq pts)).Knowledge Rel ∧
      (commitM d s O x U ψ E γO π ε₁ εγ).RBR fun p => p.Columns As Rd Rel εq pts := compiled_knowledge_masked γO h1 hgap hπ hq
end
end ProjQuotientTest
end

section
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto Query Prog Accepts descent)
section
variable {B K W Ω Out St Wit Qs Lab Ctr Str Inp : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K]
  [Fintype W] [Fintype Ω] [Fintype Qs] [Fintype Lab] [Fintype Ctr] [Fintype Inp] [Inhabited B] {Dom : Finset B}
  {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, Module B[X] (R o)]
  [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)]
  {R' : Out → Type} [∀ o, AddCommGroup (R' o)] [∀ o, Module B (R' o)] [∀ o, Module B[X] (R' o)]
  [∀ o, IsScalarTower B B[X] (R' o)] [∀ o, Finite (R' o)] {d s As n : ℕ} {E : Ends W R'} {ε₁ εγ εγ₂ εq : ℝ≥0} {ε : ℝ}
  {Rd : Vec B W → Option Wit} {Rel : St → Wit → Prop} {pts : Qs → Set Dom} (path : Dom → List Bool)
  (tag : Inp → Query (W → B) Lab Str) {adv : Prog (Inp ⊕ Lab × Ctr) Lab} (hn : adv.Bound n)
include hn

/-- The non-interactive form for these masks, with expanded challenges (`clearM`). -/
theorem compiled_masked_noninteractive {O : Finset W} {ψ : ∀ o, W → R o} {γO : Out → (O → B) →ₗ[B] Fin s → B}
    {π : ∀ o, R o → St → Proto Out}
    (h : ((commitM d s O (fun _ : Dom → W → B => Subtype.val) id ψ E γO π ε₁ εγ).bind
      (points As Rd εq pts)).Knowledge Rel)
    (fmt : (clearM Dom Qs d s O ψ E γO π ε₁ εγ εq).Format Str (Lab × (Ctr → Lab))) (hε : Proto.Ground ε _ fmt) :
    Pr (fun H : Inp ⊕ Lab × Ctr → Lab =>
      let log := runX tag H adv []
      ∃ root tr, Accepts log ⟨_, fmt⟩ path (fun tr => pts tr.2) (fun tr U => (tr.1 U).accepts univ (pts tr.2)) root tr ∧
        ¬ ∃ w ∈ (tr.1 (descent log path root)).extract As Rd, Rel (tr.1 (descent log path root)).st w) ≤
      n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) := oracleM path tag hn h fmt hε
end
end ProjQuotientTest
end

section
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto LastRound)
section
variable {B W ι Ω Out St Wit Or Qs : Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] [Fintype Ω]
  [Fintype Qs] {Dom : Finset B}
  {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, Module B[X] (R o)]
  [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)]
  {R' : Out → Type} [∀ o, AddCommGroup (R' o)] [∀ o, Module B (R' o)] [∀ o, Module B[X] (R' o)]
  [∀ o, IsScalarTower B B[X] (R' o)] [∀ o, Finite (R' o)]
  {d s As r r₀ c' : ℕ} {O : Finset W} {ψ : ∀ o, W → R o} {E : Ends W R'} {π : ∀ o, R o → St → Proto Out}
  {ε₁ εγ εq : ℝ≥0} {Rd : Vec B W → Option Wit} {Rel : St → Wit → Prop} {pts : Qs → Set Dom}

/-- Any sets of sample values serve, at no extra error, if the verifier rejects on other values. -/
theorem compiled_rejecting {x : Or → ι → B} {U : Or → ι → W → B} (good : Ω → Prop)
    (h1 : ∀ a, Names (R := fun o : {o // good o} => R o.1) d (x a) (U a) (fun o => ψ o.1) s As r r₀ c' O ε₁ εγ)
    (rej : ∀ o, ¬ good o → ∀ v st, (π o v st).RBR fun o' => ¬ E.ok o') (hgap : ∀ o', Gap B (R' o') c')
    (hπ : ∀ o v st, SoundFF d r₀ E Rd (Rel st) (π o v st)) (hq : LastRound pts (As - 1) εq) :
    ((commit d s O x U ψ E π ε₁ εγ).bind (points As Rd εq pts)).Knowledge Rel := compiled_knowledge_rej good h1 rej hgap hπ hq

/-- The map on the mask values may be drawn together with `γ`, independently, from any law. -/
theorem masks_same_coin {x : ι → B} {U : ι → W → B} {ε₁ εγ : ℝ} (h : NamesM d x U ψ s As r r₀ c' O ε₁ εγ)
    {Γ : Type} [Fintype Γ] (γO : Γ → (O → B) →ₗ[B] Fin s → B) :
    Pr (fun o => ¬ ∀ v : R o, ∃ φs : Option (Vec B W), (∀ φ ∈ φs, Cand d x U As r φ) ∧
      ∀ (R' : Type) [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R'],
        Gap B R' c' → ∀ (ψ' : W → R') (v' : R'),
        Pr (fun γ : Γ × (R o × R' →ₗ[B] Fin s → B) => ¬ ∀ (g : Fin s → degreeLT B d) (S : Finset ι), Tr x S →
          #S = As → (∀ p ∈ S, Agrees d x U O (fun i => (ψ o i, ψ' i)) (v, v') (γ.2.coprod (γO γ.1)) g p) →
          ∃ φ ∈ φs, (nrm d φ ≤ r₀ ∧ nrm d φ + #{p ∈ S | ¬ Fits x U φ p} ≤ r) ∧ defect ψ' v' φ = 0 ∧
            NS d x U ∅ (fun i => (ψ o i, ψ' i)) (v, v') S ≠ ⊥ ∧
            ∀ χ ∈ NS d x U ∅ (fun i => (ψ o i, ψ' i)) (v, v') S, ∃ f : B[X], χ = f • φ) ≤ εγ) ≤ ε₁ := same_coin h γO
end
end ProjQuotientTest
end
