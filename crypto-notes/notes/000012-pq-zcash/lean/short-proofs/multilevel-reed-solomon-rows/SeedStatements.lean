import LevelStatements
import ParamCounts.JoinHelpers
import ParamCounts.ClosedFormParameters
import ParamCounts.OneRowTowerOracle
import ParamCounts.Halves
import ParamCounts.CodedSamples
/-!
# A few seeds

Notation: `Star` is the interpolation count with `d₁ d₃ ≤ d₂`, `agr` is `S(p)`. `As` is `A`, `r = e - 1`, `c = finrank B F`,
`δ = c μ`. In the joins `k` is the raised `k₁ - δ` and `s` the rise over `μ`, rounded up; without padding
`k = μ H`, `s = 0`.
-/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace SeedParamCount.SeedStatements
variable {B F I W Ch St O Q : Type} [Field B] [Field F] [Algebra B F] [Fintype I] [Fintype W]
  [Fintype Ch] [Fintype Q] {Dom : Finset B} {ρ w k s r As ω d₁ d₂ μ H ℒ : ℕ}

/-! ## The interpolation count, the family lemma, the seed theorem -/

/-- The constants from `β` meet the interpolation count. -/
theorem count_closed_form {n N A κ d₃ ω : ℕ} (hn : 1 ≤ n) (hN : 2 ≤ N) (hκ : 1 ≤ κ) (h3 : 1 ≤ d₃) {β : ℝ}
    (hβ : β = (ω + 1 / 2) * √(n / (N - 1))) (h : β ≤ ω * A / (N - 1)) :
    Star n N A κ d₃ ω (⌈β⌉₊ - 1) (⌈κ * d₃ * (β ^ 2 / 3 + 1)⌉₊ - 1) := star_closed_form hn hN hκ h3 hβ h

theorem seed_family_count [Fintype B] {κ κ' d₃ N : ℕ} {Wd : Dom → MvPolynomial (Fin κ) B} (h3 : 1 ≤ d₃)
    (hW : ∀ x, (Wd x).totalDegree ≤ d₃) (hN : 1 ≤ N) (hNA : N ≤ As) (hs : Star #Dom N As κ d₃ ω d₁ d₂)
    (𝒜 : Finset ((Fin κ → B) × B[X])) (ha : ∀ p ∈ 𝒜, ∀ p' ∈ 𝒜, p.1 = p'.1 → p = p')
    (hg : ∀ p ∈ 𝒜, p.2.degree < N) {S : (Fin κ → B) × B[X] → Finset Dom}
    (hS : ∀ p x, x ∈ S p ↔ p.2.eval x.1 = MvPolynomial.eval p.1 (Wd x)) (hA : ∀ p ∈ 𝒜, As ≤ #(S p))
    {ℳ : ℝ} (hM : ∀ p ∈ 𝒜, #{p' ∈ 𝒜 | S p ⊆ S p'} ≤ ℳ) (hκ : κ' < κ) :
    let Γ : ℝ := max (2 * N * d₂ * #Dom / (As - (N - 1))) (#Dom * d₃)
    (#𝒜 : ℝ) ≤ (d₂ + 1) * d₁ * d₂ * Γ ^ (κ - κ' - 1) * max (Γ * Fintype.card B ^ κ') ℳ := by
  intro Γ
  obtain rfl : S = fun p => agr (fun x : Dom => (x : B)) Wd p.1 p.2 :=
    funext fun p => Finset.ext fun x => by simp [hS, agr]
  have e : Γ = gam #Dom N As d₃ d₂ := by simp only [Γ, gam, sub_sub_eq_add_sub, add_sub_right_comm]
  rw [mul_assoc _ (Γ ^ _), e, ← card_univ]
  exact family Subtype.val_injective h3 hW hN hNA (by rw [Fintype.card_fin]; omega) (by simpa using hs)
    univ 𝒜 ha (fun _ _ _ => mem_univ _) hg hA (fun p h => by convert hM p h)
    (by rw [Fintype.card_coe]; exact gam_one hNA) (by rw [Fintype.card_coe]; exact le_max_right _ _)

section Seeds
variable [Fintype B] {Xb : Fin ρ → B[X]} (hX : LinearIndependent B Xb) (hd : ∀ j, (Xb j).natDegree ≤ r)
  (hρ : 1 ≤ ρ) (hw : 1 ≤ w)
include hX hd hρ hw

/-- **Seed theorem**; rows are numbered from 0 and `χ j = (ξ_j, α_j)`. -/
theorem seeds_common_denominator (hk : 1 ≤ k) (hA : k + 3 * r ≤ As) (hs : Star #Dom (k + r) As (2 * ρ) w ω d₁ d₂)
    (U₀ : Dom → B) (U : Fin w → Dom → B) :
    let Γ : ℝ := max (2 * (k + r) * d₂ * #Dom / (As - (k + r - 1))) (#Dom * w)
    Pr (fun χ : Fin ρ → B × B => ¬ ∀ S : Finset Dom,
      Consistent (k + r) U₀ U (fun i => ∑ j, C ((χ j).1 * (χ j).2 ^ (i : ℕ)) * Xb j) S → As ≤ #S →
        ∃ D, Denom k r S U D) ≤
      (d₂ + 1) * d₁ * d₂ * Γ ^ (ρ - 1) * max Γ (w ^ ρ) / Fintype.card B ^ ρ := by
  intro Γ
  have e : Γ = gam #Dom (k + r) As w d₂ := by
    simp only [Γ, gam, sub_sub_eq_add_sub, add_sub_right_comm _ (1 : ℝ), Nat.cast_add]
  rw [mul_assoc _ (Γ ^ _), e]
  refine (Pr_mono fun χ hn h => hn fun S ⟨g, a, b⟩ hS => ?_).trans
    (seeds hX hd hρ hw Function.injective_id hk hA hs (fun _ _ => U₀) fun i _ => U i)
  obtain ⟨D, hD⟩ := h (fun _ _ => g) (fun _ _ => a) S (fun x hx => mem_agree.2 fun _ _ => b x hx) hS
  choose P hP using hD
  exact ⟨D, fun i => P i (), (hP ⟨0, hw⟩).ne, (hP ⟨0, hw⟩).degD, fun i => (hP i).degP (),
    fun i => (hP i).eq ()⟩

variable {e : W → Fin w} (he : e.Injective)
include he

/-- The same in the form that the list lemma takes, for all offsets; `e` numbers the rows. -/
theorem seeds_first_round (hk : 1 ≤ k) (hA : k + 3 * r ≤ As) (hs : Star #Dom (k + r) As (2 * ρ) w ω d₁ d₂) :
    FirstRound (M := Unit) (Dom := Dom) Set.univ (fun χ (_ : Fin 1) => seedMult Xb e χ) (k + r) As
      (CommonDenom k r) (epsSeeds (Fintype.card B) #Dom (k + r) As w ρ d₁ d₂) :=
  fun U₀ _ U => seeds hX hd hρ hw he hk hA hs U₀ U

/-! ## The list lemma applies to seeds with `d = r` -/
variable [FiniteDimensional B F] (σ : Split B B I μ) {εz : ℝ≥0}
  (hA₃ : k + finrank B F * μ + 3 * r ≤ As)
  (hs : Star #Dom (k + finrank B F * μ + r) As (2 * ρ) w ω d₁ d₂)
  (hεz : epsSeeds (Fintype.card B) #Dom (k + finrank B F * μ + r) As w ρ d₁ d₂ ≤ εz)
  (hℒ : pack Dom As (k + 2 * (finrank B F * μ + r)) ≤ ℒ) (hk : k ≤ μ * (H + s))
include σ hA₃ hs hεz

private theorem round : FirstRound (M := Unit) (Dom := Dom) Set.univ
    (fun χ (_ : Fin 1) => seedMult Xb e χ) (k + finrank B F * μ + r) As
    (CommonDenom (k + finrank B F * μ) r) εz := fun U₀ _ U =>
  (seeds hX hd hρ hw he (le_add_left (Nat.mul_pos finrank_pos σ.pos)) hA₃ hs U₀ U).trans hεz

include hℒ hk

/-- With the list lemma for plain rows: the list property that one-row levels need. -/
theorem seeds_list_property (hA : k + finrank B F * μ + r + finrank B F * μ + r ≤ As)
    {Z : Finset F} {Mu : O → F → W → B[X]}
    (hM : ∀ o, ∀ ζ ∈ Z, ∀ i, (Mu o ζ i).natDegree ≤ finrank B F * μ + r)
    (A : Solver (k + finrank B F * μ) r Dom W Unit) :
    let m := fun ζ : F => aeval σ.sg (minpoly B ζ)
    let ψ := fun (p : Hand (W → Dom → B) O F (Fin ρ → B × B)) i => Mu p.out p.ζ i + m p.ζ * seedMult Xb e p.late i
    ∃ Λ : (W → Dom → B) → Finset (W → RatFunc B), (∀ U, ↑(Λ U) = Fr σ Z (k + finrank B F * μ) r As U) ∧
      ListProperty σ H ℒ (finrank B F + s + r) (.send (W → Dom → B) .done) Λ 0 Z εz
      (fun p (G : B[X]) => G.degree < (k + finrank B F * μ + r : ℕ) ∧
        As ≤ #(passing univ p.past (ψ p) G))
      (fun _ G => G) ψ fun p G i => A.fracs (fun i _ x => ev (m p.ζ) x * p.past i x)
        (passing univ p.past (ψ p) G) (i, ()) / rat (m p.ζ) :=
  pad_list σ hk (seedMult_deg hd e) le_rfl (by omega) hℒ hM
    (fun _ _ _ _ => round hX hd hρ hw he σ hA₃ hs hεz _ trivial _) A

/-- With the list lemma for packed rows, in the form of `packed_halves`. -/
theorem seeds_packed_rows {A : Type} [Fintype A]
    {τ : B →+* B} (hD : ∀ x : Dom, τ x = x) (hσ : σ.sg.map τ = σ.sg) {θ lam lam' : A → B}
    (hθ : ∀ a b, lam a * θ b + lam' a * τ (θ b) = if a = b then 1 else 0)
    (hA : k + finrank B F * μ + r + 2 * (finrank B F * μ + r) ≤ As)
    {Z : Finset F} {Mu : O → F → W × A → B[X]}
    (hM : ∀ o, ∀ ζ ∈ Z, ∀ j, (Mu o ζ j).natDegree ≤ finrank B F * μ + r)
    (Sol : Solver (k + finrank B F * μ) r Dom W Unit) :
    let m := fun ζ : F => aeval σ.sg (minpoly B ζ)
    let ψ := fun (p : Hand (W × A → Dom → {b // τ b = b}) O F (Fin ρ → B × B)) j =>
      Mu p.out p.ζ j + m p.ζ * (C (θ j.2) * seedMult Xb e p.late j.1)
    let S := fun p G => passing univ (fun j x => (p.past j x).1) (ψ p) G
    let row := fun (p : Hand (W × A → Dom → {b // τ b = b}) O F (Fin ρ → B × B)) i (_ : Unit) x =>
      ev (m p.ζ) x * ∑ a, θ a * (p.past (i, a) x).1
    ∃ Λ, ListProperty σ H ℒ (2 * (finrank B F + s + r)) (.send _ .done) Λ 0 Z εz
      (fun p (G : B[X]) => G.degree < (k + finrank B F * μ + r : ℕ) ∧ As ≤ #(S p G))
      (fun _ G => G) ψ fun p G => halves τ lam lam' (m p.ζ * Sol.D (row p) (S p G))
        fun i => Sol.P (row p) (S p G) (i, ()) :=
  pad_packed σ hk hD hσ hθ (seedMult_deg hd e) hA hℒ (round hX hd hρ hw he σ hA₃ hs hεz) hM Sol

/-- The seeds make a one-row level for the towers below. -/
theorem seeds_one_row_level (hA : k + finrank B F * μ + r + finrank B F * μ + r ≤ As) {Z : Finset F}
    (hZ : ∀ ζ ∈ Z, IsGenerator B ζ ∧ ζ ∉ Set.range (algebraMap B F)) {ε : ℝ≥0}
    (hε : ℒ * (((H + (finrank B F + s) + r - 1 : ℕ) : ℝ) / #Z) + εz ≤ ε) (pr : Projection B H)
    (sol : Solver (k + finrank B F * μ) r Dom W Unit) :
    ∃ lv : PadRow F I W (Fin ρ → B × B) Dom H,
      (lv.μ, lv.k, lv.t, lv.d, lv.As, lv.ℒ) = (μ, k, r, r, As, ℒ) ∧ lv.ε = ε ∧
        lv.z = seedMult Xb e ∧ lv.Z = Z ∧ lv.pr = pr ∧ lv.σ ≍ σ ∧ lv.sol ≍ sol :=
  ⟨⟨μ, k, s, r, r, As, ℒ, εz, ε, σ, _, Z, pr, sol, seedMult_deg hd e, le_rfl, hk, by omega, hℒ,
    fun _ _ _ => round hX hd hρ hw he σ hA₃ hs hεz _ trivial _, hZ, hε⟩,
    rfl, rfl, rfl, rfl, rfl, .rfl, .rfl⟩

omit hk in
/-- The same without padding, for `rows_last`, `rows_on_top`, `rows_two`. -/
theorem seeds_one_row_nopad (hk : k = μ * H) (hA : k + finrank B F * μ + r + finrank B F * μ + r ≤ As)
    {Z : Finset F} (hZ : ∀ ζ ∈ Z, IsGenerator B ζ ∧ ζ ∉ Set.range (algebraMap B F)) {ε : ℝ≥0}
    (hε : ℒ * (((H + finrank B F + r - 1 : ℕ) : ℝ) / #Z) + εz ≤ ε) (pr : Projection B H)
    (sol : Solver (k + finrank B F * μ) r Dom W Unit) :
    ∃ lv : OneRow F I W (Fin ρ → B × B) Dom H,
      (lv.μ, lv.t, lv.d, lv.As, lv.ℒ) = (μ, r, r, As, ℒ) ∧ lv.ε = ε ∧
        lv.z = seedMult Xb e ∧ lv.Z = Z ∧ lv.pr = pr ∧ lv.σ ≍ σ ∧ lv.sol ≍ sol := by
  subst hk
  exact ⟨⟨μ, r, r, As, ℒ, εz, ε, σ, _, Z, pr, sol, seedMult_deg hd e, le_rfl, by omega, hℒ,
    fun _ _ _ => round hX hd hρ hw he σ hA₃ hs hεz _ trivial _, hZ, hε⟩,
    rfl, rfl, rfl, rfl, rfl, .rfl, .rfl⟩
end Seeds

/-! ## The list lemma with padding; towers -/
section Pad
variable [FiniteDimensional B F]

/-- **List lemma, plain rows,** with padding, the list named, and the supposition for the rows `m U` and the offset
`M·U` only. -/
theorem padded_list (σ : Split B B I μ) {As k s t d ℒ : ℕ} {εz : ℝ≥0} (hk : k ≤ μ * (H + s))
    {z : Ch → W → B[X]} (hz : ∀ χ i, (z χ i).natDegree ≤ t) (hd : d ≤ t)
    (hA : k + t + 2 * (finrank B F * μ) + d ≤ As)
    (hℒ : pack Dom As (k + 2 * (finrank B F * μ + d)) ≤ ℒ)
    {Z : Finset F} {Mu : O → F → W → B[X]}
    (hM : ∀ o, ∀ ζ ∈ Z, ∀ i, (Mu o ζ i).natDegree ≤ finrank B F * μ + t)
    (hC : ∀ (U : W → Dom → B) o, ∀ ζ ∈ Z,
      let row := fun i (_ : Unit) x => ev (aeval σ.sg (minpoly B ζ)) x * U i x
      Pr (fun χ => ¬ ForAllResponses (k + finrank B F * μ + t) As
        (fun (_ : Fin 1) _ x => ∑ i, ev (Mu o ζ i) x * U i x) row (fun _ => z χ)
        (CommonDenom (k + finrank B F * μ) d row)) ≤ εz)
    (A : Solver (k + finrank B F * μ) d Dom W Unit) :
    let m := fun ζ : F => aeval σ.sg (minpoly B ζ)
    let ψ := fun (p : Hand (W → Dom → B) O F Ch) i => Mu p.out p.ζ i + m p.ζ * z p.late i
    ∃ Λ : (W → Dom → B) → Finset (W → RatFunc B), (∀ U, ↑(Λ U) = Fr σ Z (k + finrank B F * μ) d As U) ∧
      ListProperty σ H ℒ (finrank B F + s + d) (.send (W → Dom → B) .done) Λ 0 Z εz
      (fun p (G : B[X]) => G.degree < (k + finrank B F * μ + t : ℕ) ∧
        As ≤ #(passing univ p.past (ψ p) G))
      (fun _ G => G) ψ fun p G i => A.fracs (fun i _ x => ev (m p.ζ) x * p.past i x)
        (passing univ p.past (ψ p) G) (i, ()) / rat (m p.ζ) :=
  pad_list σ hk hz hd hA hℒ hM hC A

/-- **List lemma, packed rows,** with padding. -/
theorem padded_halves {A : Type} [Fintype A] (σ : Split B B I μ) {As k s t d ℒ : ℕ} {εz : ℝ≥0}
    (hk : k ≤ μ * (H + s))
    {τ : B →+* B} (hD : ∀ x : Dom, τ x = x) (hσ : σ.sg.map τ = σ.sg) {θ lam lam' : A → B}
    (hθ : ∀ a b, lam a * θ b + lam' a * τ (θ b) = if a = b then 1 else 0)
    {z : Ch → W → B[X]} (hz : ∀ χ i, (z χ i).natDegree ≤ t)
    (hA : k + finrank B F * μ + t + 2 * (finrank B F * μ + d) ≤ As)
    (hℒ : pack Dom As (k + 2 * (finrank B F * μ + d)) ≤ ℒ)
    (hC : FirstRound (M := Unit) (Dom := Dom) Set.univ (fun χ (_ : Fin 1) => z χ)
      (k + finrank B F * μ + t) As (CommonDenom (k + finrank B F * μ) d) εz)
    {Z : Finset F} {Mu : O → F → W × A → B[X]}
    (hM : ∀ o, ∀ ζ ∈ Z, ∀ j, (Mu o ζ j).natDegree ≤ finrank B F * μ + t)
    (Sol : Solver (k + finrank B F * μ) d Dom W Unit) :
    let m := fun ζ : F => aeval σ.sg (minpoly B ζ)
    let ψ := fun (p : Hand (W × A → Dom → {b // τ b = b}) O F Ch) j =>
      Mu p.out p.ζ j + m p.ζ * (C (θ j.2) * z p.late j.1)
    let S := fun p G => passing univ (fun j x => (p.past j x).1) (ψ p) G
    let row := fun (p : Hand (W × A → Dom → {b // τ b = b}) O F Ch) i (_ : Unit) x =>
      ev (m p.ζ) x * ∑ a, θ a * (p.past (i, a) x).1
    ∃ Λ, ListProperty σ H ℒ (2 * (finrank B F + s + d)) (.send _ .done) Λ 0 Z εz
      (fun p (G : B[X]) => G.degree < (k + finrank B F * μ + t : ℕ) ∧ As ≤ #(S p G))
      (fun _ G => G) ψ fun p G => halves τ lam lam' (m p.ζ * Sol.D (row p) (S p G))
        fun i => Sol.P (row p) (S p G) (i, ()) :=
  pad_packed σ hk hD hσ hθ hz hA hℒ hC hM Sol

/-- A one-row level on top of any proof with doomed prefixes, for all equations that imply the checks
and any number of rows below. -/
theorem rows_over [Fintype F] {St' J : Type} [Fintype J] {H' n l t : ℕ} (lv : OneRow F I W Ch Dom H)
    (y' : O → W → F) (y'' : O → I → F) (Adm : O → Set F[X]) (idx : J → Fin n → Bool)
    (read : Table B J H' → lv.Row)
    {εq : ℝ≥0} {pts : Q → Fin t → Dom} (hq : LastRound (fun q => Set.range (pts q)) (lv.As - 1) εq)
    {next : Proto ((Fin n → F) × Dual F F[X] × F) → Proto (Outcome St' (Table B J H'))}
    (h : ∀ π' Rel', S1 Rel' π' (fun o j => eqw o.1 (idx j)) (fun o => {h | o.2.1 h = o.2.2}) →
      (next π').Doomed (fun _ => Rel'))
    (w : Late St W O F Ch Dom → Q → (Fin l → Bool) → (Fin n → Bool) → Dual F F[X])
    (v : Late St W O F Ch Dom → Q → (Fin l → Bool) → F)
    (e : ∀ p q f, (∀ c, ∑ j, w p q c (idx j) ((f j : B[X]).map (algebraMap B F)) = v p q c) →
      lv.eqs y'' Adm p (read f) ∧ ∀ i, lv.pass y' p (read f) (pts q i))
    (π : St → Proto O) (Rel : St → Table B (W × I) H → Prop)
    (s1 : ∀ st, S1 (Rel st) (π st) (fun o j => y' o j.1 * y'' o j.2) Adm) :
    ((lv.run π).onTop (·.st) (fun p f => some (lv.solve y' p (read f))) fun p =>
      next (handDown εq (w p) (v p))).Doomed Rel :=
  LevelStatements.levels_compose (valid := fun p f => lv.eqs y'' Adm p (read f) ∧
    lv.As - 1 < #{x | lv.pass y' p (read f) x}) ((row_level lv s1).mono fun _ hp _ hf =>
      ⟨_, rfl, hp _ hf⟩) fun p => h _ _ (LevelStatements.levels_next hq _ _ idx (w p) (v p) fun f q e' =>
      ⟨(e p q f e').1, Set.forall_mem_range.2 (e p q f e').2⟩)
end Pad

/-! ## Numbers: the interpolation count and `ε_z`, by kernel evaluation

Arguments: `Star n N A κ w ω d₁ d₂`, `epsSeeds Q n N A w ρ d₁ d₂`. The rows `_least` say that 8 and 7 pairs
suffice for 140 bits, not that fewer fail. -/

theorem count_built0 : Star 2818048 55296 407254 (2 * 12) 32 26 191 1625792 ∧
    epsSeeds (2 ^ 64) 2818048 55296 407254 32 12 191 1625792 ≤ 1 / 2 ^ 214 := built0

theorem count_built0_least : Star 2818048 55296 407254 (2 * 8) 32 26 191 1081824 ∧
    epsSeeds (2 ^ 64) 2818048 55296 407254 32 8 191 1081824 ≤ 1 / 2 ^ 140 := built0_least

theorem count_built1 : Star 475136 1079 25729 (2 * 8) 54 6 143 365829 ∧
    epsSeeds (2 ^ 64) 475136 1079 25729 54 8 143 365829 ≤ 1 / 2 ^ 185 := built1

theorem count_built1_least : Star 475136 1079 25729 (2 * 7) 54 6 143 320463 ∧
    epsSeeds (2 ^ 64) 475136 1079 25729 54 7 143 320463 ≤ 1 / 2 ^ 140 := built1_least

theorem count_six_seeds : Star 1474560 33541 250588 (2 * 6) 50 6 44 80300 ∧
    epsSeeds (2 ^ 64) 1474560 33541 250588 50 6 44 80300 ≤ 1 / 2 ^ 132 := example_six_seeds

theorem count_seven_seeds : Star 1474560 33542 235201 (2 * 7) 50 14 98 422625 ∧
    epsSeeds (2 ^ 64) 1474560 33542 235201 50 7 98 422625 ≤ 1 / 2 ^ 132 := example_seven_seeds

theorem count_eight_seeds : Star 1474560 33543 228607 (2 * 8) 50 29 197 1989700 ∧
    epsSeeds (2 ^ 64) 1474560 33543 228607 50 8 197 1989700 ≤ 1 / 2 ^ 132 := example_eight_seeds

theorem count_priced0 : Star 3424256 417798 1232939 (2 * 7) 32 21 61 306362 ∧
    epsSeeds (2 ^ 64) 3424256 417798 1232939 32 7 61 306362 ≤ 1 / 2 ^ 125 := priced0

theorem count_priced1 : Star 946176 20485 149013 (2 * 6) 22 11 80 116758 ∧
    epsSeeds (2 ^ 64) 946176 20485 149013 22 6 80 116758 ≤ 1 / 2 ^ 133 := priced1

/-! ## The two concrete shapes -/
section Construction
variable [Fintype B] [Fintype F] (hB : Fintype.card B = 2 ^ 64) (hF : finrank B F = 3)
include hB hF

/-- Parameters of level 0, rows not packed: `w = 32`, `μ H = 53248`, `e = 353`, `N₁ = 55296`, `ℒ = 209`; the round of `ζ` and `z` errs by
at most 2^-175. -/
theorem built_level0 (hn : #Dom = 2818048) (σ : Split B B I 512) {Xb : Fin 12 → B[X]}
    (hX : LinearIndependent B Xb) (hd : ∀ j, (Xb j).natDegree ≤ 352) (pr : Projection B 104)
    (sol : Solver (53408 + finrank B F * 512) 352 Dom (Fin 32) Unit) :
    ∃ lv : PadRow F I (Fin 32) (Fin 12 → B × B) Dom 104,
      (lv.μ, lv.k, lv.t, lv.d, lv.As, lv.ℒ) = (512, 53408, 352, 352, 407254, 209) ∧ lv.ε = 1 / 2 ^ 175 ∧
        lv.z = seedMult Xb id ∧ lv.Z = ({ζ | ζ ∉ Set.range (algebraMap B F)} : Finset F) ∧ lv.pr = pr ∧
        lv.σ ≍ σ ∧ lv.sol ≍ sol :=
  seeds_one_row_level (s := 1) (εz := 1 / 2 ^ 214) hX hd (by norm_num) (by norm_num) Function.injective_id σ
    (by rw [hF]; norm_num) (by rw [hF, hn]; exact built0.1)
    (by rw [hF, hn, hB]; exact built0.2.trans_eq (by norm_num))
    (by rw [hF]; exact pack_johnson hn (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by rw [hF]; norm_num)
    (fun ζ h => ⟨gen_of_prime (hF ▸ Nat.prime_three) (mem_filter.1 h).2, (mem_filter.1 h).2⟩)
    (by rw [card_outside hB hF, hF]; norm_num) pr sol

/-- Parameters of level 1, rows not packed: `w = 54`, `k = 1024`, `e = 8`, `N₁ = 1079`, `ℒ = 94`; error at most 2^-179. -/
theorem built_level1 (hn : #Dom = 475136) (σ : Split B B I 16) {Xb : Fin 8 → B[X]}
    (hX : LinearIndependent B Xb) (hd : ∀ j, (Xb j).natDegree ≤ 7) (pr : Projection B 64)
    (sol : Solver (1024 + finrank B F * 16) 7 Dom (Fin 54) Unit) :
    ∃ lv : PadRow F I (Fin 54) (Fin 8 → B × B) Dom 64,
      (lv.μ, lv.k, lv.t, lv.d, lv.As, lv.ℒ) = (16, 1024, 7, 7, 25729, 94) ∧ lv.ε = 1 / 2 ^ 179 ∧
        lv.z = seedMult Xb id ∧ lv.Z = ({ζ | ζ ∉ Set.range (algebraMap B F)} : Finset F) ∧ lv.pr = pr ∧
        lv.σ ≍ σ ∧ lv.sol ≍ sol :=
  seeds_one_row_level (s := 0) (εz := 1 / 2 ^ 185) hX hd (by norm_num) (by norm_num) Function.injective_id σ
    (by rw [hF]; norm_num) (by rw [hF, hn]; exact built1.1)
    (by rw [hF, hn, hB]; exact built1.2.trans_eq (by norm_num))
    (by rw [hF]; exact pack_johnson hn (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by rw [hF]; norm_num)
    (fun ζ h => ⟨gen_of_prime (hF ▸ Nat.prime_three) (mem_filter.1 h).2, (mem_filter.1 h).2⟩)
    (by rw [card_outside hB hF, hF]; norm_num) pr sol
end Construction

/-- 43 independent points at level 0: 2^-120 before grinding. -/
theorem built_points0 (hn : #Dom = 2818048) :
    LastRound (fun x : Fin 43 → Dom => Set.range x) 407253 (1 / 2 ^ 120) :=
  fun T hT => (lastRound_independent 43 _ T hT).trans (by rw [hn]; norm_num)

/-- 29 independent points at level 1: 2^-122 before grinding. -/
theorem built_points1 (hn : #Dom = 475136) :
    LastRound (fun x : Fin 29 → Dom => Set.range x) 25728 (1 / 2 ^ 122) :=
  fun T hT => (lastRound_independent 29 _ T hT).trans (by rw [hn]; norm_num)

/-- Non-vacuity: both concrete levels exist over one pair of fields, with `X_j = X^(32 j)` and `X^j`, and so do
the readings that `built_tower` asks for. -/
theorem built_exists : ∃ (B F : Type) (_ : Field B) (_ : Field F) (_ : Algebra B F)
    (_ : Fintype B) (_ : Fintype F) (Dom Dom' : Finset B)
    (lv : PadRow F (Fin 9 → Bool) (Fin 32) (Fin 12 → B × B) Dom 104)
    (lv' : PadRow F (Fin 4 → Bool) (Fin 54) (Fin 8 → B × B) Dom' 64) (ι : Fin 54 → Fin 6 → Bool)
    (read : Table B (Fin 54 × (Fin 4 → Bool)) 64 →ₗ[B] lv.Row)
    (read' : Table B (Fin 11 → Bool) 1 →ₗ[B] lv'.Row),
    Fintype.card B = 2 ^ 64 ∧ Fintype.card F = 2 ^ 192 ∧ finrank B F = 3 ∧ #Dom = 2818048 ∧ #Dom' = 475136 ∧
    (lv.μ, lv.k, lv.t, lv.d, lv.As, lv.ℒ) = (512, 53408, 352, 352, 407254, 209) ∧ lv.ε = 1 / 2 ^ 175 ∧
    lv.z = seedMult (fun j => X ^ (32 * j : ℕ)) id ∧ #lv.Z = 2 ^ 192 - 2 ^ 64 ∧
    (lv'.μ, lv'.k, lv'.t, lv'.d, lv'.As, lv'.ℒ) = (16, 1024, 7, 7, 25729, 94) ∧ lv'.ε = 1 / 2 ^ 179 ∧
    lv'.z = seedMult (fun j => X ^ (j : ℕ)) id ∧ lv'.Z = lv.Z ∧
    ι.Injective ∧ Function.Bijective read ∧ Function.Surjective read' := by
  obtain ⟨B, F, _, _, _, _, _, hB, hF⟩ := fields_exist
  obtain ⟨Dom, -, hn⟩ := exists_subset_card_eq (s := (univ : Finset B)) (n := 2818048)
    (by rw [card_univ, hB]; norm_num)
  obtain ⟨Dom', -, hn'⟩ := exists_subset_card_eq (s := (univ : Finset B)) (n := 475136)
    (by rw [card_univ, hB]; norm_num)
  obtain ⟨lv, a1, a2, a3, a4, -⟩ := built_level0 hB hF hn
    (split_any B (Fin 9 → Bool) (by simp) (by norm_num)).some (powers_indep 12 (c := 32) (by norm_num))
    (fun j => by rw [natDegree_X_pow]; omega) (projection_at_infinity B _).choose (solver_exists _ _).some
  obtain ⟨lv', b1, b2, b3, b4, -⟩ := built_level1 hB hF hn'
    (split_any B (Fin 4 → Bool) (by simp) (by norm_num)).some (Xb := fun j => X ^ (j : ℕ))
    (by simpa using powers_indep (B := B) 8 one_pos)
    (fun j => by rw [natDegree_X_pow]; omega) (projection_at_infinity B _).choose (solver_exists _ _).some
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 54) (β := Fin 6 → Bool) (by simp)
  have a := a1
  have b := b1
  simp only [Prod.mk.injEq] at a b
  obtain ⟨read, hr⟩ := LevelStatements.rows_cells (B := B) (J := Fin 54 × (Fin 4 → Bool)) (H := 64)
    (N := lv.k + finrank B F * lv.μ + lv.t) (by
      rw [a.1, a.2.1, a.2.2.1, hF, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_bool]; norm_num)
  obtain ⟨read', hr'⟩ := LevelStatements.rows_cells (B := B) (J := Fin 11 → Bool) (H := 1)
    (N := lv'.k + finrank B F * lv'.μ + lv'.t) (by
      rw [b.1, b.2.1, b.2.2.1, hF, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]; norm_num)
  refine ⟨B, F, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, Dom, Dom', lv, lv', ι, read, read', hB,
    by rw [Module.card_eq_pow_finrank (K := B), hB, hF, ← pow_mul], hF, hn, hn', a1, a2, a3,
    (congrArg card a4).trans (card_outside hB hF), b1, b2, b3, b4.trans a4.symm, ι.injective,
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hr, hr⟩, hr'⟩
  rw [finrank_pi_fintype, finrank_eq_card_basis (degreeLT.basis B _),
    finrank_eq_card_basis (degreeLT.basis B _), a.1, a.2.1, a.2.2.1, hF]
  simp

/-! ## Towers with early values and deferred terms -/
section Variants
variable {J St' Cells Ξ Y A Γ T : Type} [Fintype J] [Fintype Ξ] [Fintype A] [Fintype Γ] [Fintype T] {n : ℕ}

/-- Soundness for all tables, at the price of the factor `ℒ` on every label. -/
theorem sound_times {Rel : Table B J H → Prop} {π : Proto O} {y : O → J → F} {Adm : O → Set F[X]}
    (h : S1 Rel π y Adm) (ℒ : ℕ) : SoundAll ℒ Rel (π.times ℒ) y Adm :=
  all_of_tables h ℒ

/-- `Π⁺` with early values, the merging coin and deferred terms together. -/
theorem sound_early [Fintype F] {ℒ Θ : ℕ} {η εq εm : ℝ≥0} {pin : Ξ → Table B J H → Y}
    (hp : KeepsRank B pin 1 η) {pts : Q → Set Dom} (hq : LastRound pts Θ εq) {cf : Γ → A → F}
    (hm : Merges cf εm) (eqs : Table B J H → Prop) (pass : Table B J H → Dom → Prop)
    (idx : J → Fin n → Bool) (w : Ξ → Y → Q → A → (Fin n → Bool) → Dual F F[X])
    (tm : Ξ → Y → Q → A → T → Term F n) (v : Ξ → Y → Q → A → F)
    (h : ∀ ξ υ q f, Meets idx (w ξ υ q) (tm ξ υ q) (v ξ υ q) f →
      (eqs f ∧ ∀ x ∈ pts q, pass f x) ∧ pin ξ f = υ) :
    SoundAll ℒ (fun f => eqs f ∧ Θ < #{x | pass f x}) (earlyDown ℒ η εq εm cf w tm v)
      (fun o j => eqw o.1 (idx j)) fun o => {h | o.2.1 h = o.2.2} :=
  all_of_early hp hq hm eqs pass idx w tm v h

/-- A clear last table, checked by rounds with deferred terms. -/
theorem clear_checked [Fintype F] {Θ : ℕ} {εq εm : ℝ≥0} {pts : Q → Set Dom} (hq : LastRound pts Θ εq)
    {cf : Γ → A → F} (hm : Merges cf εm) (eqs : Table B J H → Prop) (pass : Table B J H → Dom → Prop)
    (idx : J → Fin n → Bool) (w : Q → A → (Fin n → Bool) → Dual F F[X]) (tm : Q → A → T → Term F n)
    (v : Q → A → F) (h : ∀ q f, Meets idx (w q) (tm q) (v q) f → eqs f ∧ ∀ x ∈ pts q, pass f x) :
    (clearRounds B H idx (handDownDeferred εq εm cf w tm v)).Doomed
      fun _ f => eqs f ∧ Θ < #{x | pass f x} :=
  clear_terms hq hm eqs pass idx w tm v h

/-- Powers of one coin, for equations numbered by `e`. -/
theorem merge_numbered [Fintype F] {m : ℕ} (e : A ≃ Fin m) :
    Merges (fun (γ : F) a => γ ^ (e a : ℕ)) ((m - 1 : ℕ) / Fintype.card F) :=
  powers_any e

/-- One possible early value: the row that is read, at a random point of `F`. -/
theorem early_value [Fintype F] {V : Type} [AddCommGroup V] [Module B V] {N : ℕ}
    {read : V →ₗ[B] degreeLT B N} (h : Function.Injective read) :
    KeepsRank B (fun (ξ : F) f => aeval ξ (read f).1) 1 ((N - 1 : ℕ) / Fintype.card F) :=
  value_pin h

/-- Doomed prefixes give the form with bad sets. -/
theorem doomed_knowledge {Wit : Type} {Rel : St → Wit → Prop} {π : Proto (Outcome St Wit)}
    (h : π.Doomed Rel) : π.Knowledge Rel :=
  SeedParamCount.doomed_knowledge h

variable [FiniteDimensional B F]

/-- A padded one-row level, `ζ` and `z` in one draw, on top of any proof. -/
theorem level_over (lv : PadRow F I W Ch Dom H) {π : St → Proto O} {y' : O → W → F} {y'' : O → I → F}
    {Adm : O → Set F[X]} {Rel : St → Table B (W × I) H → Prop}
    (s : ∀ st, SoundAll lv.ℒ (Rel st) (π st) (fun o j => y' o j.1 * y'' o j.2) Adm)
    (read : Cells → lv.Row) {next : Late St W O F Ch Dom → Proto (Outcome St' Cells)}
    (h : ∀ p, (next p).Doomed fun _ f => lv.Valid y' y'' Adm p (read f)) :
    (lv.over π y' read next).Doomed Rel :=
  pad_over lv s read h

/-- Equations exist that say exactly: checks, tests at the points, early values; any terms may be deferred. -/
theorem equations_early (lv : PadRow F I W Ch Dom H) (y' : O → W → F) (y'' : O → I → F)
    (Adm : O → Set F[X]) {H' t : ℕ} {idx : J → Fin n → Bool} (hi : idx.Injective)
    (read : Table B J H' →ₗ[B] lv.Row) (p : Late St W O F Ch Dom) (x : Fin t → Dom)
    (pin : A → Table B J H' →ₗ[B] F) (υ : A → F) (tm : Option (Fin t) ⊕ A → T → Term F n) :
    ∃ w v, ∀ f, Meets idx w tm v f ↔
      (lv.eqs y'' Adm p (read f) ∧ ∀ i, lv.pass y' p (read f) (x i)) ∧ ∀ a, pin a f = υ a :=
  early_equations lv y' y'' Adm hi read p x pin υ tm

/-- Two levels and a clear last table, with early values at the second level, any merging weights and deferred
terms, for all equations that imply the checks. -/
theorem two_levels [Fintype F] {W' Ch' Q' A' Γ' T' : Type} [Fintype W'] [Fintype Ch'] [Fintype Q']
    [Fintype A'] [Fintype Γ'] [Fintype T'] {Dom' : Finset B} {H' H'' a b : ℕ}
    (lv : PadRow F I W Ch Dom H) (lv' : PadRow F (Fin b → Bool) W' Ch' Dom' H')
    {π : St → Proto O} {y' : O → W → F} {y'' : O → I → F} {Adm : O → Set F[X]}
    {Rel : St → Table B (W × I) H → Prop}
    (s : ∀ st, SoundAll lv.ℒ (Rel st) (π st) (fun o j => y' o j.1 * y'' o j.2) Adm)
    (read : Table B (W' × (Fin b → Bool)) H' → lv.Row) (row : W' → Fin a → Bool)
    {η εq εm εq' εm' : ℝ≥0} {pin : Ξ → Table B (W' × (Fin b → Bool)) H' → Y} (hp : KeepsRank B pin 1 η)
    {pts : Q → Set Dom} (hq : LastRound pts (lv.As - 1) εq) {cf : Γ → A → F} (hm : Merges cf εm)
    (w : Late St W O F Ch Dom → Ξ → Y → Q → A → (Fin (a + b) → Bool) → Dual F F[X])
    (tm : Late St W O F Ch Dom → Ξ → Y → Q → A → T → Term F (a + b))
    (v : Late St W O F Ch Dom → Ξ → Y → Q → A → F)
    (e : ∀ p ξ υ q f, Meets (fun j => Fin.append (row j.1) j.2) (w p ξ υ q) (tm p ξ υ q) (v p ξ υ q) f →
      (lv.eqs y'' Adm p (read f) ∧ ∀ x ∈ pts q, lv.pass y' p (read f) x) ∧ pin ξ f = υ)
    (read' : Table B J H'' → lv'.Row) (idx : J → Fin n → Bool)
    {pts' : Q' → Set Dom'} (hq' : LastRound pts' (lv'.As - 1) εq') {cf' : Γ' → A' → F}
    (hm' : Merges cf' εm') :
    let O' := (Fin (a + b) → F) × Dual F F[X] × F
    let y₁ := fun (o : O') i => eqw (fun i => o.1 (Fin.castAdd b i)) (row i)
    let y₂ := fun (o : O') => eqw fun i => o.1 (Fin.natAdd a i)
    let P := Late St W O F Ch Dom × Late Unit W' O' F Ch' Dom'
    ∀ (w' : P → Q' → A' → (Fin n → Bool) → Dual F F[X]) (tm' : P → Q' → A' → T' → Term F n)
      (v' : P → Q' → A' → F),
      (∀ p q f, Meets idx (w' p q) (tm' p q) (v' p q) f →
        lv'.eqs y₂ (fun o => {h | o.2.1 h = o.2.2}) p.2 (read' f) ∧
          ∀ x ∈ pts' q, lv'.pass y₁ p.2 (read' f) x) →
      (lv.over π y' read fun p =>
        lv'.over (fun _ => earlyDown lv'.ℒ η εq εm cf (w p) (tm p) (v p)) y₁ read' fun p' =>
          clearRounds B H'' idx
            (handDownDeferred εq' εm' cf' (w' (p, p')) (tm' (p, p')) (v' (p, p')))).Doomed Rel :=
  SeedParamCount.two_levels lv lv' s read row hp hq hm w tm v e read' idx hq' hm'

/-- The concrete parameters, rows not packed, as an interactive proof: 43 and 29 independent points, one early value, powers, any
deferred terms. The levels are those of `built_level0`, `built_level1`; `built_exists` gives the rest. -/
theorem built_tower [Fintype F] {Ch' T' : Type} [Fintype Ch'] [Fintype T'] {Dom' : Finset B}
    (hF : Fintype.card F = 2 ^ 192) (hn : #Dom = 2818048) (hn' : #Dom' = 475136)
    (lv : PadRow F I W Ch Dom H) (lv' : PadRow F (Fin 4 → Bool) (Fin 54) Ch' Dom' 64)
    (hA : lv.As = 407254) (hN : lv.k + finrank B F * lv.μ + lv.t = 55296) (hA' : lv'.As = 25729)
    (y' : O → W → F) (y'' : O → I → F) (Adm : O → Set F[X])
    {read : Table B (Fin 54 × (Fin 4 → Bool)) 64 →ₗ[B] lv.Row} (hr : Function.Injective read)
    {row : Fin 54 → Fin 6 → Bool} (hrow : row.Injective) (read' : Table B J 1 →ₗ[B] lv'.Row)
    {idx : J → Fin n → Bool} (hi : idx.Injective) (e : Option (Fin 43) ⊕ Unit ≃ Fin 45)
    (e' : Option (Fin 29) ⊕ Empty ≃ Fin 30) :
    let O' := (Fin (6 + 4) → F) × Dual F F[X] × F
    let y₁ := fun (o : O') i => eqw (fun i => o.1 (Fin.castAdd 4 i)) (row i)
    let y₂ := fun (o : O') => eqw fun i => o.1 (Fin.natAdd 6 i)
    let P := Late St W O F Ch Dom
    let P' := Late Unit (Fin 54) O' F Ch' Dom'
    ∀ (tm : P → F → F → (Fin 43 → Dom) → _ → T → Term F (6 + 4))
      (tm' : P × P' → (Fin 29 → Dom') → _ → T' → Term F n),
      ∃ (w : P → F → F → (Fin 43 → Dom) → _) (v : P → F → F → (Fin 43 → Dom) → _)
        (w' : P × P' → (Fin 29 → Dom') → _) (v' : P × P' → (Fin 29 → Dom') → _),
      (∀ p ξ υ q f, Meets (fun j => Fin.append (row j.1) j.2) (w p ξ υ q) (tm p ξ υ q) (v p ξ υ q) f ↔
        (lv.eqs y'' Adm p (read f) ∧ ∀ i, lv.pass y' p (read f) (q i)) ∧ aeval ξ (read f).1 = υ) ∧
      (∀ p q f, Meets idx (w' p q) (tm' p q) (v' p q) f ↔
        lv'.eqs y₂ (fun o => {h | o.2.1 h = o.2.2}) p.2 (read' f) ∧ ∀ i, lv'.pass y₁ p.2 (read' f) (q i)) ∧
      ∀ (π : St → Proto O) (Rel : St → Table B (W × I) H → Prop),
        (∀ st, SoundAll lv.ℒ (Rel st) (π st) (fun o j => y' o j.1 * y'' o j.2) Adm) →
        (lv.over π y' read fun p =>
          lv'.over (fun _ => earlyDown lv'.ℒ (55295 / 2 ^ 192) (1 / 2 ^ 120) (44 / 2 ^ 192)
            (fun (γ : F) a => γ ^ (e a : ℕ)) (w p) (tm p) (v p)) y₁ read' fun p' =>
            clearRounds B 1 idx (handDownDeferred (1 / 2 ^ 122) (29 / 2 ^ 192)
              (fun (γ : F) a => γ ^ (e' a : ℕ)) (w' (p, p')) (tm' (p, p')) (v' (p, p')))).Doomed Rel := by
  intro O' y₁ y₂ P P' tm tm'
  choose w v E using fun (p : P) (ξ υ : F) q => early_equations lv y' y'' Adm
    (idx := fun j : Fin 54 × (Fin 4 → Bool) => Fin.append (row j.1) j.2) (fun j j' h => by
      have := (Fin.appendEquiv 6 4).injective (a₁ := (row j.1, j.2)) (a₂ := (row j'.1, j'.2)) h
      exact Prod.ext (hrow (congrArg Prod.fst this)) (congrArg Prod.snd this :)) read p q
    (fun _ : Unit => (aeval ξ).toLinearMap ∘ₗ Submodule.subtype _ ∘ₗ read) (fun _ => υ) (tm p ξ υ q)
  choose w' v' E' using fun (p : P × P') q => early_equations lv' y₁ y₂ (fun o => {h | o.2.1 h = o.2.2})
    hi read' p.2 q (A := Empty) Empty.elim Empty.elim (tm' p q)
  simp only [IsEmpty.forall_iff, and_true] at E'
  simp only [forall_const] at E
  refine ⟨w, v, w', v', E, E', fun π Rel s => SeedParamCount.two_levels lv lv' s read row
    (pin := fun ξ f => aeval ξ (read f).1) ?_ (pts := fun q => Set.range q) ?_ ?_ w tm v
    (fun p ξ υ q f h => by rw [Set.forall_mem_range]; exact (E p ξ υ q f).1 h) read' idx
    (pts' := fun q => Set.range q) ?_ ?_ w' tm' v'
    fun p q f h => by simpa only [Set.forall_mem_range] using (E' p q f).1 h⟩
  · convert value_pin (F := F) hr
    rw [hN, hF]; norm_num
  · rw [hA]; simpa using built_points0 hn
  · convert powers_any (F := F) e
    rw [hF]; norm_num
  · rw [hA']; simpa using built_points1 hn'
  · convert powers_any (F := F) e'
    rw [hF]; norm_num

/-- The label of the early value for `ℒ = 94`. -/
theorem built_early : (Nat.choose 94 2 : ℝ≥0) * (55295 / 2 ^ 192) ≤ 1 / 2 ^ 164 := by
  rw [Nat.choose_two_right, ← NNReal.coe_le_coe]; norm_num
end Variants

/-! ## Levels, plain or packed -/
section Levels
variable {J Ξ Y A Γ T V : Type} [Fintype J] [Fintype Ξ] [Fintype A] [Fintype Γ] [Fintype T] [AddCommGroup V]
  [Module B V] {n : ℕ} {τ : B →+* B} {θ lam lam' : A → B}

/-- For any `Π`, claims and early values read the table through `view`, for example
its weighted cells. With `good f o` for "the fold of `f` is not in `𝒞`" this is `SoundAll`. -/
theorem early_any {Tb O₁ : Type} {T : Finset Tb} {ℒ : ℕ} (hT : #T ≤ ℒ) (view : Tb → V)
    {pin : Ξ → V → Y} {η εq εγ : ℝ≥0} (hp : KeepsRank B pin 1 η) {Rel : Tb → Prop}
    {early : Ξ → Y → Proto O₁} {holds : V → O₁ → Q → Prop} {rest : Ξ → Y → O₁ → Q → Γ → Proto O}
    {good : Tb → O → Prop} (h₁ : ∀ ξ υ f, ¬ Rel f → (early ξ υ).RBR fun o => Pr (holds (view f) o) ≤ εq)
    (h₂ : ∀ ξ υ o q f, ¬ (holds (view f) o q ∧ pin ξ (view f) = υ) →
      (Proto.coin εγ Γ (rest ξ υ o q)).RBR (good f)) :
    (Proto.coin (ℒ.choose 2 * η) Ξ fun ξ => .send Y fun υ => (early ξ υ).bind fun o =>
      .coin (εq + ℒ * εγ) (Q × Γ) fun c => (rest ξ υ o c.1 c.2).times ℒ).RBR
      fun o => ∀ f ∈ T, ¬ Rel f → good f o :=
  view_pinned hT view hp h₁ h₂

/-- `sound_early` in the same way. -/
theorem early_view [Fintype F] {ℒ Θ : ℕ} {η εq εm : ℝ≥0} (view : Table B J H → V)
    {pin : Ξ → V → Y}
    (hp : KeepsRank B pin 1 η) {pts : Q → Set Dom} (hq : LastRound pts Θ εq) {cf : Γ → A → F}
    (hm : Merges cf εm) (eqs : V → Prop) (pass : V → Dom → Prop)
    (idx : J → Fin n → Bool) (w : Ξ → Y → Q → A → (Fin n → Bool) → Dual F F[X])
    (tm : Ξ → Y → Q → A → T → Term F n) (v : Ξ → Y → Q → A → F)
    (h : ∀ ξ υ q f, Meets idx (w ξ υ q) (tm ξ υ q) (v ξ υ q) f →
      (eqs (view f) ∧ ∀ x ∈ pts q, pass (view f) x) ∧ pin ξ (view f) = υ) :
    SoundAll ℒ (fun f => eqs (view f) ∧ Θ < #{x | pass (view f) x}) (earlyDown ℒ η εq εm cf w tm v)
      (fun o j => eqw o.1 (idx j)) fun o => {h | o.2.1 h = o.2.2} :=
  view_early view hp hq hm eqs pass idx w tm v h

/-- **Coded samples** as early values: `τ₀ + 3` of them serve as `τ₀` uniform ones. -/
theorem coded_samples [Fintype F] {l τ₀ : ℕ} {cells : V →+ (Fin (l + 2) → Bool) → F}
    (hc : Function.Injective cells) {x : Fin (τ₀ + 3) → F} (hx : x.Injective) :
    KeepsRank B (fun (ξ : Fin (τ₀ + 3) → Fin l → F) f j =>
      ∑ u, eqw (Fin.cons (x j) (Fin.cons (x j ^ 2 + x j) (ξ j))) u * cells f u) 1
      ((l / Fintype.card F) ^ τ₀) := coded hc hx

/-- Columns of halves in the subfield are packed columns. -/
theorem packs_halves (hθ : ∀ a b, lam a * θ b + lam' a * τ (θ b) = if a = b then 1 else 0) {v : W × A → B}
    (hv : ∀ j, τ (v j) = v j) : Packs τ θ lam lam' v := fun j => by
  simp only [map_sum, map_mul, hv, mul_sum, ← sum_add_distrib, ← mul_assoc, ← add_mul, hθ]
  simp

/-- So are the columns that are computed from any symbols `u`, for example `(u, u + τ u)`. -/
theorem packs_symbols (h : ∑ a, θ a * lam a = 1) (h' : ∑ a, θ a * lam' a = 0) (u : W → B) :
    Packs τ θ lam lam' fun j : W × A => lam j.2 * u j.1 + lam' j.2 * τ (u j.1) := fun j => by
  simp only [mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul, h, h', one_mul, zero_mul, add_zero]

variable [FiniteDimensional B F]

/-- The list lemma for plain rows gives a level. -/
theorem level_plain (lv : PadRow F I W Ch Dom H) : ∃ L : Level F I W Ch Dom H,
    (L.μ, L.N, L.t, L.As, L.ℒ) = (lv.μ, lv.k + finrank B F * lv.μ + lv.t, lv.t, lv.As, lv.ℒ) ∧ L.ε = lv.ε ∧
      L.z = lv.z ∧ L.Z = lv.Z ∧ L.pr = lv.pr ∧ L.σ ≍ lv.σ ∧ (∀ v, L.ok v) ∧ L.fr = plainFr lv.σ lv.sol := by
  refine ⟨⟨_, _, _, finrank B F + lv.s + lv.d, _, _, lv.εz, _, lv.σ, _, _, _, fun _ => True, _, lv.hz,
    fun ζ h => (lv.hZ ζ h).1, ?_, fun O Mu hM U _ => ?_⟩, rfl, rfl, rfl, rfl, rfl, .rfl, fun _ => trivial, rfl⟩
  · rw [← add_assoc H]
    exact_mod_cast lv.hε
  · obtain ⟨Λ, -, h⟩ := pad_list lv.σ lv.hk lv.hz lv.hd lv.hA lv.hℒ hM (fun U o ζ hζ => lv.hC _ _
      ⟨_, fun _ => Mu o ζ, mask_ne lv.σ ζ, mask_deg lv.σ ζ, mask_root lv.σ (lv.hZ ζ hζ).2,
        fun _ => hM o ζ hζ, fun _ _ x => by simp [mul_sum, mul_left_comm]⟩) lv.sol
    exact ⟨Λ U, h U⟩

/-- The list lemma for packed rows gives a level of twice the height. -/
theorem level_packed (σ : Split B B I μ) {t d : ℕ} {εz ε : ℝ≥0} (hk : k ≤ μ * (H + s))
    (hD : ∀ x : Dom, τ x = x) (hσ : σ.sg.map τ = σ.sg) {z : Ch → W → B[X]}
    (hz : ∀ χ i, (z χ i).natDegree ≤ t) (hA : k + finrank B F * μ + t + 2 * (finrank B F * μ + d) ≤ As)
    (hℒ : pack Dom As (k + 2 * (finrank B F * μ + d)) ≤ ℒ)
    (hC : FirstRound (M := Unit) (Dom := Dom) Set.univ (fun χ (_ : Fin 1) => z χ)
      (k + finrank B F * μ + t) As (CommonDenom (k + finrank B F * μ) d) εz)
    {Z : Finset F} (hZ : ∀ ζ ∈ Z, IsGenerator B ζ)
    (hε : ℒ * ((H + 2 * (finrank B F + s + d) - 1 : ℕ) / #Z) + εz ≤ ε) (pr : Projection B H)
    (sol : Solver (k + finrank B F * μ) d Dom W Unit) : ∃ L : Level F I (W × A) Ch Dom H,
    (L.μ, L.N, L.t, L.As, L.ℒ) = (μ, k + finrank B F * μ + t, t, As, ℒ) ∧ L.ε = ε ∧
      (L.z = fun χ j => C (θ j.2) * z χ j.1) ∧ L.Z = Z ∧ L.pr = pr ∧ L.σ ≍ σ ∧
      L.ok = Packs τ θ lam lam' ∧ L.fr = packedFr σ sol τ θ lam lam' :=
  ⟨⟨μ, k + finrank B F * μ + t, t, 2 * (finrank B F + s + d), As, ℒ, εz, ε, σ, fun χ j => C (θ j.2) * z χ j.1,
    Z, pr, Packs τ θ lam lam', packedFr σ sol τ θ lam lam', fun χ j => (natDegree_C_mul_le _ _).trans (hz χ j.1), hZ, hε,
    fun _ _ hM V hV => packs_list σ hk hD hσ hz hA hℒ hC hM sol V hV⟩, rfl, rfl, rfl, rfl, rfl, .rfl, rfl, rfl⟩

omit [FiniteDimensional B F] in
/-- The table that a packed level extracts consists of halves of one table `g`. So `Π` has to be sound for such
tables only: take the relation "halves imply witness". -/
theorem packed_witness (L : Level F I (W × A) Ch Dom H) {σ : Split B B I μ} {d : ℕ}
    {sol : Solver k d Dom W Unit} (h : L.fr = packedFr σ sol τ θ lam lam') (hσ : L.σ.sg.map τ = L.σ.sg)
    (hb : ∀ u, (L.σ.b u : B[X]).map τ = L.σ.b u)
    (hpr : ∀ φ, (L.pr.pr φ : B[X]) = (φ.num /ₘ φ.denom) %ₘ X ^ H) (y' : O → W × A → F)
    (p : Late St (W × A) O F Ch Dom) (G : L.Row) : ∃ g : W × I → B[X], ∀ j u,
      (L.solve y' p G (j, u) : B[X]) = C (lam j.2) * g (j.1, u) + C (lam' j.2) * (g (j.1, u)).map τ := by
  simp only [Level.solve, h, packedFr]
  exact rd_halves L.σ hσ hb L.pr hpr lam lam' _ _

omit [FiniteDimensional B F] in
/-- With conjugate coefficients the halves lie over the fixed field. -/
theorem packed_subfield (hτ : ∀ x, τ (τ x) = x) (a : B) (g : B[X]) :
    (C a * g + C (τ a) * g.map τ).map τ = C a * g + C (τ a) * g.map τ := by
  ext n
  simp [hτ, add_comm]

omit [FiniteDimensional B F] in
/-- Such a table fits an oracle of symbols. -/
theorem packed_holds (L : Level F I (W × A) Ch Dom H) (hD : ∀ x : Dom, τ x = x)
    (hσ : L.σ.sg.map τ = L.σ.sg) (hb : ∀ u, (L.σ.b u : B[X]).map τ = L.σ.b u) {Col : Type}
    {sym : Col → W → B} (hs : sym.Surjective) {f : Table B ((W × A) × I) H} {g : W × I → B[X]}
    (h : ∀ j u, (f (j, u) : B[X]) = C (lam j.2) * g (j.1, u) + C (lam' j.2) * (g (j.1, u)).map τ) :
    L.Holds (fun c j => lam j.2 * sym c j.1 + lam' j.2 * τ (sym c j.1)) f := fun x => by
  obtain ⟨c, hc⟩ := hs fun i => ev (L.σ.asm fun u => g (i, u)) x
  refine ⟨c, funext fun j => ?_⟩
  have e : ∀ p : B[X], τ (ev p x) = ev (p.map τ) x := fun p => by
    simp only [ev, Algebra.algebraMap_self, RingHom.id_apply]
    conv_rhs => rw [← hD x]
    exact (eval_map_apply _ _).symm
  simp only [hc, e, h, Split.asm, Polynomial.map_sum, Polynomial.map_mul, hb, ← comp_eq_aeval, map_comp, hσ,
    add_comp, mul_comp, C_comp]
  simp only [ev_sum, ev_mul, ev_add, ev_C, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- `equations_early` for these levels. -/
theorem equations_level (lv : Level F I W Ch Dom H) (y' : O → W → F) (y'' : O → I → F)
    (Adm : O → Set F[X]) {H' t : ℕ} {idx : J → Fin n → Bool} (hi : idx.Injective)
    (read : Table B J H' →ₗ[B] lv.Row) (p : Late St W O F Ch Dom) (x : Fin t → Dom)
    (pin : A → Table B J H' →ₗ[B] F) (υ : A → F) (tm : Option (Fin t) ⊕ A → T → Term F n) :
    ∃ w v, ∀ f, Meets idx w tm v f ↔
      (lv.eqs y'' Adm p (read f) ∧ ∀ i, lv.pass y' p (read f) (x i)) ∧ ∀ a, pin a f = υ a :=
  level_equations lv y' y'' Adm hi read p x pin υ tm

section
variable [Fintype B] [Fintype F] (hB : Fintype.card B = 2 ^ 64) (hF : finrank B F = 3)
  (hD : ∀ x : Dom, τ x = x)
include hB hF hD

/-- Level 0 of the concrete parameters with packed rows; the round of `ζ` and `z` errs by at most 2^-174. -/
theorem built_packed0 (hn : #Dom = 2818048) (σ : Split B B I 512) (hσ : σ.sg.map τ = σ.sg)
    {Xb : Fin 12 → B[X]} (hX : LinearIndependent B Xb) (hd : ∀ j, (Xb j).natDegree ≤ 352)
    (pr : Projection B 104) (sol : Solver (53408 + finrank B F * 512) 352 Dom (Fin 32) Unit) :
    ∃ L : Level F I (Fin 32 × A) (Fin 12 → B × B) Dom 104,
      (L.μ, L.N, L.t, L.As, L.ℒ) = (512, 55296, 352, 407254, 209) ∧ L.ε = 1 / 2 ^ 174 ∧
      (L.z = fun χ j => C (θ j.2) * seedMult Xb id χ j.1) ∧
      L.Z = ({ζ | ζ ∉ Set.range (algebraMap B F)} : Finset F) ∧ L.pr = pr ∧ L.σ ≍ σ ∧
      L.ok = Packs τ θ lam lam' ∧ L.fr = packedFr σ sol τ θ lam lam' := by
  have := level_packed (s := 1) (εz := 1 / 2 ^ 214) (ε := 1 / 2 ^ 174) (As := 407254) (ℒ := 209) (θ := θ)
    (lam := lam) (lam' := lam') (Z := {ζ : F | ζ ∉ Set.range (algebraMap B F)}) σ (by norm_num) hD hσ
    (seedMult_deg hd id) (by rw [hF]; norm_num)
    (by rw [hF]; exact pack_johnson hn (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (round hX hd (by norm_num) (by norm_num) Function.injective_id σ (by rw [hF]; norm_num)
      (by rw [hF, hn]; exact built0.1) (by rw [hF, hn, hB]; exact built0.2.trans_eq (by norm_num)))
    (fun ζ h => gen_of_prime (hF ▸ Nat.prime_three) (mem_filter.1 h).2)
    (by rw [card_outside hB hF, hF, ← NNReal.coe_le_coe]; norm_num) pr sol
  rwa [show 53408 + finrank B F * 512 + 352 = 55296 by rw [hF]] at this

/-- Level 1 of the concrete parameters with packed rows; the round of `ζ` and `z` errs by at most 2^-179. -/
theorem built_packed1 (hn : #Dom = 475136) (σ : Split B B I 16) (hσ : σ.sg.map τ = σ.sg)
    {Xb : Fin 8 → B[X]} (hX : LinearIndependent B Xb) (hd : ∀ j, (Xb j).natDegree ≤ 7)
    (pr : Projection B 64) (sol : Solver (1024 + finrank B F * 16) 7 Dom (Fin 54) Unit) :
    ∃ L : Level F I (Fin 54 × A) (Fin 8 → B × B) Dom 64,
      (L.μ, L.N, L.t, L.As, L.ℒ) = (16, 1079, 7, 25729, 94) ∧ L.ε = 1 / 2 ^ 179 ∧
      (L.z = fun χ j => C (θ j.2) * seedMult Xb id χ j.1) ∧
      L.Z = ({ζ | ζ ∉ Set.range (algebraMap B F)} : Finset F) ∧ L.pr = pr ∧ L.σ ≍ σ ∧
      L.ok = Packs τ θ lam lam' ∧ L.fr = packedFr σ sol τ θ lam lam' := by
  have := level_packed (s := 0) (εz := 1 / 2 ^ 185) (ε := 1 / 2 ^ 179) (As := 25729) (ℒ := 94) (θ := θ)
    (lam := lam) (lam' := lam') (Z := {ζ : F | ζ ∉ Set.range (algebraMap B F)}) σ (by norm_num) hD hσ
    (seedMult_deg hd id) (by rw [hF]; norm_num)
    (by rw [hF]; exact pack_johnson hn (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (round hX hd (by norm_num) (by norm_num) Function.injective_id σ (by rw [hF]; norm_num)
      (by rw [hF, hn]; exact built1.1) (by rw [hF, hn, hB]; exact built1.2.trans_eq (by norm_num)))
    (fun ζ h => gen_of_prime (hF ▸ Nat.prime_three) (mem_filter.1 h).2)
    (by rw [card_outside hB hF, hF, ← NNReal.coe_le_coe]; norm_num) pr sol
  rwa [show 1024 + finrank B F * 16 + 7 = 1079 by rw [hF]] at this
end
end Levels

/-! ## The same as oracle proofs; compilation -/
section Oracle
variable {Pos Col Out J Cells Ξ Y A Γ T : Type} [Inhabited Col] [Fintype J] [Fintype Ξ] [Fintype A]
  [Fintype Γ] [Fintype T] {n : ℕ}

/-- **Compilation** for a proof whose labels, times the grinding factors `g`, are at most `ε`. -/
theorem compiled {Wit Str Lab Ext : Type} [Fintype Lab] [Fintype Ext] {g : ℝ≥0 → ℝ≥0} {ε : ℝ≥0}
    {ι : Iop Pos Col (Out × Prop)} {ext : Out → List (Pos → Col) → Wit} {Rel : Out → Wit → Prop}
    (h : Knows ι [] ext Rel) (hl : Labels (fun ε' => g ε' * ε' ≤ ε) ι)
    {fmt : ι.Format Str (Lab × Ext)} (hd : Decodes g ι fmt)
    (path : Pos → List Bool) {Inp : Type} [Fintype Inp] (tag : Inp → Query Col Lab (ℕ × Str)) {m : ℕ}
    {adv : Prog Inp (Lab × Ext)} (hn : adv.Bound m) :
    Pr (fun H : Inp → Lab × Ext => Fails ι fmt path ext Rel (adv.run tag H [])) ≤
      m * ε + 3 * m ^ 2 / (2 * Fintype.card Lab) :=
  knows_compiled h hl hd path tag hn

/-- One point in each of 43 strata of 2^16 points, or 43 independent points. -/
theorem built_strata0 (hn : #Dom = 2818048) :
    (∀ str : Fin 43 → Finset Dom, (Pairwise fun q q' => Disjoint (str q) (str q')) → (∀ q, #(str q) = 2 ^ 16) →
      LastRound (stratified str) 407253 ((407253 / 2818048) ^ 43)) ∧
    LastRound (fun x : Fin 43 → Dom => Set.range x) 407253 ((407253 / 2818048) ^ 43) :=
  ⟨fun str hd h T hT => (lastRound_strata str hd _ T hT).trans_eq (by simp only [h]; norm_num),
    fun T hT => (lastRound_independent 43 _ T hT).trans_eq (by rw [hn]; norm_num)⟩

/-- The same for 29 strata of 2^14 points. -/
theorem built_strata1 (hn : #Dom = 475136) :
    (∀ str : Fin 29 → Finset Dom, (Pairwise fun q q' => Disjoint (str q) (str q')) → (∀ q, #(str q) = 2 ^ 14) →
      LastRound (stratified str) 25728 ((25728 / 475136) ^ 29)) ∧
    LastRound (fun x : Fin 29 → Dom => Set.range x) 25728 ((25728 / 475136) ^ 29) :=
  ⟨fun str hd h T hT => (lastRound_strata str hd _ T hT).trans_eq (by simp only [h]; norm_num),
    fun T hT => (lastRound_independent 29 _ T hT).trans_eq (by rw [hn]; norm_num)⟩

/-- `t` disjoint strata of `m` points each. -/
def Strata {t : ℕ} (m : ℕ) (str : Fin t → Finset Dom) : Prop :=
  (Pairwise fun q q' => Disjoint (str q) (str q')) ∧ ∀ q, #(str q) = m

lemma strata_exist {t m : ℕ} (hn : #Dom = t * m) : ∃ str : Fin t → Finset Dom, Strata m str := by
  let e : Fin t × Fin m ≃ Dom := Fintype.equivOfCardEq (by simp [hn])
  refine ⟨fun q => univ.image fun i => e (q, i), fun q q' h => disjoint_left.2 fun x hx hx' => ?_, fun q => ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    obtain ⟨j, -, hj⟩ := mem_image.1 hx'
    exact h (congrArg Prod.fst (e.injective hj)).symm
  · rw [card_image_of_injective _ fun i j h => congrArg Prod.snd (e.injective h), card_univ, Fintype.card_fin]

/-- Words of `d` bits name each point of a stratum exactly once. -/
theorem strata_words {t d : ℕ} {str : Fin t → Finset Dom} (h : Strata (2 ^ d) str) (q : Fin t) :
    Nonempty ((Fin d → Bool) ≃ str q) :=
  ⟨Fintype.equivOfCardEq (by simp [h.2 q])⟩

variable [FiniteDimensional B F]

/-- A one-row level, plain or packed, at any depth, on top of any oracle proof. -/
theorem oracle_level (lv : Level F I W Ch Dom H) (pos : Dom → Pos) {row : Col → W → B}
    (hok : ∀ c, lv.ok (row c)) {ι : St → Iop Pos Col O} {y' : O → W → F} {y'' : O → I → F} {Adm : O → Set F[X]}
    {Rel : St → Table B (W × I) H → Prop} {Us : List (Pos → Col)}
    (s : ∀ U st, ∃ π, (ι st).Runs (Us ++ [U]) π ∧
      SoundAll lv.ℒ (Rel st) π (fun o j => y' o j.1 * y'' o j.2) Adm)
    (read : Cells → lv.Row) {next : lv.Clear St O → Iop Pos Col (Out × Prop)}
    {ext : Out → List (Pos → Col) → Cells} (h : ∀ U t, Knows (next t) (Us ++ [U]) ext fun _ f =>
      lv.Valid y' y'' Adm (lv.state pos row U t) (read f)) :
    Knows (lv.iop ι next) Us (fun o Vs => lv.solve y' (lv.state pos row (Vs[Us.length]?.getD default) o.1)
      (read (ext o.2 Vs))) fun o => Rel o.1.1 :=
  iop_over lv pos hok s read h

/-- Its completeness. -/
theorem oracle_level_complete (lv : Level F I W Ch Dom H) (hk : lv.μ * H + finrank B F * lv.μ + lv.t ≤ lv.N)
    {pos : Dom → Pos} (hpos : pos.Injective) {row : Col → W → B}
    {ι : St → Iop Pos Col O} {y' : O → W → F} {y'' : O → I → F} {Adm : O → Set F[X]}
    {Us : List (Pos → Col)} (st : St) (f : Table B (W × I) H) (hf : lv.Holds row f)
    (s : ∀ U, ∃ π, (ι st).Runs (Us ++ [U]) π ∧
      π.Complete fun o => fold (fun j => y' o j.1 * y'' o j.2) (fun j => (f j : B[X])) ∈ Adm o)
    {next : lv.Clear St O → Iop Pos Col (Out × Prop)}
    (h : ∀ U t G, lv.eqs y'' Adm (lv.state pos row U t) G → (∀ x, lv.pass y' (lv.state pos row U t) G x) →
      ((next t).toProto (Us ++ [U])).Complete fun o => o.1.2) :
    ((lv.iop ι next).toProto Us).Complete fun o => o.1.1.1.1 = st ∧ o.1.2 :=
  iop_over_complete lv hk hpos st f hf s h

variable {W' Ch' Q' A' Γ' T' : Type} [Fintype F] [Fintype W'] [Fintype Ch'] [Fintype Q'] [Fintype A']
  [Fintype Γ'] [Fintype T'] {Dom' : Finset B} {H' H'' a b : ℕ}
  (lv : Level F I W Ch Dom H) (lv' : Level F (Fin b → Bool) W' Ch' Dom' H')
  (pos : Dom → Pos) (col : Col → W → B) (pos' : Dom' → Pos) (col' : Col → W' → B)
  {π : St → Proto O} {y' : O → W → F} {y'' : O → I → F} {Adm : O → Set F[X]}
  {Rel : St → Table B (W × I) H → Prop} {η εq εm εq' εm' : ℝ≥0}
  {V : Type} [AddCommGroup V] [Module B V] {view : Table B (W' × (Fin b → Bool)) H' → V}
  {read : V → lv.Row} {row : W' → Fin a → Bool} {pin : Ξ → V → Y}
  {pts : Q → List Dom} {cf : Γ → A → F}
  {w : Late St W O F Ch Dom → Ξ → Y → Q → A → (Fin (a + b) → Bool) → Dual F F[X]}
  {tm : Late St W O F Ch Dom → Ξ → Y → Q → A → T → Term F (a + b)}
  {v : Late St W O F Ch Dom → Ξ → Y → Q → A → F}
  {read' : Table B J H'' → lv'.Row} {idx : J → Fin n → Bool} {pts' : Q' → List Dom'} {cf' : Γ' → A' → F}
  {w' : Late Unit W' (End F (a + b)) F Ch' Dom' → Q' → A' → (Fin n → Bool) → Dual F F[X]}
  {tm' : Late Unit W' (End F (a + b)) F Ch' Dom' → Q' → A' → T' → Term F n}
  {v' : Late Unit W' (End F (a + b)) F Ch' Dom' → Q' → A' → F}

/-- The labels of the tower of two levels. -/
theorem two_labels {P : ℝ≥0 → Prop} (hπ : ∀ st, Labels P (.lift (π st) : Iop Pos Col O)) (h₀ : P lv.ε)
    (h₁ : P (lv'.ℒ.choose 2 * η)) (h₂ : P (εq + lv'.ℒ * εm)) (h₃ : P (lv'.ℒ * (2 / Fintype.card F)))
    (h₄ : P lv'.ε) (h₅ : P (εq' + εm')) (h₆ : P (2 / Fintype.card F)) :
    Labels P (twoIop lv lv' pos col pos' col' π η εq εm pts cf w tm v H'' idx εq' εm' pts' cf' w' tm' v') :=
  fun st => labels_bind (hπ st) fun _ _ => ⟨h₀, fun _ => labels_bind (fun _ => labels_bind
    ⟨h₁, fun _ _ => ⟨h₂, fun _ => labels_bind (labels_read _ _) fun _ =>
      labels_times (labels_map (labels_cube h₃ _ _ _))⟩⟩ fun _ _ => ⟨h₄, fun _ => labels_bind
    (fun _ => ⟨h₅, fun _ => labels_bind (labels_read _ _) fun _ =>
      labels_map (labels_map (labels_cube h₆ _ _ _))⟩) fun _ => trivial⟩) fun _ => trivial⟩

/-- Completeness of the tower, if honest tables meet the equations. The first oracle depends on the table alone,
and serves every statement whose outer protocol the table completes. -/
theorem two_complete
    (e : ∀ p ξ υ q f, (lv.eqs y'' Adm p (read (view f)) ∧ ∀ x ∈ pts q, lv.pass y' p (read (view f)) x) ∧
      pin ξ (view f) = υ →
      Meets (fun j => Fin.append (row j.1) j.2) (w p ξ υ q) (tm p ξ υ q) (v p ξ υ q) f)
    (e' : ∀ p q f, (lv'.eqs (colW a) (fun o => {h | o.2.1 h = o.2.2}) p (read' f) ∧
      ∀ x ∈ pts' q, lv'.pass (rowW b row) p (read' f) x) → Meets idx (w' p q) (tm' p q) (v' p q) f)
    (hk : lv.μ * H + finrank B F * lv.μ + lv.t ≤ lv.N) (hk' : lv'.μ * H' + finrank B F * lv'.μ + lv'.t ≤ lv'.N)
    (i₁ : pos.Injective) (i₂ : pos'.Injective) (s₃ : ∀ G, ∃ f, read (view f) = G ∧ lv'.Holds col' f)
    (s₄ : read'.Surjective) (f : Table B (W × I) H) (hf : lv.Holds col f) : ∃ U, ∀ st,
    ((π st).Complete fun o => fold (fun j => y' o j.1 * y'' o j.2) (fun j => (f j : B[X])) ∈ Adm o) →
    ((afterCommit (twoIop lv lv' pos col pos' col' π η εq εm pts cf w tm v H'' idx εq' εm' pts' cf' w' tm'
      v')).toProto [U]).Complete fun o => o.1.1.1.1 = st ∧ o.1.2 :=
  two_once lv lv' pos col pos' col' e e' hk hk' i₁ i₂ s₃ s₄ f hf

variable (hok : ∀ c, lv.ok (col c)) (hok' : ∀ c, lv'.ok (col' c))
  (hp : KeepsRank B pin 1 η) (hq : LastRound (fun q => {x | x ∈ pts q}) (lv.As - 1) εq)
  (hm : Merges cf εm) (hq' : LastRound (fun q => {x | x ∈ pts' q}) (lv'.As - 1) εq') (hm' : Merges cf' εm')
  (e : ∀ p ξ υ q f, Meets (fun j => Fin.append (row j.1) j.2) (w p ξ υ q) (tm p ξ υ q) (v p ξ υ q) f →
    (lv.eqs y'' Adm p (read (view f)) ∧ ∀ x ∈ pts q, lv.pass y' p (read (view f)) x) ∧
      pin ξ (view f) = υ)
  (e' : ∀ p q f, Meets idx (w' p q) (tm' p q) (v' p q) f →
    lv'.eqs (colW a) (fun o => {h | o.2.1 h = o.2.2}) p (read' f) ∧
      ∀ x ∈ pts' q, lv'.pass (rowW b row) p (read' f) x)
include hok hok' hp hq hm hq' hm' e e'

/-- Knowledge soundness of the tower, round by round, if the equations imply the checks. The extracted table lies in
a list of at most ℒ tables that the first oracle fixes. -/
theorem two_knows (s : ∀ st, SoundAll lv.ℒ (Rel st) (π st) (fun o j => y' o j.1 * y'' o j.2) Adm) :
    KnowsListed lv.ℒ
      (twoIop lv lv' pos col pos' col' π η εq εm pts cf w tm v H'' idx εq' εm' pts' cf' w' tm' v') []
      (twoExt lv lv' pos col pos' col' y' row (read ∘ view) read') fun o => Rel o.1.1 :=
  two_listed lv lv' pos col pos' col' hok hok' hp hq hm hq' hm' e e' s

/-- **The concrete parameters in the random oracle model**: 20 and 18 bits of grinding at the two rounds of points,
none elsewhere. Failure means an accepted proof whose extracted table is outside the list that the first root
fixes, or is no witness. `built_closed` meets the hypotheses, except `s`, `hπ` and `Decodes`. -/
theorem built_compiled (hF : Fintype.card F = 2 ^ 192) (h₀ : lv.ε ≤ 1 / 2 ^ 140) (h₁ : lv'.ε ≤ 1 / 2 ^ 140)
    (hℒ : lv'.ℒ = 94) (hη : η ≤ 2 ^ 16 / 2 ^ 192) (h₂ : εq = (407253 / 2818048) ^ 43)
    (h₃ : εq' = (25728 / 475136) ^ 29) (h₄ : εm ≤ 2 ^ 10 / 2 ^ 192) (h₅ : εm' ≤ 2 ^ 10 / 2 ^ 192)
    (s : ∀ st, SoundAll lv.ℒ (Rel st) (π st) (fun o j => y' o j.1 * y'' o j.2) Adm)
    (hπ : ∀ st, Labels (· ≤ 1 / 2 ^ 140) (.lift (π st) : Iop Pos Col O))
    {Str Lab Ext Inp : Type} [Fintype Lab] [Fintype Ext] [Fintype Inp] (path : Pos → List Bool)
    (tag : Inp → Query Col Lab (ℕ × Str)) :
    let ι := twoIop lv lv' pos col pos' col' π η εq εm pts cf w tm v H'' idx εq' εm' pts' cf' w' tm' v'
    ∃ 𝒯 : (Pos → Col) → Finset (Table B (W × I) H), (∀ U, #(𝒯 U) ≤ lv.ℒ) ∧
    ∀ (m : ℕ) (adv : Prog Inp (Lab × Ext)), adv.Bound m → ∀ fmt : ι.Format Str (Lab × Ext),
      Decodes (fun ε => if ε = εq + lv'.ℒ * εm then 1 / 2 ^ 20
        else if ε = εq' + εm' then 1 / 2 ^ 18 else 1) ι fmt →
      Pr (fun H : Inp → Lab × Ext => Fails ι fmt path (fun o Us => (Us[0]?.getD default,
          twoExt lv lv' pos col pos' col' y' row (read ∘ view) read' o Us))
        (fun o w => w.2 ∈ 𝒯 w.1 ∧ Rel o.1.1 w.2) (adv.run tag H [])) ≤
        m / 2 ^ 140 + 3 * m ^ 2 / (2 * Fintype.card Lab) := by
  intro ι
  obtain ⟨𝒯, c, k⟩ := two_knows lv lv' pos col pos' col' hok hok' hp hq hm hq' hm' e e' s
  refine ⟨𝒯, c, fun m adv hn fmt hd => ?_⟩
  have a1 : εq + lv'.ℒ * εm ≤ 1 / 2 ^ 120 := (add_le_add h₂.le (mul_le_mul_right h₄ _)).trans (by
    rw [hℒ, ← NNReal.coe_le_coe]; norm_num)
  have a2 : εq' + εm' ≤ 1 / 2 ^ 122 := (add_le_add h₃.le h₅).trans (by
    rw [← NNReal.coe_le_coe]; norm_num)
  have := compiled (ε := 1 / 2 ^ 140) k
    (Labels.mono (two_labels lv lv' pos col pos' col'
      (P := fun ε => ε ≤ 1 / 2 ^ 140 ∨ ε = εq + lv'.ℒ * εm ∨ ε = εq' + εm')
      (fun st => (hπ st).mono fun _ => .inl) (.inl h₀) (.inl ((mul_le_mul_right hη _).trans (by
        rw [hℒ, Nat.choose_two_right, ← NNReal.coe_le_coe]; norm_num))) (.inr (.inl rfl))
      (.inl (by rw [hℒ, hF, ← NNReal.coe_le_coe]; norm_num)) (.inl h₁) (.inr (.inr rfl))
      (.inl (by rw [hF, ← NNReal.coe_le_coe]; norm_num))) fun ε h => by
      split_ifs with b1 b2
      · exact (mul_le_mul_right (b1 ▸ a1) _).trans (by rw [← NNReal.coe_le_coe]; norm_num)
      · exact (mul_le_mul_right (b2 ▸ a2) _).trans (by rw [← NNReal.coe_le_coe]; norm_num)
      · simpa [b1, b2] using h) hd path tag hn
  refine this.trans_eq ?_
  push_cast
  ring

/-- The level `L` packs the rows `u` and `u + τ u`. Its multipliers come from the seeds for `Xb`, it draws `ζ` from all
of `F` outside `B`, and its extractor solves for the symbols and keeps the polynomial part. -/
def PackedSeeds {B F I : Type} [Field B] [Field F] [Algebra B F] [Fintype I] {w ρ H : ℕ}
    [Fintype (Fin ρ → B × B)] {Dom : Finset B} (τ : B →+* B) (Xb : Fin ρ → B[X]) (k d : ℕ)
    (L : Level F I (Fin w × Fin 2) (Fin ρ → B × B) Dom H) : Prop :=
  (L.z = fun χ j => C (![1, 0] j.2) * seedMult Xb id χ j.1) ∧
  (∀ ζ, ζ ∈ L.Z ↔ ζ ∉ Set.range (algebraMap B F)) ∧ #L.Z = 2 ^ 192 - 2 ^ 64 ∧
  (∀ x : Dom, τ x = x) ∧ (L.σ.sg.map τ = L.σ.sg ∧ ∀ u, (L.σ.b u : B[X]).map τ = L.σ.b u) ∧
  (∀ φ, (L.pr.pr φ : B[X]) = (φ.num /ₘ φ.denom) %ₘ X ^ H) ∧
  L.ok = Packs τ ![1, 0] (fun _ => 1) ![0, 1] ∧
  ∃ sol : Solver k d Dom (Fin w) Unit, L.fr = packedFr L.σ sol τ ![1, 0] (fun _ => 1) ![0, 1]

/-- The tower at the concrete parameters: fields of sizes `2^64` and `2^192`, an involution `τ ≠ id`, the two packed
levels with `X_j = X^(32 j)` and `X^j`, distinct bits for the rows, linear readings of the two rows that are handed
down, and merging by powers of one coin. -/
def Concrete {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F] (τ : B →+* B)
    {Dom Dom' : Finset B} (lv : Level F (Fin 9 → Bool) (Fin 32 × Fin 2) (Fin 12 → B × B) Dom 104)
    (lv' : Level F (Fin 4 → Bool) (Fin 54 × Fin 2) (Fin 8 → B × B) Dom' 64)
    (row : Fin 54 × Fin 2 → Fin 7 → Bool) (view : Table B ((Fin 54 × Fin 2) × (Fin 4 → Bool)) 64 → lv.Row)
    (read' : Table B (Fin 11 → Bool) 1 → lv'.Row) (cf : F → Option (Fin 43) ⊕ Unit → F)
    (cf' : F → Option (Fin 29) ⊕ Empty → F) : Prop :=
  (Fintype.card B = 2 ^ 64 ∧ Fintype.card F = 2 ^ 192 ∧ finrank B F = 3 ∧ (∀ b, τ (τ b) = b) ∧ (∃ b, τ b ≠ b) ∧
    #Dom = 2818048 ∧ #Dom' = 475136) ∧
  ((lv.μ, lv.N, lv.t, lv.As, lv.ℒ) = (512, 55296, 352, 407254, 209) ∧ lv.ε = 1 / 2 ^ 174 ∧
    PackedSeeds τ (fun j => X ^ (32 * j : ℕ)) (53408 + finrank B F * 512) 352 lv) ∧
  ((lv'.μ, lv'.N, lv'.t, lv'.As, lv'.ℒ) = (16, 1079, 7, 25729, 94) ∧ lv'.ε = 1 / 2 ^ 179 ∧
    PackedSeeds τ (fun j => X ^ (j : ℕ)) (1024 + finrank B F * 16) 7 lv') ∧
  row.Injective ∧
  (∃ rd : Table B (Fin 54 × (Fin 4 → Bool)) 64 →ₗ[B] lv.Row, Function.Bijective rd ∧
    ∀ f, view f = rd fun j => f ((j.1, 0), j.2)) ∧
  (∃ rd : Table B (Fin 11 → Bool) 1 →ₗ[B] lv'.Row, Function.Surjective rd ∧ read' = rd) ∧
  (∃ e : Option (Fin 43) ⊕ Unit ≃ Fin 45, cf = fun γ a => γ ^ (e a : ℕ)) ∧
  ∃ e : Option (Fin 29) ⊕ Empty ≃ Fin 30, cf' = fun γ a => γ ^ (e a : ℕ)

omit hok hok' hp hq hm hq' hm' e e' in
/-- Non-vacuity: the hypotheses of `built_compiled` and `two_complete` hold together for a `Concrete` tower, except
those on the outer protocol and the format. Both levels are packed, with the rows `u` and `u + τ u`; a column has 54 symbols.
Each round of points draws one point in each stratum. -/
theorem built_closed : ∃ (B F : Type) (_ : Field B) (_ : Field F) (_ : Algebra B F)
    (_ : Fintype B) (_ : Fintype F) (τ : B →+* B) (Dom Dom' : Finset B)
    (lv : Level F (Fin 9 → Bool) (Fin 32 × Fin 2) (Fin 12 → B × B) Dom 104)
    (lv' : Level F (Fin 4 → Bool) (Fin 54 × Fin 2) (Fin 8 → B × B) Dom' 64)
    (row : Fin 54 × Fin 2 → Fin 7 → Bool) (view : Table B ((Fin 54 × Fin 2) × (Fin 4 → Bool)) 64 → lv.Row)
    (read' : Table B (Fin 11 → Bool) 1 → lv'.Row) (cf : F → Option (Fin 43) ⊕ Unit → F)
    (cf' : F → Option (Fin 29) ⊕ Empty → F) (str : Fin 43 → Finset Dom) (str' : Fin 29 → Finset Dom'),
    let col := fun (c : Fin 54 → B) (j : Fin 32 × Fin 2) =>
      1 * c (j.1.castLE (by norm_num)) + ![0, 1] j.2 * τ (c (j.1.castLE (by norm_num)))
    let col' := fun (c : Fin 54 → B) (j : Fin 54 × Fin 2) => 1 * c j.1 + ![0, 1] j.2 * τ (c j.1)
    Concrete τ lv lv' row view read' cf cf' ∧ Strata (2 ^ 16) str ∧ Strata (2 ^ 14) str' ∧
    (∀ c, lv.ok (col c)) ∧ (∀ c, lv'.ok (col' c)) ∧
    KeepsRank B (fun (ξ : F) (G : lv.Row) => aeval ξ G.1) 1 (55295 / 2 ^ 192) ∧
    LastRound (fun q : ∀ j, str j => {x | x ∈ List.ofFn fun j => (q j : Dom)}) (lv.As - 1)
      ((407253 / 2818048) ^ 43) ∧
    LastRound (fun q : ∀ j, str' j => {x | x ∈ List.ofFn fun j => (q j : Dom')}) (lv'.As - 1)
      ((25728 / 475136) ^ 29) ∧
    Merges cf (44 / 2 ^ 192) ∧ Merges cf' (29 / 2 ^ 192) ∧
    (∀ (St O : Type) y' y'' Adm (p : Late St _ O F _ Dom) (ξ υ : F) (q : Fin 43 → Dom)
      (tm : Option (Fin 43) ⊕ Unit → T → Term F (7 + 4)), ∃ w v, ∀ f,
      Meets (fun j => Fin.append (row j.1) j.2) w tm v f ↔ (lv.eqs y'' Adm p (view f) ∧
        ∀ x ∈ List.ofFn q, lv.pass y' p (view f) x) ∧ aeval ξ (view f).1 = υ) ∧
    (∀ (p : Late Unit _ (End F (7 + 4)) F _ Dom') (q : Fin 29 → Dom')
      (tm : Option (Fin 29) ⊕ Empty → T → Term F 11), ∃ w v, ∀ f, Meets id w tm v f ↔
      lv'.eqs (colW 7) (fun o => {h | o.2.1 h = o.2.2}) p (read' f) ∧
        ∀ x ∈ List.ofFn q, lv'.pass (rowW 4 row) p (read' f) x) ∧
    (∀ G, ∃ f, view f = G ∧ lv'.Holds col' f) ∧ read'.Surjective ∧
    ∀ f (g : _ → B[X]), (∀ j u, (f (j, u) : B[X]) = C 1 * g (j.1, u) + C (![0, 1] j.2) * (g (j.1, u)).map τ) →
      lv.Holds col f := by
  obtain ⟨B, F, _, _, _, _, _, hB, hF⟩ := fields_exist
  have hF' : Fintype.card F = 2 ^ 192 := by rw [Module.card_eq_pow_finrank (K := B), hB, hF, ← pow_mul]
  obtain ⟨τ, t0, t1, t2⟩ := conj_exists hB
  obtain ⟨Dom, d1, hn⟩ := exists_subset_card_eq (n := 2818048) (le_of_le_of_eq (by norm_num) t1.symm)
  obtain ⟨Dom', d2, hn'⟩ := exists_subset_card_eq (n := 475136) (le_of_le_of_eq (by norm_num) t1.symm)
  have hD : ∀ x : Dom, τ x = x := fun x => (mem_filter.1 (d1 x.2)).2
  have hD' : ∀ x : Dom', τ x = x := fun x => (mem_filter.1 (d2 x.2)).2
  obtain ⟨σ, s1⟩ := split_fixed B (Fin 9 → Bool) (μ := 512) (by simp) (by norm_num)
  obtain ⟨σ', s2⟩ := split_fixed B (Fin 4 → Bool) (μ := 16) (by simp) (by norm_num)
  obtain ⟨lv, a1, a2, a5, a6, a7, a3, a4, a8⟩ := built_packed0 (θ := ![1, 0]) (lam := fun _ => 1)
    (lam' := ![0, 1]) hB hF hD hn σ (s1 τ).1 (powers_indep 12 (c := 32) (by norm_num))
    (fun j => by rw [natDegree_X_pow]; omega) (projection_at_infinity B _).choose (solver_exists _ _).some
  obtain ⟨lv', b1, b2, b5, b6, b7, b3, b4, b8⟩ := built_packed1 (θ := ![1, 0]) (lam := fun _ => 1)
    (lam' := ![0, 1]) hB hF hD' hn' σ' (s2 τ).1 (Xb := fun j => X ^ (j : ℕ))
    (by simpa using powers_indep (B := B) 8 one_pos)
    (fun j => by rw [natDegree_X_pow]; omega) (projection_at_infinity B _).choose (solver_exists _ _).some
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 54 × Fin 2) (β := Fin 7 → Bool) (by simp)
  have a := a1
  have b := b1
  simp only [Prod.mk.injEq] at a b
  have fx : ∀ {I : Type} {μ μ' : ℕ} {σ : Split B B I μ} {σ' : Split B B I μ'}, μ = μ' → σ ≍ σ' →
      (σ'.sg.map τ = σ'.sg ∧ ∀ u, (σ'.b u : B[X]).map τ = σ'.b u) →
      σ.sg.map τ = σ.sg ∧ ∀ u, (σ.b u : B[X]).map τ = σ.b u := by
    rintro _ _ _ _ _ rfl rfl h
    exact h
  have f1 := fx a.1 a3 (s1 τ)
  have f2 := fx b.1 b3 (s2 τ)
  have fy : ∀ {I W : Type} {Dom : Finset B} {μ μ' k d : ℕ} {σ : Split B B I μ} {σ' : Split B B I μ'}
      {sol : Solver k d Dom W Unit}, μ = μ' → σ ≍ σ' →
      packedFr (F := F) σ' sol τ ![1, 0] (fun _ => 1) ![0, 1] = packedFr σ sol τ ![1, 0] (fun _ => 1) ![0, 1] := by
    rintro _ _ _ _ _ _ _ _ _ _ rfl rfl
    rfl
  have g1 : PackedSeeds τ (fun j => X ^ (32 * j : ℕ)) (53408 + finrank B F * 512) 352 lv :=
    ⟨a5, fun ζ => by rw [a6]; exact mem_filter.trans (and_iff_right (mem_univ _)),
      (congrArg card a6).trans (card_outside hB hF), hD, f1, a7 ▸ (projection_at_infinity B _).choose_spec,
      a4, _, a8.trans (fy a.1 a3)⟩
  have g2 : PackedSeeds τ (fun j => X ^ (j : ℕ)) (1024 + finrank B F * 16) 7 lv' :=
    ⟨b5, fun ζ => by rw [b6]; exact mem_filter.trans (and_iff_right (mem_univ _)),
      (congrArg card b6).trans (card_outside hB hF), hD', f2, b7 ▸ (projection_at_infinity B _).choose_spec,
      b4, _, b8.trans (fy b.1 b3)⟩
  obtain ⟨read, hr⟩ := LevelStatements.rows_cells (B := B) (J := Fin 54 × (Fin 4 → Bool)) (H := 64) (N := lv.N) (by
    rw [a.2.1, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
    norm_num)
  obtain ⟨read', hr'⟩ := LevelStatements.rows_cells (B := B) (J := Fin 11 → Bool) (H := 1) (N := lv'.N) (by
    rw [b.2.1, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]; norm_num)
  have hb : Function.Bijective read := ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [finrank_pi_fintype, finrank_eq_card_basis (degreeLT.basis B _),
      finrank_eq_card_basis (degreeLT.basis B _), a.2.1]
    simp)).2 hr, hr⟩
  let view : Table B ((Fin 54 × Fin 2) × (Fin 4 → Bool)) 64 →ₗ[B] lv.Row :=
    read ∘ₗ LinearMap.funLeft B _ fun j => ((j.1, 0), j.2)
  have hi : Function.Injective fun j : (Fin 54 × Fin 2) × (Fin 4 → Bool) => Fin.append (ι j.1) j.2 :=
    (Fin.appendEquiv 7 4).injective.comp (ι.injective.prodMap Function.injective_id)
  have m1 := powers_any (F := F) (Fintype.equivFinOfCardEq (α := Option (Fin 43) ⊕ Unit) (n := 45) (by simp))
  have m2 := powers_any (F := F) (Fintype.equivFinOfCardEq (α := Option (Fin 29) ⊕ Empty) (n := 30) (by simp))
  have k1 := value_pin (F := F) (read := (LinearMap.id : lv.Row →ₗ[B] _)) Function.injective_id
  obtain ⟨str, hs⟩ := strata_exist (t := 43) (m := 2 ^ 16) (hn.trans (by norm_num))
  obtain ⟨str', hs'⟩ := strata_exist (t := 29) (m := 2 ^ 14) (hn'.trans (by norm_num))
  refine ⟨B, F, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, τ, Dom, Dom', lv, lv', ι, view, read', _, _, str, str',
    ⟨⟨hB, hF', hF, t0, t2, hn, hn'⟩, ⟨a1, a2, g1⟩, ⟨b1, b2, g2⟩, ι.injective, ⟨read, hb, fun _ => rfl⟩,
      ⟨read', hr', rfl⟩,
      ⟨Fintype.equivFinOfCardEq (α := Option (Fin 43) ⊕ Unit) (n := 45) (by simp), rfl⟩,
      Fintype.equivFinOfCardEq (α := Option (Fin 29) ⊕ Empty) (n := 30) (by simp), rfl⟩, hs, hs',
    fun c => a4 ▸ packs_symbols (by simp) (by simp) fun i : Fin 32 => c (i.castLE (by norm_num)),
    fun c => b4 ▸ packs_symbols (by simp) (by simp) c, by convert k1 using 1; rw [a.2.1, hF']; norm_num, ?_, ?_,
    by convert m1 using 1; rw [hF']; norm_num, by convert m2 using 1; rw [hF']; norm_num,
    fun _ _ y' y'' Adm p ξ υ q tm => ?_, fun p q tm => ?_, fun G => ?_, hr', fun f g h =>
    packed_holds lv hD f1.1 f1.2 (lam := fun _ => 1) (sym := fun (c : Fin 54 → B) i => c (i.castLE (by norm_num)))
      ((Fin.castLE_injective (by norm_num)).surjective_comp_right) h⟩
  · rw [a.2.2.2.1]; simp only [List.mem_ofFn', Set.ofPred_mem_eq]; exact (built_strata0 hn).1 str hs.1 hs.2
  · rw [b.2.2.2.1]; simp only [List.mem_ofFn', Set.ofPred_mem_eq]; exact (built_strata1 hn').1 str' hs'.1 hs'.2
  · have := level_equations lv y' y'' Adm hi view p q
      (fun _ : Unit => (aeval ξ).toLinearMap ∘ₗ Submodule.subtype _ ∘ₗ view) (fun _ => υ) tm
    simp only [forall_const] at this
    simp only [List.forall_mem_ofFn_iff]
    convert this
    rfl
  · have := level_equations lv' (rowW 4 ι) (colW 7) (fun o => {h | o.2.1 h = o.2.2})
      Function.injective_id read' p q (A := Empty) Empty.elim Empty.elim tm
    simp only [IsEmpty.forall_iff, and_true] at this
    simp only [List.forall_mem_ofFn_iff]
    convert this
  · obtain ⟨g, rfl⟩ := hr G
    refine ⟨fun j => ⟨C 1 * (g (j.1.1, j.2) : B[X]) + C (![0, 1] j.1.2) * (g (j.1.1, j.2) : B[X]).map τ,
      mem_degreeLT.2 (deg_add_lt (deg_mul_lt (natDegree_C _).le (mem_degreeLT.1 (g _).2) le_rfl)
        (deg_mul_lt (natDegree_C _).le (by rw [degree_map]; exact mem_degreeLT.1 (g _).2) le_rfl))⟩,
      congrArg read (funext fun j => Subtype.ext (by simp)), packed_holds lv' hD' f2.1 f2.2
        (lam := fun _ => 1) Function.surjective_id (g := fun j => g j) fun _ _ => rfl⟩

/-- A linear claim with product weights on a table: row weights, column weights, a functional and a value. -/
abbrev Opening (F : Type) [Field F] : Type := (Fin 32 × Fin 2 → F) × ((Fin 9 → Bool) → F) × Dual F F[X] × F

/-- The claim is true of the table. -/
def Opening.Holds {B F : Type} [Field B] [Field F] [Algebra B F] (c : Opening F)
    (f : Table B ((Fin 32 × Fin 2) × (Fin 9 → Bool)) 104) : Prop :=
  c.2.2.1 (fold (fun j => c.1 j.1 * c.2.1 j.2) fun j => (f j : B[X])) = c.2.2.2

omit hok hok' hp hq hm hq' hm' e e' in
/-- **An opening at the concrete parameters.** The tower is `twoIop` on `Concrete` levels, which opens one column in each
of 43 and of 29 strata, and its equations say exactly the checks, the tests at the points and the early value. The prover
commits, then names a linear claim. The root fixes a list of at most 209 tables, and an accepted claim is true of one of them. One oracle for a table of halves serves all
the claims that are true of it. -/
theorem built_opening : ∃ (B F : Type) (_ : Field B) (_ : Field F) (_ : Algebra B F) (_ : Fintype B) (_ : Fintype F)
    (τ : B →+* B) (_ : Inhabited (Fin 54 → B)) (Dom Dom' : Finset B)
    (lv : Level F (Fin 9 → Bool) (Fin 32 × Fin 2) (Fin 12 → B × B) Dom 104)
    (lv' : Level F (Fin 4 → Bool) (Fin 54 × Fin 2) (Fin 8 → B × B) Dom' 64)
    (row : Fin 54 × Fin 2 → Fin 7 → Bool) (view : Table B ((Fin 54 × Fin 2) × (Fin 4 → Bool)) 64 → lv.Row)
    (read' : Table B (Fin 11 → Bool) 1 → lv'.Row) (cf : F → Option (Fin 43) ⊕ Unit → F)
    (cf' : F → Option (Fin 29) ⊕ Empty → F) (str : Fin 43 → Finset Dom) (str' : Fin 29 → Finset Dom')
    (w : _) (v : _ → F → F → _) (w' : _) (v' : _),
    let col := fun (c : Fin 54 → B) (j : Fin 32 × Fin 2) =>
      1 * c (j.1.castLE (by norm_num)) + ![0, 1] j.2 * τ (c (j.1.castLE (by norm_num)))
    let col' := fun (c : Fin 54 → B) (j : Fin 54 × Fin 2) => 1 * c j.1 + ![0, 1] j.2 * τ (c j.1)
    let pts := fun q : ∀ j, str j => List.ofFn fun j => (q j : Dom)
    let pts' := fun q : ∀ j, str' j => List.ofFn fun j => (q j : Dom')
    let εq : ℝ≥0 := (407253 / 2818048) ^ 43
    let εq' : ℝ≥0 := (25728 / 475136) ^ 29
    let ι := twoIop (a := 7) (b := 4) (T := Empty) (T' := Empty) lv lv' Subtype.val col Subtype.val col'
      (.done : Opening F → _) (55295 / 2 ^ 192) εq (44 / 2 ^ 192) pts cf w
      (fun _ _ _ _ _ => Empty.elim) v 1 id εq' (29 / 2 ^ 192) pts' cf' w' (fun _ _ _ => Empty.elim) v'
    let g : ℝ≥0 → ℝ≥0 := fun ε => if ε = εq + lv'.ℒ * (44 / 2 ^ 192) then 1 / 2 ^ 20
      else if ε = εq' + 29 / 2 ^ 192 then 1 / 2 ^ 18 else 1
    let ext := twoExt lv lv' Subtype.val col Subtype.val col' (·.1) row (id ∘ view) read'
    let claim := fun o : lv.Clear (Opening F) (Opening F) × lv'.Clear Unit (End F (7 + 4)) ×
      Table B (Fin 11 → Bool) 1 => o.1.1
    Concrete τ lv lv' row view read' cf cf' ∧ Strata (2 ^ 16) str ∧ Strata (2 ^ 14) str' ∧
    (∀ p ξ υ q f, Meets (T := Empty) (fun j => Fin.append (row j.1) j.2) (w p ξ υ q) (fun _ => Empty.elim)
      (v p ξ υ q) f ↔ (lv.eqs (·.2.1) (fun c => {h | c.2.2.1 h = c.2.2.2}) p (view f) ∧
        ∀ x ∈ pts q, lv.pass (·.1) p (view f) x) ∧ aeval ξ (view f).1 = υ) ∧
    (∀ p q f, Meets (T := Empty) id (w' p q) (fun _ => Empty.elim) (v' p q) f ↔
      lv'.eqs (colW 7) (fun o => {h | o.2.1 h = o.2.2}) p (read' f) ∧
        ∀ x ∈ pts' q, lv'.pass (rowW 4 row) p (read' f) x) ∧
    (∀ {Str Lab Ext Inp : Type} [Fintype Lab] [Fintype Ext] [Fintype Inp] path
      (tag : Inp → Query (Fin 54 → B) Lab (ℕ × Str)), ∃ 𝒯 : (B → Fin 54 → B) → Finset _, (∀ U, #(𝒯 U) ≤ 209) ∧
      ∀ (m : ℕ) (adv : Prog Inp (Lab × Ext)), adv.Bound m → ∀ fmt : ι.Format Str (Lab × Ext), Decodes g ι fmt →
        Pr (fun H : Inp → Lab × Ext => Fails ι fmt path (fun o Us => (Us[0]?.getD default, ext o Us))
          (fun o w => w.2 ∈ 𝒯 w.1 ∧ (claim o).Holds w.2) (adv.run tag H [])) ≤
          m / 2 ^ 140 + 3 * m ^ 2 / (2 * Fintype.card Lab)) ∧
    ∀ (f : Table B ((Fin 32 × Fin 2) × (Fin 9 → Bool)) 104) (h : _ → B[X]),
      (∀ j u, (f (j, u) : B[X]) = C 1 * h (j.1, u) + C (![0, 1] j.2) * (h (j.1, u)).map τ) →
      ∃ U, ∀ c : Opening F, c.Holds f → ((afterCommit ι).toProto [U]).Complete fun o => claim o.1.1 = c ∧ o.1.2 := by
  obtain ⟨B, F, _, _, _, _, _, τ, Dom, Dom', lv, lv', row, view, read', cf, cf', str, str', hc, hs, hs',
    o, o', p, q, q', m, m', e, e', s, s', hh⟩ := built_closed (T := Empty)
  obtain ⟨⟨-, hF, c, -⟩, ⟨a, a', -⟩, ⟨b, b', -⟩, -⟩ := id hc
  simp only [Prod.mk.injEq] at a b
  choose w v e using fun p ξ υ (q : ∀ j, str j) => e (Opening F) (Opening F) (·.1) (·.2.1)
    (fun c => {h | c.2.2.1 h = c.2.2.2}) p ξ υ (fun j => q j) fun _ => Empty.elim
  choose w' v' e' using fun p (q : ∀ j, str' j) => e' p (fun j => q j) fun _ => Empty.elim
  let _ : Inhabited (Fin 54 → B) := ⟨0⟩
  have k := fun {Str Lab Ext Inp : Type} [Fintype Lab] [Fintype Ext] [Fintype Inp] path
      (tag : Inp → Query (Fin 54 → B) Lab (ℕ × Str)) =>
    built_compiled (Ext := Ext) lv lv' Subtype.val _ Subtype.val _ (π := .done) (Rel := Opening.Holds)
      (y' := (·.1)) (y'' := (·.2.1)) (Adm := fun c => {h | c.2.2.1 h = c.2.2.2})
      (η := 55295 / 2 ^ 192) (εm := 44 / 2 ^ 192) (εq := (407253 / 2818048) ^ 43)
      (εq' := (25728 / 475136) ^ 29) (εm' := 29 / 2 ^ 192) (read := id) (pin := fun (ξ : F) G => aeval ξ G.1)
      (cf := cf) (cf' := cf') o o' (by push_cast; exact p) (by push_cast; exact q) (by push_cast; exact m)
      (by push_cast; exact q') (by push_cast; exact m') (fun p ξ υ q f => (e p ξ υ q f).1)
      (fun p q f => (e' p q f).1) hF (by rw [a', ← NNReal.coe_le_coe]; norm_num)
      (by rw [b', ← NNReal.coe_le_coe]; norm_num) b.2.2.2.2 (by rw [← NNReal.coe_le_coe]; norm_num) rfl rfl
      (by rw [← NNReal.coe_le_coe]; norm_num) (by rw [← NNReal.coe_le_coe]; norm_num)
      (fun _ _ _ _ _ h => h) (fun _ => trivial) path tag
  simp only [a.2.2.2.2] at k
  refine ⟨B, F, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, τ, ⟨0⟩, Dom, Dom', lv, lv', row, view, read', cf, cf', str, str', w, v, w', v',
    hc, hs, hs', e, e', k, fun f h hf => ?_⟩
  have k' := two_complete lv lv' Subtype.val _ Subtype.val _ (π := .done) (read := id)
    (η := 55295 / 2 ^ 192) (εm := 44 / 2 ^ 192) (εq := (407253 / 2818048) ^ 43)
    (εq' := (25728 / 475136) ^ 29) (εm' := 29 / 2 ^ 192) (cf := cf) (cf' := cf')
    (y' := (·.1)) (y'' := (·.2.1)) (Adm := fun c => {h | c.2.2.1 h = c.2.2.2})
    (pin := fun (ξ : F) G => aeval ξ G.1) (fun p ξ υ q f => (e p ξ υ q f).2) (fun p q f => (e' p q f).2)
    (by rw [a.1, a.2.1, a.2.2.1, c]; norm_num) (by rw [b.1, b.2.1, b.2.2.1, c]) Subtype.val_injective
    Subtype.val_injective s s' f (hh f h hf)
  exact k'
end Oracle

end SeedParamCount.SeedStatements
