import RowLevels.FoldedStepSound
import RowLevels.LastLevelTail
import RowLevels.FoldedStepComplete
import RowLevels.MergedClaimSound
import RowLevels.LevelRowChecks
import RowLevels.TestOnLists
import RowLevels.GroupedPoints
/-!
# folded_step_sound, the next-table test, tailL and merged_claim_sound for the tail HL
The closing step is that of ClaimLayer.fold_weights_extract.
-/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldedRowStep
open PolyMultLevels FoldTowerTests
/-- **folded_step_sound**, with padded N and older riders. The table f depends on (χ, π) only. -/
theorem folded_step_sound {B F Rd : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F] [AddCommGroup Rd]
    [Module F Rd] {ν μ H N As j₁ : ℕ} {Dom : Finset B} (σ : Split B B (Fin ν → Bool) μ) (θ : Basis (Fin 3) B F)
    {τ : F →ₗ[B] B} (hτ : τ ≠ 0) (Xs : Fin 4 → B[X]) (hX : ∀ l, (Xs l).degree = (l : ℕ)) {Z : Finset F}
    (hZ : ∀ ζ ∈ Z, IsGenerator B ζ) (hN : μ * H + 3 * μ + 3 ≤ N) (hA : N ≤ As) (hn : As ≤ #Dom)
    (hj : (#Dom).choose 4 * Fintype.card F ≤ (j₁ + 1).choose 4 * Fintype.card B ^ 4)
    (hJ : #Dom * N < (As - j₁) ^ 2) {ε ε₁ ε₂ : ℝ≥0} (hε : 0 < ε)
    (h₁ : ((N + 9 * μ + 12 : ℕ) / #Z) ^ 5 * ((Fintype.card F * JJ #Dom (N + 1) (As - j₁)) ^ 2 +
      JJ #Dom N As ^ 4 / ε ^ 5) ≤ ε₁) (h₂ : 2 * ε + (N / μ + 23 : ℕ) / #Z ≤ ε₂)
    (V : Dom → F) (ω : (Fin ν → Bool) → Dual F (F[X] × Rd)) (p : (Fin ν → Bool) → Rd) (c : F) :
    ∃ f : (Fin 5 → F) → (Fin 3 → Fin 5 → F) → Table B (Fin 3 × (Fin ν → Bool)) H,
      (stepH H Z ω c ε₁ ε₂).RBR fun o =>
        ∀ G, o.Valid σ θ τ Xs V p N As G →
          ∑ u, ω u (PolyMultLevels.fold θ fun a => (f o.χ o.π (a, u) : B[X]), p u) = c ∧
          #{x ∈ passing univ (fun a x => θ.repr (V x) a) (psi σ θ τ Xs o.ζ o.Z) G |
            ev (σ.word θ (f o.χ o.π)) x ≠ V x} ≤ j₁ :=
  let ⟨f, h⟩ := FoldedRowProofs.folded_step_sound σ θ hτ Xs hX hZ hN hA hn hj hJ hε h₁ h₂ V ω p c
  ⟨f, h.mono fun _ ho G v => ho G v.1 v.2.1 v.2.2⟩

variable {B F Rd : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F] [AddCommGroup Rd]
  [Module F Rd] {ν μ : ℕ} {Dom : Finset B} {σ : Split B B (Fin ν → Bool) μ} (θ : Basis (Fin 3) B F)
  (τ : F →ₗ[B] B) (Xs : Fin 4 → B[X]) (V : Dom → F) {p : (Fin ν → Bool) → Rd} {o : End F Rd ν} {n t N As : ℕ}
  {Rn : Type} [AddCommGroup Rn] [Module F Rn]

/-- Honest rows give a valid G. -/
theorem folded_step_complete {H : ℕ} {Z : Finset F} (hZ : ∀ ζ ∈ Z, IsGenerator B ζ)
    (hX : ∀ l, (Xs l).degree = (l : ℕ)) (hN : μ * H + 3 * μ + 3 ≤ N) (ω : (Fin ν → Bool) → Dual F (F[X] × Rd))
    (f : Table B (Fin 3 × (Fin ν → Bool)) H) (ε₁ ε₂ : ℝ≥0) :
    (stepH H Z ω (∑ u, ω u (PolyMultLevels.fold θ fun a => (f (a, u) : B[X]), p u)) ε₁ ε₂).Complete fun o =>
      ∃ G, o.Valid σ θ τ Xs (fun x : Dom => ev (σ.word θ f) x) p N #Dom G :=
  FoldedRowProofs.folded_step_complete θ τ Xs hZ hX hN ω f ε₁ ε₂

/-- The next-table test for one G that is fixed before it (named, or sent in clear): if the end claim
holds on the fold of its table and of the riders, G is valid and has the value. -/
theorem stepFixedWord (x : Next σ p Rn o n) {Q : Type} [Fintype Q] (pts : Q → Fin t → Dom) {εq : ℝ≥0}
    (cov : ∀ S : Finset Dom, #S < As → Pr (fun q => ∀ s, pts q s ∈ S) ≤ εq) (T : (Fin n → Bool) → B[X])
    (hT : (∑ b, x.cell b (T b)).degree < N) :
    (x.test θ τ Xs V pts (εq + (t + 7 : ℕ) / Fintype.card F)).RBR fun e =>
      e.2.1 (∑ b, eqw e.1 b • (T b).map (algebraMap B F), ∑ b, eqw e.1 b • x.rp b) = e.2.2 →
      o.Valid σ θ τ Xs V p N As (∑ b, x.cell b (T b)) ∧
        x.val ((∑ b, x.cell b (T b)).map (algebraMap B F)) = x.v :=
  FoldedRowProofs.stepFixedWord θ τ Xs V x pts cov T hT

theorem stepFixedWord_complete (x : Next σ p Rn o n) {Q : Type} [Fintype Q] (pts : Q → Fin t → Dom) (ε : ℝ≥0)
    (T : (Fin n → Bool) → B[X]) (hv : o.Valid σ θ τ Xs V p N #Dom (∑ b, x.cell b (T b)))
    (h1 : x.val ((∑ b, x.cell b (T b)).map (algebraMap B F)) = x.v) :
    (x.test θ τ Xs V pts ε).Complete fun e =>
      e.2.1 (∑ b, eqw e.1 b • (T b).map (algebraMap B F), ∑ b, eqw e.1 b • x.rp b) = e.2.2 :=
  FoldedRowProofs.stepFixedWord_complete θ τ Xs V x pts ε T hv h1

theorem next_exists (hζ : IsGenerator B o.ζ) (cell : (Fin n → Bool) → B[X] →ₗ[B] B[X]) (val : Dual F F[X])
    (v : F) (ra : (Fin n → Bool) → Dual F Rn) (rp : (Fin n → Bool) → Rn)
    (ride : ∑ b, ra b (rp b) = o.out.2.1 (o.h, ∑ u, eqw o.out.1 u • p u)) :
    ∃ x : Next σ p Rn o n, (∀ b g, x.cell b g = cell b g) ∧ x.val = val ∧ x.v = v ∧ x.ra = ra ∧ x.rp = rp :=
  FoldedRowProofs.next_exists hζ cell val v ra rp ride

/-- The riders as the prover runs them. h has the coefficients c in the polynomials E, indexed by m bits of the cube and
a part J that the cube leaves over. After its bits the product is a constant, like the older riders' share, and every
challenge multiplies it. -/
theorem next_riders (hζ : IsGenerator B o.ζ) {m u : ℕ} {J : Type} [Fintype J]
    (cell : (Fin (m + u) → Bool) → B[X] →ₗ[B] B[X]) (val : Dual F F[X]) (v : F)
    (E : (Fin m → Bool) → J → F[X]) (c : (Fin m → Bool) → J → F) (hh : o.h = ∑ b, ∑ j, c b j • E b j) :
    ∃ x : Next σ p (Option J → F) o (m + u), (∀ b g, x.cell b g = cell b g) ∧ x.val = val ∧ x.v = v ∧
      ∀ (θ : Basis (Fin 3) B F) (τ : F →ₗ[B] B) (Xs : Fin 4 → B[X]) {Dom : Finset B} (V : Dom → F) {t : ℕ}
        {Q : Type} [Fintype Q] (pts : Q → Fin t → Dom) (ε : ℝ≥0), (x.test θ τ Xs V pts ε).All fun e =>
        let r := fun i => e.1 (Fin.castAdd u i)
        e.2.1 (0, ∑ b, eqw e.1 b • x.rp b) =
          (∑ j, (∑ b, eqw r b * o.out.2.1 (E b j, 0)) * ∑ b, eqw r b * c b j) * ∏ i, e.1 (Fin.natAdd m i) +
          o.out.2.1 (0, ∑ u, eqw o.out.1 u • p u) * ∏ i, e.1 i :=
  FoldedRowProofs.next_riders hζ cell val v E c hh

/-- The next-table test for a list of tables that the value separates. -/
theorem stepFixedTable_list (x : Next σ p Rn o n) {Q : Type} [Fintype Q] (pts : Q → Fin t → Dom) {εq : ℝ≥0}
    (cov : ∀ S : Finset Dom, #S < As → Pr (fun q => ∀ s, pts q s ∈ S) ≤ εq) {L : ℕ}
    (Λ : Finset ((Fin n → Bool) → B[X])) (hL : #Λ ≤ L) (hT : ∀ T ∈ Λ, (∑ b, x.cell b (T b)).degree < N)
    (one : Set.InjOn (fun T : (Fin n → Bool) → B[X] => x.val ((∑ b, x.cell b (T b)).map (algebraMap B F))) Λ) :
    (timesAfter L (x.test θ τ Xs V pts (εq + L * ((t + 7 : ℕ) / Fintype.card F)))).RBR fun e => ∀ T ∈ Λ,
      e.2.1 (∑ b, eqw e.1 b • (T b).map (algebraMap B F), ∑ b, eqw e.1 b • x.rp b) = e.2.2 →
      o.Valid σ θ τ Xs V p N As (∑ b, x.cell b (T b)) :=
  FoldedRowProofs.stepFixedTable_list θ τ Xs V x pts cov Λ hL hT one

/-- A value at a uniform point separates a list off C(L,2)N points. -/
theorem value_names {L : ℕ} (Λ : Finset F[X]) (hL : #Λ ≤ L) (hd : ∀ G ∈ Λ, G.degree < N) :
    Pr (fun ξ : F => ¬ Set.InjOn (eval ξ) Λ) ≤ L.choose 2 * (N / Fintype.card F) :=
  FoldedRowProofs.value_names Λ hL hd

/-- The tail, up to the points of the last level: oracle U, the naming of the table, the next-table test, sum rounds,
h, (ζ, γ), g_2 = z. The rows T are fixed by (U, samples, v). The G laid out from them is valid, and the decoder finds T
by linear algebra on any A₁ points that pass. -/
theorem tailL (x : Next σ p Rn o n) {Q : Type} [Fintype Q] (pts : Q → Fin t → Dom) {εq : ℝ≥0}
    (cov : ∀ S : Finset Dom, #S < As → Pr (fun q => ∀ s, pts q s ∈ S) ≤ εq) (hτ : τ ≠ 0)
    {J Θ : Type} [Fintype J] [Fintype Θ] {μ₁ k₀ ℓ w A₁ r δ d : ℕ} (y : ClaimLayer.Layout B B J μ₁ k₀) (hμ : 1 ≤ μ₁)
    (idx : Fin w × J ≃ (Fin n → Bool))
    (hN : ∀ T : (Fin n → Bool) → B[X], (∀ b, (T b).degree < k₀) → (∑ b, x.cell b (T b)).degree < N)
    (hδ : δ = 3 * μ₁) (hd : d = μ₁ * k₀ - 1 + δ) (hA : d + r < A₁) {ε : ℝ} (hε : 0 < ε) [Nonempty Θ]
    (Z : Θ ↪ ClaimLayer.Theta B F) (Dom₁ : Finset B) (U : B → Fin w → B) :
    ClaimLayer.Off (ClaimLayer.epsLong (Fintype.card B) #Dom₁ d A₁ r ε (((d + δ + 2 * r + w : ℕ) / Fintype.card F : ℝ) ^ ℓ))
    fun s : Fin ℓ → F × F => ∀ v : Fin ℓ → F, ∃ T : Fin w → B[X],
    (x.test θ τ Xs V pts (εq + (t + 7 : ℕ) / Fintype.card F)).RBR fun e =>
    ∀ (h : F[X]) (Φ : Θ → B[X] →+ F) (R' : Θ → Fin w → B[X]), h.degree < k₀ → (∀ ζ i, (R' ζ i).natDegree ≤ δ) →
      (∀ ζ g f, Φ ζ (y.lift g * f) = aeval (Z ζ).1 g * Φ ζ f) →
      (∀ ζ i f, Φ ζ (R' ζ i * f) = ∑ j, eqw e.1 (idx (i, j)) * aeval (Z ζ).1 (y.cmp f j)) →
    ClaimLayer.Off (ClaimLayer.bb #Dom₁ d A₁ (r + 1) / (Fintype.card B : ℝ) ^ (r + 1) + ε +
      (k₀ + 2 * r + 2 * δ : ℕ) / Fintype.card Θ)
    fun c : Θ × (Fin ℓ → F) => ∀ z : B[X], z.degree < d → Φ c.1 z = h.eval (Z c.1).1 →
      e.2.1 (h, ∑ b, eqw e.1 b • x.rp b) = e.2.2 →
      A₁ ≤ #{a ∈ Dom₁ | ClaimLayer.AgrL τ s v c.2 (y.m (Z c.1).1) (R' c.1) z a (U a)} →
      o.Valid σ θ τ Xs V p N As (∑ b, x.cell b (y.pp T (idx.symm b).1 (idx.symm b).2)) ∧
      ∀ S ⊆ {a ∈ Dom₁ | ClaimLayer.AgrL τ s v c.2 (y.m (Z c.1).1) (R' c.1) z a (U a)}, #S = A₁ →
        let K := ClaimLayer.Ker (fun j => (s j).1) (fun (i : Fin w) j => (s j).2 ^ (i : ℕ)) v U d (y.m (Z c.1).1) S
        (∃ D ≠ 0, K D) ∧ ∀ D ≠ 0, K D → ∀ i,
          (ClaimLayer.frac U (y.m (Z c.1).1) S D).2 i / (ClaimLayer.frac U (y.m (Z c.1).1) S D).1 = T i :=
  FoldedRowProofs.tailL θ τ Xs V x pts cov hτ y hμ idx hN hδ hd hA hε Z Dom₁ U

/-- merged_claim_sound: points, ϱ, γ. d₀ is the defect of the claim on h. If the merged claim holds, d₀ = 0 and z agrees on A₁
points, the last two premises of tailL. -/
theorem merged_claim_sound (h1 : θ 0 = 1) {ℓ w t₁ A₁ : ℕ} {Q : Type} [Fintype Q] (Dom₁ : Finset B) (pts : Q → Fin t₁ → B)
    (hp : ∀ q i, pts q i ∈ Dom₁) {εq : ℝ} (h0 : 0 ≤ εq)
    (cov : ∀ S : Finset B, #S < A₁ → ClaimLayer.Pr (fun q => ∀ i, pts q i ∈ S) ≤ εq) (s : Fin ℓ → F × F)
    (v γ' : Fin ℓ → F) (m z : B[X]) (R' : Fin w → B[X]) (U : B → Fin w → B) (d₀ : F) :
    ClaimLayer.Off εq fun q => ∀ ϱ : Fin t₁ → B × B, ClaimLayer.Off (t₁ / Fintype.card F) fun γ : F =>
      (∀ i j, algebraMap B F (pts q i) ≠ (s j).1) →
      d₀ + ∑ i : Fin t₁, γ ^ (i + 1 : ℕ) * (algebraMap B F (z.eval (pts q i) - ∑ a, (R' a).eval (pts q i) * U (pts q i) a) +
        (ϱ i).1 • θ 1 + (ϱ i).2 • θ 2 - m.eval (pts q i) • ∑ j, γ' j * ((∑ a, U (pts q i) a • (s j).2 ^ (a : ℕ) - v j) /
          (algebraMap B F (pts q i) - (s j).1))) = 0 →
      d₀ = 0 ∧ A₁ ≤ #{a ∈ Dom₁ | ClaimLayer.AgrL (θ.coord 0) s v γ' m R' z a (U a)} :=
  FoldedRowProofs.merged_claim_sound θ h1 Dom₁ pts hp h0 cov s v γ' m z R' U d₀

/-- The 22 levels with stepH and the 5 with the step of fold_weights_extract. -/
theorem rowsH_hold : ∀ x ∈ rowsH, x.Holds := FoldedRowProofs.rowsH_hold
theorem rowsL_hold : ∀ x ∈ rowsL, x.Holds := FoldedRowProofs.rowsL_hold
end FoldedRowStep
#print axioms FoldedRowStep.folded_step_sound
#print axioms FoldedRowStep.folded_step_complete
#print axioms FoldedRowStep.stepFixedWord
#print axioms FoldedRowStep.stepFixedWord_complete
#print axioms FoldedRowStep.next_exists
#print axioms FoldedRowStep.next_riders
#print axioms FoldedRowStep.stepFixedTable_list
#print axioms FoldedRowStep.value_names
#print axioms FoldedRowStep.tailL
#print axioms FoldedRowStep.merged_claim_sound
#print axioms FoldedRowStep.rowsH_hold
#print axioms FoldedRowStep.rowsL_hold
