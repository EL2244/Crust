import PolyMultipliers.Projection
import PolyMultipliers.OneRowTest
import PolyMultipliers.ShortKeyHash
import PolyMultipliers.SeveralTrees
import PolyMultipliers.ListProperty
import PolyMultipliers.LongNames
import PolyMultipliers.NamedLevelList
import PolyMultipliers.MaskedResponses
import PolyMultipliers.PinnedTower
import PolyMultipliers.PinsAndDecoding
import PolyMultipliers.LongNameHashes
import PolyMultipliers.PackedRows
import PolyMultipliers.MergingCoins
import PolyMultipliers.UniformMultipliers
import PolyMultipliers.DeferredProducts
import PolyMultipliers.WholeTowers
import PolyMultipliers.HonestRuns
/-!
# Levels, lists and names: statements

`As` stands for `A`, `pack` is `𝒥`, `bin` is `𝖻`, `t = e - 1`, `k = μ H`, `c = finrank B F`,
`δ = c μ`. `M` indexes the coordinates of a row; the case of one coordinate is `M = Unit`. The errors of the rounds are
the labels in the protocol trees.
-/
open Polynomial Finset Module
open scoped Classical NNReal
namespace PolyMultLevels.LevelStatements
variable {B K F L I W M Ch Uu Ξ Y Y' St O Msg Wit Q J : Type} [Field B] [Field K] [Field F] [Field L]
  [Algebra B K] [Algebra B F] [Algebra B L] [Fintype I] [Fintype W] [Fintype M] [Fintype Ch]
  [Fintype Uu] [Fintype Ξ] [Fintype Q] [Fintype J] {Dom : Finset B} {s N As k r μ : ℕ}

/-! ## Levels and towers -/

/-- **Levels with the list property.** `Wit p o φ` says that `Rd(φ)` is a witness; `π` may begin with the statement and
output it. `hπ` is soundness for each `φ ∈ Λ`. -/
theorem levels_list {P Cells : Type} (σ : Split B B I μ) {H ℒ r' : ℕ} {naming : Proto P}
    {Λ : P → Finset (W → RatFunc B)} {εζ εz : ℝ≥0} {Z : Finset F}
    {surv : Hand P O F Ch → Cells → Prop} {G : Hand P O F Ch → Cells → B[X]}
    {ψ : Hand P O F Ch → W → B[X]} {solve : Hand P O F Ch → Cells → W → RatFunc B}
    (hΛ : ListProperty σ H ℒ r' naming Λ εζ Z εz surv G ψ solve) {π : P → Proto O}
    {y : O → W × I → F} {Adm : O → Set F[X]} {Wit : P → O → (W → RatFunc B) → Prop}
    (hπ : ∀ p, ∀ φ ∈ Λ p, (π p).RBR fun o => ¬ Wit p o φ → ∀ h : degreeLT F H,
      h.1 ∈ Adm o → rat h.1 ≠ foldRat (y o) fun j => σ.cmpRat (φ j.1) j.2)
    {Φ : Hand P O F Ch → B[X] → F}
    (hR : ∀ t : Hand P O F Ch, t.ζ ∈ Z → ∃ d, Realises σ t.ζ (y t.out) d (Φ t) (ψ t)) :
    (frame naming (fun p => (π p).times ℒ) H (εζ + ℒ * ((H + r' - 1 : ℕ) / #Z)) Z εz Ch).RBR fun t =>
      ∀ f, surv t f → t.h ∈ Adm t.out → Φ t (G t f) = t.h.eval t.ζ → Wit t.past t.out (solve t f) :=
  list_frame σ hΛ hπ hR

/-- The same if `π` is sound for all of `Λ` at once. -/
theorem levels_list_joint {P Cells : Type} (σ : Split B B I μ) {H ℒ r' : ℕ} {naming : Proto P}
    {Λ : P → Finset (W → RatFunc B)} {εζ εz : ℝ≥0} {Z : Finset F}
    {surv : Hand P O F Ch → Cells → Prop} {G : Hand P O F Ch → Cells → B[X]}
    {ψ : Hand P O F Ch → W → B[X]} {solve : Hand P O F Ch → Cells → W → RatFunc B}
    (hΛ : ListProperty σ H ℒ r' naming Λ εζ Z εz surv G ψ solve) {π : P → Proto O}
    {y : O → W × I → F} {Adm : O → Set F[X]} {Wit : P → O → (W → RatFunc B) → Prop}
    (hπ : ∀ p, #(Λ p) ≤ ℒ → (π p).RBR fun o => ∀ φ ∈ Λ p, ¬ Wit p o φ → ∀ h : degreeLT F H,
      h.1 ∈ Adm o → rat h.1 ≠ foldRat (y o) fun j => σ.cmpRat (φ j.1) j.2)
    {Φ : Hand P O F Ch → B[X] → F}
    (hR : ∀ t : Hand P O F Ch, t.ζ ∈ Z → ∃ d, Realises σ t.ζ (y t.out) d (Φ t) (ψ t)) :
    (frame naming π H (εζ + ℒ * ((H + r' - 1 : ℕ) / #Z)) Z εz Ch).RBR fun t =>
      ∀ f, surv t f → t.h ∈ Adm t.out → Φ t (G t f) = t.h.eval t.ζ → Wit t.past t.out (solve t f) :=
  list_joint σ hΛ hπ hR

/-- Soundness for all tables gives `hπ`, with the statement sent first and `Rd` read through a
projection. -/
theorem tables_sound {H : ℕ} (pr : Projection B H) {Rel : St → Table B J H → Prop} {π : St → Proto O}
    {y : O → J → F} {Adm : O → Set F[X]} (s1 : ∀ st, S1 (Rel st) (π st) y Adm) (φ : J → RatFunc B) :
    (Proto.send St fun st => (π st).bind fun o => .done (st, o)).RBR fun o =>
      ¬ Rel o.1 (fun j => pr.pr (φ j)) →
        ∀ h : degreeLT F H, h.1 ∈ Adm o.2 → rat h.1 ≠ foldRat (y o.2) φ := tables_first pr s1 φ

/-- Pins, for a set `T` of tables: pins `ξ`, values `υ`, earlier coins, then points `q`
with the merging coin. Only the merging coin and later ones carry the factor `ℒ`. -/
theorem levels_pinned {Tb O₁ Γ : Type} [AddCommGroup Tb] [Module B Tb]
    [Fintype Γ] {T : Finset Tb} {ℒ : ℕ} (hT : #T ≤ ℒ) {pin : Ξ → Tb → Y} {η εq εγ : ℝ≥0}
    (hp : KeepsRank B pin 1 η) {Rel : Tb → Prop} {early : Ξ → Y → Proto O₁}
    {holds : Tb → O₁ → Q → Prop} {rest : Ξ → Y → O₁ → Q → Γ → Proto O} {good : Tb → O → Prop}
    (h₁ : ∀ ξ υ f, ¬ Rel f → (early ξ υ).RBR fun o => Pr (holds f o) ≤ εq)
    (h₂ : ∀ ξ υ o q f, ¬ (holds f o q ∧ pin ξ f = υ) →
      (Proto.coin εγ Γ (rest ξ υ o q)).RBR (good f)) :
    (Proto.coin (ℒ.choose 2 * η) Ξ fun ξ => .send Y fun υ => (early ξ υ).bind fun o =>
      .coin (εq + ℒ * εγ) (Q × Γ) fun c => (rest ξ υ o c.1 c.2).times ℒ).RBR
      fun o => ∀ f ∈ T, ¬ Rel f → good f o :=
  list_pinned hT hp h₁ h₂

/-- **Pins**, inside a level with the list property. `holds p f o q` says that `f` meets the claims at
the points `q` though it is no witness. -/
theorem levels_pinned_level {P Cells O₁ Γ : Type} [Fintype Γ] (σ : Split B B I μ) {H ℒ r' : ℕ}
    {naming : Proto P} {Λ : P → Finset (W → RatFunc B)} {εζ εz η εq εγ : ℝ≥0} {Z : Finset F}
    {surv : Hand P O F Ch → Cells → Prop} {G : Hand P O F Ch → Cells → B[X]}
    {ψ : Hand P O F Ch → W → B[X]} {solve : Hand P O F Ch → Cells → W → RatFunc B}
    (hΛ : ListProperty σ H ℒ r' naming Λ εζ Z εz surv G ψ solve) (pr : Projection B H)
    {pin : Ξ → Table B (W × I) H → Y} (hp : KeepsRank B pin 1 η)
    {Rel : P → O → Table B (W × I) H → Prop}
    {early : P → Ξ → Y → Proto O₁} {holds : P → Table B (W × I) H → O₁ → Q → Prop}
    {rest : P → Ξ → Y → O₁ → Q → Γ → Proto O} {y : O → W × I → F} {Adm : O → Set F[X]}
    (h₁ : ∀ p ξ υ f, (early p ξ υ).RBR fun o => Pr (holds p f o) ≤ εq)
    (h₂ : ∀ p ξ υ o q f, ¬ (holds p f o q ∧ pin ξ f = υ) → (Proto.coin εγ Γ (rest p ξ υ o q)).RBR
      fun o => fold (y o) (fun j => (f j : B[X])) ∈ Adm o → Rel p o f) {Φ : Hand P O F Ch → B[X] → F}
    (hR : ∀ t : Hand P O F Ch, t.ζ ∈ Z → ∃ d, Realises σ t.ζ (y t.out) d (Φ t) (ψ t)) :
    (frame naming (fun p => .coin (ℒ.choose 2 * η) Ξ fun ξ => .send Y fun υ => (early p ξ υ).bind fun o =>
        .coin (εq + ℒ * εγ) (Q × Γ) fun c => (rest p ξ υ o c.1 c.2).times ℒ)
      H (εζ + ℒ * ((H + r' - 1 : ℕ) / #Z)) Z εz Ch).RBR fun t =>
      ∀ f, surv t f → t.h ∈ Adm t.out → Φ t (G t f) = t.h.eval t.ζ →
        Rel t.past t.out fun j => pr.pr (σ.cmpRat (solve t f j.1) j.2) :=
  pinned_level σ hΛ pr hp h₁ h₂ hR

/-- `τ` random functionals give `hp` with `η^τ`. -/
theorem pinned_functionals {Tb : Type} [AddCommGroup Tb] [Module B Tb] [AddCommGroup Y]
    {l : Ξ → Tb →+ Y} {η : ℝ} (h : ∀ f ≠ 0, Pr (fun ξ => l ξ f = 0) ≤ η) (τ : ℕ) :
    KeepsRank B (fun (ξ : Fin τ → Ξ) f i => l (ξ i) f) 1 (η ^ τ) :=
  pins_keepRank h τ

/-- **The next level.** A table is valid if it meets the equations without points and more than
`Θ` points pass. The equations `(w, v)` at the points `pts q` imply both kinds of test. -/
theorem levels_next [Fintype F] {l n H Θ : ℕ} {εq : ℝ≥0} {pts : Q → Set Dom} (hq : LastRound pts Θ εq)
    (eqs : Table B J H → Prop) (pass : Table B J H → Dom → Prop) (idx : J → Fin n → Bool)
    (w : Q → (Fin l → Bool) → (Fin n → Bool) → Dual F F[X]) (v : Q → (Fin l → Bool) → F)
    (h : ∀ f q, (∀ a, ∑ j, w q a (idx j) ((f j : B[X]).map (algebraMap B F)) = v q a) →
      eqs f ∧ ∀ x ∈ pts q, pass f x) :
    S1 (fun f => eqs f ∧ Θ < #{x | pass f x}) (handDown εq w v) (fun o j => eqw o.1 (idx j))
      fun o => {h | o.2.1 h = o.2.2} := next_valid hq eqs pass idx w v h

/-- An invalid vector passes the points with probability at most `q(Θ)`. -/
theorem levels_invalid {Θ : ℕ} {εq : ℝ} {pts : Q → Set Dom} (hq : LastRound pts Θ εq) {eqs : Prop}
    {pass : Dom → Prop} (h : ¬ (eqs ∧ Θ < #{x | pass x})) :
    Pr (fun q => eqs ∧ ∀ x ∈ pts q, pass x) ≤ εq := invalid_rare hq h

/-- Every `B`-linear map from tables to `F` has the form of these equations. -/
theorem equations_exist {n H : ℕ} {idx : J → Fin n → Bool} (hi : idx.Injective)
    (l : Table B J H →ₗ[B] F) : ∃ w : (Fin n → Bool) → Dual F F[X],
      ∀ f, l f = ∑ j, w (idx j) ((f j : B[X]).map (algebraMap B F)) := linear_form hi l

/-- Completeness of the same rounds. -/
theorem levels_next_complete [Fintype F] {l n H : ℕ} {εq : ℝ≥0} (idx : J → Fin n → Bool)
    (w : Q → (Fin l → Bool) → (Fin n → Bool) → Dual F F[X]) (v : Q → (Fin l → Bool) → F)
    (f : Table B J H) (h : ∀ q a, ∑ j, w q a (idx j) ((f j : B[X]).map (algebraMap B F)) = v q a) :
    (handDown εq w v).Complete fun o =>
      o.2.1 (fold (fun j => eqw o.1 (idx j)) fun j => (f j : B[X])) = o.2.2 :=
  handDown_complete idx w v f h

/-- **Towers** of any number of levels, with doomed prefixes. -/
theorem levels_tower {Rel : St → Wit → Prop} {π : Proto (Outcome St Wit)} (h : Tower Rel π) :
    π.Doomed Rel :=
  tower_doomed h

/-- Its base: the cells in clear, then the points. -/
theorem levels_last {Cells : Type} {Θ : ℕ} {εq : ℝ≥0} {pts : Q → Set Dom} (hq : LastRound pts Θ εq)
    (eqs : Cells → Prop) (pass : Cells → Dom → Prop) :
    (clearLast εq pts eqs pass).Doomed fun _ f => eqs f ∧ Θ < #{x | pass f x} :=
  clear_last hq eqs pass

section Compose
variable {P St' Wit' : Type} {Rel : St → Wit → Prop} {first : Proto P} {st : P → St}
  {valid : P → Wit' → Prop} {ext : P → Wit' → Option Wit} {next : P → Proto (Outcome St' Wit')}

/-- Its step: one level on top of any proof, for example the plain compiled proof. -/
theorem levels_compose (h : first.RBR fun p => ∀ f, valid p f → ∃ w ∈ ext p f, Rel (st p) w)
    (h' : ∀ p, (next p).Doomed fun _ => valid p) :
    (first.bind fun p => (next p).bind fun o =>
      .done ⟨st p, o.accept, o.extracted.bind (ext p)⟩).Doomed Rel := compose_doomed h h'

/-- The same with bad sets. -/
theorem levels_compose_sets (h : first.RBR fun p => ∀ f, valid p f → ∃ w ∈ ext p f, Rel (st p) w)
    (h' : ∀ p, (next p).Knowledge fun _ => valid p) :
    (first.bind fun p => (next p).bind fun o =>
      .done ⟨st p, o.accept, o.extracted.bind (ext p)⟩).Knowledge Rel := compose_knowledge h h'

/-- Completeness composes. -/
theorem levels_compose_complete {st₀ : St}
    (h : first.Complete fun p => st p = st₀ ∧ (next p).Complete Outcome.accept) :
    (first.bind fun p => (next p).bind fun o => .done (⟨st p, o.accept, o.extracted.bind (ext p)⟩ :
      Outcome St Wit)).Complete fun o => o.st = st₀ ∧ o.accept := compose_complete h
end Compose

/-- **Merging**: the next-level theorem for any merging weights. -/
theorem merge_next [Fintype F] {A Γ : Type} [Fintype A] [Fintype Γ] {n H Θ : ℕ} {εq εm : ℝ≥0}
    {pts : Q → Set Dom} (hq : LastRound pts Θ εq) {cf : Γ → A → F} (hm : Merges cf εm)
    (eqs : Table B J H → Prop) (pass : Table B J H → Dom → Prop) (idx : J → Fin n → Bool)
    (w : Q → A → (Fin n → Bool) → Dual F F[X]) (v : Q → A → F)
    (h : ∀ f q, (∀ a, ∑ j, w q a (idx j) ((f j : B[X]).map (algebraMap B F)) = v q a) →
      eqs f ∧ ∀ x ∈ pts q, pass f x) :
    S1 (fun f => eqs f ∧ Θ < #{x | pass f x}) (handDownBy εq εm cf w v) (fun o j => eqw o.1 (idx j))
      fun o => {h | o.2.1 h = o.2.2} :=
  next_valid_by hq hm eqs pass idx w v h

/-- Powers of one `γ` are such weights. -/
theorem merge_powers [Fintype F] (n : ℕ) :
    Merges (fun (γ : F) (a : Fin n) => γ ^ (a : ℕ)) ((n - 1 : ℕ) / Fintype.card F) ∧
    Merges (fun (γ : F) (a : Fin n) => γ ^ (a + 1 : ℕ)) (n / Fintype.card F) :=
  powers_merge n

/-- So are the weights `eq(γ, ·)`. -/
theorem merge_eq [Fintype F] (l : ℕ) :
    Merges (fun (γ : Fin l → F) (a : Fin l → Bool) => eqw γ a) (l / Fintype.card F) :=
  eq_merge l

/-- Completeness. -/
theorem merge_complete [Fintype F] {A Γ : Type} [Fintype A] [Fintype Γ] {n H : ℕ} {εq εm : ℝ≥0}
    (cf : Γ → A → F) (idx : J → Fin n → Bool) (w : Q → A → (Fin n → Bool) → Dual F F[X])
    (v : Q → A → F) (f : Table B J H)
    (h : ∀ q a, ∑ j, w q a (idx j) ((f j : B[X]).map (algebraMap B F)) = v q a) :
    (handDownBy εq εm cf w v).Complete fun o =>
      o.2.1 (fold (fun j => eqw o.1 (idx j)) fun j => (f j : B[X])) = o.2.2 :=
  next_complete_by cf idx w v f h

/-- **Deferred checks**: a clear last table checked by the rounds; rounds on all
bits are the case `H = 1`. -/
theorem deferred_clear [Fintype F] {A Γ : Type} [Fintype A] [Fintype Γ] {n H Θ : ℕ} {εq εm : ℝ≥0}
    {pts : Q → Set Dom} (hq : LastRound pts Θ εq) {cf : Γ → A → F} (hm : Merges cf εm)
    (eqs : Table B J H → Prop) (pass : Table B J H → Dom → Prop) (idx : J → Fin n → Bool)
    (w : Q → A → (Fin n → Bool) → Dual F F[X]) (v : Q → A → F)
    (h : ∀ f q, (∀ a, ∑ j, w q a (idx j) ((f j : B[X]).map (algebraMap B F)) = v q a) →
      eqs f ∧ ∀ x ∈ pts q, pass f x) :
    (Proto.send (Table B J H) fun f => (handDownBy εq εm cf w v).bind fun o =>
      .done ⟨(), o.2.1 (fold (fun j => eqw o.1 (idx j)) fun j => (f j : B[X])) = o.2.2, some f⟩).Doomed
      fun _ f => eqs f ∧ Θ < #{x | pass f x} :=
  clear_rounds_by hq hm eqs pass idx w v h

/-- The same for any rounds that begin with a coin and are sound for all tables. -/
theorem deferred_clear_any {H : ℕ} {ε : ℝ≥0} {next : Ch → Proto O} {Rel : Table B J H → Prop}
    {y : O → J → F} {Adm : O → Set F[X]} (s1 : S1 Rel (.coin ε Ch next) y Adm) :
    (Proto.send (Table B J H) fun f => (Proto.coin ε Ch next).bind fun o =>
      .done ⟨(), fold (y o) (fun j => (f j : B[X])) ∈ Adm o, some f⟩).Doomed fun _ => Rel :=
  clear_rounds s1

section Deferred
variable {T : Type} [Fintype T] {n : ℕ}

/-- **Deferred checks**: inner products of fixed vectors ride on the rounds, for any merging
weights. The check `h ∈ 𝒞` may be one of the equations. -/
theorem deferred_terms [Fintype F] {A Γ : Type} [Fintype A] [Fintype Γ] {H Θ : ℕ} {εq εm : ℝ≥0}
    {pts : Q → Set Dom} (hq : LastRound pts Θ εq) {cf : Γ → A → F} (hm : Merges cf εm)
    (eqs : Table B J H → Prop) (pass : Table B J H → Dom → Prop) (idx : J → Fin n → Bool)
    (w : Q → A → (Fin n → Bool) → Dual F F[X]) (tm : Q → A → T → Term F n)
    (v : Q → A → F)
    (h : ∀ f q, (∀ a, ∑ j, w q a (idx j) ((f j : B[X]).map (algebraMap B F)) +
      ∑ t, (tm q a t).value = v q a) → eqs f ∧ ∀ x ∈ pts q, pass f x) :
    S1 (fun f => eqs f ∧ Θ < #{x | pass f x}) (handDownDeferred εq εm cf w tm v)
      (fun o j => eqw o.1 (idx j)) fun o => {h | o.2.1 h = o.2.2} :=
  deferred_tables hq hm eqs pass idx w tm v h

/-- Completeness. -/
theorem deferred_terms_complete [Fintype F] {A Γ : Type} [Fintype A] [Fintype Γ] {H : ℕ} {εq εm : ℝ≥0}
    (cf : Γ → A → F) (idx : J → Fin n → Bool)
    (w : Q → A → (Fin n → Bool) → Dual F F[X]) (tm : Q → A → T → Term F n)
    (v : Q → A → F) (f : Table B J H)
    (h : ∀ q a, ∑ j, w q a (idx j) ((f j : B[X]).map (algebraMap B F)) +
      ∑ t, (tm q a t).value = v q a) :
    (handDownDeferred εq εm cf w tm v).Complete fun o =>
      o.2.1 (fold (fun j => eqw o.1 (idx j)) fun j => (f j : B[X])) = o.2.2 :=
  deferred_complete cf idx w tm v f h

/-- A lacking variable sits on one factor, so each term is a product of two multilinear extensions. -/
theorem deferred_padding (τ : Term F n) :
    let P := fun b : Fin n → Bool => τ.p (fun i => b i) * ∏ i ∈ τ.usesᶜ, if b i then 1 else 0
    let R := fun b : Fin n → Bool => τ.q fun i => b i
    ∑ b, P b * R b = τ.value ∧ ∀ ξ, (∑ b, eqw ξ b * P b) * ∑ b, eqw ξ b * R b = τ.at ξ :=
  deferred_pad τ
end Deferred

/-- **Denominators give a list.** -/
theorem one_row_list [FiniteDimensional B F] (σ : Split B B I μ) {H t d ℒ : ℕ} {εz : ℝ≥0}
    {z : Ch → W → B[X]} (hz : ∀ χ i, (z χ i).natDegree ≤ t) (hd : d ≤ t)
    (hA : μ * H + t + 2 * (finrank B F * μ) + d ≤ As)
    (hℒ : pack Dom As (μ * H + 2 * (finrank B F * μ + d)) ≤ ℒ)
    (hC : ∀ (U₀ : Fin 1 → Unit → Dom → B) (U : W → Unit → Dom → B), Shift U₀ U t (finrank B F * μ) →
      Pr (fun χ => ¬ ForAllResponses (μ * H + finrank B F * μ + t) As U₀ U (fun _ => z χ)
        (CommonDenom (μ * H + finrank B F * μ) d U)) ≤ εz)
    {Z : Finset F} (hZ : ∀ ζ ∈ Z, ζ ∉ Set.range (algebraMap B F)) {Mu : O → F → W → B[X]}
    (hM : ∀ o, ∀ ζ ∈ Z, ∀ i, (Mu o ζ i).natDegree ≤ finrank B F * μ + t)
    (A : Solver (μ * H + finrank B F * μ) d Dom W Unit) :
    let m := fun ζ : F => aeval σ.sg (minpoly B ζ)
    let ψ := fun (p : Hand (W → Dom → B) O F Ch) i => Mu p.out p.ζ i + m p.ζ * z p.late i
    ∃ Λ, ListProperty σ H ℒ (finrank B F + d) (.send (W → Dom → B) .done) Λ 0 Z εz
      (fun p (G : B[X]) => G.degree < (μ * H + finrank B F * μ + t : ℕ) ∧
        As ≤ #(passing univ p.past (ψ p) G))
      (fun _ G => G) ψ fun p G i => A.fracs (fun i _ x => ev (m p.ζ) x * p.past i x)
        (passing univ p.past (ψ p) G) (i, ()) / rat (m p.ζ) :=
  row_list σ hz hd hA hℒ hC hZ hM A

/-- The same as a complete level, with `ζ` and `z` in one draw. A valid `G` gives a witness by
solving `D m U = P` on the points where `G = ψ·U`. -/
theorem one_row [FiniteDimensional B F] (σ : Split B B I μ) {H t d ℒ : ℕ}
    {εz : ℝ} {ε' : ℝ≥0} {z : Ch → W → B[X]}
    (hz : ∀ χ i, (z χ i).natDegree ≤ t) (hd : d ≤ t)
    (hA : μ * H + t + 2 * (finrank B F * μ) + d ≤ As)
    (hℒ : pack Dom As (μ * H + 2 * (finrank B F * μ + d)) ≤ ℒ)
    (hC : ∀ (U₀ : Fin 1 → Unit → Dom → B) (U : W → Unit → Dom → B), Shift U₀ U t (finrank B F * μ) →
      Pr (fun χ => ¬ ForAllResponses (μ * H + finrank B F * μ + t) As U₀ U (fun _ => z χ)
        (CommonDenom (μ * H + finrank B F * μ) d U)) ≤ εz)
    {Z : Finset F} (hZ : ∀ ζ ∈ Z, ζ ∉ Set.range (algebraMap B F)) {π : St → Proto O}
    {y : O → W × I → F} {Adm : O → Set F[X]} {Rel : St → Table B (W × I) H → Prop}
    (s1 : ∀ st, S1 (Rel st) (π st) y Adm) {Φ : O → F → B[X] → F} {Mu : O → F → W → B[X]}
    (hR : ∀ o, ∀ ζ ∈ Z, Realises σ ζ (y o) (finrank B F * μ + t) (Φ o ζ) (Mu o ζ))
    (pr : Projection B H) (hε : ℒ * (((H + finrank B F + d - 1 : ℕ) : ℝ) / #Z) + εz ≤ ε') :
    (late W Dom (fun st => (π st).times ℒ) H ε' Z Ch).RBR fun p =>
      let m := aeval σ.sg (minpoly B p.ζ)
      ∀ G : B[X], G.degree < (μ * H + finrank B F * μ + t : ℕ) → p.h ∈ Adm p.out →
        Φ p.out p.ζ G = p.h.eval p.ζ →
        let S := passing univ p.U (fun i => Mu p.out p.ζ i + m * z p.χ i) G
        As ≤ #S → (∃ D, Denom (μ * H + finrank B F * μ) d S (fun i x => ev m x * p.U i x) D) ∧
          ∀ D P, Frac (μ * H + finrank B F * μ) d S (fun i x => ev m x * p.U i x) D P →
            Rel p.st fun j => pr.pr (σ.cmpRat (rat (P j.1) / rat (m * D)) j.2) :=
  row_sound σ hz hd hA hℒ hC hZ s1 hR pr hε

/-- Product weights meet `hR` here and in `pins`. -/
theorem product_weights [FiniteDimensional B F] (σ : Split B B I μ) {ζ : F} (hζ : IsGenerator B ζ)
    (y' : W → F) (y'' : I → F) (t : ℕ) :
    Realises σ ζ (fun j => y' j.1 * y'' j.2) (finrank B F * μ + t)
      (fun p => ∑ u, y'' u * aeval ζ (σ.cmp p u)) fun i => aeval σ.sg (rep B ζ (y' i)) :=
  have h := realises_product σ hζ y' y''
  ⟨h.add, h.semi, fun i => (h.deg i).trans
    ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (Nat.le_add_right _ _)), h.weight⟩

/-- `ψ = M + m z` is admissible. -/
theorem late_weights [FiniteDimensional B F] {σ : Split B B I μ} {ζ : F} {y : W × I → F} {t : ℕ}
    {Φ : B[X] → F} {Mu z : W → B[X]} (h : Realises σ ζ y (finrank B F * μ + t) Φ Mu)
    (hz : ∀ i, (z i).natDegree ≤ t) :
    Realises σ ζ y (finrank B F * μ + t) Φ fun i => Mu i + aeval σ.sg (minpoly B ζ) * z i := h.late hz

/-- Completeness of the one-row level, with the values of the table's rows as the oracle. -/
theorem one_row_complete [FiniteDimensional B F] (σ : Split B B I μ) {H t ℒ : ℕ} {ε' : ℝ≥0}
    {z : Ch → W → B[X]} (hz : ∀ χ i, (z χ i).natDegree ≤ t) {Z : Finset F} {π : St → Proto O}
    {y : O → W × I → F} {Adm : O → Set F[X]} {Φ : O → F → B[X] → F} {Mu : O → F → W → B[X]}
    (hR : ∀ o, ∀ ζ ∈ Z, Realises σ ζ (y o) (finrank B F * μ + t) (Φ o ζ) (Mu o ζ)) (st : St)
    (f : Table B (W × I) H) (hπ : (π st).Complete fun o => fold (y o) (fun j => (f j : B[X])) ∈ Adm o) :
    (late W Dom (fun st => (π st).times ℒ) H ε' Z Ch).Complete fun p => p.st = st ∧
      (p.U = fun i x => ev (σ.asm fun u => f (i, u)) x) ∧
      ∃ G : B[X], G.degree < (μ * H + finrank B F * μ + t : ℕ) ∧ p.h ∈ Adm p.out ∧
        Φ p.out p.ζ G = p.h.eval p.ζ ∧
        passing univ p.U (fun i => Mu p.out p.ζ i + aeval σ.sg (minpoly B p.ζ) * z p.χ i) G = univ :=
  late_complete σ hz hR st f hπ

section Rows
variable [FiniteDimensional B F] {H : ℕ}

/-- A one-row level as the last level of a tower. -/
theorem rows_last (lv : OneRow F I W Ch Dom H) {π : St → Proto O} {y' : O → W → F} {y'' : O → I → F}
    {Adm : O → Set F[X]} {Rel : St → Table B (W × I) H → Prop}
    (s1 : ∀ st, S1 (Rel st) (π st) (fun o j => y' o j.1 * y'' o j.2) Adm) {εq : ℝ≥0}
    {pts : Q → Set Dom} (hq : LastRound pts (lv.As - 1) εq) :
    Tower Rel ((lv.run π).onTop (·.st) (fun p G => some (lv.solve y' p G)) fun p =>
      clearLast εq pts (lv.eqs y'' Adm p) (lv.pass y' p)) :=
  row_last lv s1 hq

/-- A one-row level on top of any tower; the equations exist and say exactly what they should. -/
theorem rows_on_top [Fintype F] {St' : Type} {H' a b l t : ℕ} (lv : OneRow F I W Ch Dom H)
    (y' : O → W → F) (y'' : O → I → F) (Adm : O → Set F[X])
    (read : Table B ((Fin a → Bool) × (Fin b → Bool)) H' →ₗ[B] lv.Row) (hl : 1 + t ≤ 2 ^ l)
    {εq : ℝ≥0} {pts : Q → Fin t → Dom} (hq : LastRound (fun q => Set.range (pts q)) (lv.As - 1) εq)
    {next : Proto ((Fin (a + b) → F) × Dual F F[X] × F) →
      Proto (Outcome St' (Table B ((Fin a → Bool) × (Fin b → Bool)) H'))}
    (h : ∀ π' Rel', S1 Rel' π' (fun o j => eqw (fun i => o.1 (Fin.castAdd b i)) j.1 *
      eqw (fun i => o.1 (Fin.natAdd a i)) j.2) (fun o => {h | o.2.1 h = o.2.2}) →
      Tower (fun _ => Rel') (next π')) :
    ∃ (w : Late St W O F Ch Dom → Q → (Fin l → Bool) → (Fin (a + b) → Bool) → Dual F F[X])
      (v : Late St W O F Ch Dom → Q → (Fin l → Bool) → F),
      (∀ p q f, (∀ c, ∑ j, w p q c (Fin.append j.1 j.2) ((f j : B[X]).map (algebraMap B F)) = v p q c) ↔
        lv.eqs y'' Adm p (read f) ∧ ∀ i, lv.pass y' p (read f) (pts q i)) ∧
      ∀ (π : St → Proto O) (Rel : St → Table B (W × I) H → Prop),
        (∀ st, S1 (Rel st) (π st) (fun o j => y' o j.1 * y'' o j.2) Adm) →
        Tower Rel ((lv.run π).onTop (·.st) (fun p f => some (lv.solve y' p (read f))) fun p =>
          next (handDown εq (w p) (v p))) :=
  row_on_top lv y' y'' Adm read hl hq h

/-- Two one-row levels from end to end. -/
theorem rows_two [Fintype F] {Ch' Q' : Type} [Fintype Ch'] [Fintype Q'] {Dom' : Finset B}
    {H' a b l t : ℕ} (lv : OneRow F I W Ch Dom H)
    (lv' : OneRow F (Fin b → Bool) (Fin a → Bool) Ch' Dom' H') {π : St → Proto O} {y' : O → W → F}
    {y'' : O → I → F} {Adm : O → Set F[X]} {Rel : St → Table B (W × I) H → Prop}
    (s1 : ∀ st, S1 (Rel st) (π st) (fun o j => y' o j.1 * y'' o j.2) Adm)
    (read : Table B ((Fin a → Bool) × (Fin b → Bool)) H' →ₗ[B] lv.Row) (hl : 1 + t ≤ 2 ^ l)
    {εq εq' : ℝ≥0} {pts : Q → Fin t → Dom} (hq : LastRound (fun q => Set.range (pts q)) (lv.As - 1) εq)
    {pts' : Q' → Set Dom'} (hq' : LastRound pts' (lv'.As - 1) εq') :
    let y₁ := fun (o : (Fin (a + b) → F) × Dual F F[X] × F) => eqw fun i => o.1 (Fin.castAdd b i)
    let y₂ := fun (o : (Fin (a + b) → F) × Dual F F[X] × F) => eqw fun i => o.1 (Fin.natAdd a i)
    ∃ (w : Late St W O F Ch Dom → Q → (Fin l → Bool) → (Fin (a + b) → Bool) → Dual F F[X])
      (v : Late St W O F Ch Dom → Q → (Fin l → Bool) → F),
      (∀ p q f, (∀ c, ∑ j, w p q c (Fin.append j.1 j.2) ((f j : B[X]).map (algebraMap B F)) = v p q c) ↔
        lv.eqs y'' Adm p (read f) ∧ ∀ i, lv.pass y' p (read f) (pts q i)) ∧
      Tower Rel ((lv.run π).onTop (·.st) (fun p f => some (lv.solve y' p (read f))) fun p =>
        (lv'.run fun _ : Unit => handDown εq (w p) (v p)).onTop (·.st)
          (fun p' G => some (lv'.solve y₁ p' G)) fun p' =>
          clearLast εq' pts' (lv'.eqs y₂ (fun o => {h | o.2.1 h = o.2.2}) p') (lv'.pass y₁ p')) :=
  two_rows lv lv' s1 read hl hq hq'

/-- Enough cells hold every row. -/
theorem rows_cells (h : N ≤ Fintype.card J * H) :
    ∃ read : Table B J H →ₗ[B] degreeLT B N, Function.Surjective read :=
  read_exists h
end Rows

/-! ## Long multipliers -/

/-- The bound on `𝒥(a, b)`. -/
theorem pack_bound {a b j : ℕ} (hj : j < b) (hb : b ≤ a)
    (hd : (0 : ℝ) < (a - j) ^ 2 - (#Dom - j) * (b - 1 - j)) :
    (pack Dom a b : ℝ) ≤ (#Dom).choose j / a.choose j *
      ((#Dom - j) * (a - b + 1) / ((a - j) ^ 2 - (#Dom - j) * (b - 1 - j))) := pack_le hj hb hd

/-- At most `𝒥(A, N)` responses are live, with any offsets. -/
theorem live_bound (hN : N ≤ As) (U₀ : Fin s → M → Dom → K) (U : W → M → Dom → B)
    (z : Fin s → W → K[X]) : (live N As U₀ U z).encard ≤ pack Dom As N := live_le hN

/-- The types up to `ν₀` number at most `𝒥(A, k + 2ν₀)` for every `z`. -/
theorem few_live_low {t ν₀ : ℕ} {z : Fin s → W → K[X]} (hz : ∀ a i, (z a i).natDegree ≤ t)
    (hA : k + t + ν₀ ≤ As) (hν : k + 2 * ν₀ ≤ As) (U : W → M → Dom → B) :
    {g ∈ live (k + t) As 0 U z | CommonDenom k ν₀ U (agree 0 U z fun a c => g a c)}.encard ≤
      pack Dom As (k + 2 * ν₀) := low_types hz hA hν

/-- **Few live responses on average**. -/
theorem few_live_mean {Γ : Type} [Fintype Γ] [Nonempty M] {e κ : ℕ} (hk : 1 ≤ k) (he : 1 ≤ e) (hκ : 1 ≤ κ)
    {Xb : Fin e → K[X]} (hX : IsBasis Xb) {cls : Fin e → Γ} {z : Ch → Fin s → W → K[X]}
    (hz : ∀ χ a i, (z χ a i).degree < e) {p : ℕ → ℝ}
    (hp : ∀ ν ≤ r + 1, SpreadBound B z Xb cls κ ν (p ν)) (hr : r ≤ 2 * e - 2) (hA : k + e + r ≤ As)
    (hb : IsCoprimeSplitting Xb cls ∨ k + 3 * r ≤ As) (short : e ≤ r → IsCoprimeSplitting Xb cls ∧
      (Fintype.card M + 1 ≤ κ ∨ 2 ≤ κ ∧ ∀ j j', cls j = cls j')) (U : W → M → Dom → B) :
    Counts 0 U z (k + e - 1) As k r (epsLong #Dom As k e r p)
      fun ν => p ν * minCount Dom As (k + e - 1) k ν :=
  counts_spread hk he hκ hX hz hp hr hA (hb.imp_left (·.nested hX)) shift_zero fun h =>
    ⟨rfl, (short h).1.nested hX, (short h).2.elim (Nat.succ_le_succ Fintype.card_pos).trans And.left,
      (short h).2.imp_right And.right⟩

/-- The counts stand for offsets `∑ (M_i / m) U_i` if `r < e`. -/
theorem few_live_offsets {Γ : Type} [Fintype Γ] {e κ δ : ℕ} (hk : 1 ≤ k) (hκ : 1 ≤ κ)
    {Xb : Fin e → K[X]} (hX : IsBasis Xb) {cls : Fin e → Γ} {z : Ch → Fin s → W → K[X]}
    (hz : ∀ χ a i, (z χ a i).degree < e) {p : ℕ → ℝ}
    (hp : ∀ ν ≤ r + 1, SpreadBound B z Xb cls κ ν (p ν)) (hr : r < e) (hA : k + e + δ + r ≤ As)
    (hb : IsCoprimeSplitting Xb cls ∨ k + 3 * r ≤ As) {U₀ : Fin s → M → Dom → K}
    {U : W → M → Dom → B} (hU : Shift U₀ U (e - 1) δ) :
    Counts U₀ U z (k + e - 1) As k r (epsLong #Dom As k e r p)
      fun ν => p ν * minCount Dom As (k + e - 1) k ν :=
  counts_spread hk (by omega) hκ hX hz hp (by omega) hA (hb.imp_left (·.nested hX)) hU
    fun h => absurd hr (not_lt.2 h)

/-- Long multipliers for any challenge: the counts give the hypothesis `hC` of `one_row` with `d = ν₀`. -/
theorem long_multipliers {ε : ℝ} {mean : ℕ → ℝ} {U₀ : Fin s → M → Dom → K} {U : W → M → Dom → B}
    {z : Ch → Fin s → W → K[X]} (h : Counts U₀ U z N As k r ε mean) (hN : N ≤ As) (ν₀ : ℕ) :
    Pr (fun χ => ¬ ForAllResponses N As U₀ U (z χ) (CommonDenom k ν₀ U)) ≤
      ε + ∑ ν ∈ Icc (ν₀ + 1) r, mean ν := h.low hN ν₀

/-- **Long multipliers** for uniform `z`, `r = e - 1`; read `k₁` for `k`. -/
theorem long_multipliers_uniform [Fintype B] {δ : ℕ} (ν₀ : ℕ) (hk : 1 ≤ k) (hA : k + r + δ + (r + 1) ≤ As)
    (U₀ : Fin 1 → Unit → Dom → B) (U : W → Unit → Dom → B) (hU : Shift U₀ U r δ) :
    Pr (fun χ : W → Fin (r + 1) → B => ¬ ForAllResponses (k + r) As U₀ U (fun _ i => poly (χ i))
      (CommonDenom k ν₀ U)) ≤ bin #Dom As (k + r) (r + 1) * (1 / Fintype.card B) ^ (r + 1) +
      ∑ ν ∈ Icc (ν₀ + 1) r, (1 / Fintype.card B) ^ ν * minCount Dom As (k + r) k ν := uniform_low ν₀ hk hA U₀ U hU

/-! ## A few seeds; packed rows -/

/-- Seeds without parameters: at most `⌈ϑ⌉ - 1` polynomials of degree at most `d₀` fit a word on `A₀` points. -/
theorem seeds_no_parameters {d₀ ω A₀ : ℕ} (hd : 0 < d₀) (hn : 0 < #Dom) (hω : 0 < ω) {ϑ : ℝ}
    (hϑ : ϑ = (ω + 1 / 2) * √(#Dom / d₀)) (h₁ : d₀ + 1 ≤ A₀) (h₂ : ϑ * d₀ / ω ≤ A₀) (V : Dom → F) :
    {g : degreeLT F (d₀ + 1) | A₀ ≤ #{x | ev g.1 x = V x}}.encard ≤ (⌈ϑ⌉₊ - 1 : ℕ) :=
  list_no_parameters hd hn hω hϑ h₁ h₂ V

/-- The first step for seeds: if no words `X_j U_(i(j))` are independent, there is a
denominator of weight `r`. -/
theorem seeds_dependent (Ω : Type) [Field Ω] [Algebra K Ω]
    [Algebra B Ω] [IsScalarTower B K Ω] [Infinite Ω] {ρ₀ : ℕ} {Xb : Fin ρ₀ → K[X]}
    (hX : LinearIndependent K Xb) (hd : ∀ j, (Xb j).natDegree ≤ r) {U : W → M → Dom → B}
    {S : Finset Dom} (hS : k + 3 * r ≤ #S) (h : ∀ i : Fin ρ₀ → W, ∃ c : Fin ρ₀ → Ω, c ≠ 0 ∧
      Fits (k + r) S fun m x => ∑ j, c j * (algebraMap K Ω (ev (Xb j) x) * algebraMap B Ω (U (i j) m x))) :
    CommonDenom k r U S :=
  seeds_denominator Ω hX hd hS h

/-- **Packed rows**: `τ` is the conjugation, the halves are fixed by it, `θ` packs them. The test must
hold for all offsets. -/
theorem packed_halves {A : Type} [Fintype A] [FiniteDimensional B F] (σ : Split B B I μ) {H t d ℒ : ℕ} {εz : ℝ≥0}
    {τ : B →+* B} (hD : ∀ x : Dom, τ x = x) (hσ : σ.sg.map τ = σ.sg) {θ lam lam' : A → B}
    (hθ : ∀ a b, lam a * θ b + lam' a * τ (θ b) = if a = b then 1 else 0)
    {z : Ch → W → B[X]} (hz : ∀ χ i, (z χ i).natDegree ≤ t)
    (hA : μ * H + finrank B F * μ + t + 2 * (finrank B F * μ + d) ≤ As)
    (hℒ : pack Dom As (μ * H + 2 * (finrank B F * μ + d)) ≤ ℒ)
    (hC : FirstRound (M := Unit) (Dom := Dom) Set.univ (fun χ (_ : Fin 1) => z χ)
      (μ * H + finrank B F * μ + t) As (CommonDenom (μ * H + finrank B F * μ) d) εz)
    {Z : Finset F} {Mu : O → F → W × A → B[X]}
    (hM : ∀ o, ∀ ζ ∈ Z, ∀ j, (Mu o ζ j).natDegree ≤ finrank B F * μ + t)
    (Sol : Solver (μ * H + finrank B F * μ) d Dom W Unit) :
    let m := fun ζ : F => aeval σ.sg (minpoly B ζ)
    let ψ := fun (p : Hand (W × A → Dom → {b // τ b = b}) O F Ch) j =>
      Mu p.out p.ζ j + m p.ζ * (C (θ j.2) * z p.late j.1)
    let S := fun p G => passing univ (fun j x => (p.past j x).1) (ψ p) G
    let row := fun (p : Hand (W × A → Dom → {b // τ b = b}) O F Ch) i (_ : Unit) x =>
      ev (m p.ζ) x * ∑ a, θ a * (p.past (i, a) x).1
    ∃ Λ, ListProperty σ H ℒ (2 * (finrank B F + d)) (.send _ .done) Λ 0 Z εz
      (fun p (G : B[X]) => G.degree < (μ * H + finrank B F * μ + t : ℕ) ∧ As ≤ #(S p G))
      (fun _ G => G) ψ fun p G => halves τ lam lam' (m p.ζ * Sol.D (row p) (S p G))
        fun i => Sol.P (row p) (S p G) (i, ()) :=
  packed_list σ hD hσ hθ hz hA hℒ hC hM Sol

/-- The basis `1, t` meets `hθ`. -/
theorem packed_basis {τ : B →+* B} {t : B} (h : τ t ≠ t) : ∃ lam lam' : Fin 2 → B,
    ∀ a b, lam a * ![1, t] b + lam' a * τ (![1, t] b) = if a = b then 1 else 0 :=
  halves_dual h

/-! ## Outside values (pins) after ordinary folds -/

/-- **Pins**, put together with the list theorem for levels, for `w` rows; `J = j₁`. The witness depends on
`(χ, υ)` only. -/
theorem pins [Fintype B] [Fintype F] (σ : Split B B I μ) {w e τ H J ℒ₄ ℒ₅ : ℕ}
    {εz εζ : ℝ} {ε₁ ε₂ ε₃ : ℝ≥0} (U : Fin w → Dom → B) {Z : Finset F} (hZ : ∀ ζ ∈ Z, IsGenerator B ζ)
    {π : Proto O} {y : O → Fin w × I → F} {Adm : O → Set F[X]} {Rel : Table B (Fin w × I) H → Prop}
    (s1 : S1 Rel π y Adm) (s2 : S2 B π y) {Φ : O → F → B[X] → F} {Mu : F → Fin w → B[X]}
    {c δ N₁ : ℕ} (hc : finrank B F = c) (hδ : δ = c * μ) (hN₁ : N₁ = μ * H + δ + e - 1)
    (hR : ∀ o, ∀ ζ ∈ Z, Realises σ ζ (y o) (δ + (e - 1)) (Φ o ζ) (Mu ζ))
    (h2 : 2 ≤ c) (he : c ≤ e) (heJ : e ≤ J + 1)
    (hJ : ((#Dom).choose e * (1 / Fintype.card B) ^ e / (J + 1).choose e : ℝ) ≤ 1 / Fintype.card F)
    (hN : N₁ ≤ As) (h₄ : pack Dom As N₁ ≤ ℒ₄) (hA : μ * H + δ + 2 * (c - 1) ≤ As - J)
    (h₅ : pack Dom (As - J) (μ * H + δ + 2 * (c - 1)) ≤ ℒ₅) (hz : 0 < εz) (hζ : 0 < εζ)
    (hε₁ : ((N₁ + w * (δ + e) : ℕ) / #Z : ℝ) ^ τ * ((#Z * ℒ₅) ^ 2 + (ℒ₄ / εz) ^ (w + 1) / εζ) ≤ ε₁)
    (hε₂ : εζ + (H + 2 * c - 2 + c * τ : ℕ) / #Z ≤ ε₂) (hε₃ : εz + 2 / Fintype.card F ≤ ε₃) :
    ∃ wit : (Fin τ → F) → (Fin w → Fin τ → F) → Table B (Fin w × I) H,
      (projection B w e τ H Z ε₁ π ε₂ ε₃).RBR fun p =>
        let ψ := lateMult (Mu p.ζ) (aeval σ.sg (minpoly B p.ζ)) p.z
        ∀ G, Survives U N₁ As p.χ p.υ ψ G → p.h ∈ Adm p.out → Φ p.out p.ζ G = p.h.eval p.ζ →
          Rel (wit p.χ p.υ) ∧ #{x ∈ passing univ U ψ G |
            ∃ a, ev (σ.asm fun u => wit p.χ p.υ (a, u)) x ≠ U a x} ≤ J :=
  projection_sound σ U hZ s1 s2 hc hδ hN₁ hR h2 he heJ hJ hN h₄ hA h₅ hz hζ hε₁ hε₂ hε₃

/-- A merging coin (`l/|F|`) and sumcheck rounds (`2/|F|`) meet `s1` and `s2`, for the claims
`∑_u ω(c)_u(f_u) = v(c)` on the components of `f = ∑ θ_a f_a`. -/
theorem pins_rounds [Fintype F] {w l n H : ℕ} {θ : Fin w → F} (hθ : LinearIndependent B θ)
    (ω : (Fin l → Bool) → (Fin n → Bool) → Dual F F[X]) (v : (Fin l → Bool) → F) :
    S1 (fun f : Table B (Fin w × (Fin n → Bool)) H =>
        ∀ c, ∑ u, ω c u (fold θ fun a => (f (a, u) : B[X])) = v c)
      (handDown 0 (fun _ : Unit => ω) fun _ => v) (fun o j => θ j.1 * eqw o.1 j.2)
      (fun o => {h | o.2.1 h = o.2.2}) ∧
    S2 B (handDown 0 (fun _ : Unit => ω) fun _ => v)
      fun o (j : Fin w × (Fin n → Bool)) => θ j.1 * eqw o.1 j.2 := projection_rounds hθ ω v

/-- The list property itself; `star` is the one member of `Λ`. -/
theorem pins_list [Fintype B] [Fintype F] (σ : Split B B I μ) {w e τ H J ℒ₄ ℒ₅ : ℕ}
    {εz εζ : ℝ} {ε₁ ε₂ ε₃ : ℝ≥0} (U : Fin w → Dom → B) {Z : Finset F} (hZ : ∀ ζ ∈ Z, IsGenerator B ζ)
    {Mu : F → Fin w → B[X]} {c δ N₁ : ℕ} (hc : finrank B F = c) (hδ : δ = c * μ)
    (hN₁ : N₁ = μ * H + δ + e - 1) (hM : ∀ ζ ∈ Z, ∀ a, (Mu ζ a).natDegree ≤ δ + e)
    (h2 : 2 ≤ c) (he : c ≤ e) (heJ : e ≤ J + 1)
    (hJ : ((#Dom).choose e * (1 / Fintype.card B) ^ e / (J + 1).choose e : ℝ) ≤ 1 / Fintype.card F)
    (hN : N₁ ≤ As) (h₄ : pack Dom As N₁ ≤ ℒ₄) (hA : μ * H + δ + 2 * (c - 1) ≤ As - J)
    (h₅ : pack Dom (As - J) (μ * H + δ + 2 * (c - 1)) ≤ ℒ₅) (hz : 0 < εz) (hζ : 0 < εζ)
    (hε₁ : ((N₁ + w * (δ + e) : ℕ) / #Z : ℝ) ^ τ * ((#Z * ℒ₅) ^ 2 + (ℒ₄ / εz) ^ (w + 1) / εζ) ≤ ε₁)
    (hε₂ : εζ + (c * τ : ℕ) / #Z ≤ ε₂) (hε₃ : εz + 1 / Fintype.card F ≤ ε₃) :
    let ψ := fun t : Hand ((Fin τ → F) × (Fin w → Fin τ → F)) O F (Fin w → Fin e → B) =>
      lateMult (Mu t.ζ) (aeval σ.sg (minpoly B t.ζ)) t.late
    ∃ (Λ : (Fin τ → F) × (Fin w → Fin τ → F) → Finset (Fin w → RatFunc B))
      (star : (Fin τ → F) × (Fin w → Fin τ → F) → Fin w → RatFunc B),
      (∀ p, ∀ φ ∈ Λ p, φ ∈ fracList (μ * H) (δ + (c - 1)) (As - J) U) ∧
      ListProperty σ H 1 (2 * c - 1)
        (.coin ε₁ (Fin τ → Z) fun χ => .send (Fin w → Fin τ → F) fun υ => .done (fun j => (χ j).1, υ))
        Λ ε₂ Z ε₃ (fun t G => Survives U N₁ As t.past.1 t.past.2 (ψ t) G) (fun _ G => G) ψ
        fun t _ => star t.past :=
  pins_property σ U hZ hc hδ hN₁ hM h2 he heJ hJ hN h₄ hA h₅ hz hζ hε₁ hε₂ hε₃

/-- Completeness of this level. -/
theorem pins_complete [Fintype B] [FiniteDimensional B F] (σ : Split B B I μ) {w e τ H : ℕ}
    {ε₁ ε₂ ε₃ : ℝ≥0} {Z : Finset F} {π : Proto O} {y : O → Fin w × I → F} {Adm : O → Set F[X]}
    {Φ : O → F → B[X] → F} {Mu : F → Fin w → B[X]} {δ N₁ : ℕ} (hδ : δ = finrank B F * μ) (he : 0 < e)
    (hN₁ : N₁ = μ * H + δ + e - 1)
    (hR : ∀ o, ∀ ζ ∈ Z, Realises σ ζ (y o) (δ + (e - 1)) (Φ o ζ) (Mu ζ)) (f : Table B (Fin w × I) H)
    (hπ : π.Complete fun o => fold (y o) (fun j => (f j : B[X])) ∈ Adm o) :
    (projection B w e τ H Z ε₁ π ε₂ ε₃).Complete fun p =>
      ∃ G, Survives (fun a (x : Dom) => ev (σ.asm fun u => f (a, u)) x) N₁ #Dom p.χ p.υ
          (lateMult (Mu p.ζ) (aeval σ.sg (minpoly B p.ζ)) p.z) G ∧
        p.h ∈ Adm p.out ∧ Φ p.out p.ζ G = p.h.eval p.ζ :=
  projection_complete σ hδ he hN₁ hR f hπ

/-- Unique decoding on `S(G)` finds the witness. -/
theorem pins_decoding (σ : Split B B I μ) {H J : ℕ} {U : W → Dom → B} {S : Finset Dom}
    (hA : μ * H + 2 * J ≤ As) (hS : As ≤ #S) {f : Table B (W × I) H}
    (hf : #{x ∈ S | ∃ a, ev (σ.asm fun u => f (a, u)) x ≠ U a x} ≤ J) :
    ∃ g ∈ decode (μ * H) J U S, ∀ a u, σ.cmp (g a) u = f (a, u) :=
  pins_decode σ hA hS hf

section Folds
variable [Fintype F] {l R : ℕ}

/-- Sampled folds, from the last stage back to stage 0: rows of degree below `k` with
`2^l` cells, pins in `l₀ = R + l` variables. -/
theorem folds_chain {cells : degreeLT F k →ₗ[F] (Fin l → Bool) → F} (hc : Function.Injective cells)
    {A₁ ℒ j₂ j₃ τ : ℕ} (hk : k ≤ A₁) (hℒ : pack Dom A₁ k ≤ ℒ) (h₀ : 0 < ℒ) (hR : 0 < R) (h₂ : 0 < j₂)
    (h₃ : 0 < j₃) (h₃' : j₃ ≤ Fintype.card F) {η₁ η₂ : ℝ}
    (hη₁ : η₁ = (Fintype.card F * ℒ / j₃) ^ 3 * ((R + l : ℕ) / Fintype.card F) ^ τ)
    (hη₂ : η₂ = ∑ i ∈ range R, η₁ ^ ((i + 1 : ℕ) : ℝ)⁻¹) {ε₁ ε : ℝ≥0} (hε₁ : η₁ + η₂ ≤ ε₁)
    (hε : (#Dom / j₂ + j₃) / Fintype.card F + η₂ ≤ ε) (W : Dom → (Fin R → Bool) → F) :
    (Proto.coin ε₁ (Fin τ → (Fin R → F) × (Fin l → F)) fun χ => .send (Fin τ → F) fun v =>
      (moved (degreeLT F k) (fun i t => if h : i < R then (χ t).1 (Fin.rev ⟨i, h⟩) else 0)
        ε R W v).bind fun o => .done
        (Set.InjOn (fun f t => tableExt cells (χ t).1 (χ t).2 f) {f | A₁ ≤ #(fitSet f W)} ∧
        ∀ g, (∀ t, tableExt cells ![] (χ t).2 g = o.2.2 t) → A₁ + R * j₂ ≤ #(fitSet g o.2.1) →
          ∃ f, (∀ t, tableExt cells (χ t).1 (χ t).2 f = v t) ∧ g = o.1 f ∧
            #(fitSet g o.2.1 \ fitSet f W) ≤ R * j₂)).RBR id :=
  pinned_rs hc hk hℒ h₀ hR h₂ h₃ h₃' hη₁ hη₂ hε₁ hε W

/-- Cells exist. -/
theorem folds_cells (h : k ≤ 2 ^ l) :
    ∃ cells : degreeLT F k →ₗ[F] (Fin l → Bool) → F, Function.Injective cells :=
  cells_exist h

/-- Sampled folds stage by stage, for any linear columns `col`, list bound `ℒ` and pins that kill a nonzero
table with probability at most `η₀`; `θ i` bounds `η₁^(1/(i+1))`. -/
theorem folds_pinned {V C X Pt : Type} [AddCommGroup V] [Module F V] [AddCommGroup C] [Module F C]
    [Fintype X] [Fintype Pt] (col : X → V →ₗ[F] C) (val : ∀ R : ℕ, Pt → ((Fin R → Bool) → V) →ₗ[F] F)
    {A₁ ℒ j₂ j₃ τ : ℕ} {η₀ : ℝ} (h₀ : 0 ≤ η₀)
    (hv : ∀ R' ≤ R, ∀ v ≠ 0, Pr (fun p => val R' p v = 0) ≤ η₀)
    (h₂ : 0 < j₂) (h₃ : 0 < j₃) (hℒ : ∀ R' ≤ R, ∀ W : X → (Fin R' → Bool) → C,
      {f | A₁ ≤ #{x | (col x).compLeft _ f = W x}}.encard ≤ ℒ) {θ : ℕ → ℝ} (hθ : ∀ i, 0 < θ i)
    (hη : ∀ i < R, (Fintype.card F * ℒ / j₃) ^ 3 * η₀ ^ τ ≤ θ i ^ (i + 1)) {ε₁ ε : ℝ≥0}
    (hε₁ : ℒ.choose 2 * η₀ ^ τ + ∑ i ∈ range R, θ i ≤ ε₁)
    (hε : (Fintype.card X / j₂ + j₃) / Fintype.card F + ∑ i ∈ range R, θ i ≤ ε)
    (W : X → (Fin R → Bool) → C) :
    (Proto.coin ε₁ (Fin τ → Pt) fun χ => (folds col (fun R t => val R (χ t)) ε j₂ R A₁ W).bind fun ok =>
      .done (Set.InjOn (fun f t => val R (χ t) f) {f | A₁ ≤ #{x | (col x).compLeft _ f = W x}} ∧
        ok)).RBR id :=
  pinned_folds col val h₀ hv h₂ h₃ hℒ hθ hη hε₁ hε W

/-- Polynomial rows and multilinear pins meet these hypotheses. -/
theorem folds_instance {cells : degreeLT F k →ₗ[F] (Fin l → Bool) → F} (hc : Function.Injective cells)
    {A₁ : ℕ} (hk : k ≤ A₁) (R : ℕ) :
    ∃ (col : Dom → degreeLT F k →ₗ[F] F)
      (val : ∀ R' : ℕ, (Fin R → F) × (Fin l → F) → ((Fin R' → Bool) → degreeLT F k) →ₗ[F] F),
      (∀ x f, col x f = ev f.1 x) ∧ (∀ p f, val R p f = tableExt cells p.1 p.2 f) ∧
      (∀ p f, val 0 p f = tableExt cells ![] p.2 f) ∧
      (∀ R' < R, ∀ p f, val (R' + 1) p f = val R' p (fun b => f (Fin.cons false b)) +
        (if h : R' < R then p.1 (Fin.rev ⟨R', h⟩) else 0) *
          val R' p fun b => f (Fin.cons true b) - f (Fin.cons false b)) ∧
      (∀ R' ≤ R, ∀ f ≠ 0, Pr (fun p => val R' p f = 0) ≤ (R + l : ℕ) / Fintype.card F) ∧
      ∀ (R' : ℕ) (W : Dom → (Fin R' → Bool) → F),
        {f | A₁ ≤ #{x | (col x).compLeft _ f = W x}}.encard ≤ pack Dom A₁ k :=
  pinned_hyps hc hk R

/-- The tower. Values; the outer prefix `π₀`, sound for fixed tables, which may begin with the statement;
folds; the level of `pins_list` on the folded word. The witness depends on the points and values only. Its fold
fits all but `j₁` points of `S(G)`, and its rows fit all but `R j₂` of the points that the fold fits. -/
theorem tower {O' : Type} [Fintype B] {H c e τ' N₁ A A₁ ℒ j₁ j₂ j₃ τ : ℕ}
    (σ : Split B B I μ) (θ : Basis (Fin c) B F)
    {cells : degreeLT F (μ * H) →ₗ[F] (Fin l → Bool) → F} (hc : Function.Injective cells)
    (hk : μ * H ≤ A₁) (hℒ : pack Dom A₁ (μ * H) ≤ ℒ) (hℒ' : 0 < ℒ) (hR : 0 < R) (h₂ : 0 < j₂)
    (h₃ : 0 < j₃) (h₃' : j₃ ≤ Fintype.card F) {η₁ η₂ : ℝ}
    (hη₁ : η₁ = (Fintype.card F * ℒ / j₃) ^ 3 * ((R + l : ℕ) / Fintype.card F) ^ τ)
    (hη₂ : η₂ = ∑ i ∈ range R, η₁ ^ ((i + 1 : ℕ) : ℝ)⁻¹) {ε₁ ε : ℝ≥0} (hε₁ : η₁ + η₂ ≤ ε₁)
    (hε : (#Dom / j₂ + j₃) / Fintype.card F + η₂ ≤ ε) (W : Dom → (Fin R → Bool) → F)
    {π₀ : (Fin τ → (Fin R → F) × (Fin l → F)) → (Fin τ → F) → Proto O}
    {ω : O → (Fin R → Bool) → Dual F (degreeLT F (μ * H))}
    {cl : O → F} {Rel : O → ((Fin R → Bool) → degreeLT F (μ * H)) → Prop}
    (h₀ : ∀ χ v f, (π₀ χ v).RBR fun o => ∑ b, ω o b (f b) = cl o → Rel o f)
    (hA : A₁ + R * j₂ + j₁ ≤ A) {Z : Finset F} {ε₂ ε₃ ε₄ : ℝ≥0} {Adm : O' → Set F[X]}
    {π : (Fin τ → (Fin R → F) × (Fin l → F)) →
      ((Fin R → F) × Dual F (degreeLT F (μ * H)) × F) × (Fin τ → F) → Proto O'}
    {Φ : O' → F → B[X] → F} {Mu : F → Fin c → B[X]} {y : O' → Fin c × I → F}
    (hZ : ∀ ζ ∈ Z, IsGenerator B ζ)
    (s1 : ∀ χ o, S1 (fun f : Table B (Fin c × I) H => ∀ g : degreeLT F (μ * H), g.1 = σ.word θ f →
      o.1.2.1 g = o.1.2.2 ∧ ∀ t, tableExt cells ![] (χ t).2 (fun _ => g) = o.2 t) (π χ o) y Adm)
    (s2 : ∀ χ o, S2 B (π χ o) y) {δ ℒ₁ ℒ₂ : ℕ} {εz εζ : ℝ} (hδ : δ = c * μ) (hN₁ : N₁ = μ * H + δ + e - 1)
    (hM : ∀ o, ∀ ζ ∈ Z, Realises σ ζ (y o) (δ + (e - 1)) (Φ o ζ) (Mu ζ))
    (h2 : 2 ≤ c) (he : c ≤ e) (hej : e ≤ j₁ + 1)
    (hj : ((#Dom).choose e * (1 / Fintype.card B) ^ e / (j₁ + 1).choose e : ℝ) ≤ 1 / Fintype.card F)
    (hN : N₁ ≤ A) (hℒ₁ : pack Dom A N₁ ≤ ℒ₁) (hA' : μ * H + δ + 2 * (c - 1) ≤ A - j₁)
    (hℒ₂ : pack Dom (A - j₁) (μ * H + δ + 2 * (c - 1)) ≤ ℒ₂) (hz : 0 < εz) (hζ : 0 < εζ)
    (hε₂ : ((N₁ + c * (δ + e) : ℕ) / #Z : ℝ) ^ τ' * ((#Z * ℒ₂) ^ 2 + (ℒ₁ / εz) ^ (c + 1) / εζ) ≤ ε₂)
    (hε₃ : εζ + (H + 2 * c - 2 + c * τ' : ℕ) / #Z ≤ ε₃) (hε₄ : εz + 2 / Fintype.card F ≤ ε₄) :
    let U := fun (ξ : Fin R → F) a x => θ.repr (∑ b, eqw ξ b • W x b) a
    let ψ := fun p : Proj B F O' c e τ' => lateMult (Mu p.ζ) (aeval σ.sg (minpoly B p.ζ)) p.z
    ∃ wit : (Fin τ → (Fin R → F) × (Fin l → F)) → (Fin τ → F) → (Fin R → Bool) → degreeLT F (μ * H),
      (Proto.coin ε₁ (Fin τ → (Fin R → F) × (Fin l → F)) fun χ => .send (Fin τ → F) fun v =>
        (π₀ χ v).bind fun o₀ =>
        (foldRounds (fun i t => if h : i < R then (χ t).1 (Fin.rev ⟨i, h⟩) else 0) ε R (ω o₀) (cl o₀)
          v).bind fun o =>
        (projection B c e τ' H Z ε₂ (π χ o) ε₃ ε₄).bind fun p => .done ((χ, v, o₀), o.1.1, p)).RBR
        fun q => ∀ G, Survives (U q.2.1) N₁ A q.2.2.χ q.2.2.υ (ψ q.2.2) G → q.2.2.h ∈ Adm q.2.2.out →
          Φ q.2.2.out q.2.2.ζ G = q.2.2.h.eval q.2.2.ζ → Rel q.1.2.2 (wit q.1.1 q.1.2.1) ∧
          #{x ∈ passing univ (U q.2.1) (ψ q.2.2) G |
            ev (∑ b, eqw q.2.1 b • wit q.1.1 q.1.2.1 b).1 x ≠ ∑ b, eqw q.2.1 b • W x b} ≤ j₁ ∧
          #{x : Dom | ev (∑ b, eqw q.2.1 b • wit q.1.1 q.1.2.1 b).1 x = ∑ b, eqw q.2.1 b • W x b ∧
            ∃ b, ev (wit q.1.1 q.1.2.1 b).1 x ≠ W x b} ≤ R * j₂ :=
  tower_full σ θ hc hk hℒ hℒ' hR h₂ h₃ h₃' hη₁ hη₂ hε₁ hε W h₀ hA hZ s1 s2 hδ hN₁ hM h2 he hej hj hN hℒ₁
    hA' hℒ₂ hz hζ hε₂ hε₃ hε₄

/-- Completeness of the same tower. -/
theorem tower_honest {O' : Type} [Fintype B] {H c e τ' δ N₁ τ : ℕ}
    (σ : Split B B I μ) (θ : Basis (Fin c) B F)
    {cells : degreeLT F (μ * H) →ₗ[F] (Fin l → Bool) → F} (hc : Function.Injective cells)
    {ε₁ ε ε₂ ε₃ ε₄ : ℝ≥0} (f : (Fin R → Bool) → degreeLT F (μ * H))
    {π₀ : (Fin τ → (Fin R → F) × (Fin l → F)) → (Fin τ → F) → Proto O}
    {ω : O → (Fin R → Bool) → Dual F (degreeLT F (μ * H))} {cl : O → F}
    (h₀ : ∀ χ v, (π₀ χ v).Complete fun o => ∑ b, ω o b (f b) = cl o) {Z : Finset F}
    {Adm : O' → Set F[X]} {π : (Fin τ → (Fin R → F) × (Fin l → F)) →
      ((Fin R → F) × Dual F (degreeLT F (μ * H)) × F) × (Fin τ → F) → Proto O'}
    {Φ : O' → F → B[X] → F} {Mu : F → Fin c → B[X]} {y : O' → Fin c × I → F}
    (hπ : ∀ χ o (f' : Table B (Fin c × I) H) (g : degreeLT F (μ * H)), g.1 = σ.word θ f' →
      o.1.2.1 g = o.1.2.2 → (∀ t, tableExt cells ![] (χ t).2 (fun _ => g) = o.2 t) →
      (π χ o).Complete fun o' => fold (y o') (fun j => (f' j : B[X])) ∈ Adm o')
    (hδ : δ = c * μ) (he : 0 < e) (hN₁ : N₁ = μ * H + δ + e - 1)
    (hM : ∀ o, ∀ ζ ∈ Z, Realises σ ζ (y o) (δ + (e - 1)) (Φ o ζ) (Mu ζ)) :
    let U := fun (ξ : Fin R → F) a (x : Dom) => θ.repr (∑ b, eqw ξ b • ev (f b).1 x) a
    let ψ := fun p : Proj B F O' c e τ' => lateMult (Mu p.ζ) (aeval σ.sg (minpoly B p.ζ)) p.z
    (Proto.coin ε₁ (Fin τ → (Fin R → F) × (Fin l → F)) fun χ => .send (Fin τ → F) fun v =>
      (π₀ χ v).bind fun o₀ =>
      (foldRounds (fun i t => if h : i < R then (χ t).1 (Fin.rev ⟨i, h⟩) else 0) ε R (ω o₀) (cl o₀)
        v).bind fun o =>
      (projection B c e τ' H Z ε₂ (π χ o) ε₃ ε₄).bind fun p => .done ((χ, v, o₀), o.1.1, p)).Complete
      fun (_, ξ, p) => ∃ G, Survives (U ξ) N₁ #Dom p.χ p.υ (ψ p) G ∧
        p.h ∈ Adm p.out ∧ Φ p.out p.ζ G = p.h.eval p.ζ :=
  tower_complete σ θ hc f h₀ hπ hδ he hN₁ hM

/-- Linear claims on the word are claims on its components. -/
theorem tower_word {H w : ℕ} (σ : Split B B I μ)
    (θ : Fin w → F) (l : Dual F (degreeLT F (μ * H))) : ∃ ω : I → Dual F F[X],
      ∀ (f : Table B (Fin w × I) H) (g : degreeLT F (μ * H)), g.1 = σ.word θ f →
        l g = ∑ u, ω u (fold θ fun a => (f (a, u) : B[X])) :=
  word_claims σ θ l

/-- Merging coin and rounds meet `s1` and `s2` of `tower`. -/
theorem tower_rounds {H w n : ℕ}
    (σ : Split B B (Fin n → Bool) μ) {θ : Fin w → F} (hθ : LinearIndependent B θ)
    (ℓ : (Fin l → Bool) → Dual F (degreeLT F (μ * H))) (v : (Fin l → Bool) → F)
    {ω : (Fin l → Bool) → (Fin n → Bool) → Dual F F[X]}
    (hω : ∀ c (f : Table B (Fin w × (Fin n → Bool)) H) (g : degreeLT F (μ * H)), g.1 = σ.word θ f →
      ℓ c g = ∑ u, ω c u (fold θ fun a => (f (a, u) : B[X])))
    {Claims : degreeLT F (μ * H) → Prop} (h : ∀ g, (∀ c, ℓ c g = v c) → Claims g) :
    S1 (fun f : Table B (Fin w × (Fin n → Bool)) H => ∀ g, g.1 = σ.word θ f → Claims g)
      (handDown 0 (fun _ : Unit => ω) fun _ => v) (fun o j => θ j.1 * eqw o.1 j.2)
      (fun o => {h | o.2.1 h = o.2.2}) ∧
    S2 B (handDown 0 (fun _ : Unit => ω) fun _ => v)
      fun o (j : Fin w × (Fin n → Bool)) => θ j.1 * eqw o.1 j.2 :=
  tower_claims σ hθ ℓ v hω h

/-- Points and `γ` of the level above give `h₀` of `tower`; `levels_invalid` gives `h`. -/
theorem tower_prefix {V : Type} [AddCommGroup V] [Module F V] {εq : ℝ≥0}
    (w : Q → (Fin l → Bool) → (Fin R → Bool) → Dual F V) (v : Q → (Fin l → Bool) → F)
    (f : (Fin R → Bool) → V) (h : Pr (fun q => ∀ a, ∑ b, w q a b (f b) = v q a) ≤ εq) :
    (Proto.coin (εq + l / Fintype.card F) (Q × (Fin l → F)) .done).RBR fun c =>
      ∑ b, (∑ a, eqw c.2 a • w c.1 a b) (f b) ≠ ∑ a, eqw c.2 a * v c.1 a :=
  tower_merge w v f h

/-- A table within half the distance is unique. -/
theorem tower_unique {j : ℕ}
    {S : Finset Dom} (hS : k + 2 * j ≤ #S) {W : Dom → J → F} {f f' : J → degreeLT F k}
    (h : #{x ∈ S | ∃ b, ev (f b).1 x ≠ W x b} ≤ j) (h' : #{x ∈ S | ∃ b, ev (f' b).1 x ≠ W x b} ≤ j) :
    f = f' :=
  tower_decode hS h h'

/-- A row that fits a word over `B` on `k` points lies over `B`. -/
theorem tower_field {S : Finset Dom}
    (hS : k ≤ #S) {f : F[X]} (hf : f.degree < k) {U : Dom → B}
    (h : ∀ x ∈ S, ev f x = algebraMap B F (U x)) :
    ∃ f' : B[X], f'.degree < k ∧ f = f'.map (algebraMap B F) :=
  tower_descend hS hf h
end Folds

/-! ## Random oracle and hiding -/

/-- For every oracle proof. `good` says: if the verifier accepts, the extractor finds
a witness in the oracles. -/
theorem several_trees {Pos Col Out Str Lab Ext : Type} [Inhabited Col] [Fintype Lab] [Fintype Ext] {ε : ℝ}
    (hε : 0 ≤ ε) {π : Iop Pos Col Out} {good : Out × List (Pos → Col) → Prop}
    (h : (π.toProto []).RBR good) (fmt : π.Format Str (Lab × Ext)) (hg : π.Ground ε fmt)
    (path : Pos → List Bool) {Inp : Type} [Fintype Inp] (tag : Inp → Query Col Lab (ℕ × Str)) {n : ℕ}
    {adv : Prog Inp (Lab × Ext)} (hn : adv.Bound n) :
    Pr (fun H : Inp → Lab × Ext =>
      let log := adv.run tag H []
      let opens := fun root x c => Path log 0 root (path x) c
      ∃ i l p s o, Iop.Chain opens log ⟨π, fmt, []⟩ i l p ∧ Iop.Ends opens s p.2.2 o p.1 p.2.1 ∧
        ¬ good (o, p.2.2.map (descent log path))) ≤ n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) :=
  Iop.trees_sound hε h fmt hg path tag hn

section Embed
variable {Pos Col Out Out' V : Type} [Inhabited Col] [AddCommGroup V] [Module F V] [Fintype F]

/-- The compiled proof is such an oracle proof, at any depth. -/
theorem trees_last {Off : Set (Fin s → M → Dom → K)} {ε₁ εq : ℝ≥0} {z : Ch → Fin s → W → K[X]}
    {π : Ch → St → Proto (Final (W × M) L)} {pts : Q → List Dom}
    {ext : (W → M → Dom → B) → Finset Dom → Option Wit} {Rel : St → Wit → Prop}
    (h : (compile Off ε₁ z N π εq (fun q => {x | x ∈ pts q}) ext).Knowledge Rel)
    (pos : Dom → Pos) (off : Col → Fin s → M → K) (row : Col → W → M → B)
    (hOff : ∀ cols : Dom → Col, (fun a c x => off (cols x) a c) ∈ Off)
    {ι : Ch → St → Iop Pos Col (Final (W × M) L)} {Us : List (Pos → Col)}
    (hι : ∀ U χ st, (ι χ st).Runs (Us ++ [U]) (π χ st)) :
    ((Iop.last Us.length pos off row ε₁ z N ι εq pts).toProto Us).RBR fun o =>
      ∃ U, o.2 = Us ++ [U] ∧ (o.1.2 → ∃ w ∈ ext (o.1.1.state z off row (U ∘ pos)).U
        (o.1.1.state z off row (U ∘ pos)).S, Rel o.1.1.st w) :=
  iop_last h pos off row hOff hι

/-- A named level on top of any oracle proof. -/
theorem trees_tower {Wit' : Type} {Off : Set (Fin s → M → Dom → K)} {ε₁ ε₂ : ℝ≥0}
    {z : Ch → Fin s → W → K[X]} {name : Uu → Resp K M s N → Y} {name' : Ξ → Resp K M s N → Y'}
    {π : St → Proto O} {valid : Stage St K W M O Dom s N → Wit' → Prop}
    {ext : Stage St K W M O Dom s N → Wit' → Option Wit} {Rel : St → Wit → Prop}
    (h : (level Off ε₁ z name ε₂ name' π).RBR fun p => ∀ f, valid p f → ∃ w ∈ ext p f, Rel p.st w)
    (pos : Dom → Pos) (off : Col → Fin s → M → K) (row : Col → W → M → B)
    (hOff : ∀ cols : Dom → Col, (fun a c x => off (cols x) a c) ∈ Off) {ι : St → Iop Pos Col O}
    {Us : List (Pos → Col)} (hι : ∀ U st, (ι st).Runs (Us ++ [U]) (π st))
    {next : (Ch × Uu) × Y × Ξ × Y' × St × O → Iop Pos Col (Out × Prop)}
    {ext' : Out → List (Pos → Col) → Option Wit'}
    (h' : ∀ U tr, ((next tr).toProto (Us ++ [U])).RBR fun o => Us ++ [U] <+: o.2 ∧ (o.1.2 →
      ∃ f ∈ ext' o.1.1 o.2, valid (Iop.state z name name' off row (U ∘ pos) tr) f)) :
    (((Iop.named Ch Uu Y Ξ Y' ε₁ ε₂ ι).bind fun tr => (next tr).bind fun o =>
      .done ((tr, o.1), o.2)).toProto Us).RBR fun o => Us <+: o.2 ∧ (o.1.2 →
        let p := Iop.state z name name' off row (o.2[Us.length]?.getD default ∘ pos) o.1.1.1
        ∃ w ∈ (ext' o.1.1.2 o.2).bind (ext p), Rel p.st w) :=
  iop_tower h pos off row hOff hι h'

/-- Any level whose clear rounds `π` do not read its own oracle, on top of any oracle proof. -/
theorem trees_stage {Tr Wit' : Type} {π : Proto Tr} {valid : (Pos → Col) → Tr → Wit' → Prop}
    {ext : (Pos → Col) → Tr → Wit' → Option Wit} {Rel : Tr → Wit → Prop}
    (h : ∀ U, π.RBR fun tr => ∀ f, valid U tr f → ∃ w ∈ ext U tr f, Rel tr w)
    {ι : Iop Pos Col Tr} {Us : List (Pos → Col)} (hι : ∀ U, ι.Runs (Us ++ [U]) π)
    {next : Tr → Iop Pos Col (Out × Prop)} {ext' : Out → List (Pos → Col) → Option Wit'}
    (h' : ∀ U tr, ((next tr).toProto (Us ++ [U])).RBR fun o => Us ++ [U] <+: o.2 ∧
      (o.1.2 → ∃ f ∈ ext' o.1.1 o.2, valid U tr f)) :
    (((Iop.commit ι).bind fun tr => (next tr).bind fun o => .done ((tr, o.1), o.2)).toProto Us).RBR
      fun o => Us <+: o.2 ∧ (o.1.2 → ∃ w ∈ (ext' o.1.1.2 o.2).bind
        (ext (o.2[Us.length]?.getD default) o.1.1.1), Rel o.1.1.1 w) :=
  iop_stage h hι h'

/-- The one-row level has this form. -/
theorem trees_one_row {π : St → Proto O} {H : ℕ} {ε : ℝ≥0} {Z : Finset F} {good : Late St W O F Ch Dom → Prop}
    (h : (late W Dom π H ε Z Ch).RBR good) (U : W → Dom → B) :
    (Proto.send St fun st => (π st).bind fun o => .send (degreeLT F H) fun h =>
      .coin ε (Z × Ch) fun c => .done (st, o, h, c)).RBR
      fun t => good ⟨t.1, U, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩ := late_clear h U

/-- The cells in clear, then points and reads of oracle `j`: the base for `h'`. -/
theorem trees_clear {Cells : Type} {Θ j : ℕ} {εq : ℝ≥0} {pts : Q → List Dom}
    (hq : LastRound (fun q => {x | x ∈ pts q}) Θ εq) (pos : Dom → Pos) (eqs : Cells → Prop)
    (pass : Cells → Dom → Col → Prop) {Us : List (Pos → Col)} {U : Pos → Col} (hU : Us[j]? = some U) :
    ((Iop.send Cells fun f => .coin εq Q fun q => (Iop.readAll j ((pts q).map pos)).bind fun cols =>
      .done (f, eqs f ∧ ∀ x ∈ pts q, pass f x (cols (pos x)))).toProto Us).RBR fun o =>
      Us <+: o.2 ∧ (o.1.2 → ∃ f ∈ some o.1.1, eqs f ∧ Θ < #{x | pass f x (U (pos x))}) := iop_clear hq pos eqs pass hU

/-- These rounds read the columns at their points only. -/
theorem trees_down {l n j : ℕ} {pts : Q → List Pos} (εq : ℝ≥0)
    (w : Q → (Fin l → Bool) → (Fin n → Bool) → Dual F V) {v : Q → (Pos → Col) → (Fin l → Bool) → F}
    (hv : ∀ q U U', (∀ x ∈ pts q, U x = U' x) → v q U = v q U') {Us : List (Pos → Col)}
    {U : Pos → Col} (hU : Us[j]? = some U) :
    (Iop.down j pts εq w v).Runs Us (handDown εq w fun q => v q U) :=
  iop_down εq w hv hU

/-- Clear rounds run as they are. -/
theorem trees_lift (π : Proto Out) (Us : List (Pos → Col)) : (Iop.lift π).Runs Us π :=
  iop_lift π Us

/-- List factors pass through. -/
theorem trees_scale {ι : Iop Pos Col Out} {Us : List (Pos → Col)} {π : Proto Out} (h : ι.Runs Us π) (ℓ : ℕ) :
    (ι.times ℓ).Runs Us (π.times ℓ) := iop_scale h ℓ

/-- Runs compose. -/
theorem trees_bind {ι : Iop Pos Col Out} {f : Out → Iop Pos Col Out'} {Us : List (Pos → Col)}
    {π : Proto Out} {g : Out → Proto Out'} (h : ι.Runs Us π) (h' : ∀ o, (f o).Runs Us (g o)) :
    (ι.bind f).Runs Us (π.bind g) :=
  iop_runs_bind h h'
end Embed

section Hiding
variable [Fintype B] {d : ℕ} {z' z'' : B[X]} {T : Finset Dom}

/-- Used with `d = e - 1`: two provers whose plain views have one law, and whose unmasked
responses are fixed on the opened points `T` by the plain view, give one joint law of plain view,
response and opened values of the two new rows. -/
theorem hiding_view {R₀ R₁ V : Type} [Fintype R₀] [Fintype R₁] [Fintype V] (hc : IsCoprime z' z'')
    (hd : max z'.degree z''.degree = d) (hT : #T + d ≤ k) {pl₀ : R₀ → V} {pl₁ : R₁ → V}
    (law : ∀ v, Pr (fun ρ => pl₀ ρ = v) = Pr fun ρ => pl₁ ρ = v) {val : V → Dom → B}
    {g₀ : R₀ → B[X]} {g₁ : R₁ → B[X]}
    (h₀ : ∀ ρ, (g₀ ρ).degree < (k + d : ℕ) ∧ ∀ x ∈ T, ev (g₀ ρ) x = val (pl₀ ρ) x)
    (h₁ : ∀ ρ, (g₁ ρ).degree < (k + d : ℕ) ∧ ∀ x ∈ T, ev (g₁ ρ) x = val (pl₁ ρ) x)
    (E : V → B[X] → (T → B × B) → Prop) :
    Pr (fun c : R₀ × (Fin k → B) × (Fin k → B) => E (pl₀ c.1)
      (g₀ c.1 + z' * poly c.2.1 + z'' * poly c.2.2) fun x => (ev (poly c.2.1) x.1, ev (poly c.2.2) x.1)) =
    Pr fun c : R₁ × (Fin k → B) × (Fin k → B) => E (pl₁ c.1)
      (g₁ c.1 + z' * poly c.2.1 + z'' * poly c.2.2) fun x => (ev (poly c.2.1) x.1, ev (poly c.2.2) x.1) :=
  mask_view hc hd hT law h₀ h₁ E

/-- The prover stops with probability at most `2/Q`. -/
theorem hiding_stop (d : ℕ) :
    Pr (fun c : (Fin (d + 1) → B) × (Fin (d + 1) → B) => ¬ (IsCoprime (poly c.1) (poly c.2) ∧
      max (poly c.1).degree (poly c.2).degree = d)) ≤ 2 / Fintype.card B :=
  mask_stop d
end Hiding

/-! ## Names -/
section Hash
variable [Fintype K] {Xb : ℕ → K[X]} {Δ : K[X] →ₗ[K] K[X]} {θ : ℕ → K} {Pt : Finset K} {τ d : ℕ}

/-- The hashes of `d` independent polynomials are uniform. -/
theorem rank_hash {N' : ℕ} (hX : ∀ c, (Xb c).degree = c) (hΔ : ∀ c < N', Δ (Xb c) = θ c • Xb c)
    (hθ : Set.InjOn θ (Set.Iio N')) (hP : N' + τ - 1 ≤ #Pt) {g : Fin d → K[X]}
    (hg : LinearIndependent K g) (hN : ∀ a, (g a).degree < N') (v : Fin d → Fin τ → K) :
    Pr (fun u : Fin d → Pt → K => ∀ a, rankHash Xb Δ τ u (g a) = v a) =
      1 / Fintype.card K ^ (τ * d) := hash_uniform hX hΔ hθ hP hg hN v

/-- So the hash of the concatenated response keeps rank `d`. -/
theorem rank_hash_responses (hX : ∀ c, (Xb c).degree = c) (hΔ : ∀ c < s * N, Δ (Xb c) = θ c • Xb c)
    (hθ : Set.InjOn θ (Set.Iio (s * N))) (hP : s * N + τ - 1 ≤ #Pt) :
    KeepsRank K (fun (u : Fin d → Pt → K) (g : Resp K Unit s N) => rankHash Xb Δ τ u (concat g)) d
      (1 / Fintype.card K ^ (τ * d)) := hash_keepsRank hX hΔ hθ hP
end Hash

/-- A shorter key: `𝖧(g)_j = ∑_i u_(ij) g(χ_(ij))` keeps rank `d`, with `|F|/N'` for `Q`. -/
theorem shorter_key [Fintype F] [Algebra K F] (τ d : ℕ) :
    KeepsRank K (fun (κ : Fin τ → Fin d → F × F) (g : Resp K Unit s N) j =>
      ∑ i, (κ j i).2 * aeval (κ j i).1 (concat g)) d (((s * N : ℕ) / Fintype.card F) ^ (τ * d)) :=
  short_key τ

/-- Naming, for any set `A` of at most `ℒ` vectors and any hash that keeps rank `d`. -/
theorem naming_rank {V : Type} [AddCommGroup V] [Module K V] {name : Uu → V → Y} {d ℒ : ℕ} {ε : ℝ}
    (hd : 0 < d) (hε : 0 ≤ ε) (h : KeepsRank K name d ε) {A : Set V} (hA : A.encard ≤ ℒ) :
    Pr (fun u => ∃ y, d ≤ finrank K (vectorSpan K {g ∈ A | name u g = y})) ≤ ℒ.choose (d + 1) * ε :=
  names_flat hd hε h hA

theorem naming_count (hN : N ≤ As) {U₀ : Fin s → M → Dom → K} {U : W → M → Dom → B}
    {z : Fin s → W → K[X]} {d : ℕ} {G : Set (Resp K M s N)} (hG : G ⊆ live N As U₀ U z)
    (hd : finrank K (vectorSpan K G) < d) :
    G.encard ≤ ⌊(((#Dom - N + 1) / (As - N + 1) : ℝ)) ^ (d - 1)⌋₊ := flat_count hN hG hd

theorem naming_separate [Fintype F] [Algebra K F] (τ' : ℕ) {ℒ' : ℕ} {G : Set (Resp K Unit s N)}
    (hG : G.encard ≤ ℒ') :
    Pr (fun ξ : Fin τ' → F => ¬ Set.InjOn (fun g i => aeval (ξ i) (concat g)) G) ≤
      ℒ'.choose 2 * ((s * N : ℕ) / Fintype.card F) ^ τ' :=
  names_separate (by positivity) (points_keepRank τ') hG

/-- The values `g(χ)` meet `hp` below. -/
theorem naming_points [Fintype F] [Algebra K F] (τ' : ℕ) :
    KeepsRank K (fun (ξ : Fin τ' → F) (g : Resp K Unit s N) i => aeval (ξ i) (concat g)) 1
      (((s * N : ℕ) / Fintype.card F) ^ τ') := points_keepRank τ'

/-- The second polynomial, handed down, meets `hπ` below. -/
theorem naming_second [FiniteDimensional B F] (σ : Split B B I μ) {H : ℕ} (hH : 0 < H) {π : Proto O}
    {y' : O → W → F} {y'' : O → I → F} {Adm : O → Set F[X]} {Rel : Table B (W × I) H → Prop}
    (s1 : S1 Rel π (fun o j => y' o j.1 * y'' o j.2) Adm) {Z : Finset F}
    (hZ : ∀ ζ ∈ Z, IsGenerator B ζ) (pr : Projection B H) :
    let k₂ := μ * H + (finrank B F - 1) * μ
    SoundForFractions (μ * H) r (max As (k₂ + r) - 1)
      (fun φ => some fun j : W × I => pr.pr (σ.cmpRat (φ j.1) j.2)) Rel
      ((upToZeta π H ((H + r - 1 : ℕ) / #Z) Z).bind fun o => .send (degreeLT B k₂) fun g₂ =>
        .done (σ.lastChecks y' y'' Adm k₂ o g₂)) := second_handed σ hH s1 hZ pr

section Named
variable {z : Ch → Fin s → W → K[X]}

/-- The first two terms of the first error. With `ν₁ = ℒ₀ = 0`, `ℒ₁ = ℳ + 1` this is Markov's bound on
all types; with `ν₁ = ν₀ + 1` the types up to `ν₀` are counted for every `z`. -/
theorem named_list {t ν₁ ℒ₀ ℒ₁ : ℕ} {ε : ℝ} {mean : ℕ → ℝ} (hz : ∀ χ a i, (z χ a i).natDegree ≤ t)
    (hA : k + t + r ≤ As) (h : ∀ U : W → M → Dom → B, Counts 0 U z (k + t) As k r ε mean) (h₁ : 0 < ℒ₁)
    (h₀ : ∀ ν₀, ν₀ + 1 = ν₁ → ν₀ ≤ r ∧ k + 2 * ν₀ ≤ As ∧ pack Dom As (k + 2 * ν₀) ≤ ℒ₀) :
    FewLive (M := M) (Dom := Dom) {0} z (k + t) As k r (ℒ₀ + ℒ₁ - 1)
      (ε + (∑ ν ∈ Icc ν₁ r, mean ν) / ℒ₁) := fewLive_of_counts hz hA h h₁ h₀

/-- With `𝒥(A, N)` the middle term drops, and offsets are allowed. -/
theorem named_list_all {Off : Set (Fin s → M → Dom → K)} {ε : ℝ} {ℒ : ℕ} (hN : N ≤ As)
    (hℒ : pack Dom As N ≤ ℒ) (h : FirstRound Off z N As (CommonDenom k r) ε) :
    FewLive Off z N As k r ℒ ε := fewLive_pack hN hℒ h

/-- The list property of the named level, for any two names; `k₂ = k + δ`. -/
theorem named_level_list (σ : Split B B I μ) {H ℳ d δ : ℕ} {ε εh εp : ℝ≥0} {Off : Set (Fin s → M → Dom → K)}
    {name : Uu → Resp K M s N → Y} {name' : Ξ → Resp K M s N → Y'}
    (A : Solver (μ * H) r Dom W M) (hN : N ≤ As) (hd : 0 < d) (h₁ : FewLive Off z N As (μ * H) r ℳ ε)
    (hh : KeepsRank K name d εh) (hp : KeepsRank K name' 1 εp) {Z : Finset F}
    {Mu : O → F → W × M → B[X]} (hM : ∀ o, ∀ ζ ∈ Z, ∀ i, (Mu o ζ i).natDegree ≤ δ) :
    let S := fun (p : Stage St K W M Unit Dom s N) (g : Resp K M s N) =>
      agree p.U₀ p.U p.z fun a c => g a c
    ∃ Λ, ListProperty (Ch := Unit) σ H 1 r (level Off (ε + ℳ.choose (d + 1) * εh) z name
        (⌊(((#Dom - N + 1) / (As - N + 1) : ℝ)) ^ (d - 1)⌋₊.choose 2 * εp) name' fun _ => .done ())
      Λ 0 Z 0 (fun t (f : Resp K M s N × degreeLT B (μ * H + δ)) => t.past.named f.1 ∧
        max As (μ * H + δ + r) - 1 <
          #(passing (S t.past f.1) (fun i => t.past.U i.1 i.2) (Mu t.out t.ζ) f.2))
      (fun _ f => f.2) (fun t => Mu t.out t.ζ) fun t f => A.fracs t.past.U (S t.past f.1) :=
  named_property σ A hN hd h₁ hh hp hM

/-- The named level in full. -/
theorem named_level [Fintype K] [Fintype F] [Algebra K F] [FiniteDimensional B F] (σ : Split B B I μ)
    {H ℒ d τ τ' : ℕ} {ε : ℝ≥0} {Off : Set (Fin s → Unit → Dom → K)}
    {Xb : ℕ → K[X]} {Δ : K[X] →ₗ[K] K[X]} {θ : ℕ → K} {Pt : Finset K} (hX : ∀ c, (Xb c).degree = c)
    (hΔ : ∀ c < s * N, Δ (Xb c) = θ c • Xb c) (hθ : Set.InjOn θ (Set.Iio (s * N)))
    (hP : s * N + τ - 1 ≤ #Pt) (hN : N ≤ As) (hd : 0 < d) (hH : 0 < H)
    (h₁ : FewLive Off z N As (μ * H) r ℒ ε) {π : St → Proto O} {y' : O → W × Unit → F}
    {y'' : O → I → F} {Adm : O → Set F[X]} {Rel : St → Table B ((W × Unit) × I) H → Prop}
    (s1 : ∀ st, S1 (Rel st) (π st) (fun o j => y' o j.1 * y'' o j.2) Adm) {Z : Finset F}
    (hZ : ∀ ζ ∈ Z, IsGenerator B ζ) (A : Solver (μ * H) r Dom W Unit) (pr : Projection B H) :
    let ℒ' := ⌊(((#Dom - N + 1) / (As - N + 1) : ℝ)) ^ (d - 1)⌋₊
    let k₂ := μ * H + (finrank B F - 1) * μ
    (level Off (ε + ℒ.choose (d + 1) * (1 / Fintype.card K ^ (τ * d))) z
      (fun (u : Fin d → Pt → K) g => rankHash Xb Δ τ u (concat g))
      (ℒ'.choose 2 * ((s * N : ℕ) / Fintype.card F) ^ τ')
      (fun (ξ : Fin τ' → F) (g : Resp K Unit s N) i => aeval (ξ i) (concat g))
      fun st => upToZeta (π st) H ((H + r - 1 : ℕ) / #Z) Z).RBR fun p =>
      ∀ f, p.Valid (σ.lastChecks y' y'' Adm k₂) (max As (k₂ + r) - 1) f →
        Rel p.st fun j => pr.pr (σ.cmpRat (A.fracs p.U
          (agree p.U₀ p.U p.z fun a c => f.1 a c) j.1) j.2) :=
  level_second σ hX hΔ hθ hP hN hd hH h₁ s1 hZ A pr

/-- The same for any two names and any protocol that is sound for fixed fractions, with its last
message handed down. -/
theorem named_level_any {Off : Set (Fin s → M → Dom → K)} {ℒ d Θ : ℕ} {ε εh εp : ℝ≥0}
    {name : Uu → Resp K M s N → Y} {name' : Ξ → Resp K M s N → Y'} {π : St → Proto O}
    {fin : O → Msg → Final (W × M) L} {Rd : (W × M → RatFunc B) → Option Wit} {Rel : St → Wit → Prop}
    (A : Solver k r Dom W M) (hN : N ≤ As) (hd : 0 < d) (h₁ : FewLive Off z N As k r ℒ ε)
    (hh : KeepsRank K name d εh) (hp : KeepsRank K name' 1 εp) (hΘ : As - 1 ≤ Θ)
    (hπ : ∀ st, SoundForFractions k r Θ Rd (Rel st)
      ((π st).bind fun o => .send Msg fun m => .done (fin o m))) :
    (level Off (ε + ℒ.choose (d + 1) * εh) z name
      (⌊(((#Dom - N + 1) / (As - N + 1) : ℝ)) ^ (d - 1)⌋₊.choose 2 * εp) name' π).RBR fun p =>
      ∀ f, p.Valid fin Θ f → ∃ w ∈ Rd (A.fracs p.U (p.state fin f).S), Rel p.st w :=
  level_sound A hN hd h₁ hh hp hΘ hπ

/-- For the named level, `read` reads a table as a pair `(g, G)`. -/
theorem named_next [Fintype F] {l n H Θ : ℕ} {εq : ℝ≥0} {pts : Q → Set Dom} (hq : LastRound pts Θ εq)
    (p : Stage St K W M O Dom s N) (fin : O → Msg → Final (W × M) L)
    (read : Table B J H → Resp K M s N × Msg) (idx : J → Fin n → Bool)
    (w : Q → (Fin l → Bool) → (Fin n → Bool) → Dual F F[X]) (v : Q → (Fin l → Bool) → F)
    (h : ∀ f q, (∀ a, ∑ j, w q a (idx j) ((f j : B[X]).map (algebraMap B F)) = v q a) →
      p.named (read f).1 ∧ (p.state fin (read f)).accepts (pts q)) :
    S1 (fun f => p.Valid fin Θ (read f)) (handDown εq w v) (fun o j => eqw o.1 (idx j))
      fun o => {h | o.2.1 h = o.2.2} := next_tables hq p fin read idx w v h

/-- Completeness: the oracle holds the values of the rows `f` and no offset, and the honest pair has the names and
passes everywhere. -/
theorem named_complete {e : ℕ} {Off : Set (Fin s → M → Dom → K)} {ε₁ ε₂ : ℝ≥0}
    {name : Uu → Resp K M s N → Y} {name' : Ξ → Resp K M s N → Y'} {π : St → Proto O}
    {fin : O → Msg → Final (W × M) L} (hz : ∀ χ a i, (z χ a i).natDegree ≤ e) (hN : k + e ≤ N)
    (hOff : 0 ∈ Off) (f : W × M → B[X]) (hf : ∀ i, (f i).degree < k) (st : St)
    (hπ : ((π st).bind fun o => .send Msg fun m => .done (fin o m)).Complete fun o =>
      o.ok ∧ ∀ E ∈ o.eqs, ∀ x : Dom, atPoint E x (fun i => ev (f i) x) = 0) :
    (level Off ε₁ z name ε₂ name' π).Complete fun p => p.st = st ∧
      p.U₀ = 0 ∧ (p.U = fun i c => ev (f (i, c))) ∧
      ∃ f', p.named f'.1 ∧ (p.state fin f').accepts Set.univ :=
  level_honest hz hN hOff f hf st hπ
end Named

section Long
variable {R Ky : Type} [Fintype Ky]

/-- In the form of `named_level_any`: the fresh key hashes the name. -/
theorem long_names_hashed [Fintype R] {Off : Set (Fin s → M → Dom → K)} {z : Ch → Fin s → W → K[X]}
    {Dom' : Finset B} {ℳ ℳ' d d' Θ kt At : ℕ} {ε εh εk εp : ℝ≥0}
    {name : Uu → Resp K M s N → Resp B R 1 kt} {hash : Ky → Resp B R 1 kt → Y}
    {name' : Ξ → Resp K M s N → Y'} {π : St → Proto O}
    {fin : O → Msg → Final (W × M) L} {Rd : (W × M → RatFunc B) → Option Wit} {Rel : St → Wit → Prop}
    (A : Solver k r Dom W M) (hN : N ≤ As) (hd : 0 < d) (hd' : 0 < d')
    (h₁ : FewLive Off z N As k r ℳ ε) (hh : KeepsRank K name d εh) (hk : KeepsRank B hash d' εk)
    (hp : KeepsRank K name' 1 εp) (hA : kt ≤ At) (hℳ : pack Dom' At kt ≤ ℳ')
    (hΘ : As - 1 ≤ Θ) (hπ : ∀ st, SoundForFractions k r Θ Rd (Rel st)
      ((π st).bind fun o => .send Msg fun m => .done (fin o m))) :
    (longLevel' Off Dom' (ε + ℳ.choose (d + 1) * εh) z name (ℳ'.choose (d' + 1) * εk) hash
      ((⌊(((#Dom' - kt + 1) / (At - kt + 1) : ℝ)) ^ (d' - 1)⌋₊ *
        ⌊(((#Dom - N + 1) / (As - N + 1) : ℝ)) ^ (d - 1)⌋₊).choose 2 * εp) name' π).RBR fun p =>
      ∀ f, p.1.Valid fin Θ f → At ≤ #(p.2 f.1) →
        ∃ w ∈ Rd (A.fracs p.1.U (p.1.state fin f).S), Rel p.1.st w :=
  long_sound_name A hN hd hd' h₁ hh hk hp hA hℳ hΘ hπ

/-- Completeness, with the same first oracle. -/
theorem long_names_complete [Fintype R] {e kt : ℕ} {Dom' : Finset B}
    {Off : Set (Fin s → M → Dom → K)} {z : Ch → Fin s → W → K[X]} {ε₁ ε₂ ε₃ : ℝ≥0}
    {name : Uu → Resp K M s N → Resp B R 1 kt} {hash : Ky → Resp B R 1 kt → Y}
    {name' : Ξ → Resp K M s N → Y'} {π : St → Proto O} {fin : O → Msg → Final (W × M) L}
    (hz : ∀ χ a i, (z χ a i).natDegree ≤ e) (hN : k + e ≤ N) (hOff : 0 ∈ Off) (f : W × M → B[X])
    (hf : ∀ i, (f i).degree < k) (st : St)
    (hπ : ((π st).bind fun o => .send Msg fun m => .done (fin o m)).Complete fun o =>
      o.ok ∧ ∀ E ∈ o.eqs, ∀ x : Dom, atPoint E x (fun i => ev (f i) x) = 0) :
    (longLevel' Off Dom' ε₁ z name ε₂ hash ε₃ name' π).Complete fun p => p.1.st = st ∧
      p.1.U₀ = 0 ∧ (p.1.U = fun i c => ev (f (i, c))) ∧
      ∃ f', p.1.named f'.1 ∧ (p.1.state fin f').accepts Set.univ ∧ p.2 f'.1 = univ :=
  long_complete hz hN hOff f hf st hπ

/-- `rank_hash` on the rows of the name meets `hk`. -/
theorem long_names_rank [Fintype B] {Xb : ℕ → B[X]} {Δ : B[X] →ₗ[B] B[X]} {θ : ℕ → B} {Pt : Finset B}
    {w kt τ d : ℕ} (hX : ∀ c, (Xb c).degree = c) (hΔ : ∀ c < w * kt, Δ (Xb c) = θ c • Xb c)
    (hθ : Set.InjOn θ (Set.Iio (w * kt))) (hP : w * kt + τ - 1 ≤ #Pt) :
    KeepsRank B (fun (u : Fin d → Pt → B) (π : Resp B (Fin w) 1 kt) =>
      rankHash Xb Δ τ u (concat fun i _ => π 0 i)) d (1 / Fintype.card B ^ (τ * d)) :=
  rows_rankHash hX hΔ hθ hP

/-- So does the key `ξ_x α_x^i` over `F`, for one value. -/
theorem long_names_key [Fintype F] {Xb : ℕ → B[X]} (hX : ∀ c, (Xb c).degree = c) {Pt : Finset B}
    {w kt τ : ℕ} (hP : kt + τ - 1 ≤ #Pt) :
    KeepsRank B (fun (κ : Pt → F × F) (π : Resp B (Fin w) 1 kt) (j : Fin τ) => ∑ x : Pt,
      (Xb j).eval x.1 • ((κ x).1 * ∑ i : Fin w, (π 0 i).1.eval x.1 • (κ x).2 ^ (i : ℕ))) 1
      ((w / Fintype.card F) ^ τ) :=
  rows_key hX hP

/-- The variant in which the fresh key hashes `g` again. -/
theorem long_names {Off : Set (Fin s → M → Dom → K)} {z : Ch → Fin s → W → K[X]} {Dom' : Finset B}
    {ℳ ℳ' d Θ kt At : ℕ} {ε εh εk εp : ℝ≥0} {name : Uu → Resp K M s N → R → degreeLT B kt}
    {name₂ : Ky → Resp K M s N → Y} {name' : Ξ → Resp K M s N → Y'} {π : St → Proto O}
    {fin : O → Msg → Final (W × M) L} {Rd : (W × M → RatFunc B) → Option Wit} {Rel : St → Wit → Prop}
    (A : Solver k r Dom W M) (hN : N ≤ As) (hd : 0 < d) (h₁ : FewLive Off z N As k r ℳ ε)
    (hh : KeepsRank K name d εh) (hk : KeepsRank K name₂ d εk) (hp : KeepsRank K name' 1 εp)
    (hA : kt ≤ At) (hℳ : pack Dom' At kt * ⌊(((#Dom - N + 1) / (As - N + 1) : ℝ)) ^ (d - 1)⌋₊ ≤ ℳ')
    (hΘ : As - 1 ≤ Θ) (hπ : ∀ st, SoundForFractions k r Θ Rd (Rel st)
      ((π st).bind fun o => .send Msg fun m => .done (fin o m))) :
    (longLevel Off Dom' (ε + ℳ.choose (d + 1) * εh) z name (ℳ'.choose (d + 1) * εk) name₂
      (⌊(((#Dom - N + 1) / (As - N + 1) : ℝ)) ^ (d - 1)⌋₊.choose 2 * εp) name' π).RBR fun p =>
      ∀ f, p.1.Valid fin Θ f → At ≤ #(p.2 f.1) →
        ∃ w ∈ Rd (A.fracs p.1.U (p.1.state fin f).S), Rel p.1.st w :=
  long_sound A hN hd h₁ hh hk hp hA hℳ hΘ hπ

/-- A name may be written as rows. -/
theorem long_names_rows {V : Type} [AddCommGroup V] [Module K V] {name : Uu → V → Y} {d : ℕ} {ε : ℝ}
    (h : KeepsRank K name d ε) {enc : Y → Y'} (he : enc.Injective) :
    KeepsRank K (fun u g => enc (name u g)) d ε :=
  keepsRank_rows h he

/-- With two oracles: the larger of the two last errors. -/
theorem long_names_next [Fintype F] {Dom' : Finset B}
    {l n H Θ At : ℕ} {εq εq' : ℝ≥0} {pts : Q → Set Dom} {pts' : Q → Set Dom'}
    (hq : LastRound pts Θ εq) (hq' : LastRound pts' (At - 1) εq')
    (p : Stage St K W M O Dom s N × (Resp K M s N → Finset Dom')) (fin : O → Msg → Final (W × M) L)
    (read : Table B J H → Resp K M s N × Msg) (idx : J → Fin n → Bool)
    (w : Q → (Fin l → Bool) → (Fin n → Bool) → Dual F F[X]) (v : Q → (Fin l → Bool) → F)
    (h : ∀ f q, (∀ a, ∑ j, w q a (idx j) ((f j : B[X]).map (algebraMap B F)) = v q a) →
      (p.1.named (read f).1 ∧ (p.1.state fin (read f)).accepts (pts q)) ∧ pts' q ⊆ p.2 (read f).1) :
    S1 (fun f => p.1.Valid fin Θ (read f) ∧ At ≤ #(p.2 (read f).1)) (handDown (max εq εq') w v)
      (fun o j => eqw o.1 (idx j)) fun o => {h | o.2.1 h = o.2.2} :=
  long_tables hq hq' p fin read idx w v h
end Long

/-! ## Product multipliers -/
section Products
variable [Fintype K] {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂]

/-- The test theorem, with any offsets. -/
theorem products_test (hA : k + 3 * r + 1 ≤ As)
    (Off : Set (Fin s → M → Dom → K)) :
    FirstRound Off (prodMult : (Fin s → (W₁ → Fin (r + 1) → K) × (W₂ → Fin (r + 1) → K)) → _)
      (k + 2 * r) As (fun U S => CommonDenom k r U S ∧ UniqueFrac k r U S)
      ((4 / Fintype.card K) ^ (s * (r + 1)) * bin #Dom As (k + 2 * r) (r + 1)) :=
  product_round hA Off

/-- The counts with `𝗉(ν) = (2/Q)^(sν)`. -/
theorem products_counts (hA : k + 3 * r + 1 ≤ As)
    (U : W₁ × W₂ → M → Dom → B) :
    Counts 0 U (prodMult : (Fin s → (W₁ → Fin (r + 1) → K) × (W₂ → Fin (r + 1) → K)) → _)
      (k + 2 * r) As k r ((4 / Fintype.card K) ^ (s * (r + 1)) * bin #Dom As (k + 2 * r) (r + 1))
      fun ν => (2 / Fintype.card K) ^ (s * ν) * minCount Dom As (k + 2 * r) k ν :=
  product_counts hA shift_zero

/-- The counts with offsets `∑ (M_i / m) U_i`. -/
theorem products_offsets {δ : ℕ}
    (hA : k + 3 * r + 1 + δ ≤ As) {U₀ : Fin s → M → Dom → K}
    {U : W₁ × W₂ → M → Dom → B} (hU : Shift U₀ U (2 * r) δ) :
    Counts U₀ U (prodMult : (Fin s → (W₁ → Fin (r + 1) → K) × (W₂ → Fin (r + 1) → K)) → _)
      (k + 2 * r) As k r ((4 / Fintype.card K) ^ (s * (r + 1)) * bin #Dom As (k + 2 * r) (r + 1))
      fun ν => (2 / Fintype.card K) ^ (s * ν) * minCount Dom As (k + 2 * r) k ν :=
  product_counts hA hU
end Products
end PolyMultLevels.LevelStatements
