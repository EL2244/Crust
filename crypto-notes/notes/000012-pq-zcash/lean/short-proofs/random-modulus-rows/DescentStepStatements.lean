import RowLevels.DescentStep
import RowLevels.LevelHypotheses
/-!
# The block proof's inner levels, and the step from one level to the next

These statements serve notes/short-proofs/flat-block-proof.md. The "descent" is the induction over the levels of that proof.
-/
open Polynomial Finset Module
open scoped Classical NNReal
namespace BlockRowFolds
open PolyMultLevels FoldTowerTests

/-! ## The steps -/
/-- The switch identity: W^j are the cells of the words φ. -/
theorem switch_identity {E F X J : Type} [Field E] [Field F] [Algebra E F] [Fintype E] [Fintype F]
    [Fintype X] [Fintype J] (e : Basis J E F) (es : J → F)
    (hes : ∀ j j', Algebra.trace E F (es j * e j') = if j' = j then 1 else 0) (Ψ : J → X → F) (W : J → X → E) :
    ∑ j, ∑ x, Ψ j x * algebraMap E F (W j x) = tot (Fintype.card E) (finrank E F) fun i =>
      firstW (Fintype.card E) (finrank E F) es Ψ i fun x => ∑ j, W j x • e j := by
  apply BlockRowProofs.switch_identity <;> assumption

/-- For a fixed table a false claim outlasts each switch round off one coin. -/
theorem switch_sound {E F V : Type} [Field E] [Field F] [Algebra E F] [Fintype E] [Fintype F]
    [AddCommGroup V] [Module F V] {m : ℕ} (hm : finrank E F = 2 ^ m) (s : ℕ → Dual F V) (v : F) (φ : V)
    (h : v ≠ tot (Fintype.card E) (2 ^ m) fun i => s i φ) :
    (switch m (Fintype.card E) s v).RBR fun o => o.1 φ ≠ o.2 := by
  apply BlockRowProofs.switch_sound <;> assumption

/-- A true claim stays true. -/
theorem switch_complete {E F V : Type} [Field E] [Field F] [Algebra E F] [Fintype E] [Fintype F]
    [AddCommGroup V] [Module F V] {m : ℕ} (hm : finrank E F = 2 ^ m) (s : ℕ → Dual F V) (φ : V) :
    (switch m (Fintype.card E) s (tot (Fintype.card E) (2 ^ m) fun i => s i φ)).Complete fun o => o.1 φ = o.2 := by
  apply BlockRowProofs.switch_complete <;> assumption

/-- The closing at n terms (n = 4), a_i, b_i, c being the values on a fixed table. -/
theorem closing {F : Type} [Field F] [Fintype F] {n : ℕ} (v c : F) (a b : Fin n → F) :
    (v ≠ c + ∑ i, a i * b i → ∀ α : Fin n → F, Pr (fun γ : Fin n → F =>
      v + ∑ i, γ i * α i = c + ∑ i, (α i * b i + γ i * a i)) ≤ 1 / Fintype.card F) ∧
    (v = c + ∑ i, a i * b i → ∀ γ : Fin n → F, v + ∑ i, γ i * a i = c + ∑ i, (a i * b i + γ i * a i)) := by
  apply BlockRowProofs.closing <;> assumption

/-- The fields exist. -/
theorem fields_exist : ∃ (B F : Type) (_ : Field B) (_ : Field F) (_ : Algebra B F) (_ : Fintype B) (_ : Fintype F),
    Fintype.card B = 2 ^ 32 ∧ Fintype.card F = 2 ^ 128 := by
  apply BlockRowProofs.fields_exist <;> assumption

/-- The 66 listed inner levels: conditions of the inner-level lemma, and 134 or 133 bits a round. -/
theorem levels_hold : ∀ x ∈ levels, x.Holds := BlockRowProofs.levels_hold

variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F]

/-! ## Inner levels -/
/-- **Inner levels**, R = r + 1, on any set of found columns (l.c.n ≤ ℓ); with formats and the decoder. -/
theorem inner_level_sound (l : Lvl B F) {Ξ : Type} [Fintype Ξ] {τ r ℓ nZ As a j j₁ D : ℕ} {κ ε' ε'' : ℝ≥0}
    (z : Ξ → l.c.Pts τ (r + 1)) (hκ : l.c.Kills z κ) (hn : l.c.n ≤ ℓ) (h0 : 0 < nZ) (hZ : nZ ≤ #l.Z)
    (h' : 0 < ε') (h'' : 0 < ε'')
    (h : Cond (Fintype.card B) (Fintype.card F) (finrank B F) ℓ l.c.k l.μ l.e (r + 1) As a j j₁ D)
    (U : l.c.Oracle (r + 1)) :
    ∃ bad : Ξ → Prop, Pr bad ≤ errS (Fintype.card F) ℓ l.c.k (r + 1) a D κ ∧ ∀ ξ, ¬ bad ξ → ∀ v s,
      (l.Lam0 a U (z ξ) v s).Subsingleton ∧
      (l.folds (errF (Fintype.card F) ℓ l.c.k (r + 1) a j D κ)
        (errX (Fintype.card F) (finrank B F) nZ ℓ l.c.k l.μ l.e l.τ' As j₁ ε' ε'')
        (errRounds (Fintype.card F) (finrank B F) nZ l.H l.τ' ε' ε'') (z ξ) v s).RBR fun o =>
        o.2.Test → ∀ G, o.2.Eqs G →
        let S := o.2.pass (fun x => foldAll l.c.lag o.1 (U x)) G
        As ≤ #S → ∃ φ ∈ l.Lam0 a U (z ξ) v s, #(S \ l.c.fit φ U) ≤ j₁ + (r + 1) * j ∧
          o.2.claim.1 (foldAll l.c.lag o.1 φ) = o.2.claim.2 ∧
          (∀ W : Submodule B (Tab (r + 1) F), (∀ x, U x ∈ W) → l.c.InFormat W φ) ∧
          ∀ dec, l.c.Decodes dec → ∀ T ⊆ S, l.c.k + 2 * (j₁ + (r + 1) * j) ≤ #T →
            (fun b => dec (fun x => U x b) T) = φ := by
  apply BlockRowProofs.inner_level_sound <;> assumption

/-- Honest rows pass the tail tests after the folds, with their equations, with G = Tr(Λ f). -/
theorem tail_complete (l : Lvl B F) (he : 0 < l.e) {τ : ℕ} (ε₈ : ℝ≥0) (z : Fin τ → Fin l.c.ν → F)
    (g : l.c.Row) (ω : Dual F l.c.Row) (χ : Fin l.τ' → l.Z) :
    (l.tail ε₈ z (fun t => l.c.ext (z t) g) (ω, ω g) χ).Complete fun o =>
      o.Test ∧ o.Eqs (trX B (l.Lam o.ζ o.Z * l.c.poly g)) ∧
      o.pass (fun x => ev (l.c.poly g) x) (trX B (l.Lam o.ζ o.Z * l.c.poly g)) = univ := by
  apply BlockRowProofs.tail_complete <;> assumption

/-- Honest tables pass, for any linear form on the folded row. -/
theorem folds_complete (l : Lvl B F) (he : 0 < l.e) {τ r : ℕ} (εf εχ ε₈ : ℝ≥0) (z : l.c.Pts τ (r + 1))
    (φ : Tab (r + 1) l.c.Row) (ω : (Fin (r + 1) → F) → Dual F l.c.Row) :
    (l.folds εf εχ ε₈ z (fun t => l.c.val (z t) φ) fun t => l.c.val (l.c.rest z t) (slope l.c.lag φ)).Complete
      fun o => o.2.claim.1 = ω o.1 ∧ o.2.Test ∧
        ∃ G, o.2.Eqs G ∧ o.2.pass (fun x => foldAll l.c.lag o.1 (l.c.col φ x)) G = univ := by
  apply BlockRowProofs.folds_complete <;> assumption

/-- Levels exist, with Z = F° of at least q - Q² elements. -/
theorem level_exists (Dom : Finset B) {ν H lc : ℕ} (e τ' : ℕ) (h2 : 2 ≤ 2 ^ ν * H) (hn : 2 ^ ν * H < #Dom)
    (hc : 2 ^ ν * H ≤ 2 ^ lc) (h4 : finrank B F = 4) : ∃ l : Lvl B F, l.c.Dom = Dom ∧ l.ν = ν ∧ l.μ = 2 ^ ν ∧
      l.H = H ∧ l.e = e ∧ l.τ' = τ' ∧ l.c.ν = lc ∧ Fintype.card F - Fintype.card B ^ 2 ≤ #l.Z := by
  apply BlockRowProofs.level_exists <;> assumption

/-- The listed levels meet the hypotheses of inner_level_sound, for uniform and for coded samples. -/
theorem row_applies {x : LRow} (hx : x ∈ levels) (hB : Fintype.card B = 2 ^ 32) (hF : Fintype.card F = 2 ^ 128) :
    (∃ Dom : Finset B, #Dom = x.ℓ) ∧ 2 ^ x.ν * x.H < x.ℓ ∧ ∀ Dom : Finset B, 2 ^ x.ν * x.H < #Dom →
    ∃ l : Lvl B F, l.c.Dom = Dom ∧ l.ν = x.ν ∧ l.H = x.H ∧ l.τ' = x.τ' ∧ l.c.k = 2 ^ x.ν * x.H ∧ l.μ = 2 ^ x.ν ∧
      l.e = 9 ∧ finrank B F = 4 ∧ 2 ^ 128 - 2 ^ 64 ≤ #l.Z ∧ l.c.Kills (id : l.c.Pts 7 (3 + 1) → _) x.κ ∧
      (∀ (i₁ i₂ : Fin l.c.ν) (y : Fin 10 → F), y.Injective →
        l.c.Kills (l.c.coded i₁ i₂ y : l.c.Pts 10 (3 + 1) → _) x.κ) ∧
      Cond (Fintype.card B) (Fintype.card F) (finrank B F) x.ℓ l.c.k l.μ l.e (3 + 1) x.As x.a x.j x.j₁ x.D := by
  apply BlockRowProofs.row_applies <;> assumption

/-! ## The descent, one step -/
/-- The inner-level lemma with the folds as sum rounds: the claim on the table holds. -/
theorem level_claim (l : Lvl B F) {Ξ : Type} [Fintype Ξ] {τ r ℓ nZ As a j j₁ D : ℕ} {κ ε' ε'' : ℝ≥0}
    (z : Ξ → l.c.Pts τ (r + 1)) (hκ : l.c.Kills z κ) (hn : l.c.n ≤ ℓ) (h0 : 0 < nZ) (hZ : nZ ≤ #l.Z)
    (h' : 0 < ε') (h'' : 0 < ε'')
    (h : Cond (Fintype.card B) (Fintype.card F) (finrank B F) ℓ l.c.k l.μ l.e (r + 1) As a j j₁ D)
    (U : l.c.Oracle (r + 1)) :
    ∃ bad : Ξ → Prop, Pr bad ≤ errS (Fintype.card F) ℓ l.c.k (r + 1) a D κ ∧ ∀ ξ, ¬ bad ξ → ∀ v s,
      (l.Lam0 a U (z ξ) v s).Subsingleton ∧ ∀ w cl, (l.run (errF (Fintype.card F) ℓ l.c.k (r + 1) a j D κ)
        (errX (Fintype.card F) (finrank B F) nZ ℓ l.c.k l.μ l.e l.τ' As j₁ ε' ε'')
        (errRounds (Fintype.card F) (finrank B F) nZ l.H l.τ' ε' ε'') (z ξ) v s w cl).RBR fun o =>
        o.2.Test → ∀ G, o.2.Eqs G →
        let S := o.2.pass (fun x => foldAll l.c.lag o.1 (U x)) G
        As ≤ #S → ∃ φ ∈ l.Lam0 a U (z ξ) v s, #(S \ l.c.fit φ U) ≤ j₁ + (r + 1) * j ∧ w φ = cl := by
  apply BlockRowProofs.level_claim <;> assumption

/-- The tail equations and the switch: an invalid G leaves a false claim on the words that hold it, at found points. -/
theorem hand_on {l : Lvl B F} {X : Type} [Fintype X] {J Q : Type} [Fintype J] [Fintype Q] {t m As : ℕ} {εq : ℝ≥0} (o : l.End) (W : B → F)
    (pts : Q → Fin t → B) (hq : ∀ T : Finset B, #T < As → Pr (fun q => ∀ i, pts q i ∈ T) ≤ εq)
    (hm : finrank B F = 2 ^ m) (e : Basis J B F) (es : J → F)
    (hes : ∀ j j', Algebra.trace B F (es j * e j') = if j' = j then 1 else 0)
    (bas : J → X → B[X]) (hb : ∀ j x, (bas j x).degree < l.N₁) (φ : X → F)
    (hG : ¬ (o.Eqs (readG e bas φ) ∧ As ≤ #(o.pass (fun x => W x.1) (readG e bas φ)))) :
    (handOn o W εq pts m es bas).RBR fun c => (∀ i, pts c.1 i ∈ l.c.Dom) → c.2.1 φ ≠ c.2.2 := by
  apply BlockRowProofs.hand_on <;> assumption

/-- **Descent**: the opening step of l, then the tail equations and the switch for the level l₀ below, then the remaining tail tests of l. A valid G of l gives the
member of Λ_0, and the G that it holds is valid for l₀. -/
theorem descent_step (l : Lvl B F) {Ξ : Type} [Fintype Ξ] {τ r ℓ nZ As a j j₁ D : ℕ} {κ ε' ε'' : ℝ≥0}
    (z : Ξ → l.c.Pts τ (r + 1)) (hκ : l.c.Kills z κ) (hn : l.c.n ≤ ℓ) (h0 : 0 < nZ) (hZ : nZ ≤ #l.Z)
    (h' : 0 < ε') (h'' : 0 < ε'')
    (h : Cond (Fintype.card B) (Fintype.card F) (finrank B F) ℓ l.c.k l.μ l.e (r + 1) As a j j₁ D)
    (U : l.c.Oracle (r + 1))
    {l₀ : Lvl B F} {J Q : Type} [Fintype J] [Fintype Q] {t m A₀ : ℕ} {εq : ℝ≥0} (o : l₀.End) (W : B → F)
    (pts : Q → Fin t → B) (hq : ∀ T : Finset B, #T < A₀ → Pr (fun q => ∀ i, pts q i ∈ T) ≤ εq)
    (hm : finrank B F = 2 ^ m) (e : Basis J B F) (es : J → F)
    (hes : ∀ j j', Algebra.trace B F (es j * e j') = if j' = j then 1 else 0)
    (bas : J → (Fin (r + 1) → Bool) × Fin l.c.k → B[X]) (hb : ∀ j x, (bas j x).degree < l₀.N₁) :
    ∃ bad : Ξ → Prop, Pr bad ≤ errS (Fintype.card F) ℓ l.c.k (r + 1) a D κ ∧ ∀ ξ, ¬ bad ξ → ∀ v s,
      ((handOn o W εq pts m es bas).bind fun c => (l.run (errF (Fintype.card F) ℓ l.c.k (r + 1) a j D κ)
        (errX (Fintype.card F) (finrank B F) nZ ℓ l.c.k l.μ l.e l.τ' As j₁ ε' ε'')
        (errRounds (Fintype.card F) (finrank B F) nZ l.H l.τ' ε' ε'') (z ξ) v s (c.2.1.comp words) c.2.2).bind
        fun o' => .done (c.1, o')).RBR fun p =>
        (∀ i, pts p.1 i ∈ l₀.c.Dom) → p.2.2.Test → ∀ G, p.2.2.Eqs G →
        let S := p.2.2.pass (fun x => foldAll l.c.lag p.2.1 (U x)) G
        As ≤ #S → ∃ φ ∈ l.Lam0 a U (z ξ) v s, #(S \ l.c.fit φ U) ≤ j₁ + (r + 1) * j ∧
          o.Eqs (readG e bas (words φ)) ∧ A₀ ≤ #(o.pass (fun x => W x.1) (readG e bas (words φ))) := by
  apply BlockRowProofs.descent_step <;> assumption

/-- Independent points of mass at most p meet the hypothesis hq. -/
theorem points_near {Ω : Type} [Fintype Ω] (draw : Ω → B) {p : ℝ} (h0 : 0 ≤ p)
    (hp : ∀ x, Pr (fun o => draw o = x) ≤ p) (t As : ℕ) (T : Finset B) (hT : #T < As) :
    Pr (fun q : Fin t → Ω => ∀ i, draw (q i) ∈ T) ≤ ((As - 1 : ℕ) * p) ^ t := by
  apply BlockRowProofs.points_near <;> assumption

end BlockRowFolds
