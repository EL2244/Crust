import Vrf.Qrom.Statement.Counted
import Common.Tools.Mean
/-! # Planting (designs/d-symmetric/proofs.md, section 2), and lucky answers -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Quantum Function
open scoped ENNReal
variable {Ω Z α β : Type} {V : Z → Type}

/-- A whole table of answers. -/
abbrev Table (V : Z → Type) := (z : Z) → V z
/-- A draw w fixes the table (Core.table). For each w, a family of triples: a weight, an altered draw and a set of outputs. -/
structure Planting (Ω α : Type) where
  (ι : Type) (weight : Ω → ι → ℝ≥0∞) (altered : Ω → ι → Ω) (outputs : Ω → ι → α → Prop)
namespace Planting
variable (P : Planting Ω α)
/-- Whenever y wins against w', the triples that give w' and hold y weigh at least the chance of w'. -/
def Covers (τ : PMF Ω) (win : Ω → α → Prop) : Prop := ∀ w' y, win w' y →
  τ w' ≤ ∑' c : Ω × P.ι, τ c.1 * P.weight c.1 c.2 * ind (P.altered c.1 c.2 = w' ∧ P.outputs c.1 c.2 y)
/-- The load on a point. -/
def load (tab : Ω → Table V) (w : Ω) (z : Z) : ℝ≥0∞ := ∑' i, P.weight w i * ind (tab (P.altered w i) z ≠ tab w z)
/-- The weight of the sets that hold an output. -/
def heap (w : Ω) (y : α) : ℝ≥0∞ := ∑' i, P.weight w i * ind (P.outputs w i y)
/-- Both families of triples. -/
def join (P' : Planting Ω α) : Planting Ω α := ⟨P.ι ⊕ P'.ι, fun w => Sum.elim (P.weight w) (P'.weight w),
  fun w => Sum.elim (P.altered w) (P'.altered w), fun w => Sum.elim (P.outputs w) (P'.outputs w)⟩
end Planting
/-- The chance that p's output wins against the draw. -/
def wins (τ : PMF Ω) (tab : Ω → Table V) (p : Prog Z V α) (win : Ω → α → Prop) : ℝ :=
  (mean τ fun w => mean (fixed (tab w) p) fun y => ind (win w y)).toReal

/-- **The planting lemma.** Tables have any distribution. The planting alters counted points alone. With ε' at most n ε, the
verifier's n calls cover ε'. The last clause is for a game that ends with a verifier, which accepts winning outputs alone. -/
def Plant : Prop := ∀ (Ω Z α : Type) (V : Z → Type) (τ : PMF Ω) (tab : Ω → Table V) (P : Planting Ω α) win (p : Prog Z V α)
  o j q d h (ε ε' : ℝ), 0 ≤ ε → 0 ≤ ε' → Counted all o j q d h p → P.Covers τ win → (∀ w z, ¬ o z → P.load tab w z = 0) →
  mean τ (fun w => ⨆ z, P.load tab w z) ≤ .ofReal ε → mean τ (fun w => ⨆ y, P.heap w y) ≤ .ofReal ε' →
  wins τ tab p win ≤ (√(ε' + h * ε) + 2 * √(j * q * d * ε)) ^ 2 ∧
    (∀ n : ℕ, ε' ≤ n * ε → wins τ tab p win ≤ Core.work (j * q) d (h + n) * ε) ∧
    ∀ verify : α → Prog Z V Prop, (∀ w ∈ τ.support, ∀ y ∈ (fixed (tab w) p).support,
      True ∈ (fixed (tab w) (verify y)).support → win w y) → (Core.table τ tab).Pr (p >>= verify) ≤ wins τ tab p win
/-- The planting lemma from any starting state: the first vector ψ w may read the draw and have any norm, if the planting keeps
it. Loads are then weighed by its squared norm. -/
def PlantFrom : Prop := ∀ (Ω Z α : Type) (V : Z → Type) (τ : PMF Ω) (tab : Ω → Table V) (P : Planting Ω α) win (S : Regs)
  (t : Tree S Z V α) (ψ : Ω → S.Basis → ℂ) o j q d h (ε ε' : ℝ), 0 ≤ ε → 0 ≤ ε' → t.Caps o (Reads all o · j) q d h →
  P.Covers τ win → (∀ w z, ¬ o z → P.load tab w z = 0) → (∀ w i, P.weight w i ≠ 0 → ψ (P.altered w i) = ψ w) →
  mean τ (fun w => (⨆ z, P.load tab w z) * .ofReal (mass (ψ w))) ≤ .ofReal ε →
  mean τ (fun w => (⨆ y, P.heap w y) * .ofReal (mass (ψ w))) ≤ .ofReal ε' →
  mean τ (fun w => mean (fixed (tab w) (t.shadow (ψ w))) (fun y => ind (win w y)) * .ofReal (mass (ψ w))) ≤
    .ofReal ((√(ε' + h * ε) + 2 * √(j * q * d * ε)) ^ 2)
/-- The step behind the planting lemma, for hosts with a state, so for oracles that change with the classical history. The hosts
H i have weights, and differ from H₀ at counted calls alone, with load ε at each call and state. φ i scores the end of
the run under H i. -/
def Family : Prop := ∀ (Q α σ ι : Type) (R : Q → Type) (H₀ : (x : Q) → σ → PMF (R x × σ))
  (H : ι → (x : Q) → σ → PMF (R x × σ)) (w : ι → ℝ≥0∞) (φ : ι → α × σ → ℝ≥0∞) (p : Prog Q R α) s a o j q d h (ε ε' : ℝ),
  0 ≤ ε → 0 ≤ ε' → Counted a o j q d h p → Still a H₀ → (∀ i, Still a (H i)) → (∀ i x s, ¬ o x → H i x s = H₀ x s) →
  (∀ x s, ∑' i, w i * ind (H i x s ≠ H₀ x s) ≤ .ofReal ε) → (∀ i y, φ i y ≤ 1) → (∀ y, ∑' i, w i * φ i y ≤ .ofReal ε') →
  ∑' i, w i * mean (lawWith (H i) p s) (φ i) ≤ .ofReal ((√(ε' + h * ε) + 2 * √(j * q * d * ε)) ^ 2)
/-- Two plantings cover the union of their games. Loads add point by point, so plantings that alter different oracles
combine with the larger load. -/
def Joins : Prop := ∀ (Ω Z α : Type) (V : Z → Type) (τ : PMF Ω) (tab : Ω → Table V) (P P' : Planting Ω α) win win',
  (P.Covers τ win → P'.Covers τ win' → (P.join P').Covers τ fun w y => win w y ∨ win' w y) ∧ ∀ w,
  (∀ z, (P.join P').load tab w z = P.load tab w z + P'.load tab w z) ∧ (∀ y, (P.join P').heap w y = P.heap w y + P'.heap w y) ∧
  ((∀ z, P.load tab w z = 0 ∨ P'.load tab w z = 0) →
    ⨆ z, (P.join P').load tab w z = max (⨆ z, P.load tab w z) (⨆ z, P'.load tab w z))

/-! ## Lucky answers -/
/-- Each answer has a chance above 0. -/
def Fits (ν : (z : Z) → PMF (V z)) (g : Table V) : Prop := ∀ z, g z ∈ (ν z).support
/-- `lucky g z` says that z has a lucky answer in g. Only counted points have one, and for each setting of all other
points a share ε at most of the answers at z is lucky. -/
def Rare (ν : (z : Z) → PMF (V z)) (o : Z → Bool) (lucky : Table V → Z → Prop) (ε : ℝ) : Prop :=
  (∀ g z, lucky g z → o z) ∧ ∀ g z, mean (ν z) (fun v => ind (lucky (update g z v) z)) ≤ .ofReal ε
/-- The program, with the list of the points that it calls. -/
def logged : Prog Z V β → Prog Z V (β × List Z)
  | .ret b => .ret (b, [])
  | .draw p k => .draw p fun b => logged (k b)
  | .ask z k => .ask z fun v => (fun r => (r.1, z :: r.2)) <$> logged (k v)
/-- **Search.** Random oracles on any domain. p ends with an output, and a verifier with n counted calls runs. On each
table, it accepts an output that p can give only if it calls a point with a lucky answer. -/
def Lucky : Prop := ∀ (Z α : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) lucky (p : Prog Z V α)
  (verify : α → Prog Z V Prop) o j q d h n (ε : ℝ), 0 ≤ ε → Rare ν o lucky ε → Counted all o j q d h p →
  (∀ y, Law.Calls o (verify y) n) →
  (∀ g, Fits ν g → ∀ y ∈ (fixed g p).support, ∀ r ∈ (fixed g (logged (verify y))).support, r.1 → ∃ z ∈ r.2, lucky g z) →
  (Env.random ν).Pr (p >>= verify) ≤ Core.work (j * q) d (h + n) * ε
/-- The same beside further oracles that read a draw w of any distribution, such as an ideal cipher. Their calls are
free, the lucky sets may read w, and ε is the mean of the shares. -/
def LuckyBeside : Prop := ∀ (Ω Z Z' α : Type) (V : Z → Type) (V' : Z' → Type) (ν : (z : Z) → PMF (V z)) (τ : PMF Ω)
  (tab : Ω → Table V') (lucky : Ω → Table V → Z → Prop) (p : Prog (Z ⊕ Z') (Two V V') α) (verify : α → Prog _ _ Prop)
  o j q d h n (share : Ω → ℝ) (ε : ℝ), 0 ≤ ε → (∀ w, 0 ≤ share w ∧ Rare ν o (lucky w) (share w)) →
  mean τ (fun w => .ofReal (share w)) ≤ .ofReal ε → let mark := Sum.elim o fun _ => false
  let both (g : Table V) (w : Ω) : Table (Two V V') := fun | .inl z => g z | .inr z => tab w z
  Counted all mark j q d h p → (∀ y, Law.Calls mark (verify y) n) →
  (∀ g, Fits ν g → ∀ w ∈ τ.support, ∀ y ∈ (fixed (both g w) p).support,
    ∀ r ∈ (fixed (both g w) (logged (verify y))).support, r.1 → ∃ z, .inl z ∈ r.2 ∧ lucky w g z) →
  (Core.beside (.random ν) (Core.table τ tab)).Pr (p >>= verify) ≤ Core.work (j * q) d (h + n) * ε
/-- `put` writes one answer at a counted point, and under τ that answer has the law ν, whatever the other points hold. -/
structure Fresh (τ : PMF Ω) (tab : Ω → Table V) (put : Ω → (z : Z) → V z → Ω) (ν : (z : Z) → PMF (V z)) (o : Z → Bool) : Prop where
  writes : ∀ w z v, o z → tab (put w z v) = update (tab w) z v
  back : ∀ w z v, o z → put (put w z v) z (tab w z) = w
  law : ∀ w z, o z → τ w = ν z (tab w z) * ∑' v, τ (put w z v)
/-- For each point z and lucky answer v: the draw with v at z, the chance of v, and the outputs that mention z. -/
def luckyPlanting (put : Ω → (z : Z) → V z → Ω) (ν : (z : Z) → PMF (V z)) (lucky : Ω → Z → Prop)
    (mentions : α → Finset Z) : Planting Ω α :=
  ⟨(z : Z) × V z, fun w c => ν c.1 c.2 * ind (lucky (put w c.1 c.2) c.1), fun w c => put w c.1 c.2,
    fun _ c y => c.1 ∈ mentions y⟩
/-- The planting for lucky answers, to join with others on one distribution of tables. -/
def LuckyPlants : Prop := ∀ (Ω Z α : Type) (V : Z → Type) (τ : PMF Ω) (tab : Ω → Table V) put ν o lucky
  (mentions : α → Finset Z) (ε : ℝ≥0∞), Fresh τ tab put ν o → (∀ w z v, lucky (put w z v) z → o z) → (∀ w z, lucky w z → o z) →
  (∀ w z, mean (ν z) (fun v => ind (lucky (put w z v) z)) ≤ ε) → let P := luckyPlanting put ν lucky mentions
  P.Covers τ (fun w y => ∃ z ∈ mentions y, lucky w z) ∧ (∀ w z, P.load tab w z ≤ ε) ∧
    (∀ w z, ¬ o z → P.load tab w z = 0) ∧ ∀ w y, P.heap w y ≤ (mentions y).card * ε
/-- On finitely many points, random oracles are one drawn table, which is fresh at each point, also beside a draw of any
distribution. -/
def RandomTable : Prop := ∀ (Z : Type) [Fintype Z] (V : Z → Type) (ν : (z : Z) → PMF (V z)), ∃ τ : PMF (Table V),
  (∀ g, τ g = ∏ z, ν z (g z)) ∧ Fresh τ id update ν all ∧
  (∀ (α : Type) (p : Prog Z V α), (Env.random ν).law p = (Core.table τ id).law p) ∧
  ∀ (Ω Z' : Type) (V' : Z' → Type) (τ' : PMF Ω) (tab : Ω → Table V') (ν' : (z : Z ⊕ Z') → PMF (Two V V' z)),
    (∀ z, ν' (.inl z) = ν z) → let τ₂ := τ.bind fun g => τ'.map (g, ·)
    let both (u : Table V × Ω) : Table (Two V V') := fun | .inl z => u.1 z | .inr z => tab u.2 z
    Fresh τ₂ both (fun u => fun | .inl z, v => (update u.1 z v, u.2) | .inr _, _ => u) ν' Sum.isLeft ∧
    ∀ (α : Type) (p : Prog _ _ α), (Core.beside (.random ν) (Core.table τ' tab)).law p = (Core.table τ₂ both).law p
end Vrf.Qrom
