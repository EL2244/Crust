import PolyMultipliers.ArgumentDefinitions
/-!
# Definitions for levels, lists and names
-/
open Polynomial Finset Module
open scoped Classical NNReal
namespace PolyMultLevels
section Live
variable {B K W M : Type} [Field B] [Field K] [Algebra B K] [Fintype W] {Dom : Finset B} {s : ℕ}

/-- Responses. -/
abbrev Resp (K M : Type) [Field K] (s N : ℕ) : Type := Fin s → M → degreeLT K N

/-- The live responses: `|S(g)| ≥ A`. -/
def live (N As : ℕ) (U₀ : Fin s → M → Dom → K) (U : W → M → Dom → B) (z : Fin s → W → K[X]) :
    Set (Resp K M s N) := {g | As ≤ #(agree U₀ U z fun a c => g a c)}

/-- The live responses of type `ν`: the least number with `D U_i = P_i` on `S(g)`, `deg D ≤ ν`,
`deg P_i < k + ν`. -/
def ofType (N As k ν : ℕ) (U₀ : Fin s → M → Dom → K) (U : W → M → Dom → B) (z : Fin s → W → K[X]) :
    Set (Resp K M s N) :=
  {g ∈ live N As U₀ U z | IsLeast {d | CommonDenom k d U (agree U₀ U z fun a c => g a c)} ν}

/-- `𝒥(a, κ)`: the largest number of subsets of the domain with at least `a` points and pairwise
fewer than `κ` common points. -/
noncomputable def pack (Dom : Finset B) (a κ : ℕ) : ℕ :=
  ({𝓕 : Finset (Finset Dom) | (∀ T ∈ 𝓕, a ≤ #T) ∧ ∀ T ∈ 𝓕, ∀ T' ∈ 𝓕, T ≠ T' → #(T ∩ T') < κ} :
    Finset _).sup card

/-- The second count: `∑_(d+u=ν) C(n, u) 𝒥(A - u, k + 2d)`. -/
noncomputable def count₂ (Dom : Finset B) (As k ν : ℕ) : ℕ :=
  ∑ x ∈ antidiagonal ν, (#Dom).choose x.2 * pack Dom (As - x.2) (k + 2 * x.1)

/-- The smaller of the two counts; the second is infinite if `A < k + 2ν`. -/
noncomputable def minCount (Dom : Finset B) (As N k ν : ℕ) : ℝ :=
  if k + 2 * ν ≤ As then min (bin #Dom As N ν) (count₂ Dom As k ν) else bin #Dom As N ν

/-- Off a bad set of mass `ε` the test gives a common denominator, and the mean number of live
responses of type `ν`, counted off the bad set, is at most `mean ν`. -/
def Counts {Ch : Type} [Fintype Ch] (U₀ : Fin s → M → Dom → K) (U : W → M → Dom → B)
    (z : Ch → Fin s → W → K[X]) (N As k r : ℕ) (ε : ℝ) (mean : ℕ → ℝ) : Prop :=
  ∃ bad : Ch → Prop, Pr bad ≤ ε ∧
    (∀ χ, ¬ bad χ → ForAllResponses N As U₀ U (z χ) (CommonDenom k r U)) ∧
    ∀ ν ≤ r, Ex (fun χ => if bad χ then 0 else ((ofType N As k ν U₀ U (z χ)).ncard : ℝ)) ≤ mean ν

/-- The offsets are `∑ (M_i / m) U_i` with `deg m ≤ δ`, `deg M_i ≤ δ + t` and no root of `m` in the
domain. Zero offsets have `m = 1`, `δ = 0`. -/
def Shift (U₀ : Fin s → M → Dom → K) (U : W → M → Dom → B) (t δ : ℕ) : Prop :=
  ∃ (m : K[X]) (Mo : Fin s → W → K[X]), m ≠ 0 ∧ m.natDegree ≤ δ ∧ (∀ x : Dom, ev m x ≠ 0) ∧
    (∀ a i, (Mo a i).natDegree ≤ δ + t) ∧
    ∀ a c x, ev m x * U₀ a c x = ∑ i, ev (Mo a i) x * algebraMap B K (U i c x)

/-- The first round, with at most `L` live responses. -/
def FewLive {Ch : Type} [Fintype Ch] (Off : Set (Fin s → M → Dom → K)) (z : Ch → Fin s → W → K[X])
    (N As k r L : ℕ) (ε : ℝ) : Prop :=
  ∀ U₀ ∈ Off, ∀ U, Pr (fun χ => ¬ (ForAllResponses N As U₀ U (z χ) (CommonDenom k r U) ∧
    (live N As U₀ U (z χ)).encard ≤ L)) ≤ ε

/-- The polynomial with the given coefficients. -/
noncomputable def poly {ρ : ℕ} (c : Fin ρ → K) : K[X] := ∑ j, C (c j) * X ^ (j : ℕ)

/-- Product multipliers `z_(ij) = z'_i z''_j`, fresh in each repetition. -/
noncomputable def prodMult {W₁ W₂ : Type} {ρ : ℕ}
    (χ : Fin s → (W₁ → Fin ρ → K) × (W₂ → Fin ρ → K)) (a : Fin s) (i : W₁ × W₂) : K[X] :=
  poly ((χ a).1 i.1) * poly ((χ a).2 i.2)

/-- A response read as one polynomial of degree below `s N`. -/
noncomputable def concat {N : ℕ} (g : Resp K Unit s N) : K[X] := ∑ a : Fin s, X ^ (N * a) * (g a ()).1

/-- The hash `𝖧_u(g)_j = ∑_(x ∈ Pt) X_j(x) ∑_i u_(i,x) (Δ^i g)(x)`. -/
noncomputable def rankHash (Xb : ℕ → K[X]) (Δ : K[X] →ₗ[K] K[X]) {Pt : Finset K} (τ : ℕ) {d : ℕ}
    (u : Fin d → Pt → K) (g : K[X]) (j : Fin τ) : K :=
  ∑ x : Pt, (Xb j).eval x.1 * ∑ i, u i x * ((Δ ^ (i : ℕ)) g).eval x.1

/-- Any `d + 1` affinely independent vectors collide with probability at most `ε`. -/
def KeepsRank (K : Type) [Field K] {V Uu Y : Type} [AddCommGroup V] [Module K V] [Fintype Uu]
    (name : Uu → V → Y) (d : ℕ) (ε : ℝ) : Prop :=
  ∀ (g₀ : V) (g : Fin d → V), LinearIndependent K (fun a => g a - g₀) →
    Pr (fun u => ∀ a, name u (g a) = name u g₀) ≤ ε
end Live

section Stage
variable {B K L W M Ch Uu Ξ Y Y' St O Msg : Type} [Field B] [Field K] [Field L] [Algebra B K]
  [Algebra B L] [Fintype W] [Fintype M] [Fintype Ch] [Fintype Uu] [Fintype Ξ] {Dom : Finset B}
  {s N : ℕ}

/-- The state of a level when it hands down: `named g` says that `g` has the two names sent. -/
structure Stage (St K W M O : Type) [Field K] (Dom : Finset B) (s N : ℕ) where
  st : St
  U₀ : Fin s → M → Dom → K
  U : W → M → Dom → B
  z : Fin s → W → K[X]
  named : Resp K M s N → Prop
  out : O

/-- The rounds of a level: oracle; `z, u`; `y`; `ξ`; `y'` and the statement; the claim protocol `π`. -/
noncomputable def level (Off : Set (Fin s → M → Dom → K)) (ε₁ : ℝ≥0) (z : Ch → Fin s → W → K[X])
    (name : Uu → Resp K M s N → Y) (ε₂ : ℝ≥0) (name' : Ξ → Resp K M s N → Y') (π : St → Proto O) :
    Proto (Stage St K W M O Dom s N) :=
  .send (Off × (W → M → Dom → B)) fun U =>
  .coin ε₁ (Ch × Uu) fun c =>
  .send Y fun y =>
  .coin ε₂ Ξ fun ξ =>
  .send Y' fun y' =>
  .send St fun st =>
  (π st).bind fun o =>
  .done ⟨st, U.1.1, U.2, z c.1, fun g => name c.2 g = y ∧ name' ξ g = y', o⟩

/-- The state of the plain compiled proof for the response `g` and the last message `m`. -/
noncomputable def Stage.state (p : Stage St K W M O Dom s N) (fin : O → Msg → Final (W × M) L)
    (f : Resp K M s N × Msg) : State St W M L Dom :=
  ⟨p.st, p.U, agree p.U₀ p.U p.z fun a c => f.1 a c, fin p.out f.2⟩

/-- `(g, m)` is valid if `g` has the names, the clear checks hold and more than `Θ` points
pass. -/
def Stage.Valid (p : Stage St K W M O Dom s N) (fin : O → Msg → Final (W × M) L) (Θ : ℕ)
    (f : Resp K M s N × Msg) : Prop :=
  p.named f.1 ∧ ∃ T : Finset Dom, Θ < #T ∧ (p.state fin f).accepts T
end Stage

section Next
variable {F V O Q : Type} [Field F] [AddCommGroup V] [Module F V]

/-- The protocol up to `ζ`: `π`; `h`; `ζ`. -/
noncomputable def upToZeta (π : Proto O) (H : ℕ) (εζ : ℝ≥0) (Z : Finset F) :
    Proto (O × degreeLT F H × Z) :=
  π.bind fun o => .send (degreeLT F H) fun h => .coin εζ Z fun ζ => .done (o, h, ζ)

/-- The checks on `g₂` for product weights: `h ∈ 𝒞`, `Φ(g₂) = h(ζ)`, and `g₂ = ∑ M_i U_i` at a point. -/
noncomputable def Split.lastChecks {B I R : Type} [Field B] [Algebra B F] [Fintype I] [Fintype R]
    {μ H : ℕ} {Z : Finset F} (σ : Split B B I μ) (y' : O → R → F) (y'' : O → I → F)
    (Adm : O → Set F[X]) (k₂ : ℕ) (o : O × degreeLT F H × Z) (g₂ : degreeLT B k₂) : Final R B :=
  ⟨o.2.1.1 ∈ Adm o.1 ∧ ∑ u, y'' o.1 u * aeval o.2.2.1 (σ.cmp g₂ u) = o.2.1.1.eval o.2.2.1,
    {linEq g₂ fun i => aeval σ.sg (rep B o.2.2.1 (y' o.1 i))}⟩

/-- `eq(ξ, b)`. -/
def eqw {n : ℕ} (ξ : Fin n → F) (b : Fin n → Bool) : F := ∏ i, if b i then ξ i else 1 - ξ i

variable [Fintype F] [Fintype Q]

/-- Sumcheck rounds for the claim `∑_b w_b(f_b) = v`. They end in a point `ξ`, a linear form and a
value, for the claim `w(∑_b eq(ξ, b) f_b) = v`. -/
noncomputable def cubeRounds : (n : ℕ) → ((Fin n → Bool) → Dual F V) → F →
    Proto ((Fin n → F) × Dual F V × F)
  | 0, w, v => .done (![], w ![], v)
  | n + 1, w, v =>
    .send {q : F[X] // q.natDegree ≤ 2 ∧ q.eval 0 + q.eval 1 = v} fun q =>
    .coin (2 / Fintype.card F) F fun ξ =>
    (cubeRounds n (fun b => (1 - ξ) • w (Fin.cons false b) + ξ • w (Fin.cons true b))
      (q.1.eval ξ)).bind fun o => .done (Fin.cons ξ o.1, o.2)

/-- Points `q` and a coin `γ`; the equations `∑_b w(q, c)_b(f_b) = v(q, c)`, `c ∈ {0,1}^l`,
are merged with the weights `eq(γ, c)`; then sumcheck rounds. -/
noncomputable def handDown {l n : ℕ} (εq : ℝ≥0) (w : Q → (Fin l → Bool) → (Fin n → Bool) → Dual F V)
    (v : Q → (Fin l → Bool) → F) : Proto ((Fin n → F) × Dual F V × F) :=
  .coin (εq + l / Fintype.card F) (Q × (Fin l → F)) fun c =>
  cubeRounds n (fun b => ∑ a, eqw c.2 a • w c.1 a b) (∑ a, eqw c.2 a * v c.1 a)
end Next

section Late
variable {B F W O St : Type} [Field B] [Field F]

/-- All labels multiplied by `ℓ`. -/
def Proto.times (ℓ : ℕ) : Proto O → Proto O
  | .done o => .done o
  | .send Msg next => .send Msg fun m => times ℓ (next m)
  | @coin _ ε Ch _ next => .coin (ℓ * ε) Ch fun c => times ℓ (next c)

/-- The state of the one-row level when it hands down. -/
structure Late (St W O F Ch : Type) [Field F] (Dom : Finset B) where
  st : St
  U : W → Dom → B
  out : O
  h : F[X]
  ζ : F
  χ : Ch

/-- Oracle and statement; `π`; `h`; then `ζ` and `z` in one draw. -/
noncomputable def late (W : Type) (Dom : Finset B) (π : St → Proto O) (H : ℕ) (ε : ℝ≥0) (Z : Finset F)
    (Ch : Type) [Fintype Ch] : Proto (Late St W O F Ch Dom) :=
  .send (W → Dom → B) fun U => .send St fun st => (π st).bind fun o =>
  .send (degreeLT F H) fun h => .coin ε (Z × Ch) fun c => .done ⟨st, U, o, h, c.1, c.2⟩

/-- The multipliers `ψ_a = M_a + m z_a`. -/
noncomputable def lateMult (M : W → B[X]) (m : B[X]) {e : ℕ} (z : W → Fin e → B) (a : W) : B[X] :=
  M a + m * poly (z a)

/-- `G` survives: degree below `N₁`, `G(χ_j) = ψ(χ_j)·υ_j`, and `G = ψ·U` on `A` points. -/
def Survives [Algebra B F] [Fintype W] {Dom : Finset B} {T : Type} (U : W → Dom → B) (N₁ As : ℕ)
    (χ : T → F) (υ : W → T → F) (ψ : W → B[X]) (G : B[X]) : Prop :=
  G.degree < N₁ ∧ (∀ j, aeval (χ j) G = ∑ a, aeval (χ j) (ψ a) * υ a j) ∧ As ≤ #(passing univ U ψ G)

/-- The state of the projection when it hands down. -/
structure Proj (B F O : Type) [Field F] (w e τ : ℕ) where
  χ : Fin τ → F
  υ : Fin w → Fin τ → F
  out : O
  h : F[X]
  ζ : F
  z : Fin w → Fin e → B

/-- The projection: `χ`; `υ`; the claim protocol `π`; `h`; `ζ`; `z`. -/
noncomputable def projection (B : Type) [Fintype B] (w e τ H : ℕ) (Z : Finset F) (ε₁ : ℝ≥0)
    (π : Proto O) (ε₂ ε₃ : ℝ≥0) : Proto (Proj B F O w e τ) :=
  .coin ε₁ (Fin τ → Z) fun χ => .send (Fin w → Fin τ → F) fun υ => π.bind fun o =>
  .send (degreeLT F H) fun h => .coin ε₂ Z fun ζ => .coin ε₃ (Fin w → Fin e → B) fun z =>
  .done ⟨fun j => χ j, υ, o, h, ζ, z⟩
end Late

section Frame
variable {B F I W O P Ch Cells : Type} [Field B] [Field F] [Fintype I] [Fintype W] [Fintype Ch] {μ : ℕ}

/-- Height `r'`: some `Δ ≠ 0` of degree at most `r'` makes `Δ(σ) φ` polynomial of degree below
`μ (H + r')`. -/
def Split.Height (σ : Split B B I μ) (H r' : ℕ) (φ : W → RatFunc B) : Prop :=
  ∃ (Δ : B[X]) (Q : W → B[X]), Δ ≠ 0 ∧ Δ.natDegree ≤ r' ∧
    ∀ i, (Q i).degree < (μ * (H + r') : ℕ) ∧ φ i = rat (Q i) / rat (aeval σ.sg Δ)

/-- The transcript of a level when it hands down; `past` holds oracle, naming phase and statement. -/
structure Hand (P O F Ch : Type) [Field F] where
  past : P
  out : O
  h : F[X]
  ζ : F
  late : Ch

/-- `ζ`, then the late coin. -/
noncomputable def lateCoins (εζ : ℝ≥0) (Z : Finset F) (εz : ℝ≥0) (Ch : Type) [Fintype Ch] (p : P)
    (o : O) (h : F[X]) : Proto (Hand P O F Ch) :=
  .coin εζ Z fun ζ => .coin εz Ch fun c => .done ⟨p, o, h, ζ, c⟩

/-- The first rounds of a level: oracle and naming; `π`; `h`; `ζ`; the late coin. -/
noncomputable def frame (naming : Proto P) (π : P → Proto O) (H : ℕ) (εζ : ℝ≥0) (Z : Finset F)
    (εz : ℝ≥0) (Ch : Type) [Fintype Ch] : Proto (Hand P O F Ch) :=
  naming.bind fun p => (π p).bind fun o => .send (degreeLT F H) fun h => lateCoins εζ Z εz Ch p o h

/-- The list property `(ℒ, r')`: off the bad sets of naming, `Λ` has at most `ℒ` tuples of height `r'`;
off those of `ζ` and the late coin, every survivor has `G = ψ·φ` for the `φ ∈ Λ` that `solve` finds. -/
def ListProperty (σ : Split B B I μ) (H ℒ r' : ℕ) (naming : Proto P) (Λ : P → Finset (W → RatFunc B))
    (εζ : ℝ≥0) (Z : Finset F) (εz : ℝ≥0) (surv : Hand P O F Ch → Cells → Prop)
    (G : Hand P O F Ch → Cells → B[X]) (ψ : Hand P O F Ch → W → B[X])
    (solve : Hand P O F Ch → Cells → W → RatFunc B) : Prop :=
  naming.RBR fun p => #(Λ p) ≤ ℒ ∧ (∀ φ ∈ Λ p, σ.Height H r' φ) ∧
    ∀ o h, (lateCoins εζ Z εz Ch p o h).RBR fun t =>
      ∀ f, surv t f → solve t f ∈ Λ p ∧ rat (G t f) = ∑ i, rat (ψ t i) * solve t f i
end Frame

section Long
variable {B K W M R Ch Uu Ky Ξ Y Y' St O : Type} [Field B] [Field K] [Fintype Ch] [Fintype Uu]
  [Fintype Ky] [Fintype Ξ] {Dom : Finset B} {s N kt : ℕ}

/-- A level with a long name: oracle; `z` and a key; an oracle on `Dom'` for the rows of the first
name; a fresh key; `y`; `ξ`; `y'` and the statement; the claim protocol `π`. It also ends with the map
from a response to the columns of the second oracle that the rows of its first name fit. -/
noncomputable def longLevel (Off : Set (Fin s → M → Dom → K)) (Dom' : Finset B) (ε₁ : ℝ≥0)
    (z : Ch → Fin s → W → K[X]) (name : Uu → Resp K M s N → R → degreeLT B kt) (ε₂ : ℝ≥0)
    (name₂ : Ky → Resp K M s N → Y) (ε₃ : ℝ≥0) (name' : Ξ → Resp K M s N → Y') (π : St → Proto O) :
    Proto (Stage St K W M O Dom s N × (Resp K M s N → Finset Dom')) :=
  .send (Off × (W → M → Dom → B)) fun U =>
  .coin ε₁ (Ch × Uu) fun c =>
  .send (R → Dom' → B) fun Ut =>
  .coin ε₂ Ky fun κ =>
  .send Y fun y =>
  .coin ε₃ Ξ fun ξ =>
  .send Y' fun y' =>
  .send St fun st =>
  (π st).bind fun o =>
  .done (⟨st, U.1.1, U.2, z c.1, fun g => name₂ κ g = y ∧ name' ξ g = y', o⟩,
    fun g => {x | ∀ i, ev (name c.2 g i).1 x = Ut i x})
end Long

section Trees
variable {Pos Col Out Str Ans Lab Ext : Type}

/-- An oracle proof with any number of oracles: `commit` sends one, `read j x` reads column `x` of
oracle `j`, at any time. -/
inductive Iop (Pos Col Out : Type) : Type 1
  | done (o : Out)
  | send (Msg : Type) (next : Msg → Iop Pos Col Out)
  | coin (ε : ℝ≥0) (Ch : Type) [Fintype Ch] (next : Ch → Iop Pos Col Out)
  | commit (next : Iop Pos Col Out)
  | read (j : ℕ) (x : Pos) (next : Col → Iop Pos Col Out)

namespace Iop
/-- The interactive protocol. It ends with the output and the list of oracles. -/
def toProto [Inhabited Col] : Iop Pos Col Out → List (Pos → Col) → Proto (Out × List (Pos → Col))
  | done o, Us => .done (o, Us)
  | send Msg next, Us => .send Msg fun m => toProto (next m) Us
  | @coin _ _ _ ε Ch _ next, Us => .coin ε Ch fun c => toProto (next c) Us
  | commit next, Us => .send (Pos → Col) fun U => toProto next (Us ++ [U])
  | read j x next, Us => toProto (next (Us[j]?.getD default x)) Us

/-- How messages are parsed and challenges decoded. -/
def Format (Str Ans : Type) : Iop Pos Col Out → Type
  | done _ => Unit
  | send Msg next => (Str → Option Msg) × ∀ m, Format Str Ans (next m)
  | @coin _ _ _ _ Ch _ next => (Ans → Option Ch) × ∀ c, Format Str Ans (next c)
  | commit next => Format Str Ans next
  | read _ _ next => ∀ c, Format Str Ans (next c)

/-- As `Proto.Ground`. -/
def Ground [Fintype Ans] (ε : ℝ) : (π : Iop Pos Col Out) → π.Format Str Ans → Prop
  | done _, _ => True
  | send _ next, f => ∀ m, Ground ε (next m) (f.2 m)
  | @coin _ _ _ ε' Ch _ next, f => (∃ γ : ℝ≥0, γ * ε' ≤ ε ∧
      ∀ c, Pr (fun a => f.1 a = some c) ≤ γ / Fintype.card Ch) ∧ ∀ c, Ground ε (next c) (f.2 c)
  | commit next, f => Ground ε next f
  | read _ _ next, f => ∀ c, Ground ε (next c) (f c)

/-- A position: what is left to run, its format, and the roots so far. -/
abbrev Place (Pos Col Out Str Ans Lab : Type) : Type 1 :=
  Σ π : Iop Pos Col Out, π.Format Str Ans × List Lab

variable (opens : Lab → Pos → Col → Prop) (s : Str)

/-- One round leads to `p`: messages from `s`, the root `rt`, opened columns, the challenge from `a`. -/
def Step (rt : Lab) (a : Ans) (p : Place Pos Col Out Str Ans Lab) :
    (π : Iop Pos Col Out) → π.Format Str Ans → List Lab → Prop
  | done _, _, _ => False
  | send _ next, f, rs => ∃ m, f.1 s = some m ∧ Step rt a p (next m) (f.2 m) rs
  | @coin _ _ _ _ _ _ next, f, rs => ∃ c, f.1 a = some c ∧ p = ⟨next c, f.2 c, rs⟩
  | commit next, f, rs => Step rt a p next f (rs ++ [rt])
  | read j x next, f, rs => ∃ l c, rs[j]? = some l ∧ opens l x c ∧ Step rt a p (next c) (f c) rs

/-- After the last challenge: messages from `s` and opened columns lead to the output `o`. -/
def Ends (rs : List Lab) (o : Out) : (π : Iop Pos Col Out) → π.Format Str Ans → Prop
  | done o', _ => o' = o
  | send _ next, f => ∃ m, f.1 s = some m ∧ Ends rs o (next m) (f.2 m)
  | read j x next, f => ∃ l c, rs[j]? = some l ∧ opens l x c ∧ Ends rs o (next c) (f c)
  | _, _ => False

/-- The log holds a chain of `i` rounds. The chain query of round `i + 1` has the previous label and a
root as pointers, and the string `(i, s)`. -/
inductive Chain (log : Log Col Lab Ext (ℕ × Str)) (start : Place Pos Col Out Str (Lab × Ext) Lab) :
    ℕ → Lab → Place Pos Col Out Str (Lab × Ext) Lab → Prop
  | init {a} : (.init, a) ∈ log → Chain log start 0 a.1 start
  | step {i l p rt s a p'} : Chain log start i l p → (.first l rt (i, s), a) ∈ log →
      Step opens s rt a p' p.1 p.2.1 p.2.2 → Chain log start (i + 1) a.1 p'
end Iop
end Trees
end PolyMultLevels
