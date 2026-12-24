import PolyMultipliers.MultiTreeDefinitions
/-!
# Definitions for merged checks and for the last level of a folding scheme

Only definitions.
-/
open Polynomial Finset
open scoped Classical NNReal
namespace PolyMultLevels
section Run
variable {B K L W M Ch St O : Type} [Field B] [Field K] [Field L] [Algebra B K] [Fintype W]
  [Fintype Ch] {Dom : Finset B} {s : ℕ}

/-- Everything sent or drawn before the points; `o` is the record kept of the inner protocol. -/
structure Run (K W M Ch St O : Type) [Field K] (Dom : Finset B) (s : ℕ) where
  U₀ : Fin s → M → Dom → K
  U : W → M → Dom → B
  χ : Ch
  g : Fin s → M → K[X]
  st : St
  o : O

/-- The rounds of `commit`, with the whole record as output. The inner protocol may read `χ` and `g`. -/
noncomputable def commitAll (Off : Set (Fin s → M → Dom → K)) (ε₁ : ℝ≥0) (N : ℕ)
    (π : Ch → (Fin s → M → K[X]) → St → Proto O) : Proto (Run K W M Ch St O Dom s) :=
  .send (Off × (W → M → Dom → B)) fun U =>
  .coin ε₁ Ch fun χ =>
  .send (Fin s → M → degreeLT K N) fun g =>
  .send St fun st =>
  (π χ (fun a c => g a c) st).bind fun o => .done ⟨U.1, U.2, χ, fun a c => g a c, st, o⟩

/-- The state of the verifier of `compile`; `fin` reads checks and equations off the record. -/
noncomputable def Run.state (p : Run K W M Ch St O Dom s) (z : Ch → Fin s → W → K[X])
    (fin : O → Final (W × M) L) : State St W M L Dom :=
  ⟨p.st, p.U, agree p.U₀ p.U (z p.χ) p.g, fin p.o⟩
end Run

/-- The sumcheck protocol for `n` variables and degree `d`. It ends in a point and a relation `ok c v`:
the verifier accepts the claimed sum `c` if the value at the point is `v`. -/
noncomputable def sumcheck {F : Type} [Field F] [Fintype F] (d : ℕ) :
    (n : ℕ) → Proto ((Fin n → F) × (F → F → Prop))
  | 0 => .done (![], Eq)
  | n + 1 => .send (degreeLE F d) fun m => .coin (d / Fintype.card F) F fun a =>
      (sumcheck d n).bind fun o =>
        .done (Fin.cons a o.1, fun c v => m.1.eval 0 + m.1.eval 1 = c ∧ o.2 (m.1.eval a) v)

/-- `σ_0 = X`, `σ_(j+1) = σ_j² + σ_j`. -/
noncomputable def tower (B : Type) [Field B] : ℕ → B[X]
  | 0 => X
  | j + 1 => tower B j ^ 2 + tower B j

/-- `X_n`: the product of the `σ_j` over the bits of `n`. -/
noncomputable def cantor (B : Type) [Field B] (n : ℕ) : B[X] := ∏ j ∈ n.bitIndices.toFinset, tower B j

/-- The coefficients of `p` in the basis `X_a = ∏_(a j) σ_j` of `B[X]_{<2^m}`. -/
noncomputable def coef {B : Type} [Field B] (m : ℕ) (p : B[X]) : (Fin m → Bool) → B :=
  Classical.epsilon fun c => p = ∑ a, C (c a) * ∏ j, bif a j then tower B j else 1

/-- The multilinear extension of a table, in characteristic 2. -/
noncomputable def mle {F : Type} [Field F] {m : ℕ} (f : (Fin m → Bool) → F) (x : Fin m → F) : F :=
  ∑ a, f a * ∏ j, bif a j then x j else 1 + x j

variable {K F Pos O : Type} [Field K] [Field F] [Algebra K F] [Algebra (ZMod 2) K] [Fintype F]
  [Fintype Pos] {Dom : Finset K}

/-- The parameters of the last level: words of `b` bits, `w` rows of degree below `k = 2^l H`, `t` strata.
Seed words sit at the positions `pos` of one bit string and are read on the elements `bit`. -/
structure Level (K F Pos : Type) [Field K] [Field F] [Algebra K F] [Algebra (ZMod 2) K]
    (Dom : Finset K) where
  (b w l H r t : ℕ)
  bit : Fin b → K
  bit_indep : LinearIndependent (ZMod 2) bit
  pos : Fin (r + 1) × Bool × Fin b → Pos
  pos_inj : pos.Injective
  σ : Split K K (Fin l → Bool) (2 ^ l)
  σ_eq : σ.sg = tower K l
  basis_eq : ∀ u, (σ.b u : K[X]) = ∏ j, bif u j then tower K j else 1
  plane : Submodule K F
  one_mem : 1 ∈ plane
  proper : plane ≠ ⊤
  v : F
  v_out : v ∉ Set.range (algebraMap K F)
  str : Fin t → Finset Dom
  disjoint : Pairwise fun q q' => Disjoint (str q) (str q')

/-- The end of `Π₀`: weights `y_i eq(θ, u)`, and `h ∈ 𝒞` means `err h = 0`. -/
structure Claim (F : Type) [Field F] (w l : ℕ) where
  y : Fin w → F
  θ : Fin l → F
  err : F[X] → F

noncomputable def Claim.weight {w l : ℕ} (c : Claim F w l) (j : Fin w × (Fin l → Bool)) : F :=
  c.y j.1 * ∏ a, bif j.2 a then c.θ a else 1 + c.θ a

/-- The linear claim: `h ∈ 𝒞` says `⟨h, A⟩ = c₀` for the coefficients of `h`. -/
structure Linear (F : Type) (w l n : ℕ) where
  y : Fin w → F
  θ : Fin l → F
  c₀ : F
  A : (Fin n → Bool) → F

noncomputable def Linear.claim {w l n : ℕ} (c : Linear F w l n) : Claim F w l :=
  ⟨c.y, c.θ, fun h => c.c₀ + ∑ a, coef n h a * c.A a⟩

namespace Level
variable (Λ : Level K F Pos Dom)

/-- All messages and coins of the level. -/
structure View (O : Type) where
  U₀ : Dom → K
  U : Fin Λ.w → Dom → K
  ans : Pos → ZMod 2
  g : K[X]
  o : O
  h : F[X]
  ζ : F
  g₂ : K[X]
  x : ∀ q, Λ.str q
  γ : F

/-- After the seeds: `g`; `Π₀`; `h`; `ζ` off the plane; `g₂`; one point a stratum and the coin `γ`. -/
noncomputable def tail (εζ εq : ℝ≥0) (π : Proto O) (U₀ : Dom → K) (U : Fin Λ.w → Dom → K)
    (ans : Pos → ZMod 2) : Proto (Λ.View O) :=
  .send (degreeLT K (2 ^ Λ.l * Λ.H + Λ.r)) fun g =>
  π.bind fun o =>
  .send (degreeLT F Λ.H) fun h =>
  .coin εζ ({ζ | ζ ∉ Λ.plane} : Finset F) fun ζ =>
  .send (degreeLT K (2 ^ Λ.l * Λ.H + (3 * 2 ^ Λ.l - 1))) fun g₂ =>
  .coin εq ((∀ q, Λ.str q) × F) fun c =>
  .done ⟨U₀, U, ans, g, o, h, ζ, g₂, c.1, c.2⟩

/-- The level: the oracle, one uniform bit string, then `tail`. -/
noncomputable def proto (Off : Set (Dom → K)) (ε₁ εζ εq : ℝ≥0) (π : Proto O) : Proto (Λ.View O) :=
  .send (Off × (Fin Λ.w → Dom → K)) fun U =>
  .coin ε₁ (Pos → ZMod 2) fun ans => Λ.tail εζ εq π U.1 U.2 ans

/-- The words `ξ_j` (`e = false`) and `α_j` (`e = true`) of the bit string. -/
noncomputable def seed (ans : Pos → ZMod 2) (j : Fin (Λ.r + 1)) (e : Bool) : K :=
  ∑ a, ans (Λ.pos (j, e, a)) • Λ.bit a

/-- `z_i = ∑_j ξ_j α_j^i X_j`. -/
noncomputable def z (ans : Pos → ZMod 2) (i : Fin Λ.w) : K[X] :=
  ∑ j, C (Λ.seed ans j false * Λ.seed ans j true ^ (i : ℕ)) * cantor K j

variable {Λ} (p : Λ.View O) (c : Claim F Λ.w Λ.l)
/-- The clear checks: no `θ_j = 1`, and `∏ (1 + θ_j)` times the top component of `g₂` at `ζ` is `h(ζ)`. -/
def View.clear : Prop :=
  (∀ j, c.θ j ≠ 1) ∧ (∏ j, (1 + c.θ j)) * aeval p.ζ (Λ.σ.cmp p.g₂ fun _ => true) = p.h.eval p.ζ

/-- The value that `g₂(x)` must have: `[V ∏_j (1/(1 + θ_j) + σ_j(x))](σ(x))`, `V = ∑_i y_i U_i(x)`. -/
noncomputable def View.target (x : Dom) : K :=
  (rep K p.ζ ((∑ i, c.y i * algebraMap K F (p.U i x)) *
    ∏ j, ((1 + c.θ j)⁻¹ + algebraMap K F (ev (tower K j) x)))).eval (ev Λ.σ.sg x)

/-- The errors of the two checks at `x`, both in `K`, packed as `e₁ + v e₂`. -/
noncomputable def View.packed (x : Dom) : F :=
  algebraMap K F (ev p.g x - (p.U₀ x + ∑ i, ev (Λ.z p.ans i) x * p.U i x)) +
  Λ.v * algebraMap K F (ev p.g₂ x - p.target c x)

/-- The merged equation: `h ∈ 𝒞` and the `t` packed checks, on the powers of `γ`. -/
def View.merged : Prop := c.err p.h + ∑ q : Fin Λ.t, p.γ ^ ((q : ℕ) + 1) * p.packed c (p.x q) = 0

/-- The message formats hold. -/
def View.Short : Prop := p.g.degree < (2 ^ Λ.l * Λ.H + Λ.r : ℕ) ∧
  p.g₂.degree < (2 ^ Λ.l * Λ.H + (3 * 2 ^ Λ.l - 1) : ℕ)

/-- The summand of the final sumchecks, in the variables `ri` (rows) and `ra` (high bits of the
index), as the verifier evaluates it; `A` is the linear form behind `h ∈ 𝒞`. -/
noncomputable def View.summand {m n : ℕ} (A : (Fin n → Bool) → F) (ri : Fin m → F) (ra : Fin n → F) : F :=
  let part := fun (f : F[X]) (x : Dom) => mle (fun a => ∑ u : Fin Λ.l → Bool,
    coef (Λ.l + n) f (Fin.append u a) * ev (∏ j, bif u j then tower F j else 1) x) ra
  (∏ b, ri b) * (mle (coef n p.h) ra * mle A ra) + ∑ q : Fin Λ.t, p.γ ^ ((q : ℕ) + 1) *
    ((∏ b, (1 + ra b + ra b * ev (tower F (Λ.l + b)) (p.x q).1)) *
      ((∑ i, algebraMap K F (p.U i (p.x q)) * ∏ b : Fin m, bif i.1.testBit b then ri b else 1 + ri b) *
        ∑ j, algebraMap K F (Λ.seed p.ans j false) * ((∏ b, (1 + ri b + ri b *
          algebraMap K F (Λ.seed p.ans j true) ^ 2 ^ (b : ℕ))) * part (cantor F j) (p.x q)) +
      (∏ b, ri b) * part (p.g.map (algebraMap K F) + C Λ.v * p.g₂.map (algebraMap K F)) (p.x q)))

/-- The check at the end `o` of the final `m + n` sumcheck rounds. -/
def View.ends {m n : ℕ} (c : Linear F Λ.w Λ.l n) (o : (Fin (m + n) → F) × (F → F → Prop)) : Prop :=
  o.2 (c.c₀ + ∑ q : Fin Λ.t, p.γ ^ ((q : ℕ) + 1) *
      (algebraMap K F (p.U₀ (p.x q)) + Λ.v * algebraMap K F (p.target c.claim (p.x q))))
    (p.summand c.A (fun b => o.1 (b.castAdd n)) fun b => o.1 (b.natAdd m))

/-- The final rounds. -/
noncomputable def View.final (m : ℕ) {n : ℕ} (c : Linear F Λ.w Λ.l n) : Proto Prop :=
  (sumcheck 2 (m + n)).bind fun o => .done (p.ends c o)

/-- The array that the extractor reads from `(U₀, U, z, g)`: solve `D U_i = P_i` on `S(g)`, project. -/
noncomputable def View.array (A : Solver (2 ^ Λ.l * Λ.H) Λ.r Dom (Fin Λ.w) Unit)
    (pr : Projection K Λ.H) : Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H := fun j =>
  pr.pr (Λ.σ.cmpRat (A.fracs (fun i _ => p.U i) (agree (s := 1) (fun _ (_ : Unit) => p.U₀)
    (fun i _ => p.U i) (fun _ => Λ.z p.ans) fun _ _ => p.g) (j.1, ())) j.2)

variable (Λ) {St Wit : Type} (past : Proto St) (π : St → Proto O) (cl : St → O → Claim F Λ.w Λ.l)
  (ext : St → Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H → Option Wit)
/-- The scheme that sends the array `f` in clear after `past`, the earlier rounds with their oracles. -/
noncomputable def inClear : Proto (Outcome St Wit) :=
  past.bind fun a => .send (Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H) fun f => (π a).bind fun o =>
    .done ⟨a, (cl a o).err (fold (cl a o).weight fun j => (f j : K[X])) = 0, ext a f⟩

/-- The whole scheme: `past`, the level, and `later` rounds that prove the merged equation. -/
noncomputable def concreteLevel (Off : Set (Dom → K)) (ε₁ εζ εq : ℝ≥0) (later : St → Λ.View O → Proto Prop)
    (A : Solver (2 ^ Λ.l * Λ.H) Λ.r Dom (Fin Λ.w) Unit) (pr : Projection K Λ.H) :
    Proto (Outcome St Wit) :=
  past.bind fun a => (Λ.proto Off ε₁ εζ εq (π a)).bind fun p => (later a p).bind fun acc =>
    .done ⟨a, p.clear (cl a p.o) ∧ acc, ext a (p.array A pr)⟩

/-- The same scheme as an oracle proof for `noninteractive_program`: its views have blank oracles. -/
noncomputable def iop {Pa O' : Type} (past : IOP Pa) (π : Pa → Proto O) (ε₁ εζ εq : ℝ≥0)
    (later : Pa → Λ.View O → Proto O') : IOP (Pa × Λ.View O × O') :=
  past.bind fun a => .coin true ε₁ (Pos → ZMod 2) fun ans =>
    ((Λ.tail εζ εq (π a) 0 0 ans).bind fun p => (later a p).bind fun o' => .done (a, p, o')).plain
end Level

/-- Every run that starts with `n` oracles ends in some `tr` with `idx tr` oracles. -/
def IOP.Count {Tr : Type} (idx : Tr → ℕ) : IOP Tr → ℕ → Prop
  | done tr, n => n = idx tr
  | send _ next, n => ∀ m, Count idx (next m) n
  | @coin _ b _ _ _ next, n => ∀ c, Count idx (next c) (n + b.toNat)
end PolyMultLevels
