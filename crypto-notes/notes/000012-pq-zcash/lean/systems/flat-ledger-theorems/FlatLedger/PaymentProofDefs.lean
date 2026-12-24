import FlatLedger.CodingLines
import FlatLedger.DualReader
/-! The payment proof: definitions. k = F_2. Axes count from 0 (D 0, D 1, D 2), rounds too.
All rounds share one type of challenges, drawn uniformly, and one type of messages; each round reads its part. -/
open Finset BigOperators Classical Polynomial
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace FlatLedger.PaymentProof
open TapeTheorems

abbrev Pt (K : Type) := Fin 3 → K
/-- Bit rows: cells; the rows of N; the rows of Q^0 (none) and of Q^(i,e+1) (some (i,e)). -/
abbrev Row (K Z : Type) := (Pt K ⊕ Z) ⊕ (Option (Fin 3 × Fin 5) × Z)

/-- [y]_theta: a polynomial over k of degree below [K:k] with value y at theta. -/
noncomputable def br (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (θ y : K) : k[X] :=
  if h : ∃ p : k[X], p.degree < (Module.finrank k K : ℕ) ∧ aeval θ p = y then h.choose else 0

/-- The data of a type. I indexes f_i, i < M (f_M is none in Option I), C components, S the U_p, Z the zeta_b,
Sy symbols, Nc entries of public rows, Eq equations. The hypotheses are those that column knowledge uses. -/
structure Par (k B K F Inst : Type) [Field k] [Field B] [Field K] [Field F] [Algebra k B] [Algebra k K] [Algebra B F] where
  (I C S Z Sy Nc Eq : Type)
  [fI : Fintype I] [fC : Fintype C] [fS : Fintype S] [fZ : Fintype Z] [fSy : Fintype Sy] [fEq : Fintype Eq]
  (μ dB k0 A Δ nv dl t n : ℕ)
  R : TraceReader.Reader k B C μ dB
  xb : Polynomial.Sequence k
  ζ : Z → K
  κ : S → F
  D : Fin 3 → Finset K
  D3 : ∀ i, 3 ≤ #(D i)
  Doff : ∀ i, ∃ r, r ∉ D i
  ν : K
  hν : ν ∈ D 2
  o : Fin 3 → K
  ho : ∀ i, o i ∈ D i
  rg : Fin 3 → ℕ → Fin k0
  sym : Sy → MvPolynomial (Fin k0 ⊕ Nc) K
  sym_deg : ∀ y, (sym y).totalDegree ≤ 4
  c : Pt K → Nc → K
  Γ : Inst → Eq → Pt K → Sy → K
  y : Inst → Eq → K
  mon : Eq → (Fin nv →₀ ℕ)
  mon_inj : Function.Injective mon
  mon_ne : ∀ ι, mon ι ≠ 0
  mon_deg : ∀ ι, ((mon ι).sum fun _ e => e) ≤ dl
  /-- the component that holds a row; none: the row is 0, uncommitted -/
  loc : Row K Z → Option (I × C)
  x : ℕ → B
  x_inj : Set.InjOn x (range (t * n))
  /-- point j of stratum q -/
  pt : Fin t → Fin n → ℕ
  pt_lt : ∀ q j, pt q j < t * n
  pt_inj : Function.Injective fun z : Fin t × Fin n => pt z.1 z.2
  t0 : 0 < t
  n0 : 0 < n
  big : μ * k0 + Module.finrank k K * μ ≤ A
  prim : ∃ θ : K, (minpoly k θ).natDegree = Module.finrank k K
  /-- Dec keeps any k (or more) of the fitting columns -/
  keep : Finset ℕ → Finset ℕ
  keep_spec : ∀ G, keep G ⊆ G ∧ (μ * k0 ≤ #G → μ * k0 ≤ #(keep G))
attribute [instance] Par.fI Par.fC Par.fS Par.fZ Par.fSy Par.fEq

namespace Par
variable {k B K F Inst : Type} [Field k] [Field B] [Field K] [Field F] [Algebra k B] [Algebra k K] [Algebra B F]
  [Fintype K] [Fintype F] (P : Par k B K F Inst)

abbrev ℓ : ℕ := P.t * P.n
abbrev kk : ℕ := P.μ * P.k0
/-- 2A >= l + k. -/
def Half : Prop := P.ℓ + P.kk ≤ 2 * P.A
abbrev d (i : Fin 3) : ℕ := 5 * (#(P.D i) - 1)
abbrev Tab := Row K P.Z → Fin P.k0 → k
abbrev Wit := Pt K → Fin P.k0 → k
abbrev Tup := Option P.I → B[X]

noncomputable def L (i : Fin 3) (a r : K) : K := (Lagrange.basis (P.D i) id a).eval r
noncomputable def cells : Finset (Pt K) := {a ∈ Fintype.piFinset P.D | a 2 ≠ P.ν}
/-- The interpolant of T on the cells, 0 at nu. -/
noncomputable def interp (T : Pt K → K) (z : Pt K) : K := ∑ a ∈ P.cells, T a * ∏ i, P.L i (a i) (z i)
noncomputable def wide (N : P.Z → Fin P.k0 → k) (j : Fin P.k0) : K := ∑ b, P.ζ b * algebraMap k K (N b j)
noncomputable def w (W : P.Tab) (z : Pt K) (j : Fin P.k0) : K :=
  P.interp (fun a => algebraMap k K (W (.inl (.inl a)) j)) z + P.L 2 P.ν (z 2) * P.wide (fun b => W (.inl (.inr b))) j
noncomputable def w0 (W : P.Tab) (z : Pt K) (j : Fin P.k0) : K :=
  P.wide (fun b => W (.inr (none, b))) j +
    ∑ e : Fin 3 × Fin 5, z e.1 ^ ((e.2 : ℕ) + 1) * P.wide (fun b => W (.inr (some e, b))) j
noncomputable def Λ (i : Fin 3) (z : Pt K) : K := ∏ i' ∈ univ.erase i, P.L i' (P.o i') (z i')
noncomputable def Ψ (z : Pt K) (v : Fin P.k0 → K) : K :=
  ∑ i, P.Λ i z * ∑ e ∈ range (#(P.D i) - 1), z i ^ (5 * e) * v (P.rg i e)
noncomputable def lam (u : Fin P.nv → K) (ι : P.Eq) : K := (P.mon ι).prod fun v e => u v ^ e
/-- <Gamma(z), S(v, c(z))>. -/
noncomputable def gate (X : Inst) (u : Fin P.nv → K) (z : Pt K) (v : Fin P.k0 → K) : K :=
  ∑ s, P.interp (fun a => ∑ ι, P.lam u ι * P.Γ X ι a s) z *
    MvPolynomial.eval (Sum.elim v fun j => P.interp (fun a => P.c a j) z) (P.sym s)
noncomputable def Φ (X : Inst) (u : Fin P.nv → K) (W : P.Tab) (z : Pt K) : K :=
  P.gate X u z (P.w W z) + P.Ψ z (P.w0 W z)
noncomputable def lhs (X : Inst) (wt : P.Wit) (ι : P.Eq) : K :=
  ∑ a ∈ P.cells, ∑ s, P.Γ X ι a s * MvPolynomial.eval (Sum.elim (fun j => algebraMap k K (wt a j)) (P.c a)) (P.sym s)
/-- The relation: uncommitted rows are 0, and every equation holds. -/
def Rel (X : Inst) (wt : P.Wit) : Prop :=
  (∀ a, P.loc (.inl (.inl a)) = none → wt a = 0) ∧ ∀ ι, P.lhs X wt ι = P.y X ι

/-- The coefficient of a bit row in w(r) + xi w^0(r). -/
noncomputable def coef (r : Pt K) (ξ : K) : Row K P.Z → K
  | .inl (.inl a) => if a ∈ P.cells then ∏ i, P.L i (a i) (r i) else 0
  | .inl (.inr b) => P.L 2 P.ν (r 2) * P.ζ b
  | .inr (none, b) => ξ * P.ζ b
  | .inr (some e, b) => ξ * (r e.1 ^ ((e.2 : ℕ) + 1) * P.ζ b)
noncomputable def γ (r : Pt K) (ξ : K) (ic : P.I × P.C) : K := ∑ row with P.loc row = some ic, P.coef r ξ row
/-- The multipliers R_i, and the multiplier built from the minimal polynomial of θ, for f_M. -/
noncomputable def mult (r : Pt K) (θ ξ : K) : Option P.I → B[X]
  | none => P.R.io (minpoly k θ)
  | some i => ∑ c, P.R.du c * P.R.io (br k θ (P.γ r ξ (i, c)))
/-- A vector read as a polynomial in Y, at theta. -/
noncomputable def valAt (θ : K) (v : Fin P.k0 → K) : K := ∑ j, v j * aeval θ (P.xb j)
/-- Entry j of a polynomial in Y. -/
noncomputable def co (p : k[X]) (j : Fin P.k0) : k :=
  (P.xb.basis fun i => (leadingCoeff_ne_zero.2 (P.xb.ne_zero i)).isUnit).repr p j
/-- The bit rows of a tuple of polynomials. -/
noncomputable def tab (φ : P.Tup) : P.Tab := fun row =>
  (P.loc row).elim 0 fun ic => P.co (P.R.comp ic.2 (φ (some ic.1)))
noncomputable def wit (φ : P.Tup) : P.Wit := fun a => P.tab φ (.inl (.inl a))

abbrev Off (i : Fin 3) := {r : K // r ∉ P.D i}
abbrev Th (_ : Par k B K F Inst) := {θ : K // (minpoly k θ).natDegree = Module.finrank k K}
/-- (alpha, coins of the lambda); r_1, r_2, r_3; (theta, xi); a point in each stratum. -/
abbrev Chal := ((Option P.I → F) × (Fin P.nv → K)) × (P.Off 0 × P.Off 1 × P.Off 2) × (P.Th × K) × (Fin P.t → Fin P.n)
instance (i) : Nonempty (P.Off i) := nonempty_subtype.2 (P.Doff i)
instance : Nonempty P.Th := nonempty_subtype.2 P.prim
instance : Nonempty (Fin P.n) := ⟨⟨0, P.n0⟩⟩
instance : Nonempty (Fin P.t) := ⟨⟨0, P.t0⟩⟩
structure Msg where
  g : F[X]
  p : K[X]
  v : Fin P.k0 → K
  v0 : Fin P.k0 → K
  z : B[X]
/-- A column: the f_i, then the U_p. -/
abbrev Col := (Option P.I → B) × (P.S → B)
variable {P}
def Chal.α (ρ : P.Chal) := ρ.1.1
def Chal.u (ρ : P.Chal) := ρ.1.2
def Chal.r0 (ρ : P.Chal) : K := ρ.2.1.1
def Chal.r1 (ρ : P.Chal) : K := ρ.2.1.2.1
def Chal.r2 (ρ : P.Chal) : K := ρ.2.1.2.2
def Chal.θ (ρ : P.Chal) : K := ρ.2.2.1.1
def Chal.ξ (ρ : P.Chal) : K := ρ.2.2.1.2
variable (P)
noncomputable def pos (ρ : P.Chal) : Finset ℕ := univ.image fun q => P.pt q (ρ.2.2.2 q)

def FitG (α : Option P.I → F) (g : F[X]) (p : ℕ) (col : P.Col) : Prop :=
  g.eval (algebraMap B F (P.x p)) = ∑ s, P.κ s * algebraMap B F (col.2 s) + ∑ i, α i * algebraMap B F (col.1 i)
def FitZ (r : Pt K) (θ ξ : K) (z : B[X]) (p : ℕ) (col : P.Col) : Prop :=
  z.eval (P.x p) = ∑ i, (P.mult r θ ξ i).eval (P.x p) * col.1 i
/-- The checks of the verifier. -/
structure Checks (X : Inst) (u : Fin P.nv → K) (r : Pt K) (θ ξ : K) (g : F[X]) (p : Fin 3 → K[X])
    (v v0 : Fin P.k0 → K) (z : B[X]) : Prop where
  dg : g.degree < P.kk
  dp : ∀ i, (p i).natDegree ≤ P.d i
  dz : z.degree < (P.kk + Module.finrank k K * P.μ : ℕ)
  dv : ∀ j : Fin P.k0, P.Δ ≤ j → v0 j = 0
  c1 : ∑ a ∈ P.D 0, (p 0).eval a = ∑ ι, P.lam u ι * P.y X ι
  c2 : ∑ a ∈ P.D 1, (p 1).eval a = (p 0).eval (r 0)
  c2' : ∑ a ∈ P.D 2, (p 2).eval a = (p 1).eval (r 1)
  c3 : (p 2).eval (r 2) = P.gate X u r v + P.Ψ r v0
  c4 : aeval θ (P.R.rd z) = P.valAt θ fun j => v j + ξ * v0 j
/-- The verifier. e_i = (rho_i, message i + 1): (g, P_1), P_2, P_3, (v, v_0), z. -/
def V (X : Inst) : List (P.Chal × P.Msg) → P.Chal → (ℕ → P.Col) → Prop
  | [e5, e4, e3, e2, e1], ρ, f =>
    P.Checks X e1.1.u ![e2.1.r0, e3.1.r1, e4.1.r2] e5.1.θ e5.1.ξ e1.2.g ![e1.2.p, e2.2.p, e3.2.p] e4.2.v e4.2.v0 e5.2.z ∧
    ∀ p ∈ P.pos ρ, P.FitG e1.1.α e1.2.g p (f p) ∧ P.FitZ ![e2.1.r0, e3.1.r1, e4.1.r2] e5.1.θ e5.1.ξ e5.2.z p (f p)
  | _, _, _ => False
/-- The decoder: interpolate each f_i on known columns that fit, and read the cells. -/
noncomputable def Dec : List (P.Chal × P.Msg) → (ℕ → Option P.Col) → P.Wit
  | [e5, e4, e3, e2, e1], f => P.wit fun i => Lagrange.interpolate
      (P.keep {p ∈ range P.ℓ | ∃ col, f p = some col ∧ P.FitG e1.1.α e1.2.g p col ∧
        P.FitZ ![e2.1.r0, e3.1.r1, e4.1.r2] e5.1.θ e5.1.ξ e5.2.z p col}) P.x fun p => (f p).elim 0 (·.1 i)
  | _, _ => 0
/-- The errors of the payment proof. -/
noncomputable def ε : ℕ → ℝ
  | 0 => P.ℓ / (Fintype.card F - 1) + P.dl / Fintype.card K
  | 1 => P.d 0 / (Fintype.card K - #(P.D 0))
  | 2 => P.d 1 / (Fintype.card K - #(P.D 1))
  | 3 => P.d 2 / (Fintype.card K - #(P.D 2))
  | 4 => (P.k0 - 1 : ℕ) / Fintype.card P.Th + 1 / Fintype.card K
  | _ => ((P.A - 1 : ℕ) / P.ℓ) ^ P.t

/-! The true partial sums, and the bad sets. -/
noncomputable def T2 (X : Inst) (u : Fin P.nv → K) (W : P.Tab) (a b c : K) : K := P.Φ X u W ![a, b, c]
noncomputable def T1 (X : Inst) (u : Fin P.nv → K) (W : P.Tab) (a b : K) : K := ∑ c ∈ P.D 2, P.T2 X u W a b c
noncomputable def T0 (X : Inst) (u : Fin P.nv → K) (W : P.Tab) (a : K) : K := ∑ b ∈ P.D 1, P.T1 X u W a b
def On (f : ℕ → P.Col) (T : Finset ℕ) (φ : P.Tup) : Prop :=
  P.A ≤ #T ∧ ∀ i, (φ i).degree < P.kk ∧ ∀ p ∈ T, (φ i).eval (P.x p) = (f p).1 i
/-- phi fits A columns. -/
def Near (f : ℕ → P.Col) (φ : P.Tup) : Prop := ∃ T ⊆ range P.ℓ, P.On f T φ
/-- phi fits all columns that fit g, A or more, and is no witness. -/
def Lie (X : Inst) (f : ℕ → P.Col) (e1 : P.Chal × P.Msg) (φ : P.Tup) : Prop :=
  P.On f {p ∈ range P.ℓ | P.FitG e1.1.α e1.2.g p (f p)} φ ∧ ¬ P.Rel X (P.wit φ)
def Hit (n : ℕ) (p : K[X]) (T : K → K) (r : K) : Prop := p.natDegree ≤ n ∧ (∃ a, p.eval a ≠ T a) ∧ p.eval r = T r
def Bset (X : Inst) (f : ℕ → P.Col) : List (P.Chal × P.Msg) → P.Chal → Prop
  | [], ρ => Bad (range P.ℓ) (fun p => algebraMap B F (P.x p)) P.kk P.A (fun p => ∑ s, P.κ s * algebraMap B F ((f p).2 s))
        (fun i p => algebraMap B F ((f p).1 i)) ρ.α ∨
      ∃ φ, P.Near f φ ∧ ¬ P.Rel X (P.wit φ) ∧ ∑ a ∈ P.D 0, P.T0 X ρ.u (P.tab φ) a = ∑ ι, P.lam ρ.u ι * P.y X ι
  | [e1], ρ => ∃ φ, P.Lie X f e1 φ ∧ Hit (P.d 0) e1.2.p (P.T0 X e1.1.u (P.tab φ)) ρ.r0
  | [e2, e1], ρ => ∃ φ, P.Lie X f e1 φ ∧ Hit (P.d 1) e2.2.p (P.T1 X e1.1.u (P.tab φ) e2.1.r0) ρ.r1
  | [e3, e2, e1], ρ => ∃ φ, P.Lie X f e1 φ ∧ Hit (P.d 2) e3.2.p (P.T2 X e1.1.u (P.tab φ) e2.1.r0 e3.1.r1) ρ.r2
  | [e4, e3, e2, e1], ρ => ∃ φ, P.Lie X f e1 φ ∧
      ¬ (e4.2.v = P.w (P.tab φ) ![e2.1.r0, e3.1.r1, e4.1.r2] ∧ e4.2.v0 = P.w0 (P.tab φ) ![e2.1.r0, e3.1.r1, e4.1.r2]) ∧
      P.valAt ρ.θ (e4.2.v - P.w (P.tab φ) ![e2.1.r0, e3.1.r1, e4.1.r2]) +
        ρ.ξ * P.valAt ρ.θ (e4.2.v0 - P.w0 (P.tab φ) ![e2.1.r0, e3.1.r1, e4.1.r2]) = 0
  | _, _ => False
end Par
end FlatLedger.PaymentProof
