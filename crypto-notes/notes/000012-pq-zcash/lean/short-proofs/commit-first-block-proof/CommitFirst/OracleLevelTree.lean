import CommitFirst.PinnedPremise

/-! The tree protocol (without masks) as one oracle-level tree after an abstract front. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Polynomial Finset Module
namespace CommitFirst
open SampledLists PinProtocolCounts PinRoundKnowledge Pt Fold

/-- one table level: T = s_m, b = mu, sg = X_J, n = J; symbols in K, digits in F0 (bits; chunks) -/
structure Lv (F0 F K U : Type) [Field F0] [Field F] [Field K] [Algebra F0 K] [Algebra F K] [DecidableEq U]
    (b n l : ℕ) where
  T : F[X]
  hT : Blk T b
  Xc : Fin b → F[X]
  hX : ∀ c, (Xc c).degree = (c : ℕ)
  Xs : Fin b → F[X]
  hS : DualB hT Xc Xs
  B : BitD F0 K K U l
  sg : F[X]
  hsg : Blk sg n
  et : K
  Xj : Fin n → F[X]
  Xd : Fin n → F[X]
  dual : DualB hsg Xj Xd
  hXd : ∀ j, (Xd j).natDegree < n
  br : K → F[X]
  hbr : ∀ z, aeval et (br z) = z
  db : ℕ
  hdb : ∀ z, (br z).natDegree ≤ db
  /-- deg h ≤ dh -/
  dh : ℕ

abbrev Pl (R : Type) (b n : ℕ) := R × Fin b × Fin n
/-- a committed table: columns, and which can be opened -/
abbrev Tb (F ι R : Type) := (ι → R → F) × (ι → Prop)
structure Pins (Ω J R K : Type) where
  ok : Ω → Prop
  ξ : Ω → J → K
  φ : Ω → J → R → K
/-- uniform positions: a coin field c is refused unless rng c, and names point ix c -/
structure Pos (F ι C : Type) where
  x : ι → F
  rng : C → Prop
  ix : C → ι
  inj : Set.InjOn (fun c => x (ix c)) {c | rng c}

variable {F0 F K U R J : Type} [Field F0] [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F0 K] [Algebra F K]
  [Fintype U] [DecidableEq U] [Fintype R] [Fintype J] {b n l : ℕ}
namespace Lv
variable (L : Lv F0 F K U b n l)
instance (ζ : K) : Finite (Rt L.T ζ) := rt_finite L.hT ζ
noncomputable abbrev t0 := th L.sg L.et
noncomputable def la0 : Rt L.sg L.et →ₗ[K] K := Fold.co L.hsg L.et (n - 1)
noncomputable def sym (w : R → Fin b → Rt L.sg L.et) (p : Pl R b n) : K :=
  L.la0 (aeval L.t0 (L.Xd p.2.2) * w p.1 p.2.1)
/-- the array of symbols of a fraction -/
noncomputable def arr (π : PG F R) : Pl R b n → K := L.sym (Om L.T L.Xc L.t0 π)
/-- the value of digit weights W on an array -/
noncomputable def tv (W : Pl R b n → U → K) (om : Pl R b n → K) : K :=
  ∑ p, ∑ u, W p u * algebraMap F0 K (L.B.e.repr (om p) u)
/-- B^_ic -/
noncomputable def BF (Bw : Pl R b n → K) (i : R) (c : Fin b) : F[X] := ∑ j, (L.br (Bw (i, c, j))).comp L.sg * L.Xd j
noncomputable def psi (Bw : Pl R b n → K) (ζ : K) (i : R) : Rt L.T ζ :=
  ∑ c, aeval ζ (L.BF Bw i c) • aeval (th L.T ζ) (L.Xs c)
/-- the element with coordinates d -/
noncomputable def el (ζ : K) (d : Fin b → K) : Rt L.T ζ := ∑ c, d c • aeval (th L.T ζ) (L.Xc c)
noncomputable def top (ζ : K) : Rt L.T ζ →ₗ[K] K := Fold.co L.hT ζ (b - 1)
/-- {r}(x) -/
noncomputable def ev (ζ : K) (r : Rt L.T ζ) (x : F) : K := (rep L.hT ζ r).eval (algebraMap F K x)
/-- T(x, w) -/
noncomputable def Tv (ξ : J → K) (φ : J → R → K) (y : J → K) (ζ : K) (ψ : R → Rt L.T ζ) (y' : Rt L.T ζ)
    (c : (J → K) × (Fin b → K)) (x : F) (w : R → F) : K :=
  ∑ j, c.1 j * ((∑ i, w i • φ j i - y j) / (algebraMap F K x - ξ j)) +
    (∑ i, w i • L.ev ζ (L.el ζ c.2 * ψ i) x - L.ev ζ (L.el ζ c.2 * y') x) / (algebraMap F K (L.T.eval x) - ζ)
/-- the vector whose kernel the extractor reads -/
noncomputable def Wv {ι : Type} (x : ι → F) (v : ι → R → F) (ξ : J → K) (φ : J → R → K) (y : J → K) (ζ : K)
    (ψ : R → Rt L.T ζ) (y' : Rt L.T ζ) : ι → (J → K) × Rt L.T ζ :=
  Wq x v (ξ, th L.T ζ) (fun i => (fun j => φ j i, ψ i)) (y, y')
/-- M' = m_ζ(T) -/
noncomputable def Mp (ζ : K) : F[X] := (minpoly F ζ).comp L.T
/-- h has the format and la0(h) = v -/
def ckh (h : F[X]) (v : K) : Prop := h.natDegree ≤ L.dh ∧ L.la0 (aeval L.t0 h) = v
end Lv
/-- pr = Tr(u .) -/
noncomputable def prj (F : Type) [Field F] [Algebra F K] (u a : K) : F := Algebra.trace F K (u * a)

structure Eps where
  (e0 eE e1 ez eL eQ em e6 ez2 eg2 eQ2 : ℚ)

/-- Public data.  X statements, S0 end states of the front; κ = k - 1, κ2 = k' - 1. -/
structure T3 (F0 F K U U2 R Re Rl J JE JL Ω ΩE ΩL ι ι2 C C2 X S0 : Type) [Field F0] [Field F] [Field K]
    [Algebra F0 K] [Algebra F K] [DecidableEq U] [DecidableEq U2] (b n l b2 n2 l2 lh : ℕ) where
  L1 : Lv F0 F K U b n l
  L2 : Lv F F K U2 b2 n2 l2
  P1 : Pins Ω J R K
  PE : Pins ΩE JE Re K
  PL : Pins ΩL JL (Re ⊕ Rl) K
  p1 : Pos F ι C
  p2 : Pos F ι2 C2
  front : X → Pt S0
  /-- the front's coins are not refused -/
  ck : S0 → Prop
  val : S0 → K
  W : S0 → Pl R b n → U → K
  Zs : K → Prop
  u0 : K
  /-- y read off E's symbols, G off level 2's -/
  dy : (Pl Re b2 n2 → K) →ₗ[F] (J → K)
  dG : (Pl (Re ⊕ Rl) b2 n2 → K) →ₗ[F] F[X]
  r4 : R → Fin lh → Fin 4
  /-- φ on all helper indices -/
  φx : Ω → J → (Fin lh → Fin 4) → K
  (κ a q κ2 a2 q2 η : ℕ)

variable {U2 Re Rl JE JL Ω ΩE ΩL ι ι2 C C2 X S0 : Type} [Fintype U2] [DecidableEq U2] [Fintype Re] [Fintype Rl]
  [DecidableEq Re] [DecidableEq Rl] [DecidableEq J] [Fintype JE] [DecidableEq JE] [Fintype JL] [DecidableEq JL]
  [Fintype Ω] [Fintype ΩE] [Fintype ΩL] [Fintype ι] [DecidableEq ι] [Fintype ι2] [DecidableEq ι2] [Fintype C]
  [Fintype C2] {b2 n2 l2 lh : ℕ}
namespace T3
variable (P : T3 F0 F K U U2 R Re Rl J JE JL Ω ΩE ΩL ι ι2 C C2 X S0 b n l b2 n2 l2 lh)
/-- k+ - 1 -/
noncomputable def κp : ℕ := P.κ + finrank F K * b
def yof (om : Pl (Re ⊕ Rl) b2 n2 → K) : J → K := P.dy fun p => om (.inl p.1, p.2)

/-- level 1 after (ζ, γ, δ): table, pins, weights, h, coins -/
structure C1 (F K R J Ω ι : Type) [Field F] (b n : ℕ) where
  tb : Tb F ι R
  ω : Ω
  Bw : Pl R b n → K
  h : F[X]
  ζ : K
  c : (J → K) × (Fin b → K)
variable (t : C1 F K R J Ω ι b n)
noncomputable def T1 (y : J → K) (i : ι) : K :=
  P.L1.Tv (P.P1.ξ t.ω) (P.P1.φ t.ω) y t.ζ (P.L1.psi t.Bw t.ζ) 0 t.c (P.p1.x i) (t.tb.1 i)
noncomputable def Mx (i : ι) : F := (P.L1.Mp t.ζ).eval (P.p1.x i)
/-- point i can be opened and G agrees there -/
def ok1 (y : J → K) (G : F[X]) (i : ι) : Prop := t.tb.2 i ∧ G.eval (P.p1.x i) = P.Mx t i * prj F P.u0 (P.T1 t y i)
/-- u0 m_ζ'(ζ) h(ζ), and top(G/δ) -/
noncomputable def tc : K := P.u0 * aeval t.ζ (derivative (minpoly F t.ζ)) * aeval t.ζ t.h
noncomputable def tG (G : F[X]) : K :=
  P.L1.top t.ζ (Ring.inverse (P.L1.el t.ζ t.c.2) * aeval (th P.L1.T t.ζ) G)
/-- level 1's extractor on (x, M'v): a points pass, and every such set gives (p, M'g) with Wit of its array -/
def Got1 (Wit : (Pl R b n → K) → Prop) (y : J → K) (G : F[X]) : Prop :=
  Good P.p1.x (fun i r => P.Mx t i * t.tb.1 i r) P.κp P.a
    (P.L1.Wv P.p1.x (fun i r => P.Mx t i * t.tb.1 i r) (P.P1.ξ t.ω) (P.P1.φ t.ω)
      (fun j => y j * aeval (P.P1.ξ t.ω j) (P.L1.Mp t.ζ)) t.ζ (P.L1.psi t.Bw t.ζ) 0) (P.ok1 t y G)
    fun π' => ∃ π : PG F R, π' = (π.1, fun r => P.L1.Mp t.ζ * π.2 r) ∧ Wit (P.L1.arr π)
/-- the helper rounds' B side at index u -/
noncomputable def Bx (x : F) (u : Fin lh → Fin 4) : K :=
  ∑ j, t.c.1 j * (P.φx t.ω j u / (algebraMap F K x - P.P1.ξ t.ω j)) +
    P.L1.ev t.ζ (P.L1.el t.ζ t.c.2 * Function.extend P.r4 (P.L1.psi t.Bw t.ζ) 0 u) x /
      (algebraMap F K (P.L1.T.eval x) - t.ζ)
variable (o : Fin P.q → ι) (gm : K)
noncomputable def endv (e : Fin lh → K) : K :=
  ∑ s, (∑ i, t4 e (P.r4 i) * algebraMap F K (t.tb.1 (o s) i)) *
    ∑ u, t4 e⁻¹ u * (gm ^ ((s : ℕ) + 1) * P.Bx t (P.p1.x (o s)) u)
/-- v' -/
noncomputable def v2 (Ts : Fin P.q → K) : K :=
  ∑ s : Fin P.q, gm ^ ((s : ℕ) + 1) * algebraMap F K (P.Mx t (o s) * prj F P.u0 (Ts s)) + P.tc t
/-- what v' claims, as a function of level 2's array -/
noncomputable def Lam (om : Pl (Re ⊕ Rl) b2 n2 → K) : K :=
  ∑ s : Fin P.q, gm ^ ((s : ℕ) + 1) * algebraMap F K ((P.dG om).eval (P.p1.x (o s)) + P.Mx t (o s) * prj F P.u0
    (∑ j, t.c.1 j * (P.yof om j / (algebraMap F K (P.p1.x (o s)) - P.P1.ξ t.ω j)))) + P.tG t (P.dG om)
noncomputable def W2 (p : Pl (Re ⊕ Rl) b2 n2) (u : U2) : K := P.Lam t o gm (Pi.single p (P.L2.B.e u))

/-- both pin sets of level 2 -/
def ξ2 (ωE : ΩE) (ωL : ΩL) : JE ⊕ JL → K := Sum.elim (P.PE.ξ ωE) (P.PL.ξ ωL)
def φ2 (ωE : ΩE) (ωL : ΩL) : JE ⊕ JL → Re ⊕ Rl → K := Sum.elim (fun j => Sum.elim (P.PE.φ ωE j) 0) (P.PL.φ ωL)

variable (ε : Eps) (cl : Prop → Prop → (((Pl R b n → K) → Prop) → Prop) → Prop)
open Classical in
/-- from L's tops on; gd, ac = refusals, checks so far -/
noncomputable def low (gd ac : Prop) (mE : Tb F ι2 Re) (ωE : ΩE) (yE : JE → K) : Pt Prop :=
  .round ε.eL (Tb F ι2 Rl) ΩL inferInstance fun mL ωL => if P.PL.ok ωL then
  .round ε.eQ (JL → K) (Fin P.q → C) inferInstance fun yL Q =>
  let o := fun s => P.p1.ix (Q s)
  .round ε.em (Fin P.q → K) K inferInstance fun Ts gm =>
  (hIter ε.e6 lh (∑ s : Fin P.q, gm ^ ((s : ℕ) + 1) * Ts s)).bind fun e =>
  (P.L2.B.rounds ε.e1 (P.v2 t o gm Ts)).bind fun f =>
  let Bw := fun p => P.L2.B.wt f.1 (P.W2 t o gm p)
  .round ε.ez2 F[X] K inferInstance fun h ζ => if P.Zs ζ then
  .round ε.eg2 (Rt P.L2.T ζ) (Fin P.η → (JE ⊕ JL → K) × (Fin b2 → K)) inferInstance fun y' c =>
  .round ε.eQ2 (Fin P.η → F[X]) (Fin P.q2 → C2) inferInstance fun z Q2 =>
  let v := fun i => Sum.elim (mE.1 i) (mL.1 i)
  let ok := fun i => mE.2 i ∧ mL.2 i ∧ ∀ k, (z k).eval (P.p2.x i) = prj F P.u0 (P.L2.Tv (P.ξ2 ωE ωL) (P.φ2 ωE ωL)
    (Sum.elim yE yL) ζ (P.L2.psi Bw ζ) y' (c k) (P.p2.x i) (v i))
  .ret (cl (gd ∧ IsUnit (P.L1.el t.ζ t.c.2) ∧ (∀ s, P.p1.rng (Q s)) ∧ (∀ β, e.1 β ≠ 0) ∧ ∀ s, P.p2.rng (Q2 s))
    (ac ∧ (∀ s, t.tb.2 (o s)) ∧ e.2 = P.endv t o gm e.1 ∧ P.L2.ckh h f.2 ∧ P.L2.top ζ y' = aeval ζ h ∧
      (∀ k, (z k).degree < P.κ2) ∧ ∀ s, ok (P.p2.ix (Q2 s)))
    fun Wit => Good P.p2.x v P.κ2 P.a2 (P.L2.Wv P.p2.x v (P.ξ2 ωE ωL) (P.φ2 ωE ωL) (Sum.elim yE yL) ζ
      (P.L2.psi Bw ζ) y') ok fun π2 => P.Got1 t Wit (P.yof (P.L2.arr π2)) (P.dG (P.L2.arr π2)))
  else .ret (cl False False fun _ => False) else .ret (cl False False fun _ => False)

open Classical in
/-- from the first row coin on -/
noncomputable def mid (st : X) (tb : Tb F ι R) (ω : Ω) (mE : Tb F ι2 Re) (ωE : ΩE) (yE : JE → K) : Pt Prop :=
  (P.front st).bind fun s => (P.L1.B.rounds ε.e1 (P.val s)).bind fun f =>
  .round ε.ez F[X] (K × (J → K) × (Fin b → K)) inferInstance fun h c => if P.Zs c.1 then
  P.low ⟨tb, ω, fun p => P.L1.B.wt f.1 (P.W s p), h, c.1, c.2⟩ ε cl (P.ck s) (P.L1.ckh h f.2) mE ωE yE
  else .ret (cl False False fun _ => False)

open Classical in
/-- The protocol.  Leaf: cl statement (coins not refused) (checks pass) (what the two-stage extractor gets). -/
noncomputable def tree (cl : X → Prop → Prop → (((Pl R b n → K) → Prop) → Prop) → Prop) : Pt Prop :=
  .round ε.e0 (X × Tb F ι R) Ω inferInstance fun m ω => if P.P1.ok ω then
  .round ε.eE (Tb F ι2 Re) ΩE inferInstance fun mE ωE => if P.PE.ok ωE then
  .round 0 (JE → K) Unit inferInstance fun yE _ => P.mid ε (cl m.1) m.1 m.2 ω mE ωE yE
  else .ret (cl m.1 False False fun _ => False) else .ret (cl m.1 False False fun _ => False)
end T3
end CommitFirst
