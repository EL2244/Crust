import Reproof.RecursiveMatrix
import Reproof.UniversalKeys
/-! The recursive circuit of Section 6: two slots, each the compiled verifier of the IOP whose
matrix is that of the circuit itself.  Definitions. -/
open Finset Classical Polynomial Module
set_option synthInstance.maxSize 4096
noncomputable section
namespace Reproofs
open Law
variable {F : Type} [Field F]

/-- the polynomial with these coefficients -/
def poly {m : ℕ} (c : Fin m → F) : F[X] := ∑ i : Fin m, monomial i (c i)
/-- the key with columns θ, and the columns of a key -/
def keyOf {A : Type} [AddCommGroup A] [Module F A] {e : ℕ} (θ : Fin e → A) : (Fin e → F) →+ A :=
  .mk' (fun s => ∑ i, s i • θ i) fun _ _ => by simp [add_smul, sum_add_distrib]
def columns {A : Type} [AddCommGroup A] {e : ℕ} (T : (Fin e → F) →+ A) (i : Fin e) : A :=
  T (Pi.single i 1)
/-- binary digits -/
def bin (m i : ℕ) (j : Fin m) : Bool := i.testBit j

/-- Sizes.  σ: digest; e, e': salts; nx, nw, na: statement, data and assertions of Φ; r: state that
the G_i share; nr, nb, nl: variables of μ for the row, the block and the point of I. -/
structure Par (F : Type) where
  I : Finset F
  L : Finset F
  (κ t σ e e' nx nw na r nr nb nl : ℕ)

namespace Par
variable (P : Par F)
/-- F is a prime field, so that additive keys are linear; the blocks and points fit the cube -/
structure OK : Prop where
  prime : Function.Surjective (Nat.cast : ℕ → F)
  nonempty : P.I.Nonempty
  disjoint : Disjoint P.I P.L
  t : 1 ≤ P.t
  nb : 3 * P.κ ≤ 2 ^ P.nb
  nl : P.I.card ≤ 2 ^ P.nl

abbrev n := P.nr + (P.nb + P.nl)
abbrev Mat := Fin (2 ^ P.nr) → Fin 3 × Fin P.κ → F → F
abbrev inst (M : P.Mat) : Inst F (Fin P.κ) := ⟨P.I, P.L, P.t, 2 ^ P.nr, M⟩
abbrev A := Inst.Col F (Fin P.κ)
abbrev V := Fin P.e → F
abbrev V' := Fin P.e' → F
abbrev Z := Fin P.σ → F
abbrev X := Fin P.nx → F
abbrev Pt := Fin P.n → F
/-- (x, ρ, y) -/
abbrev St := P.X × P.Pt × F
/-- coefficients of ψ₀ and ψ₁ -/
abbrev Psi := (Fin (P.I.card + P.t) → F) × (Fin (2 * (P.I.card + P.t) + P.I.card - 2) → F)
/-- a proof: key, all digests, ψ₀ and ψ₁, and for each query a leaf and its salt -/
abbrev Pf := (Fin P.e → P.A) × (P.L → P.Z) × P.Psi × (Fin P.t → P.A × P.V)
/-- inputs of a child block: the triple, and the terms in M as advice -/
abbrev In := (F × P.X × P.Pf × P.Pt × F) × (Fin P.t → F)
/-- ξ, the powers ξ^(2^i), the column, the Lagrange values -/
abbrev Desc := F × (Fin P.nr → F) × (Fin 3 × Fin P.κ → F) × (P.I → F)
/-- a claim for each query, and the child's own (ρ, y) -/
abbrev Claims := (Fin P.t → P.Desc × F) × P.Pt × F
abbrev Asserts := F × F × (Fin P.t → P.Z × F × F)
/-- η, k', s', T', messages -/
abbrev Coins := P.Pt × P.Pt × P.V' × (Fin P.e' → P.Pt) × (Fin P.n → F × F)
/-- what the G_i read beside the messages: x, wires of the child blocks, T', k', d' -/
abbrev Seed := P.X × (Fin 2 → P.In × P.Claims) × (Fin P.e' → P.Pt) × P.Pt × P.Z
abbrev AccIn := P.St × (Fin 2 → P.In × P.Claims) × P.Coins
abbrev AppIn := P.X × (Fin 2 → F × P.X) × (Fin P.nw → F)
/-- all inputs of the circuit -/
abbrev AllIn := P.St × (Fin 2 → P.In) × (Fin P.nw → F) × P.Coins
abbrev AllAsserts := (Fin 2 → P.Asserts) × (Fin P.na → F) × P.Pt × F
abbrev n'' := Fintype.card (Fin 2 × Option (Fin P.t))

def pub (st : P.St) : Fin (P.nx + (P.n + 1)) → F := Fin.append st.1 (Fin.append st.2.1 fun _ => st.2.2)
/-- x̂ = (1, x, ρ, y, 0, ..) -/
def xhat (st : P.St) : Fin (2 ^ P.nr) → F := Reproofs.xhat (P.pub st) _

def blk (p : Fin 3 × Fin P.κ) : Fin P.nb → Bool := bin _ (finProdFinEquiv p)
def pnt (a : P.I) : Fin P.nl → Bool := bin _ (P.I.equivFin a)
/-- the vertex of the cube for a row, a block and a point of I -/
def cell (q : Fin (2 ^ P.nr) × (Fin 3 × Fin P.κ) × P.I) : Fin P.n → Bool :=
  Fin.append (bin _ q.1) (Fin.append (P.blk q.2.1) (P.pnt q.2.2))
/-- μ = M, padded with zeros to a cube -/
def table (M : P.Mat) : (Fin P.n → Bool) → F :=
  Function.extend P.cell (fun q => M q.1 q.2.1 q.2.2) 0

/-- the weights of the two types of claim -/
def E : P.Desc ⊕ P.Pt → P.Pt → F
  | .inl D, ρ => D.1 * (∏ i, (1 + ρ (i.castAdd _) * (D.2.1 i - 1))) *
      (mle (Function.extend P.blk D.2.2.1 0) (fun i => ρ ((i.castAdd _).natAdd _)) *
        mle (Function.extend P.pnt D.2.2.2 0) fun i => ρ ((i.natAdd _).natAdd _))
  | .inr ρ', ρ => ∏ i, (ρ' i * ρ i + (1 - ρ' i) * (1 - ρ i))
def claim (c : P.Claims) : Option (Fin P.t) → (P.Desc ⊕ P.Pt) × F
  | some j => (.inl (c.1 j).1, (c.1 j).2)
  | none => (.inr c.2.1, c.2.2)
def idx : Fin P.n'' → Fin 2 × Option (Fin P.t) := (Fintype.equivFin _).symm
def lag (I : Finset F) (ζ : F) (a : I) : F := (Lagrange.basis I id a).eval ζ
def bit (β : Bool) : F := if β then 1 else 0
end Par

/-- The hashes and the application block: any programs of products.  The only condition is that
the query challenge takes values in L. -/
structure Hashes (P : Par F) where
  leaf : Prog F (F × P.A × P.V) P.Z
  first : Prog F (P.St × (Fin P.e → P.A) × (P.L → P.Z)) ((Fin 2 × Fin P.κ → F) × F)
  query : Prog F ((P.St × (Fin P.e → P.A) × (P.L → P.Z)) × P.Psi) (Fin P.t → F)
  query_mem : ∀ u j, query.eval u j ∈ P.L
  pad : Prog F (P.Pt × P.V') P.Z
  seed : Prog F P.Seed (Fin P.r → F)
  G : ℕ → Prog F ((Fin P.r → F) × (Fin P.n → F × F)) F
  app : Prog F P.AppIn (Fin P.na → F)

namespace Hashes
variable {P : Par F} (H : Hashes P)

/-- (α, ξ) from the statement, key and digests; the points of L from these and ψ₀, ψ₁ -/
def chal (st : P.St) (θ : Fin P.e → P.A) (d : P.L → P.Z) (ψ : P.Psi) : (P.inst 0).Chal :=
  (H.first.eval (st, θ, d), fun j => ⟨H.query.eval ((st, θ, d), ψ) j, H.query_mem _ _⟩)

/-- the compiled verifier: for each query, the verifier of the IOP and the leaf hash -/
def Verify (M : P.Mat) (st : P.St) (π : P.Pf) : Prop :=
  let c := H.chal st π.1 π.2.1 π.2.2.1
  ∀ j, let o := π.2.2.2 j
    (P.inst M).Accept (P.xhat st) c (c.1, fun _ => c.2 j) (poly π.2.2.1.1, poly π.2.2.1.2)
      (fun _ => o.1) ∧
    π.2.1 (c.2 j) = H.leaf.eval (c.2 j, o.1 + keyOf π.1 o.2, o.2)

/-- the compiler: uniform key matrix, no shift, one attempt -/
def compiler [Finite F] (M : P.Mat) :
    Compiler P.St (P.inst M).Mes (P.inst M).Chal P.L P.A P.V P.Z P.Pf :=
  let co := fun ψ : F[X] × F[X] => ((fun i => ψ.1.coeff i, fun i => ψ.2.coeff i) : P.Psi)
  { Good := fun _ _ => True
    h := fun _ ζ u => H.leaf.eval (ζ, u)
    H := fun st T _ m d _ => H.chal st (columns T) (fun ζ => (d ζ).getD 0) (co (m.headD 0).1)
    Out := fun st rc => rc.2.2.2.map fun o =>
      let d := fun ζ => (rc.2.2.1 ζ).getD 0
      let ψ := co (o.1.1.getD 1 0).1
      let q := (H.chal st (columns rc.1) d ψ).2
      (columns rc.1, d, ψ, fun j => ((o.1.1.headD 0).2 (q j), (o.2 (q j)).getD 0))
    key := (unif (Fin P.e → P.A)).map keyOf
    shift := ret 0
    salt := unif _
    cap := 1 }

/-- what a child block computes from (β, x, π, ρ, y) and advice h: assertions and claims -/
def childFun (u : P.In) : P.Asserts × P.Claims :=
  let β := u.1.1; let π := u.1.2.2.1; let h := u.2
  let st : P.St := (u.1.2.1, u.1.2.2.2)
  let α := (H.first.eval (st, π.1, π.2.1)).1
  let ξ := (H.first.eval (st, π.1, π.2.1)).2
  let ζ := H.query.eval ((st, π.1, π.2.1), π.2.2.1)
  let o := π.2.2.2
  ((β * (β - 1),
    β * (∑ a ∈ P.I, (poly π.2.2.1.2).eval a - ∑ ρ : Fin _, ξ ^ ((ρ : ℕ) + 1) * P.xhat st ρ),
    fun j => (β • (∑ a, Par.lag P.L (ζ j) a • π.2.1 a
        - H.leaf.eval (ζ j, (o j).1 + keyOf π.1 (o j).2, (o j).2)),
      β * ((poly π.2.2.1.1).eval (ζ j) - ((o j).1.2.1 + ∑ i, α i * (o j).1.1 i)),
      β * ((poly π.2.2.1.2).eval (ζ j) - ((o j).1.2.2 + h j)))),
   fun j => ((ξ, fun i => ξ ^ 2 ^ (i : ℕ), ext3 (o j).1.1, Par.lag P.I (ζ j)), h j), st.2)

/-- G_i on i messages -/
def chain (u : P.Seed) (hist : List (F × F)) : F :=
  (H.G hist.length).eval (H.seed.eval u, fun j => hist.reverse.getD j 0)

/-- what the accumulation block computes: the G_i, U(ρ) and Γ_n -/
def accFun (u : P.AccIn) : P.Pt × F × F :=
  let ρ := u.1.2.1; let η := u.2.2.1; let k := u.2.2.2.1; let s := u.2.2.2.2.1
  let θ := u.2.2.2.2.2.1; let ms := u.2.2.2.2.2.2
  let G := H.chain (u.1.1, u.2.1, θ, k, H.pad.eval (η + k + keyOf θ s, s))
  let cl := fun ι => P.claim (u.2.1 (P.idx ι).1).2 (P.idx ι).2
  (fun i => G (sofar ms i), ∑ ι : Fin _, G [] ^ (ι : ℕ) * P.E (cl ι).1 ρ,
    gamEnd ρ ms (∑ ι : Fin _, G [] ^ (ι : ℕ) * (cl ι).2))
end Hashes

/-- gates of two child blocks, of Φ, of the accumulation block, and one for y U(ρ) -/
abbrev AllGates (kc ka kl : ℕ) := (Fin 2 × Fin kc) ⊕ Fin ka ⊕ Option (Fin kl)

/-- programs of products for the two blocks, and room for all wires and rows in the IOP -/
structure Build {P : Par F} (H : Hashes P) where
  ok : P.OK
  child : Prog F P.In (P.Asserts × P.Claims)
  child_eval : child.eval = H.childFun
  k : ℕ
  acc : Gates F P.AccIn k
  wG : Fin P.n → Fin k
  wU : Fin k
  wΓ : Fin k
  acc_run : ∀ u, (fun i => acc.run u (wG i), acc.run u wU, acc.run u wΓ) = H.accFun u
  pos : Sys.Slot F P.AllIn (AllGates child.k H.app.k k) → Fin P.κ × F
  inj : Function.Injective pos
  mem : ∀ s, (pos s).2 ∈ P.I
  fit : P.nx + (P.n + 1) + 1 + finrank F ((Fin 2 × AllGates child.k H.app.k k → F) × P.AllAsserts)
    ≤ 2 ^ P.nr

namespace Build
variable {P : Par F} {H : Hashes P} (B : Build H)
abbrev Wires := P.AllIn × (AllGates B.child.k H.app.k B.k → F)
abbrev CW := P.In × (Fin B.child.k → F)
abbrev Dt (H : Hashes P) := (Fin P.nw → F) × (Fin H.app.k → F)

/-- the wires that each block reads -/
def inChild (l : Fin 2) (v : B.Wires) : B.CW := (v.1.2.1 l, fun i => v.2 (.inl (l, i)))
def inApp (v : B.Wires) : P.AppIn × (Fin H.app.k → F) :=
  ((v.1.1.1, fun l => ((v.1.2.1 l).1.1, (v.1.2.1 l).1.2.1), v.1.2.2.1), fun i => v.2 (.inr (.inl i)))
def inAcc (v : B.Wires) : P.AccIn × (Fin B.k → F) :=
  ((v.1.1, fun l => (v.1.2.1 l, (B.child.out (B.inChild l v)).2), v.1.2.2.2),
    fun i => v.2 (.inr (.inr (some i))))

/-- the whole circuit as gates, public values and assertions -/
def sys : Sys F P.AllIn P.AllAsserts (AllGates B.child.k H.app.k B.k) (P.nx + (P.n + 1)) where
  fac b g v := match g with
    | .inl (l, i) => B.child.gates.fac b i (B.inChild l v)
    | .inr (.inl i) => H.app.gates.fac b i (B.inApp v)
    | .inr (.inr (some i)) => B.acc.fac b i (B.inAcc v)
    | .inr (.inr none) => if b = 0 then v.1.1.2.2 else (B.inAcc v).2 B.wU
  pub v := P.pub v.1.1
  asr v := (fun l => (B.child.out (B.inChild l v)).1, H.app.out (B.inApp v),
    fun i => v.1.1.2.1 i - ((B.inAcc v).2 (B.wG i) + v.1.2.2.2.1 i),
    v.2 (.inr (.inr none)) - (B.inAcc v).2 B.wΓ)
  aff := by
    have a : ∀ l, Aff F (B.inChild l) := fun l => by unfold inChild; fun_prop
    have b : Aff F B.inApp := by unfold inApp; fun_prop
    have c : Aff F B.inAcc := by unfold inAcc; fun_prop
    refine ⟨?_, by unfold Par.pub; fun_prop, by fun_prop⟩
    rintro s (⟨l, i⟩ | i | _ | i)
    exacts [(Gates.fac_aff _ s i).comp (a l), (Gates.fac_aff _ s i).comp b, by fun_prop,
      (Gates.fac_aff _ s i).comp c]

/-- the matrix of the circuit -/
def M : P.Mat := B.sys.matrix B.pos _

def wiresOfTrip (t : Trip F P.X P.Pf P.n) : F × P.X × P.Pf × P.Pt × F := (Par.bit t.1, t.2)
def tripOfWires (u : F × P.X × P.Pf × P.Pt × F) : Trip F P.X P.Pf P.n := (u.1 = 1, u.2)

/-- the circuit, with μ = M -/
def circuit [Finite F] : Circuit F P.X P.Pf (Dt H) B.CW (P.Desc ⊕ P.Pt) P.Pt P.V' P.Z (Fin 2)
    (Option (Fin P.t)) P.n P.n'' where
  μ := P.table B.M
  E := P.E
  child t :=
    let u : P.In := (wiresOfTrip t, fun j =>
      ∑ z, P.E (.inl ((H.childFun (wiresOfTrip t, 0)).2.1 j).1) (bits z) * P.table B.M z)
    (u, B.child.gates.run u)
  rows t w := w.1.1 = wiresOfTrip t ∧ B.child.gates.Rows w ∧ (B.child.out w).1 = 0
  claim w := P.claim (B.child.out w).2
  Φ x ch w :=
    let v := ((x, fun l => (Par.bit (ch l).1, (ch l).2), w.1), w.2)
    H.app.gates.Rows v ∧ H.app.out v = 0
  idx := P.idx
  h₀ := id
  h' := H.pad.eval
  G x ch T k d := H.chain (x, fun l => ((ch l).2.1, (B.child.out (ch l).2).2), columns T, k, d)
  key := (unif (Fin P.e' → P.Pt)).map keyOf
  shift := unif _

abbrev Adv := Advice F P.X P.Pf (Dt H) B.CW P.Pt P.V' (Fin 2) P.n
def coins (a : B.Adv) : P.Coins := (a.η, a.k, a.s, columns a.T, a.ms)
/-- the inputs of the accumulation block -/
def accIn (st : P.St) (a : B.Adv) : P.AccIn :=
  (st, fun l => ((a.ch l).2.1, (B.child.out (a.ch l).2).2), B.coins a)
/-- the wire vector of a witness of R* -/
def flat (st : P.St) (W : B.Adv × List F) : B.Wires :=
  ((st, fun l => (W.1.ch l).2.1, W.1.w.1, B.coins W.1),
    Sum.elim (fun q => (W.1.ch q.1).2.2 q.2) (Sum.elim W.1.w.2
      fun i => i.elim (st.2.2 * W.2.getD B.wU 0) fun i => W.2.getD i 0))
/-- the witness of R* in a wire vector -/
def unflat (v : B.Wires) : B.Adv × List F :=
  let c := v.1.2.2.2
  (⟨fun l => (tripOfWires (v.1.2.1 l).1, B.inChild l v), (v.1.2.2.1, (B.inApp v).2),
      c.1, c.2.1, c.2.2.1, keyOf c.2.2.2.1, c.2.2.2.2⟩,
    List.ofFn (B.inAcc v).2 ++ List.ofFn (coord F _ (B.inAcc v).1))
end Build

/-- the gates of a program on lists of wires: gate outputs, last first, then the inputs -/
def Gates.toList {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] :
    {k : ℕ} → Gates F U k → List (Gate F)
  | _, nil => []
  | _, snoc (k := k) gs a b =>
    let v := fun ws : List F =>
      (((coord F U).symm fun i => ws.getD (k + i) 0, fun i => ws.getD i 0) : U × (Fin k → F))
    ⟨fun ws => a (v ws) * b (v ws), fun ws w => w = a (v ws) * b (v ws), fun _ _ => Iff.rfl⟩
      :: gs.toList

/-- an IOP run on an encoding of statements and witnesses -/
def IOP.pull {X W X' W' Ω Msg C J A : Type} (I : IOP X W Ω Msg C J A) (R : X' → W' → Prop)
    (f : X' → X) (g : X' → W' → W) (h : ∀ x w, R x w → I.R (f x) (g x w)) :
    IOP X' W' Ω Msg C J A :=
  ⟨R, I.n, I.rnd, fun x w => I.coins (f x) (g x w), fun x w => I.msg (f x) (g x w),
    fun x w => I.leaf (f x) (g x w), fun x => I.opened (f x), fun x => I.ans (f x),
    fun x w r c j a => I.honest _ _ r c j (h x w a)⟩
end Reproofs
