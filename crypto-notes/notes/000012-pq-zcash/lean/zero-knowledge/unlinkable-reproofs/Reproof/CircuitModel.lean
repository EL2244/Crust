import Reproof.Model
/-! Circuit, padded accumulation, Check, Derive.  Definitions only.
Total gates are Lean functions and each block takes only its listed arguments, so
these parts of the structure condition hold by construction. -/
open Finset Classical
noncomputable section
namespace Reproofs
open Law
section
variable {F : Type} [Field F] {n : ℕ}

def bits (z : Fin n → Bool) : Fin n → F := fun i => if z i then 1 else 0
/-- sum of f over the cube -/
def cube (f : (Fin n → F) → F) : F := ∑ z : Fin n → Bool, f (bits z)
/-- multilinear extension -/
def mle (μ : (Fin n → Bool) → F) (ρ : Fin n → F) : F :=
  ∑ z, μ z * ∏ i, if z i then ρ i else 1 - ρ i
/-- degree at most 1 in each variable, as a function (implied by formal degree at most 1) -/
def MultiAffine (f : (Fin n → F) → F) : Prop := ∀ ρ i t,
  f (Function.update ρ i t) = (1 - t) * f (Function.update ρ i 0) + t * f (Function.update ρ i 1)
/-- fix the first variable -/
def fix (f : (Fin (n + 1) → F) → F) (t : F) : (Fin n → F) → F := fun z => f (Fin.cons t z)
/-- g(t) with constant and quadratic coefficients m, and g(0) + g(1) = Γ -/
def gpoly (Γ : F) (m : F × F) (t : F) : F := m.1 + (Γ - 2 * m.1 - m.2) * t + m.2 * t ^ 2

/-- the prover: returns ρ and the messages; G reads the messages so far -/
def accP (G : List (F × F) → F) : (n : ℕ) → (U M : (Fin n → F) → F) → (η : Fin n → F) →
    List (F × F) → (Fin n → F) × (Fin n → F × F)
  | 0, _, _, _, _ => (Fin.elim0, Fin.elim0)
  | n + 1, U, M, η, hist =>
    let m := (cube (fix U 0 * fix M 0), cube ((fix U 1 - fix U 0) * (fix M 1 - fix M 0)))
    let t := G (m :: hist) + η 0
    let o := accP G n (fix U t) (fix M t) (Fin.tail η) (m :: hist)
    (Fin.cons t o.1, Fin.cons m o.2)

/-- the assertions ρ_i = G_i + η_i and y U(ρ) = Γ_n -/
def accV (G : List (F × F) → F) (y : F) : (n : ℕ) → (U : (Fin n → F) → F) → (η ρ : Fin n → F) →
    (ms : Fin n → F × F) → List (F × F) → (Γ : F) → Prop
  | 0, U, _, ρ, _, _, Γ => y * U ρ = Γ
  | n + 1, U, η, ρ, ms, hist, Γ => ρ 0 = G (ms 0 :: hist) + η 0 ∧
      accV G y n (fix U (ρ 0)) (Fin.tail η) (Fin.tail ρ) (Fin.tail ms) (ms 0 :: hist)
        (gpoly Γ (ms 0) (ρ 0))

/-- messages 1..i+1, newest first -/
def sofar (ms : Fin n → F × F) (i : Fin n) : List (F × F) := ((List.ofFn ms).take (i + 1)).reverse
/-- Γ_n from Γ_0 -/
def gamEnd (ρ : Fin n → F) (ms : Fin n → F × F) (Γ : F) : F :=
  (List.ofFn fun i => (ms i, ρ i)).foldl (fun Γ p => gpoly Γ p.1 p.2) Γ
end

/-- a total gate: for all values of the earlier wires its rows hold exactly on the computed output -/
structure Gate (F : Type) where
  out : List F → F
  rows : List F → F → Prop
  total : ∀ ws w, rows ws w ↔ w = out ws
/-- the computed wires of a straight-line program (last gate first) -/
def wiresOf {F : Type} (inp : List F) : List (Gate F) → List F
  | [] => inp
  | g :: gs => g.out (wiresOf inp gs) :: wiresOf inp gs
/-- the wire vector extends the inputs and satisfies the rows of all gates -/
def RowsHold {F : Type} (inp : List F) : List (Gate F) → List F → Prop
  | [], ws => ws = inp
  | _ :: _, [] => False
  | g :: gs, w :: ws => g.rows ws w ∧ RowsHold inp gs ws

/-- a triple (β, x, o) with o = (π, ρ, y) -/
abbrev Trip (F X P : Type) (n : ℕ) := Bool × X × P × (Fin n → F) × F

structure Circuit (F X P Dt CW D A' V' Z Sl Cl : Type) [Field F] [AddCommGroup A'] [AddCommGroup V']
    (n n'' : ℕ) where
  μ : (Fin n → Bool) → F
  E : D → (Fin n → F) → F
  child : Trip F X P n → CW                -- all wires of a child block, advice included
  rows : Trip F X P n → CW → Prop          -- all rows of the child block
  claim : CW → Cl → D × F                  -- the claims it outputs
  Φ : X → (Sl → Bool × X) → Dt → Prop      -- all rows of the application block
  idx : Fin n'' → Sl × Cl                  -- claim number ι
  h₀ : (Fin n → F) → A'
  h' : A' × V' → Z
  G : X → (Sl → Trip F X P n × CW) → (V' →+ A') → A' → Z → List (F × F) → F   -- G_i on i messages
  key : Law (V' →+ A')
  shift : Law A'

/-- the advice of the circuit -/
structure Advice (F X P Dt CW A' V' Sl : Type) [AddCommGroup A'] [AddCommGroup V'] (n : ℕ) where
  ch : Sl → Trip F X P n × CW
  w : Dt
  η : Fin n → F
  k : A'
  s : V'
  T : V' →+ A'
  ms : Fin n → F × F

namespace Circuit
variable {F X P Dt CW D A' V' Z Sl Cl : Type} [Field F] [AddCommGroup A'] [AddCommGroup V']
  {n n'' : ℕ} (c : Circuit F X P Dt CW D A' V' Z Sl Cl n n'')

def TrueClaim (p : D × F) : Prop := p.2 = ∑ z, c.E p.1 (bits z) * c.μ z
def Check (t : Trip F X P n) : Prop :=
  c.rows t (c.child t) ∧ ∀ a, c.TrueClaim (c.claim (c.child t) a)
def Valid (x : X) (inp : (Sl → Trip F X P n) × Dt) : Prop :=
  (∀ l, c.Check (inp.1 l)) ∧ c.Φ x (fun l => ((inp.1 l).1, (inp.1 l).2.1)) inp.2

def cl (ch : Sl → Trip F X P n × CW) (ι : Fin n'') : D × F := c.claim (ch (c.idx ι).1).2 (c.idx ι).2
def U (ch : Sl → Trip F X P n × CW) (γ : F) (ρ : Fin n → F) : F :=
  ∑ ι : Fin n'', γ ^ (ι : ℕ) * c.E (c.cl ch ι).1 ρ
def Γ₀ (ch : Sl → Trip F X P n × CW) (γ : F) : F := ∑ ι : Fin n'', γ ^ (ι : ℕ) * (c.cl ch ι).2

/-- the key and the shift of the advice are values that the prover can draw -/
def Drawable (a : Advice F X P Dt CW A' V' Sl n) : Prop := c.key.w a.T ≠ 0 ∧ c.shift.w a.k ≠ 0

/-- all rows of the first two kinds of block and all assertions of the last -/
def Holds (st : X × (Fin n → F) × F) (a : Advice F X P Dt CW A' V' Sl n) : Prop :=
  let G := c.G st.1 a.ch a.T a.k (c.h' (c.h₀ a.η + a.k + a.T a.s, a.s))
  (∀ l, c.rows (a.ch l).1 (a.ch l).2) ∧ c.Φ st.1 (fun l => ((a.ch l).1.1, (a.ch l).1.2.1)) a.w ∧
    accV G st.2.2 n (c.U a.ch (G [])) a.η st.2.1 a.ms [] (c.Γ₀ a.ch (G []))

/-- The structure condition on rows: the last block is total gates on its input wires; three kinds of wire carry
G_i, U(ρ), Γ_n, computed from the listed arguments only; E has degree at most 1 in each ρ_i -/
structure LastBlock where
  inp : X × (Fin n → F) × F → Advice F X P Dt CW A' V' Sl n → List F
  gs : List (Gate F)
  wG : Fin n → ℕ
  wU : ℕ
  wΓ : ℕ
  computes : ∀ st a, let ws := wiresOf (inp st a) gs
    let G := c.G st.1 a.ch a.T a.k (c.h' (c.h₀ a.η + a.k + a.T a.s, a.s))
    (∀ i, ws.getD (wG i) 0 = G (sofar a.ms i)) ∧ ws.getD wU 0 = c.U a.ch (G []) st.2.1 ∧
      ws.getD wΓ 0 = gamEnd st.2.1 a.ms (c.Γ₀ a.ch (G []))
  degree : ∀ d, MultiAffine (c.E d)

/-- R*: all rows of the circuit, on the advice and a wire vector of the last block -/
def Rstar (b : c.LastBlock) (st : X × (Fin n → F) × F)
    (W : Advice F X P Dt CW A' V' Sl n × List F) : Prop :=
  (∀ l, c.rows (W.1.ch l).1 (W.1.ch l).2) ∧
  c.Φ st.1 (fun l => ((W.1.ch l).1.1, (W.1.ch l).1.2.1)) W.1.w ∧ RowsHold (b.inp st W.1) b.gs W.2 ∧
  (∀ i, st.2.1 i = W.2.getD (b.wG i) 0 + W.1.η i) ∧ st.2.2 * W.2.getD b.wU 0 = W.2.getD b.wΓ 0

/-- Φ with the simulation trapdoor: it also accepts a second preimage of the public string ω, with slots and further data that meet the guard Ψ. Nobody generates that preimage. -/
def branch {S Z'' Dv : Type} (h'' : S → Z'') (Ψ : X → (Sl → Bool × X) → Dv → Prop) (ω : S) :
    Circuit F X P (Dt ⊕ Dv × S) CW D A' V' Z Sl Cl n n'' :=
  { c with Φ := fun x ch w => w.elim (c.Φ x ch) fun v => Ψ x ch v.1 ∧ v.2 ≠ ω ∧ h'' v.2 = h'' ω }

/-- a guard: no slot is in use -/
def Unused (_ : X) (ch : Sl → Bool × X) (_ : Unit) : Prop := ∀ l, (ch l).1 = false
/-- the prototype's guard: Φ accepts the slots and the data for some statement -/
def Overrides (_ : X) (ch : Sl → Bool × X) (w : Dt) : Prop := ∃ x', c.Φ x' ch w

/-- the honest accumulation: the point ρ and the advice -/
def acc (x : X) (inp : (Sl → Trip F X P n) × Dt) (η : Fin n → F) (k : A') (s : V') (T : V' →+ A') :
    (Fin n → F) × Advice F X P Dt CW A' V' Sl n :=
  let ch := fun l => (inp.1 l, c.child (inp.1 l))
  let G := c.G x ch T k (c.h' (c.h₀ η + k + T s, s))
  let o := accP G n (c.U ch (G [])) (mle c.μ) η []
  (o.1, ⟨ch, inp.2, η, k, s, T, o.2⟩)

variable [Finite F] [Finite V']
def accLaw (x : X) (inp : (Sl → Trip F X P n) × Dt) := do
  let T ← c.key
  let η ← unif (Fin n → F)
  let k ← c.shift
  let s ← unif V'
  pure (c.acc x inp η k s T)

/-- universal key; uniform shift, or any shift law (such as none) if h₀ η is uniform, as for h₀ = id -/
def PadDraws [Finite A'] : Prop :=
  Universal c.key ∧ (c.shift = unif A' ∨ (unif (Fin n → F)).map c.h₀ = unif A')

variable {W Ω Msg C J A V Z' : Type} [AddCommGroup A] [AddCommGroup V] [Fintype J]
/-- Check(1, x, ·) inside Out -/
def checked (K : Compiler (X × (Fin n → F) × F) Msg C J A V Z' P) :
    Compiler (X × (Fin n → F) × F) Msg C J A V Z' P :=
  { K with Out := fun st rc => (K.Out st rc).filter fun π => c.Check (true, st.1, π, st.2) }

/-- Derive on a valid input; wires computes the full wire vector W -/
def derive (I : IOP (X × (Fin n → F) × F) W Ω Msg C J A)
    (K : Compiler (X × (Fin n → F) × F) Msg C J A V Z' P)
    (wires : X × (Fin n → F) × F → Advice F X P Dt CW A' V' Sl n → W)
    (x : X) (inp : (Sl → Trip F X P n) × Dt) : Law (Option P × (Fin n → F) × F) := do
  let o ← c.accLaw x inp
  let st := (x, o.1, mle c.μ o.1)
  let π ← prove I (c.checked K) st (wires st o.2)
  pure (π, o.1, mle c.μ o.1)

/-- one attempt of Derive with its own pad and salts from the law σ; only the result is shown -/
def deriveS (I : IOP (X × (Fin n → F) × F) W Ω Msg C J A)
    (K : Compiler (X × (Fin n → F) × F) Msg C J A V Z' P)
    (wires : X × (Fin n → F) × F → Advice F X P Dt CW A' V' Sl n → W) (σ : Law (J → V))
    (x : X) (inp : (Sl → Trip F X P n) × Dt) : Law (Option (P × (Fin n → F) × F)) := do
  let o ← c.accLaw x inp
  let st := (x, o.1, mle c.μ o.1)
  let T ← K.key
  let rc ← attemptS I K σ T st (wires st o.2)
  pure (((c.checked K).result st rc).map fun π => (π, st.2))
end Circuit
end Reproofs
