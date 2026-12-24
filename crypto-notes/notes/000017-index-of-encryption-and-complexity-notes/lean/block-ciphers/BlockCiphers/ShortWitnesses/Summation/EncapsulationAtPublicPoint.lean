import BlockCiphers.ShortWitnesses.Summation.ConditionalEncapsulation
import BlockCiphers.ShortWitnesses.Summation.MixturesOfPlantedMatrices
import BlockCiphers.ShortWitnesses.Summation.SplittingPolynomialClaims

/-! Defines encapsulation conditioned on a claim about the value a known polynomial takes at a public point (`Pub`),
and its security. The construction `Pub.zero` treats constant polynomials. In the next level (`Pub.succ`), each call
takes one of two summands at random, and these choices determine a key whose pad masks the calls. -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

open Finset

variable {lam s h d : ℕ} {δ δ' : ℝ} {K : BinField h} {σ : Type} [Finite σ] {A : Str}

/-- Without knowing the point y, the maker samples vectors b in W and additional coins. The evaluation
points of the polynomial are determined by y together with the vectors w, which are affine in y. -/
structure Pub (lam : ℕ) (K : BinField h) (σ : Type) [Finite σ] (A : Str) : Type 1 extends Kem lam K.str A where
  W : Str
  Ω : Type
  [finiteΩ : Finite Ω] [nonemptyΩ : Nonempty Ω]
  make : Ω → W → ((σ → K) → K) → F2 → X.Mat lam → T × A
  (wOf bOf : Ω → (σ → K) → W → W)
  pts : (σ → K) × W → Q → σ → K
  one : ∀ a, X.one a
  bOf_wOf : ∀ ω y b, bOf ω y (wOf ω y b) = b
  wOf_affine : ∀ ω b, IsAffine fun y => wOf ω y b
  pts_affine : IsAffine pts

attribute [instance] Pub.finiteΩ Pub.nonemptyΩ

namespace Pub

/-- Security, given the vectors w, for polynomials of degree below d. -/
def Secure (P : Pub lam K σ A) (φ : K →+ F2) (d s : ℕ) (δ : ℝ) : Prop :=
  ∀ Φ, DegLT Φ d → ∀ y w, ∃ S : P.Sim fun _ q => Φ (P.pts (y, w) q), ∀ e Y,
    S.Approx s δ (e = φ (Φ y)) Y fun ω => P.make ω (P.bOf ω y w) Φ e Y

theorem Secure.mono {P : Pub lam K σ A} {φ : K →+ F2} (h : P.Secure φ d s δ) (hδ : δ ≤ δ') : P.Secure φ d s δ' :=
  fun Φ hΦ y w => (h Φ hΦ y w).imp fun _ hS e Y => (hS e Y).mono hδ

/-- Every length is bounded by S, and t is the cost of one bit of a pad. -/
abbrev Small (P : Pub lam K σ A) (S t : ℕ) : Prop := P.toKem.Small S S (S * (len A + 1) * t)

/-- The case of constant polynomials: the mask is zero for a true claim and uniform for a false one. -/
noncomputable def zero (lam : ℕ) (φ : K →+ F2) (σ : Type) [Finite σ] (A : Str) : Pub lam K σ A where
  T := .of (Empty → F2)
  X := .oneSided Empty
  Q := Empty
  Ξ := Unit
  op _ := 0
  W := .of (Empty → F2)
  Ω := A
  make ω _ Φ e _ := (0, if e = φ (Φ 0) then 0 else ω)
  wOf _ _ b := b
  bOf _ _ w := w
  pts _ := Empty.elim
  one _ := trivial
  bOf_wOf _ _ _ := rfl
  wOf_affine _ _ := .const _
  pts_affine := .const _

/-- The index set of the calls. Summing the sides chosen in the calls (j, j') gives bit j of the key. -/
abbrev Call (lam : ℕ) : Type := Fin lam × Fin lam

/-- The key that the sides determine. -/
def key (s : Call lam → F2) : Key lam := fun j => ∑ j', s (j, j')

variable (P : Pub lam K σ (.of (Key lam))) (φ : K →+ F2) (κ : F2 → K → K)
  (pad : Key lam → (Call lam → P.T × Key lam) × A)

/-- The bits r together with the masked strings of the calls, and the mask. -/
def wrap (r s : Call lam → F2) (c : Call lam → P.T × Key lam) : ((Call lam → F2) × (Call lam → P.T × Key lam)) × A :=
  ((r, c + (pad (key s)).1), (pad (key s)).2)

/-- The sides, computed from the bits r, the assignment and the values. -/
def sides (p : (Call lam → F2) × (Call lam × Option P.X.X → F2) × (Call lam × K × Option (F2 × P.Q) → K)) :
    Call lam → F2 := fun t => p.1 t + φ (∑ θ, κ 0 θ * p.2.2 (t, θ, none)) + p.2.1 (t, none) + 1

/-- The entries that a single call opens, computed from its side, unmasked string, assignment and values. -/
def openCall (p : F2 × (P.T × Key lam) × (Option P.X.X → F2) × (K × Option (F2 × P.Q) → K)) : Option P.X.X → Key lam :=
  let m := P.op (p.2.1.1, fun a => p.2.2.1 (some a), fun q => ∑ θ, κ p.1 θ * p.2.2.2 (θ, some (p.1, q)))
  if p.2.2.1 none = 1 then fun o => o.elim (p.2.1.2 + m.1) m.2 else 0

/-- The construction with one additional level. -/
noncomputable def succ : Pub lam K σ A where
  T := .of ((Call lam → F2) × (Call lam → P.T × Key lam))
  X := .oneSided (Call lam × Option P.X.X)
  Q := Call lam × K × Option (F2 × P.Q)
  Ξ := (Call lam → F2) × (Call lam → F2) × (Call lam → P.Ξ × P.T × Key lam)
  op p :=
    let s := P.sides φ κ (p.1.1, p.2)
    let m := pad (key s)
    (m.2, fun a => P.openCall κ (s a.1, (p.1.2 + m.1) a.1, fun o => p.2.1 (a.1, o), fun q => p.2.2 (a.1, q)) a.2)
  W := .of ((Call lam → σ → K) × (Call lam → P.W))
  Ω := (Call lam → F2) × (Call lam → F2) × (Call lam → P.Ω)
  make ω b Φ e Y := P.wrap pad ω.1 ω.2.1 fun t =>
    P.make (ω.2.2 t) (b.2 t) (half κ (ω.2.1 t) Φ (b.1 t)) (ω.1 t + ω.2.1 t * (e + 1)) (fun a => Y (t, some a)) +
      (0, Y (t, none) 1)
  wOf ω y b := (fun t => base (ω.2.1 t) (b.1 t) y, fun t => P.wOf (ω.2.2 t) (y + b.1 t) (b.2 t))
  bOf ω y w := (fun t => base (ω.2.1 t) (w.1 t) y, fun t => P.bOf (ω.2.2 t) (y + base (ω.2.1 t) (w.1 t) y) (w.2 t))
  pts p q := q.2.2.elim (mix 0 q.2.1 (p.2.1 q.1) (p.1 + p.2.1 q.1)) fun c =>
    mix c.1 q.2.1 (base c.1 (p.2.1 q.1) p.1) (P.pts (p.1 + base c.1 (p.2.1 q.1) p.1, p.2.2 q.1) c.2)
  one _ := trivial
  bOf_wOf ω y b := by simp only [base_base, P.bOf_wOf]
  wOf_affine ω b := .prodMk (by fun_prop) <| .pi fun t => (P.wOf_affine _ _).comp (by fun_prop)
  pts_affine := .pi fun ⟨t, θ, o⟩ => by
    cases o with
    | none => simp only [Option.elim]; fun_prop
    | some c => exact isAffine_mix _ _ (by fun_prop) ((IsAffine.apply c.2).comp (P.pts_affine.comp (by fun_prop)))

end Pub

end Pke.Kdm
