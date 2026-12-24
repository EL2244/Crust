import BlockCiphers.ShortWitnesses.Summation.ConditionalEncapsulation
import BlockCiphers.ShortWitnesses.Summation.MixturesOfPlantedMatrices
import BlockCiphers.ShortWitnesses.Summation.SplittingPolynomialClaims

/-! Defines encapsulation conditioned on a claim about the value a polynomial takes at a partly hidden point
(`Hid`), and its security. The next level (`Hid.succ`) is built from r instances, each of which splits the claim and
calls the previous level on both summands. -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

open Finset

/-- A linear combination of values of a polynomial whose variables form two groups; in each term a given
map is applied to the second argument. -/
structure Comb (K ρ J : Type) : Type where
  coef : J → K
  arg : J → (ρ → K) → ρ → K

namespace Comb

variable {K σ ρ J : Type} [Field K] [Fintype K] [Fintype J] (F : Comb K ρ J)

/-- The combination evaluated at y and u. -/
def eval (P : (σ ⊕ ρ → K) → K) (y : σ → K) (u : ρ → K) : K := ∑ j, F.coef j * P (Sum.elim y (F.arg j u))

/-- The combination that corresponds to one summand. -/
def half (κ : F2 → K → K) (s : F2) (b : ρ → K) : Comb K ρ (J × K) :=
  ⟨fun p => κ s p.2 * F.coef p.1, fun p u => F.arg p.1 (mix s p.2 b u)⟩

theorem eval_half (κ : F2 → K → K) (s : F2) (b : ρ → K) (P : (σ ⊕ ρ → K) → K) (y : σ → K) :
    (F.half κ s b).eval P y = Kdm.half κ s (F.eval P y) b := by
  funext u
  simp only [eval, half, Kdm.half, Fintype.sum_prod_type_right, mul_sum, mul_assoc]

end Comb

variable {lam r s h d D : ℕ} {δ δ' : ℝ} {K : BinField h} {σ ρ J : Type} [Finite σ] [Finite ρ] [Fintype J] {A : Str}

/-- The combination and u are known to the maker, whose output is affine in y. For every value q and every
term j, two-sided coordinates hold the bits of a point. -/
structure Hid (lam : ℕ) (K : BinField h) (σ ρ J : Type) [Finite σ] [Finite ρ] (A : Str) : Type 1
    extends Kem lam K.str A where
  Ω : Type
  [finiteΩ : Finite Ω] [nonemptyΩ : Nonempty Ω]
  src : Q → J → Idx (σ ⊕ ρ → K) → X.X
  make : Ω → ((σ ⊕ ρ → K) → K) → Comb K ρ J → (ρ → K) → F2 → X.Mat lam → (σ → K) → T × A
  two : ∀ q j b, ¬X.one (src q j b)
  affine : ∀ ω P F u e Y, IsAffine (make ω P F u e Y)

attribute [instance] Hid.finiteΩ Hid.nonemptyΩ

namespace Hid

/-- The point that an assignment determines. -/
noncomputable def point (H : Hid lam K σ ρ J A) (x : H.X.X → F2) (q : H.Q) (j : J) : σ ⊕ ρ → K :=
  ofBits _ (H.src q j) x

/-- Security when the degree is below D in y and below d in u. -/
def Secure (H : Hid lam K σ ρ J A) (φ : K →+ F2) (D d s : ℕ) (δ : ℝ) : Prop :=
  ∀ P : (σ ⊕ ρ → K) → K, (∀ v, DegLT (fun y => P (Sum.elim y v)) D) → ∀ (F : Comb K ρ J) y, DegLT (F.eval P y) d →
    ∃ S : H.Sim fun x q => ∑ j, F.coef j * P (H.point x q j), ∀ u e Y,
      S.Approx s δ (e = φ (F.eval P y u)) Y fun ω => H.make ω P F u e Y y

theorem Secure.mono {H : Hid lam K σ ρ J A} {φ : K →+ F2} (h : H.Secure φ D d s δ) (hδ : δ ≤ δ') :
    H.Secure φ D d s δ' :=
  fun P hP F y hF => (h P hP F y hF).imp fun _ hS u e Y => (hS u e Y).mono hδ

/-- The entries that belong to a side and a key. -/
abbrev Word (lam : ℕ) : Str := .of (Option (Fin lam) → Key lam)

variable (lam σ ρ) in
/-- Existence of lowest levels with sides k for combinations with up to j terms, where one bit of a pad
costs t. -/
def Leaves (k : Sides) (φ : K →+ F2) (s : ℕ) (ε : ℝ) (j S g t : ℕ) : Prop :=
  ∀ (J : Type) [Fintype J], Fintype.card J ≤ j →
    ∃ H : Hid lam K σ ρ J (Word lam), H.Small S g (S * t) ∧ H.X.HasSides k ∧ H.Secure φ (2 ^ h) 1 s (g * ε)

variable (H : Hid lam K σ ρ (J × K) (Word lam)) (κ : F2 → K → K)
  (pad : Key lam → (Fin r × F2 → H.T × Word lam) × A)

/-- The pads added up, where each key leaves the strings of its own instance unmasked. -/
def pads (k : Fin r → Key lam) : (Fin r × F2 → H.T × Word lam) × A :=
  ∑ t, (fun p => if p.1 = t then 0 else (pad (k t)).1 p, (pad (k t)).2)

/-- The entries that a single instance opens, computed from its two unmasked strings, its assignment and
its values. -/
def openCall (p : (F2 → H.T × Word lam) × (Option (Fin lam) ⊕ H.X.X → F2) × (K × H.Q → K)) :
    Option (Fin lam) ⊕ H.X.X → Key lam :=
  let s := p.2.1 (.inl none)
  let m := H.op ((p.1 s).1, fun a => p.2.1 (.inr a), fun q => ∑ θ, κ s θ * p.2.2 (θ, q))
  Sum.elim ((p.1 s).2 + m.1) m.2

/-- The next level, built from r instances. -/
noncomputable def succ : Hid lam K σ ρ J A where
  T := .of (Fin r × F2 → H.T × Word lam)
  X := ⟨Fin r × (Option (Fin lam) ⊕ H.X.X), fun p => ((Coord.two _).sum H.X).one p.2⟩
  Q := Fin r × K × H.Q
  Ξ := (Fin r → (ρ → K) × F2) × (Fin r → Key lam) × (Fin r × F2 → H.Ξ × H.T × Word lam)
  op p :=
    let m := H.pads pad fun t j => p.2.1 (t, .inl (some j))
    (m.2, fun a => H.openCall κ (fun s => (p.1 + m.1) (a.1, s), fun o => p.2.1 (a.1, o), fun q => p.2.2 (a.1, q)) a.2)
  Ω := (Fin r → (ρ → K) × F2) × (Fin r → Key lam) × (Fin r × F2 → H.Ω)
  src q j b := (q.1, .inr (H.src q.2.2 (j, q.2.1) b))
  make ω P F u e Y y := (fun p =>
    let b := base p.2 (ω.1 p.1).1 u
    H.make (ω.2.2 p) P (F.half κ p.2 b) (u + b) ((ω.1 p.1).2 + p.2 * (e + 1)) (fun a => Y (p.1, .inr a)) y +
      (0, fun o => Y (p.1, .inl o) (o.elim p.2 (ω.2.1 p.1))), 0) + H.pads pad ω.2.1
  two _ _ _ := H.two _ _ _
  affine _ _ _ _ _ _ := .add (.prodMk (.pi fun _ => .add (H.affine _ _ _ _ _ _) (.const _)) (.const _)) (.const _)

theorem hasSides_succ {k : Sides} (h : H.X.HasSides k) : (H.succ κ pad).X.HasSides k :=
  fun p => Coord.hasSides_two.sum h p.2

end Hid

end Pke.Kdm
