import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Rat.Floor
import Standards.Basic

/-!
RFC 9380 as relations. A mapping is the set of pairs of an input and a point that meet its equations, which have
no divisions where the text treats a zero denominator apart, and no choice of a square root.
-/
namespace Standards.Rfc9380Second.Spec
open Polynomial Finset WeierstrassCurve

variable {p m : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (ZMod p) F] (β : Module.Basis (Fin m) (ZMod p) F)

/-! ## 4 Utility functions -/

/-- 4.1: `sgn0(x) == 1`. -/
def Negative (x : F) : Prop := ∃ i, Odd (β.repr x i).val ∧ ∀ j < i, β.repr x j = 0

/-- 6.4: `y` is negative if and only if `s` holds, unless it is zero. -/
def HasSign (s : Prop) (y : F) : Prop := y ≠ 0 → (Negative β y ↔ s)

/-- 4, I: what is asked of `sqrt`. -/
def IsSqrt (sqrt : F → F) : Prop := ∀ x, IsSquare x → sqrt x ^ 2 = x

/-! ## 5 Hashing to a finite field -/

/-- 5. -/
def L (p k : ℕ) : ℕ := ⌈((Nat.clog 2 p + k : ℕ) / 8 : ℚ)⌉₊

/-- 5.2: entry `j` of `u_i` has the digits `t` in base 256, and the bytes are in the order of `(i, j, t)`. -/
noncomputable def elements {count L : ℕ} (bytes : Vector Byte (count * m * L)) (i : Fin count) : F :=
  ∑ j, (∑ t, ((bytes[finProdFinEquiv (finProdFinEquiv (i, j), t)].toNat : ZMod p) * 256 ^ t.rev.val)) • β j

def Hashes (H : Hash) (x y : Bytes) : Prop := ∃ h, (H x h).toList = y

/-- 5.3.1, 5.3.2: `s` is `I2OSP(n, len)`. -/
def Numeral (n len : ℕ) (s : Bytes) : Prop := s.length = len ∧ Nat.ofDigits 256 (s.reverse.map (·.toNat)) = n

/-- 5.3.1: byte `t` of the output is byte `t mod b` of block `1 + ⌊t / b⌋`. -/
def Xmd (H : Hash) (msg DST out : Bytes) : Prop :=
  out.length ≤ 255 * H.L ∧ ∃ (d l : Bytes) (i b : ℕ → Bytes),
    Numeral DST.length 1 d ∧ Numeral out.length 2 l ∧ (∀ j ≤ 255, Numeral j 1 (i j)) ∧
    Hashes H (List.replicate H.B 0 ++ msg ++ l ++ i 0 ++ DST ++ d) (b 0) ∧
    Hashes H (b 0 ++ i 1 ++ DST ++ d) (b 1) ∧
    (∀ j ∈ Icc 2 255, Hashes H (List.zipWith (· ^^^ ·) (b 0) (b (j - 1)) ++ i j ++ DST ++ d) (b j)) ∧
    ∀ t < out.length, out[t]? = (b (1 + t / H.L))[t % H.L]?

/-- 5.3.2. -/
def Xof (H : Bytes → (d : ℕ) → Vector Byte d) (msg DST out : Bytes) : Prop :=
  ∃ d l, Numeral DST.length 1 d ∧ Numeral out.length 2 l ∧ out = H (msg ++ l ++ DST ++ d) out.length

/-! ## 6 Deterministic mappings -/

/-- 6.6. -/
def short (A B : F) : Affine F := ⟨0, 0, 0, A, B⟩

noncomputable def g (A B : F) : F[X] := X ^ 3 + C A * X + C B

/-- 6.4: `x` is the first of the candidates that meets the condition. -/
def First {α : Type} (P : α → Prop) (candidate : ℕ → α) (x : α) : Prop :=
  ∃ n, candidate n = x ∧ P x ∧ ∀ k < n, ¬P (candidate k)

/-- The curve has a point above `x`. -/
def Abscissa (W : Affine F) (x : F) : Prop := ∃ y, W.Equation x y

/-- 6.6.1. -/
structure SvdwZ (A B Z : F) : Prop where
  nonzero : Z ≠ 0
  one : (g A B).eval Z ≠ 0
  two_three : ∃ r ≠ 0, 4 * (g A B).eval Z * r ^ 2 = -(g A B).derivative.eval Z - 3 * A
  four : Abscissa (short A B) Z ∨ Abscissa (short A B) (-Z / 2)

def Svdw (A B Z u x y : F) : Prop :=
  let G := (g A B).eval Z
  let t := u ^ 2 * G
  ∃ c x₁ x₂ x₃, c ^ 2 = -G * (3 * Z ^ 2 + 4 * A) ∧ ¬Negative β c ∧ x₁ + x₂ + Z = 0 ∧
    (t ^ 2 = 1 → x₁ = x₂ ∧ x₃ = Z) ∧
    (t ^ 2 ≠ 1 → (x₂ - x₁) * (1 + t) = 2 * u * c ∧ (x₃ - Z) * (c * (1 - t)) ^ 2 = (2 * G * (1 + t)) ^ 2) ∧
    First (Abscissa (short A B)) (fun | 0 => x₁ | 1 => x₂ | _ => x₃) x ∧
    (short A B).Equation x y ∧ HasSign β (Negative β u) y

/-- 6.6.2. -/
structure SswuZ (A B Z : F) : Prop where
  one : ¬IsSquare Z
  two : Z ≠ -1
  three : Irreducible (g A B - C Z)
  four : Abscissa (short A B) (B / (Z * A))

def Sswu (A B Z u x y : F) : Prop :=
  let t := Z * u ^ 2
  ∃ x₁, (t ^ 2 + t = 0 → Z * A * x₁ = B) ∧ (t ^ 2 + t ≠ 0 → A * x₁ * (t ^ 2 + t) + B * (t ^ 2 + t + 1) = 0) ∧
    First (Abscissa (short A B)) (fun | 0 => x₁ | _ => t * x₁) x ∧
    (short A B).Equation x y ∧ HasSign β (Negative β u) y

/-- 6.6.3, E: the polynomial with these coefficients. -/
noncomputable def polynomial (k : List F) : F[X] := ∑ i : Fin k.length, monomial i k[i]

/-- 6.6.3: `iso_map`, for `x = a / b` and `y = y' * c / d`. -/
inductive IsoMap {W' W : Affine F} (a b c d : F[X]) : W'.Point → W.Point → Prop
  | identity : IsoMap a b c d 0 0
  | exception {x y h} : (b * d).IsRoot x → IsoMap a b c d (.some x y h) 0
  | finite {x y h x' y' h'} : ¬(b * d).IsRoot x → x' * b.eval x = a.eval x → y' * d.eval x = y * c.eval x →
      IsoMap a b c d (.some x y h) (.some x' y' h')

/-- 6.7. -/
def OnMontgomery (J K s t : F) : Prop := K * t ^ 2 = s ^ 3 + J * s ^ 2 + s

/-- 6.7.1. -/
structure Elligator2Curve (J K Z : F) : Prop where
  J_ne : J ≠ 0
  K_ne : K ≠ 0
  disc : ¬IsSquare ((J ^ 2 - 4) / K ^ 2)
  Z : ¬IsSquare Z

def Elligator2 (J K Z u s t : F) : Prop :=
  ∃ s₁, (Z * u ^ 2 = -1 → s₁ = -J) ∧ (Z * u ^ 2 ≠ -1 → s₁ * (1 + Z * u ^ 2) = -J) ∧
    First (fun s => ∃ t, OnMontgomery J K s t) (fun | 0 => s₁ | _ => -s₁ - J) s ∧
    OnMontgomery J K s t ∧ HasSign β (∃ t, OnMontgomery J K s₁ t) (t / K)

/-- 6.8.1, D.1, G.2.2, G.2.4: `(v, w) = (a / b, c / d)`, or the identity if that is not defined. -/
def RationalMap (a b c d v w : F) : Prop := (b * d = 0 → v = 0 ∧ w = 1) ∧ (b * d ≠ 0 → v * b = a ∧ w * d = c)

/-! ## 3, 7 Encodings -/

/-- 3, 7: `P = h_eff * (Q_0 + … )`, where `Q_i` is the image of `u_i`. -/
def Encodes {G : Type} [AddCommGroup G] (Maps : F → G → Prop) (hEff : ℕ) {n : ℕ} (u : Fin n → F) (P : G) : Prop :=
  ∃ Q : Fin n → G, (∀ i, Maps (u i) (Q i)) ∧ P = hEff • ∑ i, Q i

/-! ## F, G, H -/

/-- F.2.1. -/
def SqrtRatio (Z u v : F) (b : Bool) (y : F) : Prop :=
  (b ↔ IsSquare (u / v)) ∧ v * y ^ 2 = if b then u else Z * u

/-- G.3: the Frobenius map, carried over to the twist by `ξ = 1 + I`. -/
def Psi (p : ℕ) (ξ x y x' y' : F) : Prop := x' * ξ ^ ((p - 1) / 3) = x ^ p ∧ y' * ξ ^ ((p - 1) / 2) = y ^ p

/-- G.3. -/
def ClearsG2 {G : Type} [AddCommGroup G] (ψ : G → G) (P Q : G) : Prop :=
  let c : ℤ := -0xd201000000010000
  Q = (c ^ 2 - c - 1) • P + (c - 1) • ψ P + ψ (ψ (2 • P))

/-- H. -/
def Recommended (Criteria : F → Prop) (start Z : F) : Prop :=
  First Criteria (fun n => (-1) ^ n * (start + (n / 2 : ℕ))) Z

end Standards.Rfc9380Second.Spec
