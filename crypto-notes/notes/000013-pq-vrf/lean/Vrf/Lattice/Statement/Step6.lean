import Vrf.Lattice.Statement.Claims
import Vrf.Qrom.Statement.Rerand
/-! # Step 6 of Theorem 4, as a case of `Vrf.Qrom.Rerand` -/
noncomputable section
namespace Vrf.Lattice.Claims
open Classical Common Leftover Subgaussian Qrom
namespace Step6
variable (S : Step6) [NeZero S.P.q]
instance : NeZero S.Q' := ⟨mul_ne_zero (by positivity) (NeZero.ne _)⟩
instance : NeZero S.g := ⟨by unfold g; positivity⟩
abbrev Wide := Leftover.Vec S.P.n6 256 (ZMod S.Q')
abbrev Low := Fin S.P.m → ZMod S.Q'
/-- Scalar i is coefficient i. -/
def pos (P : Params) (i : Fin P.m) : Fin 256 := Fin.ofNat 256 i
/-- A ternary key and ternary noise on the m scalars of M samples, all independent. -/
def secret : PMF (Vec S.P.n6 × (Fin S.M → S.Low)) :=
  (Subgaussian.pi fun _ => Subgaussian.pi fun _ : Fin 256 => Leftover.ternary).bind fun k =>
    (Subgaussian.pi fun _ => Subgaussian.pi fun _ => Leftover.ternary).map fun e => (k, fun j i => (e j i : ℤ))
/-- The setting. `key` reads the problem's secret as integers, and a request shows any function `G` of the claim and the digits. -/
def setting {K I X Z : Type} (χ : PMF (K × I × (Fin S.M → S.Low))) (μ : PMF I) (dot : K → S.Wide →+ S.Low) (key : K → Vec S.P.n6)
    (G : X → Leftover.Vec S.P.n6 256 (ZMod S.P.Q) → Option Bytes → Bytes → Z) : Rerand.Setting := {
  K, I, X, Z, χ, μ, dot, B := S.Wide, V := S.Low, C := Coin S.P.n6 256 S.P.m S.g, Y := Leftover.Vec S.P.n6 256 (ZMod S.P.Q),
  W := Value S.P, m := S.M
  hash := Leftover.hash S.P.q S.P.Q, guess c p := guess S.P.q S.P.Q c p.2, value k := scalars (pos S.P) (key k)
  g x y w := G x y (claimOf S.P (lift S.P w)) (digits S.P (lift S.P w))
  fragile _ _ := Fragile S.P S.B, near := Near S.B }
end Step6
/-- **The premises hold** at each set of `Numbers`. -/
def Meets : Prop := ∀ (S : Step6) [NeZero S.P.q] (lucky twice : ℕ), S.Holds lucky twice →
  ∀ (K I X Z : Type) (χ : PMF (K × I × (Fin S.M → S.Low))) μ dot (key : K → Vec S.P.n6) (G : X → _ → _ → _ → Z),
  χ.map (fun s => (key s.1, s.2.2)) = S.secret → (∀ s ∈ χ.support, ∀ b, dot s.1 b = scalars (Step6.pos S.P) (key s.1) b) →
  let T := S.setting χ μ dot key G
  T.Sound false (1 / 2 ^ lucky) ∧ T.Rare (√(1 / 2 ^ twice)) ∧ T.leftover ≤ 1 / 2 ^ (4 * S.P.T + 1)
/-- The setting's value is Dot. -/
def ValueIsDot : Prop := ∀ (P : Params), Fits P → ∀ (b k : Vec P.n6),
  lift P (scalars (Step6.pos P) k fun l => Digest.Poly.map (Int.castRingHom _) (b l)) = dot P b k
end Vrf.Lattice.Claims
