import Vrf.Vole.Proof.Quantum.Gaps
import Vrf.Vole.Statement.QuantumDerived
/-! # Desks that draw the salt of a request -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function Nizk Fintype
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X}
def saltOv (s : R.St) (r : X.Sent) (σ : X.Salt) : Ov X R
  | .salt s' r' => if s = s' ∧ r' = r then some σ else none
  | _ => none
def coinsAt (s : R.St) (σ : X.Salt) (w : Bits S.Wit) : Pt R X := .coins (if X.binds then some s else none) σ (S.cut w)
def coinsOv (s : R.St) (σ : X.Salt) (w : Bits S.Wit) (k : X.Tops × (S.Mask → Bits S.Spare)) : Ov X R
  | .coins s' σ' δ => if Pt.coins s' σ' δ = coinsAt s σ w then some k else none
  | _ => none
namespace Kit
variable (κ : Kit R X ζ)
def anewing (wit : Wit0 R) (r : X.Sent) (f : Tab X R → R.St → X.Salt → Note R X → PMF κ.Out') (g : Tab X R) (s : R.St) : PMF κ.Out' :=
  (wit s).elim (.pure ⟨none, none, fun _ => none, False⟩) fun y => (unif X.Salt).bind fun σ =>
    (f g s σ (r, y)).map fun o => { o with writes := (saltOv s r σ).or o.writes }
/-- The real prover with derived coins, and the simulator. -/
def realAt (g : Tab X R) (s : R.St) (σ : X.Salt) (r : Note R X) : PMF κ.Out' :=
  .pure (κ.given g s σ r (Prod.map κ.e id (g (.coins (if X.binds then some s else none) σ (S.cut r.2.1)))))
def simAt (g : Tab X R) (s : R.St) (σ : X.Salt) (r : Note R X) : PMF κ.Out' := (κ.keepLaw g (s, r.2.2) r.1 σ).map (outOf σ r.2.1)
/-- The simulator guesses at trees and coins under the salt of a proof alone, and answers all hidden entries there. -/
structure Whole : Prop where
  own : ∀ m z δ, κ.A.guess m z = some δ → z.isTree m.σ ∨ ∃ s δ', z = .coins s m.σ δ'
  told : ∀ m w, ∀ y ∈ (κ.H.shown m.c).support, ∀ u, m.o = κ.H.opens (w ∘ .inl) m.c y → told κ.A m w =
    (κ.H.hid m.σ m.c y u (m.unseen w).1).or
      (coinsOv m.x.1 m.σ w (κ.e.symm (κ.H.shift (w ∘ .inl) m.c (κ.H.base m.c y u)), (m.unseen w).2.1))
end Kit
/-- The correlated trees with derived coins. -/
def DerivedPaths : Prop := ∀ (F : LeanForm) [Fintype (Pt (S := F.S) F.R F.X)] (ζ : Ending F.X) (fine : ζ.Ok (S := F.S) F.R) (r),
  F.G.Exact → F.co = .derived r → ∃ (H : Paths F.trees) (path : _) (e : F.fakerAt ζ = ζ.fakerOn (S := F.S) id rfl H.short H.opening path),
    H.Ok (1 / 2 ^ card F.Head) ∧
    (digestKitAt (S := F.S) (X := F.X) (T := F.trees) fine (.refl _) F.sa F.co H path (e ▸ F.tells _ (F.fakerAt ζ))).Whole
/-- With a new salt for each request, the real prover and the simulator are close. -/
def AnewStep : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) [Fintype (Pt R X)] (ζ : Ending X) (fine : ζ.Ok R)
  (T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt) (t : X.Tops ≃ T.Tops) sa co (H : Paths T) path A (ε M : ℝ) (r : X.Sent)
  (G : Type) (RG : G → Type) (side : Table RG) (wit : Kit.Wit0 R) p (j q d h n : ℕ), let κ := digestKitAt fine t sa co H path A
  H.Ok ε → S.Exact → R.Graded (S.dm + 1) → κ.Whole → Kit.Valid wit → 0 < M → M ≤ card X.Salt → M ≤ card X.D → Vole.Plays j q d h n p →
  let J : ℝ := 4 * R.more + 14
  Quantum.Textbook.Close (won (play side True (pi Pt.law) (κ.anewing wit r κ.realAt) p)) (won (play side True (pi Pt.law) (κ.anewing wit r κ.simAt) p))
    (2 * J * √(j * q * d * n / M)) (J * (h * n / M + n ^ 2 / 2 / M) + n * κ.F.stuck)
end Vrf.Vole
