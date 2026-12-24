import MaskedHiding.QuantumAdversaryDefs
/-! Resampling, quantum. -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {B Pt Val Rq Rc Out : Type} [Fintype B] [Finite Pt] [Finite Val] [Nonempty Val]

/-- Request q names the law L q and gets a sample r.  In world 1 (b = true) the table is then drawn
afresh at the point pt q r, if there is one. -/
def resamp (L : Rq → Law Rc) (pt : Rq → Rc → Option Pt) (b : Bool) (h : Pt → Val) (q : Rq) :
    Law (Rc × (Pt → Val)) :=
  (L q).bind fun r => (unif Val).map fun y =>
    (r, if b then (pt q r).elim h fun x => Function.update h x y else h)

/-- mean of f (output, last table) in world b, from a uniform table and the state ψ -/
def world (L : Rq → Law Rc) (pt : Rq → Rc → Option Pt) (f : Out → (Pt → Val) → ℝ)
    (A : QAdv B Pt Val Rq Rc Out) (ψ : Vec B) (b : Bool) : ℝ :=
  (unif (Pt → Val)).E fun h => A.val id (fun s _ => s) (resamp L pt b) f h ψ

/-- with c queries and calls made so far: on every branch at most N samples, each after at most T
queries and calls -/
def QAdv.Samp (T : ℕ) : QAdv B Pt Val Rq Rc Out → ℕ → ℕ → Prop
  | .done _, _, _ => True
  | .call _ k, c, N => ∀ y, Samp T (k y) (c + 1) N
  | .req _ k, c, N => 0 < N ∧ c ≤ T ∧ ∀ r, Samp T (k r) c (N - 1)
  | .query Q k, c, N => Samp T k (c + Q.s) N
  | .meas _ _ _ k, c, N => ∀ i, Samp T (k i) c N

/-- finer budget: on every branch the sum over samples of (queries so far) * (mass m q) is at most ε -/
def QAdv.Cost (m : Rq → ℝ) : QAdv B Pt Val Rq Rc Out → ℕ → ℝ → Prop
  | .done _, _, ε => 0 ≤ ε
  | .call _ k, c, ε => ∀ y, Cost m (k y) (c + 1) ε
  | .req q k, c, ε => ∀ r, Cost m (k r) c (ε - c * m q)
  | .query Q k, c, ε => Cost m k (c + Q.s) ε
  | .meas _ _ _ k, c, ε => ∀ i, Cost m (k i) c ε
end MaskedHiding
