import NodeHiding.OperationsBranch
import NodeHiding.NodeToyFamily
/-! The attempt with the prover's own stops; Sim′; a toy family with the branch. -/
open Finset Classical
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
variable {K F Id Rt Pf Dt Z Td Tau : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F) {e : ℕ}

/-- The prover with its stops: κ, digests, the number of coins drawn; if f₁ is sent,
all messages and coins; if columns are opened, their salts.  Tail, nonces, paths are functions of these. -/
def wire (P : Circ F) (h : Hsh (Fin 8 → K) (Option (Vw K F)) (Coin F) (Fin n0) K Z 55 e) (x : Fin 8 → K)
    (W : ℕ → ℕ → K) (d : Dr (Mask K F) (Fin n0) K 55 e) :=
  let dg := fun t : Fin n0 => h.H t (d.2.2 t) (S.col (colU S (put d.1.1 W) (nat d.1.2) t) + hankel d.2.1 (d.2.2 t))
  let w := trace (InLive S) (prover S P W d.1) (fun ms => h.Γ x d.2.1 dg (ms.map some)) 43
  (d.2.1, dg, w.2.length, if 41 < w.2.length then some w else none,
    if w.2.length = 43 then (feed w.2.tail 41).t.map fun t j => d.2.2 (t j) else none)

/-- a first step, then honest steps on the same root, each over the object before; the last is the input returned -/
def chain {Ob : Type} (step : Id → List Ob × Dt → Law (Option Ob)) (dt : Dt) :
    Law (Option Ob) → List (Id × Dt) → Op Ob (List Ob × Dt)
  | μ, [] => .inner μ fun o => .last ([o], dt)
  | μ, p :: l => .inner μ fun o => chain step dt (step p.1 ([o], p.2)) l
/-- id j on data dt takes a child of id i and keeps the root r -/
def Reg.Keeps (R : Reg K F Id Rt Pf Dt Z e) (r : Rt) (i j : Id) (dt : Dt) : Prop :=
  R.hides j ∧ (∃ A, R.slots j = [A] ∧ i ∈ A) ∧ R.app j [r] dt r

namespace Toy
def app (i : Bool) (rs : List K) (d : K × K) (r : K) : Prop := if i then rs = [r] else r = d.1 * d.2
/-- the toy family with the branch; the test 𝖥(td) = τ is asserted on values and has no constraint -/
def nodeB (b : Module.Basis (Fin 3) K F) (R₀ : Reg K F Bool K F ((K × K) × Option Td) Z e) (hn : R₀.n false ≤ R₀.n true)
    (h : Bool → Hsh (Fin 8 → K) (Option (Vw K F)) (Coin F) (Fin n0) K Z 55 e) (Fn : Td → Tau) (τ : Tau) :
    NodeFormat K F Bool K F ((K × K) × Option Td) Z Bool e :=
  let R : Reg K F Bool K F ((K × K) × Option Td) Z e := { R₀ with
    rank := Bool.toNat
    slots := fun i => if i then [Set.univ] else []
    hides := fun _ => True
    wt := fun _ _ _ _ _ => 1
    V := fun _ _ π v => v false = π
    app := branch app Fn τ
    slot_le := by rintro (_ | _) S h (_ | _) - <;> simp_all }
  ⟨fun _ => circ b, R,
    ⟨fun _ s => if s then .final else .applies,
      fun st inp d s => if s then R.Final st inp d else R.app st.1 (inp.1.map Obj.root) inp.2 st.2,
      fun st inp d => let o := R.fold st inp d
        table b (R.pub st inp d) fun s => [ext (R.n st.1) o.2.1 o.1 0, ext (R.n st.1) o.2.1 (R.tab (R.n st.1)) 0, o.2.2.2].getD s 0⟩,
    h, fun i _ _ => some (R.val (R.n i) fun _ => 1)⟩
end Toy
end NodeHiding
