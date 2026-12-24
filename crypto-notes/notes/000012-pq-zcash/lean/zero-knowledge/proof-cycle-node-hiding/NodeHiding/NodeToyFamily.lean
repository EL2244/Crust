import NodeHiding.NodeProgram
import NodeHiding.IopDefinition
/-! The node at the proof system, and a toy family. -/
open Finset Classical
noncomputable section
namespace NodeHiding
open Reproofs Law

/-- a node whose hiding ids prove with the IOP -/
structure NodeFormat (K F Id Rt Pf Dt Z As : Type) (e : ℕ) where
  circ : Id → Circ F
  R : Reg K F Id Rt Pf Dt Z e
  P : Prog K F Id Rt Pf Dt As (ℕ → ℕ → K) e
  h : Id → Hsh (Fin 8 → K) (Option (Vw K F)) (Coin F) (Fin n0) K Z 55 e
  out : Id → (Fin 8 → K) → PRec (Option (Vw K F)) (Coin F) (Fin n0) K Z 55 e → Option Pf

variable {K F Id Rt Pf Dt Z As : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F) {e : ℕ}
def NodeFormat.node [Finite K] [Finite F] (N : NodeFormat K F Id Rt Pf Dt Z As e) :
    Node K F Id Rt Pf Dt Z As (ℕ → ℕ → K) (Mask K F) (Option (Vw K F)) (Coin F) (Fin n0) 55 e :=
  ⟨N.R, N.P, fun i => iop S (N.circ i), N.h, N.out⟩
/-- the assumptions (Z), (S) and (C) -/
structure NodeFormat.ZSC (N : NodeFormat K F Id Rt Pf Dt Z As e) : Prop where
  Z : ∀ i, N.R.hides i → (N.circ i).Z
  S' : PremS N.R N.P
  C : PremC N.R N.P fun i => Sat S (N.circ i)

namespace Toy
variable (b : Module.Basis (Fin 3) K F)
/-- one constraint w₀ w₁ = w₂ on three elements of F in blocks 65, 66, 67 -/
def circ : Circ F := ⟨fun s r u j => if r = 0 ∧ s < 3 ∧ u = 65 + s then nat b j else 0, 0, 0, 0⟩
def table (x : Fin 8 → K) (v : ℕ → F) (u j : ℕ) : K :=
  if u = 64 then (if 168 ≤ j then nat x (j - 168) else 0) else if 65 ≤ u ∧ u < 68 then nat (b.repr (v (u - 65))) j else 0

/-- Id false has no slot and knows a, b with root = a b.  Id true has one slot for either id and keeps the
root.  A proof is the value of one claim.  Table 𝖬, sizes and all hashes are those of R₀. -/
def reg (R₀ : Reg K F Bool K F (K × K) Z e) (hn : R₀.n false ≤ R₀.n true) : Reg K F Bool K F (K × K) Z e :=
  { R₀ with
    rank := Bool.toNat
    slots := fun i => if i then [Set.univ] else []
    hides := fun _ => True
    wt := fun _ _ _ _ _ => 1
    V := fun _ _ π v => v false = π
    app := fun i rs d r => if i then rs = [r] else r = d.1 * d.2
    slot_le := by
      rintro (_ | _) S h (_ | _) - <;> simp_all }

/-- the constraint holds the app's product (no slot) or the last assertion of the fold -/
def vals (R : Reg K F Bool K F (K × K) Z e) (st : Bool × K) (inp : Inp Bool K F F (K × K)) (d : Pads K F e) (s : ℕ) : F :=
  let o := R.fold st inp d
  if st.1 then [ext (R.n st.1) o.2.1 o.1 0, ext (R.n st.1) o.2.1 (R.tab (R.n st.1)) 0, o.2.2.2].getD s 0
  else algebraMap K F ([inp.2.1, inp.2.2, st.2].getD s 0)
def node (R₀ : Reg K F Bool K F (K × K) Z e) (hn : R₀.n false ≤ R₀.n true)
    (h : Bool → Hsh (Fin 8 → K) (Option (Vw K F)) (Coin F) (Fin n0) K Z 55 e) : NodeFormat K F Bool K F (K × K) Z Unit e :=
  let R := reg R₀ hn
  let v := vals R
  ⟨fun _ => circ b, R,
    ⟨fun i _ => if i then .final else .applies, fun st inp d _ => v st inp d 0 * v st inp d 1 = v st inp d 2,
      fun st inp d => table b (R.pub st inp d) (v st inp d)⟩,
    h, fun i _ _ => some (R.val (R.n i) fun _ => 1)⟩
end Toy
end NodeHiding
