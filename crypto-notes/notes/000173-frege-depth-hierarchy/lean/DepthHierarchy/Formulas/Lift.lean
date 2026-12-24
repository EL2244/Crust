import DepthHierarchy.Formulas.Ordering
/-!
# Hiding the variables of a 3-CNF in tables (Definition 12.1)

Every table has `K` rows and `q` colors. In the root table only row 0 is uncolored. Chains of `q` matchings, which preserve
colors, lead from there to a table for each variable of `τ`, and from those to a table for each clause. So every table has one
uncolored row. The values in the uncolored rows must satisfy `τ`, but no variable says where those rows are.
-/
namespace DepthHierarchy
open ProofSystems

namespace Lift
variable (τ : ThreeCNF) (q K : ℕ)

/-- A chain leads from the root table to the table of `y`, or to the table of `c` from that of its `j`th variable. -/
inductive Chain
  | toVar (y : τ.Var)
  | toClause (c : τ.Clause) (j : Fin 3)

inductive Table
  | root
  | ofVar (y : τ.Var)
  | ofClause (c : τ.Clause)
  /-- The `i`th table of a chain, for `0 < i < q`. -/
  | inner (ch : Chain τ) (i : Fin (q + 1))

inductive Var
  /-- Row `r` of the table `X` has the color `w`. -/
  | color (X : Table τ q) (r : Fin K) (w : Fin q)
  /-- The value in row `r` of the table of `y`. -/
  | value (y : τ.Var) (r : Fin K)
  /-- The value in row `r` of table `i + 1` of the chain of `(c, j)`. The last of these is column `j` of the table of `c`. -/
  | carried (c : τ.Clause) (j : Fin 3) (i : Fin q) (r : Fin K)
  /-- Row `r` of table `i` of the chain is matched with row `s` of table `i + 1`. -/
  | matched (ch : Chain τ) (i : Fin q) (r s : Fin K)
  /-- The variables that split the clause "row `r` has a partner". -/
  | aux (ch : Chain τ) (i : Fin q) (forward : Bool) (r : Fin K) (s : Fin (K + 1))

inductive Clause
  | root (r : Fin K) (w : Fin q)
  | somePartner (ch : Chain τ) (i : Fin q) (forward : Bool) (r : Fin K) (piece : Piece K)
  | onePartner (ch : Chain τ) (i : Fin q) (forward : Bool) (r s s' : Fin K) (h : s ≠ s')
  | sameColor (ch : Chain τ) (i : Fin q) (r s : Fin K) (w : Fin q) (b : Bool)
  | sameValue (c : τ.Clause) (j : Fin 3) (i : Fin q) (r s : Fin K) (b : Bool)
  | row (c : τ.Clause) (r : Fin K)

variable {τ q K}

def Chain.source : Chain τ → Table τ q
  | .toVar _ => .root
  | .toClause c j => .ofVar (τ.lit c j).1

def Chain.target : Chain τ → Table τ q
  | .toVar y => .ofVar y
  | .toClause c _ => .ofClause c

/-- The `q + 1` tables of a chain. -/
def Chain.table (ch : Chain τ) (i : Fin (q + 1)) : Table τ q :=
  if i.val = 0 then ch.source else if i.val = q then ch.target else .inner ch i

/-- The literal "in table `i` of the chain of `(c, j)`, row `r` holds `b`". The first table is that of a variable, and its values
are negated if the variable is negated in `c`. -/
def holds (c : τ.Clause) (j : Fin 3) (i : Fin (q + 1)) (r : Fin K) (b : Bool) : Literal (Var τ q K) :=
  Fin.cases (.value (τ.lit c j).1 r, (τ.lit c j).2 == b) (fun i => (.carried c j i r, b)) i

/-- Row `r` has the partner `s` in the `i`th matching, read forwards or backwards. -/
def partner (ch : Chain τ) (i : Fin q) (forward : Bool) (r s : Fin K) : Var τ q K :=
  if forward then .matched ch i r s else .matched ch i s r

def lit : Clause τ q K → Fin 3 → Literal (Var τ q K)
  | .root r w => fun _ => (.color .root r w, decide (r.val ≠ 0 ∧ r.val % q = w.val))
  | .somePartner ch i forward r piece => split (.aux ch i forward r) (fun s => (partner ch i forward r s, true)) piece
  | .onePartner ch i forward r s s' _ =>
    ![(partner ch i forward r s, false), (partner ch i forward r s', false), (partner ch i forward r s', false)]
  | .sameColor ch i r s w b =>
    ![(.matched ch i r s, false), (.color (ch.table i.castSucc) r w, !b), (.color (ch.table i.succ) s w, b)]
  | .sameValue c j i r s b => ![(.matched (.toClause c j) i r s, false), holds c j i.castSucc r (!b), holds c j i.succ s b]
  | .row c r => fun j => holds c j (Fin.last q) r true

section
set_option synthInstance.maxSize 2048
instance : Finite (Chain τ) := .of_equiv _ (proxy_equiv% _)
instance : Finite (Table τ q) := .of_equiv _ (proxy_equiv% _)
instance : Finite (Var τ q K) := .of_equiv _ (proxy_equiv% _)
instance : Finite (Clause τ q K) := .of_equiv _ (proxy_equiv% _)
end

/-- The number of rows: `10 M` decoys of each color, and the uncolored row. -/
abbrev rows (q M : ℕ) : ℕ := 10 * M * q + 1

end Lift

/-- `Lift_{q,M}(τ)`. -/
abbrev lift (q M : ℕ) (τ : ThreeCNF) : ThreeCNF :=
  { Var := Lift.Var τ q (Lift.rows q M), Clause := Lift.Clause τ q (Lift.rows q M), lit := Lift.lit }

/-- The result of lifting `d` times. -/
def liftTimes (q M : ℕ) (τ : ThreeCNF) : ℕ → ThreeCNF
  | 0 => τ
  | d + 1 => lift q M (liftTimes q M τ d)

/-- The formula `τ_{d,k,n}` of Definition 12.5. The last lift has `k` shares. Undoing it leaves trees of height `D`, and the
`d` lifts before it have enough shares to withstand that width. -/
def separating (d k n : ℕ) : ThreeCNF :=
  let h := 8 * n
  let D := k * h
  lift k (2 ^ 14 * k) (liftTimes (D * h) (2 ^ 14 * D) (OP (D * h)) d)

/-- The formula `η_d(a)` of Section 17.1. -/
def eta (d a : ℕ) : ThreeCNF := liftTimes a a (OP a) d

end DepthHierarchy
