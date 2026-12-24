import Radius
import RecursiveNode.GateRelations
import RecursiveNode.ChildHeaderFrame
/-! The wide nodes wr, wc in four parts, each laid out and tied by ports; checks on a filtered compiled circuit. -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits CompiledCircuits List
section
variable {W N B : Type} (A : Alg W N B) (v : Vars W N B)
def topA (k : Nat) : W := let t := treeA A k ((range' 1 k).map v.w) ((range' (k + 1) (k - 1)).map v.b); if rung(32, 8) < k ∨ k = 4 then A.sel (v.b 0) (chA A v A.z (range' 1 k)) t else t
def upsD (d : Nat) : W → List Nat → List W
  | x, [] => [x]
  | x, o :: p => x :: upsD d (A.Hb (v.b (o + d)) tls tsn [A.sel (v.b o) (v.w o) x, A.sel (v.b o) x (v.w o)]) p
/-- a slot at o under word 1: word, on; d levels; d tag bits; d + 1 stop bits -/
def slotD (d o : Nat) : Cks W N B := let s := (range' (o + 2 * d + 1) (d + 1)).map v.b
  (.slot 2, .isT A.tt (s.foldr A.or (A.cB false))) :: (s.zip (upsD A v d (v.w o) (range' (o + 1) d))).map fun y => (.slot 3, .eqW y.1 y.2 (v.w 1))
end
def sls (n d : Nat) : List Nat := (range n).map (3 + (3 * d + 2) * ·)
/-- ports: tree, root, anchor | join, trees | end, start, join | root, anchor, then the join or (end, start) of each part -/
def kdR (P : Par) : Rel Ck := ⟨fun A v => kidK A P v 5, fun _ v => v.w 0, fun A v => [v.w 5, A.H DomainTagNumber.it [v.w 5, v.w 6], v.w 1]⟩
def tpR (k : Nat) : Rel Ck := ⟨fun _ _ => [], fun _ v => v.w 0, fun A v => topA A v k :: (range' 1 k).map v.w⟩
def slR (n d : Nat) : Rel Ck := ⟨fun A v => (sls n d).flatMap (slotD A v d), fun _ v => v.w 0, fun A v => [chA A v (v.w 2) (sls n d), v.w 2, v.w 1]⟩
def fnR (m : Nat) : Rel Ck := ⟨fun A v => [(.slot 1, .eqW (A.cB (m != 0)) (v.w 2) A.z)], fun _ v => v.w 0, fun A v => A.H DomainTagNumber.it [v.w (2 + m), v.w 1] :: v.w 1 :: if m = 0 then [v.w 2] else (range m).flatMap fun i => [v.w (2 + (i + 1)), v.w (2 + i)]⟩
end LedgerRules.RecursiveRows.RecursiveSoundness
namespace CompiledCircuits
/-- the rows that f keeps, their parts that g keeps -/
def tableF (b : ByteArray) (f g : RowChecker.Row → Bool) : Array RowChecker.Row := (⟨[], []⟩ :: (((rowsG (glueC b)).filter f).flatMap parts).filter g).toArray
/-- the frame without rank comparisons (wide blocks have no adder) -/
def FrameRows.stmW (g : FrameRows.Cfg) (k : List Nat) : Stm := { FrameRows.stmK g k with zs := (FrameRows.xr (FrameRows.v 0) (cs g.id) :: (zip FrameRows.xr (FrameRows.v4 6) (FrameRows.v4 300)).l ++
  g.ks.flatMap fun o => (zip FrameRows.xr (FrameRows.v4 (o + 2)) (FrameRows.v4 2)).l ++ FrameRows.pick (FrameRows.v o) (cs 0) (cs 0) (o + 500) (g.ids.getD (o / 1000 - 1) [])) }
def Rel.checkT (R : Rel ν) (cv : Nat → Leaf.Dg) (T : Array RowChecker.Row) (find : RowChecker.Row → Nat) (cap : Nat) (pc : List Nat) (a : Prog × Lay) : Bool := a.1.port.map (·.2) == pc && CompiledCircuits.check T cap (R.stm cv) find a.1 a.2
open LedgerRules.RecursiveRows.RecursiveSoundness List Leaf in
/-- F = the frame's ports; columns x (anchor), u (join), t, p, q; a = advice of the parts: children 1..k, join 0, end k + 1, slots from k + 2 -/
def wideC (P : LedgerRules.ChainCircuits.Par) (cv : Nat → Leaf.Dg) (T : Array RowChecker.Row) (find : RowChecker.Row → Nat) (cap k m n e : Nat) (F : List Nat) (x u : D Nat) (t p q : Nat → D Nat) (a : Nat → Prog × Lay) : Bool :=
  ((range' 1 k).all fun i => (kdR P).checkT cv T find cap ((t i).l ++ ((F.drop (10 * i - 6)).take 4 ++ x.l)) (a i)) && (tpR k).checkT cv T find cap ((u :: (range' 1 k).map t).flatMap D.l) (a 0) &&
  ((range m).all fun i => (slR n e).checkT cv T find cap ([p i, q i, u].flatMap D.l) (a (k + 2 + i))) && (fnR m).checkT cv T find cap (F.take 4 ++ (x :: if m = 0 then [u] else (range m).flatMap fun i => [p i, q i]).flatMap D.l) (a (k + 1))
end CompiledCircuits
