import RecursiveNode.GateRelations
/-! rl with g seats (the one-seat rl is g = 1), and the list word of one seat. null and sgx take any list of places. -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness.Many
open LedgerRules.ChainCircuits CompiledCircuits List
/-- the first variable of each seat -/
def seats (d g : Nat) : List Nat := range' 8 g (4 + d + 2 ^ d)
section
variable {W N B : Type} (A : Alg W N B) (P : Par) (v : Vars W N B) (d g : Nat) (alg : U)
def lf (i : Nat) : Nat := P.lgE + 51 + g * (4 + d + 2 ^ d) + (P.C + 12) * i
def sv (i : Nat) : Vars W N B := ⟨fun j => v.w (lf P d g (if j = 1 then 0 else i) + 3 + j), fun j => v.n (lf P d g (if j = 0 then i else 0) + 3 + j), fun j => v.b (lf P d g i + 3 + j)⟩
def outA (i : Nat) : W := let o := lf P d g i; let y := (sR P box).out A (sv P v d g i); let h := A.H tsn [v.w o, y]
  A.sel (v.b o) (if i = 0 then A.sel (v.b 0) y h else h) (v.w o)
/-- a released leaf needs the tally at 0 after the LAST seat, the one policy word and the one message word -/
def lfK (i : Nat) : Cks W N B := let o := lf P d g i; let u := sh v (P.lgE + 43); let q := (sR P box).port A (sv P v d g i)
  (.slot 15, .eqN (v.b o) (runA A u d alg (seats d g)).2.1 (A.cN 0)) :: (.slot 16, .eqW (v.b o) (u.w 5) (q.headD A.z)) :: (.slot 17, .eqW (v.b o) (u.w 4) (q.tail.headD A.z)) :: (sR P box).cks A (sv P v d g i)
def jn (n : Nat) : List B := (range (n - 1)).map fun i => v.b (lf P d g i + 2)
def rlK (n : Nat) : Cks W N B := let s := P.lgE + 9
  (.slot 14, .eqW A.tt (treeA A n ((range n).map fun i => v.w (lf P d g i)) (jn P v d g n)) (v.w (s + 17))) :: kidK A P v 5 ++ slotK A v s ++ slotK A v (s + 17) ++ coreK A (sh v (P.lgE + 43)) d alg (v.w s) (seats d g) ++ (range n).flatMap (lfK A P v d g alg)
end
/-- ports: own root, the child's, the list word of each seat -/
def rlR (P : Par) (d g : Nat) (alg : U) (n : Nat) : Rel Ck := ⟨fun A v => rlK A P v d g alg n, fun _ v => v.w 0,
  fun A v => A.H DomainTagNumber.it [treeA A n ((range n).map (outA A P v d g)) (jn P v d g n), v.w 1] :: A.H DomainTagNumber.it [v.w 5, v.w 6] :: (seats d g).map fun o => v.w (P.lgE + 43 + o + 3)⟩
/-- ports: H(key, message), key, message -/
def seatR : Rel Ck := ⟨fun _ _ => [], fun _ v => v.w 2, fun A v => [A.H 1033 [v.w 0, v.w 1], v.w 0, v.w 1]⟩
theorem seat_nat : seatR.Natural := fun h _ => ⟨rfl, rfl, congrArg (· :: _) (h.H _ [_, _]).symm⟩
/-- one seat is the one-seat text of the recursive design -/
theorem one_seat (P d alg n) : rlR P d 1 alg n = RecursiveSoundness.rlR P d alg n := by
  have e : lf P d 1 = RecursiveSoundness.lf P d := funext fun i => by unfold lf RecursiveSoundness.lf; omega
  unfold rlR rlK lfK jn outA sv; rw [e]; rfl
end LedgerRules.RecursiveRows.RecursiveSoundness.Many
namespace CompiledCircuits
/-- seat n of a text whose ports are (key, message) pairs: all checks, the ports of that seat -/
def Stm.seat (G : Stm) (n : Nat) : Stm := { G with port := (G.port.drop (8 * n)).take 8 }
end CompiledCircuits
