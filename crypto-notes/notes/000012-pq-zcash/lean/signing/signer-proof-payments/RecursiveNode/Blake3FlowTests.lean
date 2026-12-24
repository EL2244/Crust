import RecursiveNode.BlockNodeCheck
/-! TESTS on real BLAKE3 (evaluated, not proved): honest flows are valid derivations with no collision whose root holds the node's word l (the premises of soundU and ju); each theft breaks the named check, and only that. -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness.Test
open LedgerRules.ChainCircuits LedgerRules.Safe CompiledCircuits List
def P : Par := { C := 4 }
def w (n : Nat) : W4 := ⟨.ofNat n, 7, 0, 1⟩
def o : Ops W4 := opsB 1 (w 0)
def tk (n : Nat) : W4 := hc o (tkC (w (2 * n + 50), w (2 * n + 51)))
def pol (t : UInt64) : Quo W4 := ⟨t, (range 16).map fun n => (w (n + 20), tk n), w 9⟩
def uu (n : Nat) : W4 := o.H 202 [w (n + 200), tk n]
/-- one step: policy t, label x, the state so far (need, mask; need 99: fin), paid members, the rider (from 16 on: no member), close, leaf, state out -/
structure In where
  (t : UInt64) (st : Option (UInt64 × Nat)) (pay : List Nat) (rd : Nat) (cl lf bs : Bool)
  (x : W4 := w 99) (c : UInt64 := 1) (ws : List (Nat × W4) := []) (ns : List (Nat × UInt64) := []) (fl : List Nat := [])
def q (i : In) : List ((W4 × W4) × Bool) := (range 4).map fun j => match i.pay[j]? with | some m => ((w 99, uu m), true) | none => ((.z, uu 77), false)
/-- variables of huR P 4 4 2 (head from 55); ws, ns overwrite, fl flips; y = the state word in the child -/
def vr (i : In) (y : W4) : Vars W4 U Bool := let p := pol i.t; let on := i.st.isSome; let (n, m) := i.st.getD (0, 0); let ls : List (Nat × Nat × Path W4 Bool) := (i.pay.zipIdx ++ [(i.rd, 4)]).map fun x : Nat × Nat => (76 + 7 * x.2, x.1, pathOf o DomainTagNumber.kn 4 (p.lv o) (x.1 % 16))
  let ws := i.ws ++ [(5, if on then sn o y .z else .z), (21, y), (39, y), (55, i.x), (56, root o DomainTagNumber.kn 4 (p.lv o)), (57, p.hv), (58, (raL o (q i)).1), (59, uu i.rd), (112, w 30), (113, w 40)] ++
    ls.flatMap fun (a, j, s) => [(a, tk j), (a + 1, w (j + 200)), (a + 2, w (j + 20))] ++ s.zipIdx.map fun z => (a + 3 + z.2, z.1.2)
  let bs := [(0, true), (27, !on), (28, on), (39, on), (44, !on), (45, on), (55, on && n != 99), (56, i.bs), (57, n == 99), (58, i.cl), (111, i.lf)] ++ (range 16).map (fun j => (60 + j, m.testBit j)) ++
    ls.flatMap fun (a, j, s) => (a, a != 104 || j < 16) :: s.zipIdx.map fun z => (a + 3 + z.2, z.1.1)
  ⟨fun j => (ws.lookup j).getD .z, fun j => ((i.ns ++ [(55, n), (56, .ofNat m), (57, i.t), (58, i.c)]).lookup j).getD 0, fun j => ((bs.lookup j).getD false != i.fl.contains j)⟩
def st (v : Vars W4 U Bool) := stU (val o) (sh v 55) 4 4 (w 5)
/-- the steps of a flow, newest first, over the idle re; the names of false checks -/
def run (l : List In) : List (StStep W4) × W4 × List String := l.foldl (fun s i => let v := vr i s.2.1
  (.u (o.H DomainTagNumber.it [v.w 5, v.w 6]) (reU o P v 4 4 (w 5) 2) (huW P v 4 4 (w 5) (q i)) :: s.1, st v, s.2.2 ++ ((((huR P 4 4 2 (w 5)).cks (val o) v).filter (!·.2.ok)).map fun | (.slot n, _) => s!"slot{n}" | _ => "lift").eraseDups)) ([.a []], .z, [])
def bad (l : List In) := (run l).2.2
/-- valid (rows: on the label w 99, or the idle one), no collision, and the last root is H_it(l, 0) for the node's l on the account t and the word u of r -/
def good (t : UInt64) (r : Nat) (l : List In) : Bool := let s := (run l).1; let b : Bu := ⟨w 99, uu r, [(.z, openA (val o) P ((pol t).au o 4) (w 30) (w 40) (replicate 4 .z) 0 1)]⟩
  valid o P (hQuad P false true 13 8 0) (fun _ _ => false) 4 1 (fun _ _ => true) (fun f u => f == w 99 || u == uu 77) s && (let h := (polQ o 4 1 (pol t) ++ s.flatMap (·.calls o 4 1)).eraseDups.map (hc o); h.Nodup ∧ .z ∉ h) && (s.map (·.root o)).head? == some (o.H DomainTagNumber.it [(b.lv o (w 5)).getD 1 .z, .z])
def a (t : UInt64) (st : Option (UInt64 × Nat)) (pay : List Nat) : In := ⟨t, st, pay, 40, false, false, true, w 99, 1, [], [], []⟩
def z (t : UInt64) (st : Option (UInt64 × Nat)) (pay : List Nat) (rd : Nat) : In := { a t st pay with rd, cl := true, lf := true, bs := false }
#guard good 1 3 [z 1 none [] 3] ∧ good 0 3 [z 0 none [] 3] ∧ good 1 40 [z 1 none [3] 40] ∧ good 5 0 [z 5 none [9, 2, 15, 4] 0] ∧ good 2 40 [a 2 none [7], z 2 (some (1, 128)) [1] 40]
#guard good 16 40 [a 16 none [15, 14, 13, 12], a 16 (some (12, 0xf000)) [0, 1, 2, 3], a 16 (some (8, 0xf00f)) [8, 9, 11, 10], z 16 (some (4, 0xff0f)) [4, 5, 6, 7] 40]
#guard good 2 5 [{ z 2 none [1] 5 with lf := false, bs := true }, { z 2 (some (99, 0)) [] 5 with cl := false, fl := [104] }]   -- fin carried to a later step
#guard bad [z 1 none [] 40] = ["slot27"] ∧ bad [z 0 none [] 40] = ["slot27"] ∧ bad [z 3 none [1] 2] = ["slot27"] ∧ bad [{ z 2 none [1] 40 with cl := false }] = ["slot29"]
#guard bad [z 1 none [19] 40] = ["slot22"] ∧ bad [{ z 1 none [] 19 with fl := [104] }] = ["slot30"] ∧ bad [z 2 none [1, 1] 40] = ["slot24"] ∧ bad [z 2 none [1] 1] = ["slot32"]
#guard bad [a 1 none [1, 2]] = ["slot23"] ∧ bad [{ a 1 none [1] with rd := 2 }] = ["slot31"] ∧ bad [{ z 1 none [] 3 with ws := [(59, uu 40)] }] = ["slot26"]
#guard bad [{ z 1 none [3] 40 with x := w 98 }] = ["slot25"] ∧ bad [{ z 1 none [3] 40 with ws := [(58, .z)] }] = ["slot25"] ∧ bad [{ z 1 none [3] 40 with ws := [(77, w 1)] }] = ["slot25"]   -- rows on another label, no row, another u
#guard bad [a 2 none [7], z 2 (some (1, 128)) [7] 40] = ["slot24"] ∧ bad [a 2 none [7], { z 2 (some (1, 128)) [7] 40 with fl := [67] }] = ["slot21"] ∧ bad [{ z 1 none [] 3 with fl := [60] }] = ["slot21"]
#guard [z 2 (some (1, 0)) [7] 40, z 2 (some (0, 128)) [] 40, z 3 (some (1, 128)) [1] 40, { z 2 (some (1, 128)) [] 1 with x := w 98 }].all (bad [a 2 none [7], ·] = ["slot20"])   -- mask, need, account, label
#guard let f := { z 2 none [1] 5 with lf := false, bs := true }; let g := fun t r => { z t (some (99, 0)) [] r with cl := false, fl := [104] }
  [g 3 5, g 2 6, { g 2 5 with x := w 98 }, { g 2 5 with c := 2 }].all (bad [f, ·] = ["slot28"]) ∧ bad [a 2 none [1], g 2 5] = ["slot28"]   -- account, u, label, c; ok read as fin
#guard [{ z 1 none [] 3 with c := 2 }, { z 1 none [] 3 with x := w 98 }, z 1 none [] 4, z 2 none [1] 3].all fun i => bad [i] = [] ∧ !good 1 3 [i]   -- true steps, not the node's l
#guard bad [{ z 2 (some (1, 128)) [1] 40 with ws := [(21, st (vr (a 2 none [7]) .z))] }] = ["slot3"]   -- a state word that the child does not hold
#guard bad [{ z 1 none [] 3 with ws := [(111, w 1)] }] = ["slot14"] ∧ bad [{ z 1 none [] 3 with fl := [44] }] = ["slot2"] ∧ bad [{ z 1 none [] 3 with ws := [(1, w 1)] }] = ["slot1"]   -- another list, no stop, another anchor
/-- members 0 .. t - 1, four a step -/
def all (t : Nat) : List In := (range ((t + 3) / 4)).map fun j => (if t ≤ 4 * j + 4 then (z · · · 40) else a) (.ofNat t) (if j = 0 then none else some (.ofNat (t - 4 * j), 2 ^ (4 * j) - 1)) (range' (4 * j) (min 4 (t - 4 * j)))
#guard (range' 1 16).all fun t => bad (all t) = []
end LedgerRules.RecursiveRows.RecursiveSoundness.Test
