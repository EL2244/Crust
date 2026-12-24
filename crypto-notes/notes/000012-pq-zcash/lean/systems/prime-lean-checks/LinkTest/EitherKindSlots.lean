import LinkTest.SyncReads
/-! Either-kind slots. -/
namespace PrimeDesign.CircuitLink
variable (X : Ctx)
/-- g passes under each value of the rising bits u. -/
def each (u : List Form) (g : Nat → Ctx → G Unit) : G Unit := fun s k =>
  (rising X u && (List.range u.length).all fun j => let Y := X.at u j; Y.bad || g j Y s fun _ _ => true) && k () s
/-- Anchor and epoch of a live note: new, born in a file, the child, the child read on. -/
def srcG (l : HF) (n : Nt) : Nat → G (Dv × Form)
  | 0 => do let m ← mem X .tg; eqd X m.1 n.cm; let e ← peek X .st [none, none, some m.2]; lec X e EM; pure ((← hh X .st [none, some (int e), some m.2]).2, e)
  | 1 => do let r ← reads X 17 n.mky d0; birth X n r; pure (r.hi, r.n)
  | 2 => do eqd X n.cm l.c; pure (l.b, l.i)
  | _ => do let r ← reads X 17 n.mky d0; eqd X r.f.1.lo l.b; eqd X n.cm l.c; eq1 X r.f.1.e l.i; pure (r.hi, r.n)
def outS : G (Dv × Dv × Dv × Form) := do
  let p ← here; let t ← hh X .ou (.replicate 4 none); isInt X t.1[3]!; let rk ← hh X .rk [some t.2, none]; seek p; let c ← hh X .cm [some t.1[1]!, some t.1[2]!, some t.1[3]!, none]
  pure (← dg X rk.2 c.1[3]! c.2 (← h1 X .pad [t.1[1]!, t.1[2]!, t.1[3]!, rk.2]), t.1[1]!, t.1[2]!, t.1[3]!.a)
/-- live: not idle; src: the source by kind; y: the move may lift (liftOrSame, else usame). -/
structure Sl where (u : List Form) (live y : Bool) (l : HF) (src : Nat → Nat)
def mvG (b : Bool) (a : Dv) (q : Dv × Dv × Dv) : G Unit := if b then liftOrSame X a q else usame X a q
/-- Root, value in, value out. -/
def kindG (s : Sl) (q : Dv × Dv × Dv) : Nat → G (Dv × Form × Form)
  | 0 => do chk (!s.live); pure (d0, [], [])
  | 2 => do let d ← outS X; lec X d.2.2.2 MX; pure (d.1, [], d.2.2.2)
  | k => do let n ← note X; let a ← srcG X s.l n (s.src k); mvG X s.y a.1 q; let f ← nfs X n.mky a.2; pure (← spendG X n.cm n.ak f.1 f.2, n.v, [])
def slotG (q : Dv × Dv × Dv) (s : Sl) : G (Dv × Form × Form) := do
  let p ← here; let v := (← hh X .cm (.replicate 4 none)).1[2]!.a; let r ← hh X .dg (.replicate 4 none); let e ← here; let lv := add (s.u.headD []) (X.k 1); let o := (hot s.u)[2]!
  let d ← by1 X lv r.2; let a ← kdot X [(add lv o, v)]; let b ← kdot X [(o, v)]; seek p
  each X s.u fun k Y => do let x ← kindG Y s q k; eqd Y x.1 d; eq1 Y x.2.1 a; eq1 Y x.2.2 b
  seek e; pure (d, a, b)
def slots (q : Dv × Dv × Dv) (i o : Form) : List Sl → G (List Dv × Form × Form)
  | [] => pure ([], i, o)
  | s :: l => do let x ← slotG X q s; let r ← slots q (← plus X i x.2.1) (← plus X o x.2.2) l; pure (x.1 :: r.1, r.2)
def Ctx.ch (n i : Nat) : List Form := (X.us.filter (·.length = n)).getD i []
def kidA (l : HF) (q : Dv × Dv × Dv) (h : Dv) (p : Nat) : Bool → G (Form × Form)
  | true => do eqd X h l.c; let e ← here; seek p; liftOrSame X l.b q; seek e; pure (l.i, l.j)
  | false => do eqd X h (X.cw (eps X.z .act)); pure ([], [])
def cellSl (l : HF) (i : Nat) : Option HF → Sl | some c => ⟨X.ch 3 i, i = 0, true, c, fun _ => 2⟩ | none => ⟨X.ch 3 i, i = 0, true, l, fun _ => 0⟩
def cell (act : Bool) (a b : Option HF) (l o : HF) : G Unit := do
  let q ← anchorG X o.b; let s ← slots X q [] [] [cellSl X l 0 a, cellSl X l 1 b, cellSl X l 2 none, cellSl X l 3 none]
  let p ← here; let t := (← chunk X).1.take 12; seek p; let n ← kidA X l q (← oneChunk X .act t) p act; let h ← oneChunk X .act (s.1 ++ t)
  let u ← alu X n.1 s.2.1 []; let v ← alu X u.1 (add s.2.2 (X.k (-1))) (X.k 1)
  actOut X o v.1 (← band X (← alu X (← alu X n.2 (X.k 255) u.2).1 [] v.2).1 (X.k 255)) o.b h
def cells : List Rule := [⟨0, 0, fun X l _ => cell X false none none l⟩, ⟨14, 0, fun X l _ => cell X true none none l⟩, ⟨11, 0, fun X l _ => cell X false l none l⟩,
  ⟨11, 11, fun X l r => cell X false l r l⟩, ⟨14, 11, fun X l r => cell X true r none l⟩]
def planCells : Plan := ⟨nth (small ++ cells).length 0, [], fun ks => ((small ++ cells)[ks.headD 0]?).toList.map (·.go)⟩
end PrimeDesign.CircuitLink
