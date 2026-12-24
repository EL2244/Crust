import LinkTest.SyncReads
import LinkTest.OuterLevels
import LinkTest.SigningCircuit
/-! The check for the wide circuits wr, wc and wk. -/
namespace PrimeDesign.CircuitLink
variable (X : Ctx)
def pairsG : List Dv → G (List Dv) | a :: b :: l => do let r ← h1 X .nd [a, b]; pure (r :: (← pairsG l)) | _ => pure []
/-- n levels over x: leftmost node and its sibling a level, and the top. -/
def upG (x : List Dv) : Nat → G (List (Dv × Dv) × Dv)
  | 0 => pure ([], x.headD d0)
  | n + 1 => do let t ← upG (← pairsG X x) n; pure ((x.headD d0, x.tail.headD d0) :: t.1, t.2)
def chunksG (d : Nat) : G (List Dv × List (Dv × Dv) × Dv) := do let c ← (List.range (2 ^ d)).mapM fun _ => chunk X; pure (c.flatMap (·.1), ← upG X (c.map (·.2)) d)
def nameG (l : List (Dv × Dv)) (top : Dv) : G Dv := do
  let b ← bitOn X ((l.headD default).2.add (X.cw (em X.z 0))).a; named { X with us := [b, X.k 1] :: X.us } .wd l top
def facOn (a : Form) : G Form := pickAny (X.rows X.ib (N X.m a)) fun r => some (r.ps.headD default).1
/-- If on = 1: a is t, or under the tree. -/
def moveG (on : Form) (a t : Dv) : Option (Dv × Dv × Dv) → G Unit
  | none => dot0 X [(on, a.add t)]
  | some q => do
    let g ← facOn X (a.add t).a; dot0 X [(g, a.add t)]; let g := add g on; neIf X g (a.add (X.cw (hx X.z .em [0])))
    dot0 X [(g, ((outs (← climb X .ys a 20)).getLastD d0).add q.1)]; dot0 X [(g, q.2.1.add q.2.2)]
def liveG (a : Form) : Nat → G Form | 0 => pure (X.k 1) | _ => bitOn X a
/-- The child's words; the slot's part of the new list. -/
def slot (f : File) (dc dy : Nat) (t : Dv) (q : Option (Dv × Dv × Dv)) (i : Nat) : G (List Dv × List Dv × List (Dv × Dv) × Dv) := do
  let h ← head X; eqd X h.2 (f.root i); chk (i + 1 < f.kid.length / 4); let c ← chunksG X dc; let n ← nameG X c.2.1 c.2.2; let on ← liveG X (n.add h.1.c).a i
  dot0 X [(on, n.add h.1.c)]; dot0 X [(on, (int h.1.t).add (int (X.k 15)))]; dot0 X [(add on (X.k 1), n.add (X.cw (eps X.z .wd)))]; moveG X on h.1.b t q
  pure (c.1, ← chunksG X dy)
def ancG (t : Dv) : Bool → G (Option (Dv × Dv × Dv)) | false => pure none | true => do pure (some (← anchorG X t))
def wide (span : Bool) (lv dc dy : Nat) : App := fun X f => do
  let _ ← (List.range (2 ^ lv)).mapM fun _ => head X
  let o ← pub X f; seek 0; let q ← ancG X o.b span; let a ← slot X f dc dy o.b q 0; let s := a :: (← (List.range' 1 (2 ^ lv - 1)).mapM (slot X f dc dy o.b q))
  let t ← upG X (s.map (·.2.2.2)) lv; let n ← nameG X (a.2.2.1 ++ t.1) t.2; stampOut X o o.b n; netK X lv (s.flatMap (·.1)) (s.flatMap (·.2.1))
def only (n : Nat) (a : App) : Plan := ⟨fun X f => if f.kid.length / 4 = n then [X.k 1] else [], [], fun _ => [a]⟩
def planWr : Plan := only 33 (wide true 5 1 1)
def planWc : Plan := only 9 (wide false 3 4 3)
/-- Eight subtrees of height 5 and the act list over them. -/
def overG : G (List Dv × Dv) := do
  let p ← here; let x := (← (List.range 4).mapM fun _ => hh X .nd [none, none]).flatMap (·.1); chk (x.length = 8); seek p
  let t ← upG X x 3; let u ← unary X 3; let r ← pick X u (t.1.map (·.1) ++ [t.2])
  let _ ← ((u.zip t.1).zipIdx 5).mapM fun x => dot0 X [(x.1.1, x.1.2.2.add (X.cw (em X.z x.2)))]
  pure (x, ← h1 X .list [⟨X.k 2, numF (hot (.replicate 5 [] ++ u)), [], []⟩, r])
def putG (e z : Dv) : List Form → List Dv → List Dv → G Unit
  | h :: u, a :: l, b :: m => do dot0 X [(h, a.add e)]; eqd X b (a.add (← by1 X h (e.add z))); putG e z u l m
  | [], [], [] => pure ()
  | _, _, _ => chk false
/-- The name A with the subtree z in an empty place. -/
def graftG (A z : Dv) : G Dv := do
  let a ← overG X; let b ← overG X; let e := X.cw (em X.z 5); let n := A.add (X.cw (eps X.z .act)); let st ← bitOn X n.a
  dot0 X [(st, n)]; dot0 X [(add st (X.k 1), a.2.add A)]; let _ ← a.1.mapM fun x => dot0 X [(st, x.add e)]
  putG X e z (hot (← unary X 7)) a.1 b.1; pure b.2
def longWalk (l o : HF) : G Unit := do
  let q ← hh X .sg (.replicate 4 none); isInt X q.1[3]!; let s1 ← h1 X .wk [q.1[0]!, q.1[1]!, q.1[2]!]
  eqd X (q.2.add (← gate X (q.2.add s1)).2) l.d
  let u ← unary X 511; let p ← linksG X q.1[0]! q.1[1]! q.1[2]! (X.k 1 :: (u.take 511).map (add · (X.k 1)))
  let c ← chunksG X 5; chk (c.1.map (·.l.map (N X.m)) = (p.map (·.2)).map (·.l.map (N X.m))); let n ← graftG X l.c c.2.2
  let t ← pick X u (p.map (·.1)); let w ← h1 X .wk [q.1[0]!, q.1[1]!, t]; let c := t.add (X.cw (hx X.z .c0 [0]))
  let g ← gate X c; eqd X g.2 d0; nzIf X c (add g.1 (X.k 1)); out X o ⟨X.k 16, [], [], [], d0, d0, n, ← by1 X (add g.1 (X.k 1)) w, l.e⟩
def planWk : Plan := ⟨fun X _ => if X.us.any (·.length = 512) then [X.k 1] else [], [], fun _ => [(r1 16 longWalk).go1]⟩
end PrimeDesign.CircuitLink
