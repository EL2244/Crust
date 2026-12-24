import Validator.ValidatorParts.Validator
/-! Loaders: total code from bytes; counts are cut at the size of the file. Nothing is proved of them but that they are functions. -/
namespace ByteValidator.CodeLoaders
open SealFront
@[inline] def u8 (b : @& ByteArray) (o : Nat) : UInt64 := if h : o < b.size then b[o].toUInt64 else 0
@[inline] def w32 (b : @& ByteArray) (o : Nat) : UInt64 := u8 b o ||| u8 b (o + 1) <<< 8 ||| u8 b (o + 2) <<< 16 ||| u8 b (o + 3) <<< 24
@[inline] def w64 (b : @& ByteArray) (o : Nat) : UInt64 := w32 b o ||| w32 b (o + 4) <<< 32
def u32 (b : @& ByteArray) (o : Nat) : Nat := (w32 b o).toNat
def u64 (b : @& ByteArray) (o : Nat) : Nat := (w64 b o).toNat
def fAt (b : @& ByteArray) (o : Nat) : F := ⟨w64 b o, w64 b (o + 8)⟩
/-- The first n items of tabs. -/
def items (b : ByteArray) (n : Nat) : Array ByteArray := (n.fold (fun _ _ (s : Array ByteArray × Nat) =>
  let e := s.2 + 8 + u64 b s.2; (s.1.push (b.extract (s.2 + 8) e), e)) (#[], 64)).1
/-- The leaf's tables. -/
def tables (b : ByteArray) : Tables := Id.run do
  let w := fun i => u64 b (8 * i); let c := fun i => min (w i) (b.size / 8 - i)
  let K := w 66; let be := min (w 67) 64; let ne := c 76
  let cl := tab (64 * be) fun i => w (84 + i)
  let mut p := 84 + 64 * be
  let mut pats : Array (Array (List Piece)) := #[]
  for _ in [0:2] do
    let n := c p; p := p + 1
    let mut a := #[]
    for _ in [0:n] do
      let m := c p; p := p + 1
      a := a.push ((List.range m).map fun j => ⟨(w (p + 4 * j)), (w (p + 4 * j + 1)), (w (p + 4 * j + 2)), (w (p + 4 * j + 3))⟩); p := p + 4 * m
    pats := pats.push a
  let n := tab 6 fun i => c (p + i); p := p + 6
  let mut loc : Array Loc := .replicate 4096 {}
  let mut used : Array Bool := .replicate (128 * be) false
  let mut uc : Array (List Nat) := .replicate 8 []
  for _ in [0:n[0]!] do
    loc := loc.modify (512 * (w p) + 16 * (w (p + 4)) + (w (p + 5))) fun q => {q with T := q.T ++ [⟨(w (p + 1)), (w (p + 2)), (w (p + 3)), (w (p + 6))⟩]}
    uc := uc.modify (w p) ((32 * (w (p + 2)) + (w (p + 1))) :: ·); p := p + 7
  for _ in [0:n[1]!] do
    loc := loc.modify (512 * (w p) + 16 * (w (p + 3)) + (w (p + 4))) fun q => {q with L := q.L ++ [⟨(w (p + 1)), (w (p + 2)), (w (p + 5))⟩]}
    uc := uc.modify (w p) ((32 * (w (p + 2)) + (w (p + 1))) :: ·); p := p + 6
  for _ in [0:n[2]!] do
    loc := loc.modify (512 * (w p) + 16 * (w (p + 1)) + (w (p + 2))) fun q => {q with C := q.C ^^^ (List.range 8).foldr (fun k s => s * 2 ^ 64 + (w (p + 3 + k))) 0}
    p := p + 11
  for h in [0:be] do
    for k in [0:8] do
      if (cl.extract (64 * h) (64 * h + 64)).contains k then for x in uc[k]! do used := used.setIfInBounds (128 * h + x) true
  let mut P : Array (List TP) := .replicate (64 * be) []
  for _ in [0:n[3]!] do
    P := P.modify (64 * (w p) + (w (p + 1))) (· ++ [⟨(w (p + 2)), (w (p + 3)), (w (p + 4)), (w (p + 5)), (w (p + 7)) / 344⟩])
    used := used.setIfInBounds (128 * (w p) + 32 * (w (p + 3)) + (w (p + 2))) true; p := p + 8
  let mut E : Array Eqn := .replicate ne {}
  for _ in [0:n[4]!] do
    E := E.modify (w p) fun q => {q with E := q.E ++ [⟨(w (p + 1)), (w (p + 2)), (w (p + 3)), (w (p + 4)), (w (p + 5)), (w (p + 6)) != 0⟩]}
    used := used.setIfInBounds (128 * (w (p + 1)) + 32 * (w (p + 4)) + (w (p + 3))) true; p := p + 7
  for _ in [0:n[5]!] do
    E := E.modify (w p) fun q => if (w (p + 1)) = 0 then {q with k := q.k ^^^ ((w (p + 3)) + 2 ^ 64 * (w (p + 4)))} else
      if (w (p + 1)) = 1 then {q with pub := q.pub ++ [(w (p + 2))]} else {q with port := q.port ++ [(w (p + 2))]}
    p := p + 5
  let nO := c p; p := p + 1
  let nx := pats[1]!.size
  let mut g : Array Nat := #[]
  for _ in [0:nO] do
    E := E.modify (w p) fun q => {q with E := q.E ++ (List.range 16).map fun a => ⟨(w (p + 1)), a, (w (p + 2)), (w (p + 3)), nx + 16 * (w (p + 4)) + a, false⟩}
    let x := 128 * (w (p + 1)) + 32 * (w (p + 3)) + (w (p + 2))
    g := g.push x; used := used.setIfInBounds x false; p := p + 5
  for x in [0:128 * be] do if used[x]! then g := g.push x
  let mut slot : Array Nat := .replicate (128 * be) g.size
  for k in [0:g.size] do slot := slot.setIfInBounds g[k]! k
  let xp := pats[1]!.map (·.flatMap fun z => if z.m < 4 then [z] else (List.range (min z.n 64)).map fun j => let k := z.m - 4
    let y := phiInv (phi (F.ofNat ((w (p + 2 * (k / 4))) + 2 ^ 64 * (w (p + 2 * (k / 4) + 1)))) * ZE[j + 64 * (k % 2)]!)
    ⟨z.s + j, (if k / 2 % 2 = 1 then y.hi else y.lo).toNat <<< min z.d 512, 1, 3⟩) ++ Array.ofFn (n := 128) fun b => [⟨1620, b, 1, 0⟩]
  return ⟨K, be, (w 68), (w 74) >>> 20 % 512, (w (p + 25)), nO, (List.range 8).foldr (fun k s => s * 2 ^ 64 + (w (p + 40 + k))) 0, cl, g, slot,
    pats[0]!, xp, loc, P, E⟩
/-- The sizes of the nine kinds of entries of a program. -/
def sizes : List Nat := [24, 56, 4, 4, 8, 8, 16, 16, 48]
def pfile (b : ByteArray) : PFile := Id.run do
  let mut o := 24
  let mut at' : Array (Nat × Nat) := #[]
  for s in sizes do
    let n := min (u64 b o) b.size
    at' := at'.push (o + 8, n); o := o + 8 + s * n
  let kc := fun i => fAt b (at'[6]!.1 + 16 * i)
  let many := fun k j => at'[1]!.2.fold (fun i _ s => let o := at'[1]!.1 + 56 * i; if u32 b o % 256 = 1 then s + u32 b (o + 4 * k) else s) 0 > 2 * at'[j]!.2
  if many 9 2 ∨ many 11 4 ∨ many 13 5 then return default
  let W := tab at'[1]!.2 fun i =>
    let w := fun k => u32 b (at'[1]!.1 + 56 * i + 4 * k)
    let t := w 0 % 256
    let l := fun (k : Nat) => if t = 1 then List.range' (w k) (w (k + 1)) else []
    ({t := t, map := w 1, k := w 2, src := w 3, ln := if t = 0 then [w 4, w 5, w 6, w 7] else [], kc := if t = 1 then kc (w 2) else 0
      xs := (l 8).map fun j => u32 b (at'[2]!.1 + 4 * j), ls := (l 10).map fun j => (u32 b (at'[4]!.1 + 8 * j), kc (u32 b (at'[4]!.1 + 8 * j + 4)))
      ps := (l 12).map fun j => (u32 b (at'[5]!.1 + 8 * j), u32 b (at'[5]!.1 + 8 * j + 4))} : Wire)
  return ⟨u32 b 0, u32 b 8, u32 b 12, u32 b 20, W, tab at'[3]!.2 fun j => u32 b (at'[3]!.1 + 4 * j),
    tab (at'[7]!.2 / 128) fun m => tab 128 fun z => fAt b (at'[7]!.1 + 16 * (128 * m + z)),
    tab at'[8]!.2 fun j => ((List.range 6).map fun k => u32 b (at'[8]!.1 + 48 * j + 4 * k), fAt b (at'[8]!.1 + 48 * j + 32))⟩
def modeOf (P : PFile) (pid : Std.HashMap (Nat × Nat × Nat) (List Nat)) (bat : Bool) (it : Nat → ByteArray) : Mode := Id.run do
  let n := P.W.size
  let ops := fun (q : Wire) => q.xs ++ q.ls.map (·.1) ++ q.ps.flatMap fun u => [u.1, u.2]
  let mut rch := Array.replicate n false
  for a in P.az do rch := rch.setIfInBounds a true
  for j in [0:n] do
    if rch[n - 1 - j]! then for x in ops P.W[n - 1 - j]! do rch := rch.setIfInBounds x true
  let mut cn := Array.replicate n false
  let mut dp := Array.replicate n 0
  let mut sums : Array (List Nat) := .replicate 5 []
  for i in [0:n] do
    let q := P.W[i]!
    if !rch[i]! then continue
    if q.t != 1 then cn := cn.setIfInBounds i (q.t != 0 && !bat); continue
    let o := (ops q).filter (!cn.getD · false)
    if o.isEmpty then cn := cn.setIfInBounds i true; continue
    let d := q.ps.foldl (fun d u => if cn.getD u.1 false || cn.getD u.2 false then d else max d (max q.src (1 + max (dp.getD u.1 0) (dp.getD u.2 0)))) (o.foldl (fun d x => max d (dp.getD x 0)) 0)
    dp := dp.setIfInBounds i d; sums := sums.modify d (i :: ·)
  let mut pid := pid
  let mut ents : Array (List Ent) := #[[]]
  let mut fold := false
  for d in [0:4] do
    let c := it (4 * d); let o := it (4 * d + 1); let q := it (4 * d + 2); let m := it (4 * d + 3)
    let k := c.size / 4
    let pos := fun j => if q.size = 0 then j else u32 q (4 * j)
    let len := if q.size = 0 then k else (List.range k).foldl (fun s j => max s (pos j + 1)) P.emap
    if q.size != 0 then fold := true
    let mut E : Array Ent := .replicate (min len (2 ^ 22)) ⟨2 ^ 40, []⟩
    let mut lo := 0
    for j in [0:k] do
      let mut ts := []
      let hi := min (u32 o (4 * j + 4)) (m.size / 12)
      for t in [lo:hi] do
        let (w, u, v) := (u32 m (12 * t), u32 m (12 * t + 4), u32 m (12 * t + 8))
        match pid.getD (w, u, v) [], pid.getD (w, v, u) [] with
        | x :: r, _ => ts := (x, false) :: ts; pid := pid.insert (w, u, v) r
        | [], x :: r => ts := (x, true) :: ts; pid := pid.insert (w, v, u) r
        | _, _ => pure ()
      lo := max lo hi
      E := E.setIfInBounds (pos j) ⟨u32 c (4 * j), ts⟩
    ents := ents.push E.toList
  return ⟨sums, ents, fold⟩
def progOf (P : PFile) (fw fo : Nat) (tb : Array ByteArray) (o : Nat) : Prog := Id.run do
  let P := {P with W := P.W.mapIdx fun j q => if fw ≤ j ∧ (q.t = 2 ∨ q.t = 4) then {q with k := q.k - fo} else q}
  let mut pr := #[]
  let mut p0 := #[]
  let mut pid : Std.HashMap (Nat × Nat × Nat) (List Nat) := ∅
  for q in P.W do
    let w := p0.size
    p0 := p0.push pr.size
    for u in q.ps do
      pid := pid.insert (w, u) (pr.size :: pid.getD (w, u) []); pr := pr.push u
  return ⟨P, fw, pr, p0, modeOf P pid false fun j => tb.getD (o + j) .empty, modeOf P pid true fun j => tb.getD (o + 32 + j) .empty⟩
/-- The approval's forms: n inputs, 28 groups. -/
def apTab (b : ByteArray) (hm : Str) : ApTab := let w := fun i => u32 b (4 * i); let n := min (w 7) 4096
  let f := (n + 448).fold (fun _ _ (s : Array (List (Nat × Nat)) × Nat) => let m := min (w s.2) (b.size / 4 - s.2)
    (s.1.push ((List.range' (s.2 + 1) m).map fun i => (w i / 256, w i % 256)), s.2 + 1 + m)) (#[], 10)
  ⟨n, min (w 8) 4096, f.1, tab 28 fun i => w (f.2 + i), tab 28 fun i => w (f.2 + 28 + i), hm⟩
end ByteValidator.CodeLoaders
