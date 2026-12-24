import Verifier.MerkleForests
/-! The image: menu of formats, parameter texts in their one spelling, FD. -/
namespace TerminalVerifier
def parsePar (t : String) : Par := let l := ((t.splitOn "\n").filter (· ≠ "")).map fun l => ((l.splitOn " ").filter (· ≠ "layer")).map fun w =>
    let e := w.splitOn "="; (e.head!, e.getD 1 "")
  ⟨l.headD [], l.tail.toArray⟩
def runs : List Nat → List (Nat × Nat) := List.foldr (fun a l => match l with
  | (b, n) :: r => if a = b then (b, n + 1) :: r else (a, 1) :: l
  | [] => [(a, 1)]) []
/-- the text spelled from the parsed values; keys rise; the keys in z are spelled 0 only -/
def canon1 (p : LP) (i u l z : String) : String := let m := fun (s k : String) => (s.splitOn " ").contains k
  if !(p.zip p.tail).all (fun e => e.1.1 < e.2.1) then "?" else " ".intercalate (p.map fun (k, v) => k ++ "=" ++
    if m i k then toString (p.i k % 2 ^ 26) else if m u k then toString (p.i k % 2 ^ 64) else if m z k then "0"
    else if m "lw0 l0 l2" k then let x := (v.replace "." "").toNat?.getD 0; s!"{x / 10000}.{(toString (x % 10000 + 10000)).drop 1}"
    else if m l k then "/".intercalate ((List.range (if k = "pa" then min 8 (v.splitOn "/").length else 1)).map fun j =>
      ",".intercalate ((runs (p.v k j)).map fun e => toString (e.1 % 10000) ++ if e.2 > 1 then s!"x{e.2}" else "")) else "?") ++ "\n"
def canon (p : Par) : String := p.ly.foldl (fun o y => o ++ "layer " ++ canon1 y
  "mp s L D k k2 eta q a t t0 sig0 zk ns dz ht fr sp gst jb gw gv jc jsid js jq jnp jd jD ja0 jk jw jnodes jgx iid nodes gx tail up m31 maxpath Mx"
  "thrpin thrgam thrq thrjp thrjf thrjq" "ja jra jdep m0 dep fa ra pa ua sch" "vg") (canon1 p.g "lam V R nb nw deg lag kc room" "" "ai ab" "spg")
/-- the loader's range tests (its error sums are left to the kernel rows) -/
def parOk (p : Par) : Bool := decide (132 ≤ p.g.i "lam" ∧ p.g.i "lam" ≤ 160 ∧ 9 ≤ p.g.i "V" ∧ p.g.i "V" ≤ 14 ∧ p.g.i "lag" = 1 ∧ 2 ≤ p.ly.size ∧ p.ly.size ≤ 4) &&
  p.ly.toList.zipIdx.all fun (y, j) => let h := if j + 1 = p.ly.size then 0 else 1; let L := y.i "L"; let D := y.i "D"; let t := y.i "t"
    8 ≤ L ∧ L ≤ 32 ∧ 2 ≤ D ∧ D ≤ 8 ∧ L * D ≤ 128 ∧ y.i "s" ≤ 128 ∧ 1 ≤ y.i "q" ∧ 2 ≤ t ∧ y.i "eta" = 2 ∧ y.i "iid" = 1 ∧ y.i "ns" ≤ h ∧ y.i "fr" ≤ h ∧ y.i "ht" ≤ 2 * min h j ∧ y.i "dz" ≤ 18 * h ∧ y.i "mp" = h ∧
    y.i "gst" + h ≤ 1 ∧ y.i "sp" + y.i "zk" ≤ 1 ∧ (y.v "sch").sum = (if j = 0 then 0 else 24) ∧ (y.v "sch").length % 2 = 0 ∧ (j ≠ 0 → y.i "zk" + y.i "jc" = 0) ∧
    (h = 1 → 0 < y.i "thrpin" ∧ y.i "thrpin" ≤ 2 ^ 47 ∧ t % D = 0 ∧ (t / D).gcd (L * D) = 1) ∧ (h = 0 → t.gcd L = 1) ∧ (y.i "jc" ≠ 0 → 0 < y.i "thrjp" ∧ y.i "thrjp" ≤ 2 ^ 47)
structure Fm where (p : ByteArray) (par : Par) (room : Nat) deriving Inhabited
def Fm.h (f : Fm) (i : Nat) : Nat := (u32 f.p (4 * i)).toNat
def Fm.kind (f : Fm) : Nat := (by8 f.p 3).toNat - 48
def bad (c : Bool) (s : String) : Except String Unit := if c then throw ("image: " ++ s) else pure ()
def image (b : ByteArray) : Except String (Array Fm) := do
  let h := fun i => (u64 b (8 * i)).toNat
  bad (b.size < 512 ∨ h 0 ≠ 0x6567616d692d7062 ∨ h 3 < 1 ∨ h 3 > 16 ∨ h 4 = 0 ∨ h 5 ≠ 24) "head"
  let mut o := 512; let mut f : Array Fm := #[]
  for i in [0:h 3] do
    let x := h (8 + 2 * i); let y := h (9 + 2 * i); bad (x < 96 ∧ (x ≠ 0 ∨ i = 0) ∨ y > 4096 ∨ o + x + y > b.size) "lengths"
    let t := (String.fromUTF8? (b.extract (o + x) (o + x + y))).getD "?"; let p := parsePar t
    let e : Fm := ⟨if x = 0 then f.back!.p else b.extract o (o + x), p, 0⟩
    let m := if e.kind = 3 then min ((p.g.i "kc" 1 % 128) <<< (e.h 12 % 16)) ((e.h 2 - 1) % 256 * 128) else (e.h 15 % 128) <<< (e.h 12 % 16)
    let e := { e with room := p.g.i "room" m }; let e0 := f.getD 0 e
    bad (canon p ≠ t ∨ !parOk p) "text"
    bad (e.room > m ∨ e.h 13 ≠ 8 ∨ e.h 14 ≠ e0.h 14 ∨ i ≠ 0 ∧ e.room ≤ f.back!.room ∨ e.kind ≠ e0.kind ∨ e.kind < 3 ∨ e.kind > 4) "menu"
    bad (p.g.i "R" ≠ 24 ∨ h 6 ≠ p.ly[0]!.i "zk" ∨ h 7 ≠ p.ly.size ∨ e.h 14 ≠ 0 ∧ h 6 = 0) "words 5-7"
    f := f.push e; o := o + x + y
  bad (o + h 4 ≠ b.size) "size"
  return f
/-- byte reader for programs -/
abbrev R := ReaderT ByteArray (EStateM String Nat)
def R.bad (c : Bool) (s : String) : R Unit := if c then throw ("program: " ++ s) else pure ()
@[inline] def R.at {α} (n : Nat) (f : ByteArray → Nat → α) : R α := do let b ← read; let p ← get; R.bad (p + n > b.size) "short"; set (p + n); return f b p
def R.raw (n : Nat) : R ByteArray := .at n fun b p => b.extract p (p + n)
def R.vi : R Nat := do
  let mut x := 0
  for s in [0:6] do
    let y := (← R.at 1 by8).toNat; x := x + (y % 128) <<< (7 * s)
    if y < 128 then return x
  throw "program: varint"
def R.done : R Bool := do return (← get) = (← read).size
def R.rep {α} (n : Nat) (f : R α) : R (Array α) := do R.bad (n ≥ 2 ^ 23) "count"; (Array.range n).mapM fun _ => f
def R.on {α} (f : R α) (b : ByteArray) : Except String α := match f b 0 with
  | .ok a _ => pure a
  | .error e _ => throw e
def zz (x : Nat) : Int := if x % 2 = 0 then (x / 2 : Nat) else -(x / 2 + 1 : Nat)
end TerminalVerifier
