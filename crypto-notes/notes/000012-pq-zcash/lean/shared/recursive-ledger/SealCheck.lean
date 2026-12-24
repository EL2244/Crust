import TowerBytes.ResidentSealCheck
/-! Runs the checks of a seal's circuit files on bytes.
  image IMAGE                 the digest, and the parts of okY that need no advice: hdSeal, lfB, disjSeal, and fmtX for each format
  records IMAGE RECORDS [n]   leafSeal on the first n groups
  seal IMAGE LIST SEAL...     chkSeal on each seal -/
open TowerProofs ByteImages FTwoLanes SliceQuantum ReferenceVerifier
unsafe def addr {α} (x : α) : Nat := (ptrAddrUnsafe x).toNat
def timed (s : String) (f : Unit → Bool) : IO Bool := do
  let t ← IO.monoMsNow; let b ← IO.lazyPure f; IO.println s!"{s} {b}"; IO.eprintln s!"  {(← IO.monoMsNow) - t} ms"; return b
def hex (d : Rows.D) : String := String.join (d.l.flatMap fun x => (List.range 8).map fun i => (x.extractLsb' (8 * i) 8).toHex)
unsafe def main (a : List String) : IO UInt32 := do
  let m ← IO.FS.readBinFile a[1]!
  let I := opn m; let mut ok := true
  match a[0]!, a.drop 2 with
  | "image", _ =>
    IO.println s!"digest {hex I.fd}, formats {I.nf}, positions {I.z.get.2.2}, margin {I.mX}"
    let t := I.tX fun _ => ⟨[], .empty, 0, 0, 0, [], fun _ _ => 0, id, id, 0, 0⟩
    for (s, f) in [("tie", fun (_ : Unit) => I.tie), ("tab", fun _ => I.tab), ("hdSeal", fun _ => I.hdSeal), ("lfB", fun _ => I.lfB), ("disjSeal", fun _ => I.disjSeal)] do ok := (← timed s f) && ok
    for i in [0:I.nf] do ok := (← timed s!"fmtX, {I.su i 3} slots" fun _ => I.fmtX I.crt t i) && ok
  | "records", r :: n =>
    let b ← IO.FS.readBinFile r; let k := #[I.kx 0, I.kx 1]; let z := I.V.rl + I.S.rl
    for g in [0:min (b.size / z) ((n.head?.bind String.toNat?).getD b.size)] do for j in [0:2] do
      let o := g * z + j * I.V.rl
      ok := (← timed s!"group {g}, lane {j}" fun _ => (Im.leafSeal (k.getD · I.S) (j, b.extract o (o + if j = 0 then I.V.rl else I.S.rl))).run KeccakPerm.kL) && ok
  | "seal", l :: ss =>
    let b ← IO.FS.readBinFile l; let L := GSeal.ImagePinning.items (b.extract 8 b.size); let q := I.lookMemo addr addr (I.memoFormats addr addr)
    for s in ss do
      let y ← IO.FS.readBinFile s
      ok := (← timed s fun _ => I.chkRSeal q (I.fit (r32 b 0), r32 b 4, L, y)) && ok
  | _, _ => ok := false
  return if ok then 0 else 1
