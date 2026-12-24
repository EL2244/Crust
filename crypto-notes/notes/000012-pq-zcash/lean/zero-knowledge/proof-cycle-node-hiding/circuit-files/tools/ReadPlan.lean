import CircuitFiles.Check
/-! The file DIR/plan.ID. -/
open NodeHiding.Files TowerField

abbrev Rd := StateM (ByteArray × Nat)
def num : Rd Nat := modifyGet fun s => (CompiledCircuits.wd s.1 s.2, (s.1, s.2 + 1))
def many {α} (f : Rd α) (n : Nat) : Rd (Array α) := n.foldM (fun _ _ a => a.push <$> f) #[]
def list : Rd (List Nat) := do return (← many num (← num)).toList
def pairs : List Nat → List (Nat × Nat)
  | a :: b :: l => (a, b) :: pairs l
  | _ => []
def readPlan (G : Nat → Nat → Lc) : Rd Plan := do
  let part := fun l : List Nat => if l = [] then ⟨[], []⟩ else (parts (row G l[0]! l[1]!)).getD l[2]! ⟨[], []⟩
  let n ← num
  let pi ← many list n; let ch ← many list n; let e0 ← many list n; let e1 ← many list n; let u ← many list n
  let t ← many list (n + 1); let l ← many list 11
  let final := part (← list); let claim := part (← list); let weight := part (← list)
  let st ← many (do let tag ← num; let d ← list; let o ← list; let m ← num; return (tag, d, o, m)) (← num)
  let mut tms := Array.replicate 1048576 0; let mut bstep := Array.replicate 4096 0
  for m in [:st.size] do
    for c in st[m]!.2.2.1 do tms := tms.set! c (m + 1)
    if st[m]!.1 = 1 then bstep := bstep.set! st[m]!.2.1[0]! m
  let steps := st.map fun (tag, d, o, _) => match tag with
    | 0 => Step.solve (part d) o
    | 1 => .block d[0]! d[1]!
    | 2 => .elt o (match d[0]! with | 0 => .pad d[1]! | 1 => .msg false d[1]! | 2 => .msg true d[1]! | _ => .val)
    | 3 => .word d[0]!
    | _ => .solve ⟨[], [(o[0]!, kT 1)]⟩ o
  let fills ← many (do
    let ins ← list; let outs ← list; let chg ← list; let zero ← list; let rows := (pairs (← list)).toArray
    let mut bt := Array.replicate 16384 0; let mut at' := Array.replicate 16384 0
    for m in [:rows.size] do bt := bt.set! rows[m]!.2 (m + 1); at' := at'.set! rows[m]!.1 m
    return (⟨ins, outs, chg, zero, rows, bt, at'⟩ : Fill)) (← num)
  let mut mode := Array.replicate 4096 ((3, 0, 0) : Nat × Nat × K)
  for (u, k, r, v) in ← many (do let u ← num; let k ← num; let r ← num; let v ← num; return (u, k, r, v)) (← num) do
    mode := mode.set! u (k, r, .ofNat 64 v)
  return ⟨n, (pi[·]!), (ch[·]!), (e0[·]!), (e1[·]!), (u[·]!), (t[·]!), l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!, l[6]!, l[7]!, l[8]!, l[9]!,
    (l[10]!)[0]!, final, claim, weight, steps, tms, st.map fun x => if x.2.2.2 < 2 ^ 63 then some x.2.2.2 else none, fills, (bstep[·]!), (mode[·]!),
    fun m => (st[m]!.2.1.getD 0 3, st[m]!.2.1.getD 1 0)⟩
