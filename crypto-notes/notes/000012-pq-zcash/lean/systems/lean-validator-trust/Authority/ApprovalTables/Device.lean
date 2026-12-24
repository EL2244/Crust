import Authority.ApprovalTables.TableWords
/-! The device's core, and the strings that free fields and coins determine. -/
namespace ByteValidator.ApprovalWords
def ubs (n : Nat) (f : Nat → F) : Str := (List.range n).flatMap fun i => le 2 (phiInv (f i)).toNat
def wbs (n : Nat) (f : Nat → F) : Str := (List.range n).flatMap fun i => (phiInv (f i)).bytes
/-- Coordinates on X_g, g < 2^n, of the polynomial with value v e at w(o + e). -/
def icm (n o : Nat) : Array V := tab (2 ^ n) fun e => tens (fun i => WT[(o + e) >>> i]! + 1) (fun _ => 1) 1 n
def ico (M : Array V) (v : V) : V := tab M.size fun g => sum M.size fun e => v[e]! * M[e]![g]!
def IC5 : Array V := icm 5 0
def pk (c : V) (o : Nat) : F := dotAt c o KA 0 8
def mix (G : V) (e : Nat) (c : Nat → F) : F := sum 151 fun r => G[e + r]! * c r
/-- V less M0 at w(z), on the column c. -/
def fold (w : V) (z : Nat) (c : V) : F := let L := lagx WT[z]! 5 #[1]
  WT[z / 32]! * pk c 135 + sum 135 fun r => dotAt w (32 * r) L 0 32 * c[r]!
def msg2 (R p : V) : Str := let e := tab 4 (up p · 0 2); let f := tab 4 (up p · 2 16)
  ubs 1794 (R[·]!) ++ zero 12 ++ wbs 136 (p[·]!) ++ wbs 4 (e[·]!) ++ wbs 4 (f[·]!) ++ wbs 7 fun z => let g := lag WT[z]! 4; dot g e 4 * dot g f 4
section
variable (T : ApTab) (v : Str) (a : V)
/-- Cells from wire bytes v and tape symbols a (177 region + row): wires and pads, the pads of v_0, the quotient. -/
def cel0 : V := let w := symsGo 1088 v #[]
  tab 2176 fun g => if g < 1088 then w[g]! else if g / 32 = 52 then 0 else a[177 * (g % 32) + g / 32]!
def cel1 (t : V) : V := tab 2176 fun g => if g / 32 = 52 then pads t 0 2 (g % 32) * pads t 2 16 (g % 32) + pads t 18 16 (g % 32) else t[g]!
def cel2 (t : V) : V := let X := gX T t; let B := gB t; let C := gC T t
  let Q := tab 67 fun b => let y := WT[128 + b]!; let U := lagWith D67 y 67; let z := (Zy y)⁻¹
    ico (icm 5 (4096 + 32 * b)) (tab 32 fun e => let L := lagx WT[4096 + 32 * b + e]! 5 U; (dot L X 2144 * dot L B 2144 + dot L C 2144) * z)
  tab 4320 fun g => if g < 2176 then t[g]! else Q[g / 32 - 68]![g % 32]!
def cell (t : V) (r i : Nat) : F :=
  if r < 135 then t[32 * r + i]! else if 143 ≤ r ∧ r < 151 ∧ i = 31 then sum 31 fun j => a[177 * j + r]! else a[177 * i + r]!
def rows (t : V) : Array V := tab 177 fun r => let c := ico IC5 (tab 32 (cell a t r)); tab 69 fun i => if i < 32 then c[i]! else a[177 * i + r]!
end
structure Core where
  T : ApTab
  t : V
  P : Array V
def core (T : ApTab) (v tape : Str) : Core := let a := symsGo 12213 tape #[]; let t := cel2 T (cel1 (cel0 v a)); ⟨T, t, rows a t⟩
namespace Core
variable (D : Core) (c1 c2 : Str)
def at' (z : Nat) : V := let N := Xt WT[z]! 1 7; tab 177 fun r => dot D.P[r]! N 69
def R : V := let G := Gam c1; tab 1794 fun k => D.P[151 + k % 26]![k / 26]! + mix G (k % 26) (D.P[·]![k / 26]!)
def W : V := let w := (wts D.T (rs c1) (ths c2)).1; ico (icm 7 0) (tab 128 fun z => let c := D.at' z; pk c 143 + fold w z c)
def col (p : Nat) : Str := let c := D.at' (p + 32); ubs 177 (c[·]!)
def m2 : Str := msg2 (D.R c1) (parts D.T D.t (rs c1))
def m3 : Str := let w := D.W c1 c2; wbs 101 (w[·]!)
end Core
section
variable (T : ApTab) (pc c1 c2 : Str) (y : V)
def xp0 : V := tab 136 fun i => if i % 34 < 18 then y[33 * (i / 34) + i % 34]! else if i % 34 = 18 then 0 else y[33 * (i / 34) + i % 34 - 1]!
def xp : V := let p := xp0 y; let r := rs c1; let c := kws pc 7; tab 136 fun i => let s := i / 34
  if i % 34 = 18 then up p s 19 15 + up p s 0 2 * up p s 2 16 + sum 7 fun j => rho r[s]! j * c[j]! else p[i]!
def xw (c0 : F) (p : V) : V := let d := des (ths c2); tab 101 fun i => if i < 31 then y[132 + i]! else if i = 31 then c0 + dot d p 136 else y[131 + i]!
def xc (G w R W c : V) (z : Nat) : V := let N := Xt WT[z]! 1 7; let m := (phiInv (dot W N 101 + fold w z c)).toNat
  let d := tab 151 fun r => if r < 143 then c[r]! else sy (m >>> (16 * (r - 143)))
  tab 177 fun r => if r < 151 then d[r]! else sum 69 (fun i => R[26 * i + (r - 151)]! * N[i]!) + mix G (r - 151) (d[·]!)
/-- m_2, m_3 and the columns at the places pl, from 17,882 free bytes: R, parts less v_0, V less V_31, 143 symbols a column. -/
def expand (pl : List Nat) (s : Str) : Str × Str × List Str :=
  let R := symsGo 1794 s #[]; let y := kws (s.drop 3588) 232; let c := symsGo 5291 (s.drop 7300) #[]
  let w := wts T (rs c1) (ths c2); let p := xp pc c1 y; let W := xw c2 y w.2 p; let G := Gam c1
  (msg2 R p, wbs 101 (W[·]!), pl.zipIdx.map fun z => let d := xc G w.1 R W (tab 143 fun r => c[143 * z.2 + r]!) (z.1 + 32); ubs 177 (d[·]!))
end
end ByteValidator.ApprovalWords
