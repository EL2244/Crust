import TowerProofs.WireMachineWords
import TowerProofs.KeccakMachineWords
/-! The leaf check on bytes. The program file is parsed once; its op lists only PROPOSE lanes and wires; then every row and every call is tested. -/
namespace TowerProofs.KeccakPrograms.ByteWires
open TowerProofs.SlotProgramsModel
def le (b : ByteArray) (o : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (b.get! o).toNat + 256 * le b (o + 1) n
structure Raw where
  P : Prog
  (rl emap : Nat)
  (hop raw fx : Array (Array Nat))
  X : Array Nat
  wU : Array WU
  hw : wU = wus P
def NOL := 4294967295
/-- the layout of the program file; equal maps get one number -/
def parse (b : ByteArray) : Raw :=
  let o := ([24, 56, 4, 4, 8, 8, 16, 16, 48].scanl (fun o z => o + 8 + z * le b o 8) 24).toArray
  let v := fun s z (fs : List (Nat × Nat)) => (Array.range (min b.size (le b o[s]! 8))).map fun i => (fs.map fun x => le b (o[s]! + 8 + z * i + x.1) x.2).toArray
  let u := fun a n => (List.range n).map fun i => (a + 4 * i, 4); let w := v 1 56 ((0, 1) :: (2, 1) :: u 4 13); let one := fun s z => (v s z [(0, z)]).map (·[0]!)
  let X := one 2 4; let L := v 4 8 (u 0 2); let T := v 5 8 (u 0 2); let kc := (one 6 16).map Q.of; let mp := (one 7 16).map Q.of; let nn := fun (l : List Nat) => l.filter (· ≠ NOL)
  let mp := (Array.range (mp.size / 128)).map fun m => mp.extract (128 * m) (128 * m + 128); let cn := mp.map fun m => (mp.findIdx? (· = m)).getD 0
  let P : Prog := ⟨le b 0 4, mp, w.map fun x => if x[0]! = 2 then .pub x[3]! else if x[0]! ≠ 1 then .view cn[x[2]!]! (nn [x[5]!, x[6]!]) (nn [x[7]!, x[8]!]) else
      .sum kc[x[3]!]! ((List.range' x[9]! x[10]!).map (fun i => ((1 : Q), X[i]!)) ++ (List.range' x[11]! x[12]!).map fun i => (kc[(L[i]!)[1]!]!, (L[i]!)[0]!)) ((List.range' x[13]! x[14]!).map fun i => ((T[i]!)[0]!, (T[i]!)[1]!)),
    (one 3 4).toList, (v 8 48 (u 0 6 ++ [(32, 16)])).toList.map fun x => (nn [x[0]!, x[1]!, x[4]!], nn [x[2]!, x[3]!, x[5]!], Q.of x[6]!)⟩
  ⟨P, le b 12 4, le b 20 4, v 0 24 (u 0 4 ++ [(16, 8)]), w, v 8 48 (u 0 6), X, wus P, rfl⟩
variable (R : Raw) (b : ByteArray)
/-- word k < 4 of the item, the first 32 bytes of the record -/
def pub (k : Nat) : K := if k < 4 then .ofNat 64 (le b (8 * k) 8) else 0
def hop1 (h : Array Nat) (ln : Array K) : Array K := let d := h[1]!; let x := ln.getD h[2]! 0; let y := ln.getD h[3]! 0; let c := h[4]!
  if h[0]! = 0 then ln.setIfInBounds d (.ofNat 64 (le b h[2]! (c % 16)) ^^^ y) else if h[0]! = 1 then ln.setIfInBounds d (.ofNat 64 c ^^^ x ^^^ y)
  else if h[0]! = 3 ∧ x.getLsbD c then [0, 2, 4, 6].foldl (fun ln i => ln.swapIfInBounds (d + i) (h[3]! + i)) ln
  else if h[0]! = 5 then ln.setIfInBounds d (.ofNat 64 (c ^^^ x.toNat >>> (h[3]! % 64) % 1 <<< (h[3]! / 256))) else ln
abbrev Rec := Array (Option (List K × List K))
def ph1 (k : Array K → Rec → Bool) : List (Array Nat) → Array K → Rec → OP (List K) (List K) Bool
  | [], ln, rc => .ret (k ln rc)
  | h :: l, ln, rc => if h[0]! = 2 then let d := h[1]!; let x := (List.range 25).map fun i => ln.getD (50 * d + 2 * i) 0
      .ask x fun y => ph1 k l (y.zipIdx.foldl (fun ln z => ln.setIfInBounds (50 * d + 2 * z.2 + 1) z.1) ln) (rc.setIfInBounds d (some (x, y)))
    else if h[0]! = 4 ∧ (ln.getD h[2]! 0).toNat ≠ le b h[3]! 8 then .ret false else ph1 k l (hop1 b h ln) rc
def red (piv : List (Nat × Nat)) (x : Nat × Nat) : Nat × Nat := piv.foldl (fun x p => if x.1 ^^^ p.1 < x.1 then (x.1 ^^^ p.1, x.2 ^^^ p.2) else x) x
def ph2 (ln : Array K) : Array K × Array U := let s := (R.wU.zip R.raw).foldl (fun (s : Array K × Array U × Nat × List (Nat × Nat)) (x, r) => let (ln, val, pv) := s
    let pv := if r[0]! = 3 ∧ r[1]! = 2 ∧ pv.1 ≠ r[9]! then (r[9]!, (List.range 128).foldl (fun piv j =>
      (red piv (BitVec.toNat ((R.P.mp[R.emap]!)[j % 16]! * (val.getD R.X[r[9]! + j / 16]! .z).q), 1 <<< j) :: piv).mergeSort (·.1 ≥ ·.1)) []) else pv
    let ln := if r[0]! = 3 then
      let z := val.getD r[4]! .z
      let f := vw R.P.mp r[3]! (if r[1]! = 0 then z.q else if r[1]! = 1 then (Nat.repeat (fun (p : U × U) => let t := p.1.mul p.1; (t, p.2.mul t)) 127 (z, ⟨0, 1⟩)).2.q else Q.of (red pv.2 (BitVec.toNat z.q, 0)).2)
      (ln.setIfInBounds r[5]! (lo f)).setIfInBounds r[7]! (hi f) else ln
    let y := wvU (ln.getD · 0) (pub b) val x; (ln, val.push y, pv)) (ln, #[], NOL, [])
  (s.1, s.2.1)
def test (P : Prog) (W : Array WU) (ln pub : Nat → K) (val : Array U) (rc : Rec) : Bool := P.az.all (val.getD · .z = .z) && (P.fx.all fun r => q2 (xs ln r.1) (xs ln r.2.1) = r.2.2) &&
  ((List.range P.ncall).all fun c => match rc.getD c none with | some g => (List.range 25).all fun i => ln (50 * c + 2 * i) = g.1.getD i 0 ∧ ln (50 * c + 2 * i + 1) = g.2.getD i 0 | none => false) &&
  W.toList.zipIdx.all fun x => val.getD x.2 .z = wvU ln pub val x.1
/-- The check of a record (item, proof), as a program over the permutation -/
def check : OP (List K) (List K) Bool := if b.size ≠ R.rl then .ret false else
  ph1 b (fun ln rc => let s := ph2 R b ln; test R.P R.wU (s.1.getD · 0) (pub b) s.2 rc) R.hop.toList (Array.replicate 102400 0) (Array.replicate R.P.ncall none)
/-- a log of calls on states, seen on lists of lanes -/
def onL (B : KeccakPerm.S × KeccakPerm.S → Prop) (g : List K × List K) : Prop := B (fun i => g.1.getD i 0, fun i => g.2.getD i 0)
variable {R b} {L : List K × List K → Prop}
theorem ph1_ok {k} : ∀ l ln rc, (∀ c g, rc.getD c none = some g → L g) → (ph1 b k l ln rc).Runs L true → ∃ ln rc, (∀ c g, rc.getD c none = some g → L g) ∧ k ln rc = true
  | [], ln, rc, a, r => by unfold ph1 at r; generalize e : k ln rc = z at r; cases r; exact ⟨ln, rc, a, e⟩
  | h :: l, ln, rc, a, r => by
    unfold ph1 at r; split at r
    · cases r with | ask m r =>
      refine ph1_ok l _ _ (fun c g e => ?_) r
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at e
      split at e
      · split at e <;> cases e; exact m
      · exact a c g (by rwa [Array.getD_eq_getD_getElem?])
    · split at r
      · cases r
      · exact ph1_ok l _ _ a r
theorem check_ok {B} (r : (check R b).Runs (onL B) true) : ∃ ln val, R.P.Sat ln (pub b) val ∧ ∀ c < R.P.ncall, B (gate ln c) := by
  unfold check at r; split at r; cases r
  obtain ⟨ln, rc, a, t⟩ := ph1_ok _ _ _ (fun c g e => by rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at e; split at e <;> cases e) r
  simp only [test, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at t
  generalize ph2 R b ln = s at t
  refine ⟨_, fun i => (s.2.getD i .z).q, ⟨fun i x e => (congrArg U.q (t.2 (wu _ x, i) (List.mem_zipIdx_iff_getElem?.mpr (by rw [R.hw, wus, Array.getElem?_toList, Array.getElem?_map, e]; rfl)))).trans (wv_eq R.P _ _ _ x), fun i m => congrArg U.q (t.1.1.1 i m), t.1.1.2⟩, fun c l => ?_⟩
  have u := t.1.2 c l; split at u; swap; cases u
  simp only [List.all_eq_true, decide_eq_true_eq, List.mem_range] at u
  exact (congrArg B (Prod.ext (funext fun i => (u i i.2).1) (funext fun i => (u i i.2).2))).mpr (a _ _ ‹_›)
/-- the compiled check -/
def leafOk (R : Raw) (b : ByteArray) : Bool := (check R b).run KeccakPerm.kL
theorem leafOk_runs (h : leafOk R b = true) : (check R b).Runs (onL fun g => g.2 = KeccakPerm.f g.1) true := by
  rw [← h, leafOk]; generalize check R b = p
  induction p with
  | ret => exact .ret
  | ask x k ih => exact .ask (KeccakPerm.kL_f x) (ih _)
/-- cid: chains over the shape (entries 9, 10, 11 = network, branch, chain id; 13 = margin X), the circuit, the expanded circuit and, if network is set, both lengths -/
def chain (kind : Nat) (w : Nat → K) (n : Nat) (s : List K) : List K := (List.range ((n + 15) / 16)).foldl (fun s j =>
  (KeccakPerm.kL (s ++ (List.range' (16 * j) 16).map (fun i => if i < n then w i else 0) ++ [.ofNat 64 (j + kind <<< 32 + 0x9f <<< 56)])).take 4) s
def cid (sh : List Nat) (c x : ByteArray) : List K := let g := (sh.getD · 0); let f := fun b i => BitVec.ofNat 64 (le b (8 * i) 8)
  chain 0 (fun i => .ofNat 64 ((if i = 0 then c else x).size / 8)) (if g 9 = 0 then 0 else 2) <| chain 10 (f x) (x.size / 8) (chain 8 (f c) (c.size / 8) (chain 7 (fun i => .ofNat 64 ([0x4c4e, g 0, g 1, g 2, g 3, g 4, g 5, g 6, max 4 (g 13), c.size / 8, 24, g 7, 4 + 32 * (g 8 / 2 % 2 * 8 + g 8 / 8 * 2) + 512 * (g 8 / 4 % 2) + 1024 * g 12, g 9, g 10, g 11].getD i 0)) 16 [0, 0, 0, 0]))
#print axioms check_ok
end TowerProofs.KeccakPrograms.ByteWires
