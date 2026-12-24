import CircuitFiles.Definitions
/-! The mechanical check of a circuit against a plan. Definitions. -/
namespace NodeHiding.Files
open TowerField
def coef (l : Lc) (c : ℕ) : T := ((l.filter (·.1 = c)).map Prod.snd).foldr fadd T.zero
/-- the form reads only good columns, once equal columns are added up -/
def on (good : ℕ → Bool) (l : Lc) : Bool := l.all fun e => good e.1 || coef l e.1 = T.zero
def same (l l' : Lc) : Bool := on (fun _ => false) (l ++ l')
def pure (l : Lc) : Bool := l.all fun e => e.2.c1 = 0 ∧ e.2.c2 = 0
def rest (k : Con) (o : List ℕ) : Lc := k.c.filter (·.1 ∉ o)
def forms (k : Con) (o : List ℕ) : List Lc := rest k o :: k.ps.flatMap fun p => [p.1, p.2]
/-- k is the product a b = c -/
def isMul (k : Con) (a b c : Lc) : Bool := match k.ps with
  | [p] => same p.1 a && same p.2 b && same k.c c
  | _ => false

/-- every bit constraint that reads a changed word defines a bit from earlier ones, or is switched off -/
def Fill.ok (kl : ℕ → ℕ → List ℕ) (f : Fill) : Bool :=
  (List.range f.rows.size).all (fun m => let p := f.rows.getD m (0, 0)
    (kl 0 p.1 ++ kl 1 p.1 ++ (kl 2 p.1).erase p.2).all (f.bt.getD · 0 ≤ m)) &&
  (List.range 16384).all fun r => let a := kl 0 r; let b := kl 1 r; let c := kl 2 r; let m := f.at'.getD r 0; let p := f.rows.getD m (0, 0)
    (a ++ b ++ c).all (fun y => y % 256 ∉ f.chg) ||
    (c = [] && (a = [] || f.zero.any fun i => a = [256 * i + 167])) ||
    (m < f.rows.size && p.1 = r && p.2 ∈ c && f.bt.getD p.2 0 = m + 1 &&
      (a ++ b ++ c).all fun y => y % 256 ∈ f.outs || (y % 256 ∈ f.ins && f.bt.getD y 0 = 0))

namespace Plan
variable (P : Plan) (kl : ℕ → ℕ → List ℕ) (G : ℕ → ℕ → Lc)
def srcIns : Src → List ℕ
  | .pad _ => []
  | .msg _ e => (P.weight.ps.flatMap fun p => cols p.2) ++ (List.range e).flatMap fun i => cols (P.pt i)
  | .val => (List.range P.n).flatMap fun i => cols (P.pt i)
def ins : Step → List ℕ
  | .solve k o => (forms k o).flatMap cols
  | .block u i => (P.fill i).ins.map (256 * u + ·)
  | .elt _ s => P.srcIns s
  | .word _ => []
def all (f : ℕ → Bool) : Bool := (List.range P.steps.size).all f
/-- each step reads earlier words, and a constraint can be solved for the words it is to define -/
def stepsOk : Bool := P.all fun m => (P.ins (P.step m)).all (P.tm · ≤ m) && match P.step m with
  | .solve k o => o.all (P.tm · = m + 1) && o.Nodup && (k.c.filter (·.1 ∈ o)).isPerm (tri o) &&
      (o.length = 3 || (o.length = 1 && (forms k o).all pure))
  | _ => true
/-- the step that writes c -/
def by' (c : ℕ) : Option Step := if 0 < P.tm c ∧ P.tm c ≤ P.steps.size then some (P.step (P.tm c - 1)) else none
def solved (k : Con) : Bool := k.cols.any fun c => match P.by' c with | some (.solve k' _) => k' = k | _ => false
def con (c : ℕ) : Con := match P.by' c with | some (.solve k _) => k | _ => ⟨[], []⟩
def wrote (l : List ℕ) (s : Src) : Bool := l.length = 3 && l.Nodup && l.all (P.by' · = some (.elt l s))
/-- every constraint lies in the table, and reads no changed word, or is solved, or is the last assertion of the fold -/
def rowsOk : Bool := (List.range 3).all fun kind => (List.range 16384).all fun r => let k := row G kind r
  k.cols.all (· < 1032192) && (parts k).all fun k => P.Free k || P.solved k || k = P.final
/-- word c is the constant a.2.2, by a free or solved constraint in row a.2.1 of kind a.1, or by the solved constraint that writes c -/
def const (c : ℕ) (a : ℕ × ℕ × K) : Bool := let f := fun k : Con => k.ps = [] && same k.c [(c, kT 1), (168, kT a.2.2)]
  (a.1 < 3 && a.2.1 < 16384 && (parts (row G a.1 a.2.1)).any fun k => f k && (P.Free k || P.solved k)) || (f (P.con c) && P.solved (P.con c))
def blocksOk : Bool := (List.range P.fills.size).all (fun i => (P.fill i).ok kl) &&
  ((List.range 3).all fun q => (List.range 16384).all fun r => (kl q r).all (· < 16384)) &&
  (List.range 4032).all fun u => (List.range 256).all (fun j => P.tm (256 * u + j) = 0) || let m := P.bstep u
    m < P.steps.size && match P.step m with
    | .block u' i => let f := P.fill i
      u' = u && i < P.fills.size && (List.range 256).all (fun j => P.tm (256 * u + j) = 0 || j ∈ f.chg) && f.outs.all (fun j => P.tm (256 * u + j) = m + 1) &&
      (f.zero = [] || (P.const G (256 * u + 167) (P.mode u) && f.zero.all fun i => i < 64 && !(P.mode u).2.2.getLsbD i))
    | _ => false
def shapeOk : Bool := P.tm 168 = 0 && (List.range P.tms.size).all fun c => P.tm c = 0 || (c % 256 < 208 && c / 256 < 3904)

/-! Two runs agree on the words of labelled steps, if they agree on the granted words gr, and their difference is
the same at c and at r c. -/
def good (gr lab : ℕ → Bool) (m c : ℕ) : Bool := gr c || (0 < P.tm c && P.tm c ≤ m && lab (P.tm c - 1))
def formOk (r : ℕ → ℕ) (g : ℕ → Bool) (l : Lc) : Bool := on g (l.map fun e => (r e.1, e.2))
def agrees (r : ℕ → ℕ) (gr lab : ℕ → Bool) (env : Bool) (m : ℕ) : Bool := match P.step m with
  | .solve k o => (forms k o).all (formOk r (P.good gr lab m))
  | .block u i => (P.ins (.block u i)).all fun c => P.good gr lab m (r c)
  | .elt _ (.pad _) | .word _ => false
  | .elt _ s => env && (P.srcIns s).all fun c => P.good gr lab m (r c)
def labels (r : ℕ → ℕ) (gr : ℕ → Bool) (env : Bool) : Array Bool :=
  (List.range P.steps.size).foldl (fun a m => a.push (P.agrees r gr (a.getD · false) env m)) #[]
def shows (r : ℕ → ℕ) (gr : ℕ → Bool) (env : Bool) (goal : List ℕ) : Bool :=
  let a := P.labels r gr env; let lab := fun m => m < P.steps.size && a.getD m false
  P.all (fun m => !lab m || P.agrees r gr lab env m) && goal.all (P.good gr lab P.steps.size)
def chs : List ℕ := (List.range P.n).flatMap P.ch
/-- Besides unchanged words, the digest of the pads reads only them, their commitment only y and the salt, and the challenges
read the pads only through earlier entries of the point; the public words and the accumulator read only the statement, the point and its value. -/
def flowOk : Bool := let free := fun c => P.tm c == 0; let key := fun c => free c || c ∈ P.κ ++ P.k ++ P.d
  P.shows id (fun c => free c || (P.pad c).isSome) false P.a && P.shows id (fun c => free c || c ∈ P.y ++ P.salt) false P.d &&
  P.shows id (fun c => key c || (P.pad c).isSome) true P.chs && P.shows P.ren key true P.chs &&
  P.shows P.ren (· ∈ 168 :: P.st ++ P.v) false (List.range' 168 8 ++ P.acc)
def drawsOk : Bool := (P.n = 0 || P.κ.length = 11 && P.k.length = 4 && P.salt.length = 8 && P.a.length = 4 && P.y.length = 4 && P.d.length = 4 &&
  (List.range 23).all (fun i => P.by' ((P.κ ++ P.k ++ P.salt).getD i 0) = some (.word i)) &&
  (List.range 4).all (fun q => let k := P.con (P.y.getD q 0)
    P.solved k && k.ps = (List.range 8).map (fun i => ([(P.κ.getD (q + i) 0, kT 1)], [(P.salt.getD i 0, kT 1)])) &&
    same k.c [(P.y.getD q 0, kT 1), (P.a.getD q 0, kT 1), (P.k.getD q 0, kT 1)])) &&
  P.st.length = 10 && P.st.all (P.tm · = 0)

/-! The weights are multilinear in the point. -/
def still (c : ℕ) : Bool := P.pad c = none && (P.tm c = 0 || P.mask (P.tm c - 1) = none)
def atom (m c : ℕ) : Option (Lc × ℕ) := match P.pad c, P.by' c, P.mask (P.tm c - 1) with
  | some (e, 0), _, _ => some (tri (P.pi e), 2 ^ e)
  | none, some (.solve _ o), some μ => if P.tm c ≤ m ∧ o.head? = some c then some (tri o, μ) else none
  | _, _, _ => none
def atoms (m : ℕ) (l : Lc) : List (T × Lc × ℕ) := l.filterMap fun e => (P.atom m e.1).map (e.2, ·)
def deg (m : ℕ) (l : Lc) : ℕ := ((P.atoms m l).map (·.2.2)).foldr (· ||| ·) 0
def linear (m : ℕ) (l : Lc) : Bool := on P.still (l ++ (P.atoms m l).flatMap fun a => a.2.1.map fun e => (e.1, fmul a.1 e.2))
def weightsOk : Bool := let N := P.steps.size; let lab := fun m => (P.mask m).isSome; let free := fun c => P.tm c == 0
  P.masks.size ≤ N && P.all (fun m => match P.mask m, P.step m with
    | none, _ => true
    | some μ, .solve k o => o.length = 3 && (forms k o).all (fun l => P.linear m l && P.deg m l ||| μ = μ) &&
        k.ps.all (fun p => P.deg m p.1 &&& P.deg m p.2 = 0) && P.agrees P.ren free lab false m
    | _, _ => false) &&
  P.weight.ps.all fun p => P.linear N p.1 && formOk P.ren (P.good free lab N) p.1
/-- the claims, the rounds and the last assertion; a circuit without slots has none, and holds the value at the point 0 -/
def foldOk : Bool := ((P.final = ⟨[], []⟩ && P.n = 0) || P.solved P.claim && P.solved P.weight && same P.claim.c (tri (P.t 0)) && same P.weight.c (tri P.s) &&
  P.claim.ps.map Prod.snd = P.weight.ps.map Prod.snd && P.claim.ps.all (fun p => (cols p.1).all (P.tm · = 0)) &&
  isMul P.final (tri P.s) (tri P.v) (tri (P.t P.n))) && P.wrote P.v .val &&
  (List.range P.n).all fun e => let a := P.con ((P.u e).headD 0); let b := P.con ((P.t (e + 1)).headD 0)
    P.wrote (P.pi e) (.pad e) && (P.ch e).length = 3 && (P.ch e).all P.still && P.wrote (P.e0 e) (.msg false e) && P.wrote (P.e1 e) (.msg true e) &&
    P.solved a && isMul a (P.pt e) (tri (P.e1 e)) (tri (P.u e) ++ tri (P.t e) ++ tri (P.e1 e)) &&
    P.solved b && isMul b (P.pt e) (tri (P.u e)) (tri (P.t (e + 1)) ++ tri (P.e0 e))

/-- Each changed word is defined by a constraint of the circuit, or holds a draw, a message or the value, or is word 167
of the first block, which is set to 0. -/
def onlyOk : Bool := P.all (fun m => match P.step m with
    | .solve k _ => k = ⟨[], [(167, kT 1)]⟩ || ((P.place m).1 < 3 && (P.place m).2 < 16384 && k ∈ parts (row G (P.place m).1 (P.place m).2))
    | .block u _ => u < 4032
    | _ => true) &&
  (List.range P.fills.size).all (fun i => let f := P.fill i; f.outs.all fun j => j < 256 && (List.range 64).all fun b =>
    let m := f.bt.getD (256 * b + j) 0; let p := f.rows.getD (m - 1) (0, 0)
    0 < m && m ≤ f.rows.size && p.2 = 256 * b + j && p.1 < 16384 && p.2 ∈ kl 2 p.1 &&
      (kl 0 p.1 ++ kl 1 p.1 ++ (kl 2 p.1).erase p.2).all fun y => y % 256 ∈ f.outs || (y % 256 ∈ f.ins && f.bt.getD y 0 = 0)) &&
  (List.range P.tms.size).all fun c => P.tm c = 0 || match P.by' c with
    | some (.solve _ o) => c ∈ o
    | some (.block u i) => c / 256 = u && i < P.fills.size && c % 256 ∈ (P.fill i).outs
    | some _ => true
    | none => false

/-- The check. -/
def ok : Bool := P.stepsOk && P.rowsOk G && P.blocksOk kl G && P.shapeOk && P.flowOk && P.drawsOk && P.weightsOk && P.foldOk && P.onlyOk kl G
end Plan

def look {α} (A : Array (Array α)) (f : ℕ → ℕ → α) (q r : ℕ) : α := match (A.getD q #[])[r]? with | some x => x | none => f q r
def tab {α} (a n : ℕ) (f : ℕ → ℕ → α) : Array (Array α) := (Array.range a).map fun q => (Array.range n).map (f q)
open CompiledCircuits in
/-- row R of matrix s with the columns as stored, counted from the start of the table -/
def stored (b : ByteArray) (O : Array ℕ) (s R : ℕ) : Lc := let k := 2 ^ min (wd b 4) 13; let n := wd b O[s]! * k
  let f := fun o r y => let a := if r = 0 then 0 else wd b (o + 1 + r)
    (List.range' a (min (wd b (o + 2 + r) - a) b.size)).map fun i => let p := o + 2 + wd b o + 4 * i; let x := wd b p
      (if x / 256 < wd b 5 then x else x + 256 * y, (⟨.ofNat 64 (wd b (p + 1)), .ofNat 64 (wd b (p + 2)), .ofNat 64 (wd b (p + 3))⟩ : T))
  if R < n then f O[s]! (R / k) (R % k) else if R - n < wd b O[32 + s]! then f O[32 + s]! (R - n) 0 else []
open RecursiveVerifier.ProductDecider CompiledCircuits in
/-- The check on the block file k and the circuit file b, with the rows read once: the zone has 64 blocks, no matrix has more than 2^14 rows,
the stored columns lie outside the zone, and the plan fits. -/
def okFile (k b : ByteArray) (P : Plan) : Bool := let O := offs b
  let G := fun q r => if q < 32 then matC b O (2 ^ min (wd b 4) 13) q r else []
  wd b 1 = 64 && ((List.range 32).all fun q => nrow b O q ≤ 16384 && (List.range 16384).all fun r => stored b O q r = (G q r).map fun e => (e.1 + 16384, e.2)) &&
  P.ok (look (tab 3 16384 (kr k)) (kr k)) (look (tab 32 16384 G) G)
end NodeHiding.Files
