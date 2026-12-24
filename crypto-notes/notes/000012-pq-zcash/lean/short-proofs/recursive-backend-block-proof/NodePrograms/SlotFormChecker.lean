import NodePrograms.SealProgramDefinition
import TowerProofs.SlotPrograms
/-! Checker: a program U of the program layer implies a slot-form client program L.  Polynomials in atoms 4096 w + view. -/
namespace NodeLayerPrograms
open TowerProofs TowerProofs.Q
abbrev Po := List (List Nat × Q)
def pmul (p q : Po) : Po := p.flatMap fun a => q.map fun b => (a.1.merge b.1, a.2 * b.2)
def psc (c : Q) (p : Po) : Po := p.map fun a => (a.1, c * a.2)
def mrg (e : List Nat × Q) : Po → Po
  | [] => if e.2 = 0 then [] else [e]
  | f :: l => if e.1 = f.1 then mrg (e.1, e.2 + f.2) l else if e.2 = 0 then mrg f l else e :: mrg f l
def pnf (l : Po) : Po := match l.mergeSort (fun a b => !b.1.lex a.1) with
  | [] => []
  | e :: l => mrg e l
variable (U : Pg) (L : SlotProgramsModel.Prog) (X : Nat → Option Po)
def xp (u : Nat) : Po := if u = 0 then [([], 1)] else (X u).getD [([4096 * u], 1)]
def fU (f : Nat) : Po := pnf (U.fo[f]!.flatMap fun e => psc U.co[e.2.2]! (if e.2.1 = 0 then xp X e.1 else [([4096 * e.1 + e.2.1], 1)]))
def rowU (r : Nat) : Po := (U.ro[r]?).elim [] fun r => pnf ((r.1.flatMap fun p => pmul (fU U X p.1) (fU U X p.2)) ++ fU U X r.2)
/-- hints: place n is word al n of U, or the polynomial ψ n; vm maps views -/
structure Hs where
  (al vm dr rm cm : Nat → Nat)
  ψ : Nat → Po
  pick : Po → List ((List Nat × Q) × Nat)
variable (h : Hs) (nt : Nat)
def phi (n : Nat) : Po := if 52 ≤ n % 4096 then (if n % 4096 = 52 then [([], 1)] else []) else if h.al n ≠ 0 then xp X (h.al n) else h.ψ n
def con (p : Po) : Q := (p.map (·.2)).sum
def vok (v : Nat) : Bool := decide (nt < h.vm v ∧ h.vm v < 4096) && (List.range 128).all fun i => (U.vw[h.vm v]!)[i]! = (L.view.getD v #[]).getD i 0
def isC (n : Nat) : Bool := (phi X h n).all (·.1 = [])
def fL (f : Nat) : Po := pnf ((L.form.getD f []).flatMap fun e => psc e.2.2 (if e.2.1 = 0 then phi X h e.1 else
  if isC X h e.1 then [([], SlotProgramsModel.ap L.view e.2.1 (con (phi X h e.1)))] else [([4096 * h.al e.1 + h.vm e.2.1], 1)]))
def rowL (r : List Nat) : Po := pnf (r.flatMap fun p => pmul (fL L X h (L.sa.getD p 0)) (fL L X h (L.sb.getD p 0)) ++ fL L X h (L.sc.getD p 0))
def cp (c g : Nat) : Nat := c / 2 * 4096 + 2 * g + c % 2
/-- the BLAKE3 compression map of the client rows -/
def E (x : Rows.In) : Rows.Out := let s := RowChecker.unflat (BlakeCompression.rounds 7 (RowChecker.flat (x.cv.l ++ x.ct.l)) (RowChecker.flat (x.m0.l ++ x.m1.l))); ⟨.of (s.getD · 0) 0, .of (s.getD · 0) 4⟩
def Call (w : Nat → Q) (d : Rows.D) : Prop := E ⟨SlotProgramsModel.d2 (w 0) (w 1), d, SlotProgramsModel.d2 (w 2) (w 3), SlotProgramsModel.d2 (w 4) (w 5)⟩ = ⟨SlotProgramsModel.d2 (w 6) (w 7), SlotProgramsModel.d2 (w 8) (w 9)⟩
instance (w d) : Decidable (Call w d) := by unfold Call; infer_instance
def callOk (c : Nat) : Bool := (L.ct[SlotProgramsModel.ctq L.inb c]?).all fun d => match U.ca[h.cm c]? with
  | some x => (List.range 10).all (fun g => h.al (cp c g) = x[g]! ∧ x[g]! ≠ 0) && d = ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, (ctr U x).1, (ctr U x).2⟩
  | none => (List.range 10).all (fun g => isC X h (cp c g)) && Call (fun g => con (phi X h (cp c g))) d
def defOk (u : Nat) : Bool := (X u).all fun p => rowU U (fun v => if v < u then X v else none) (h.dr u) = pnf (([4096 * u], 1) :: p)
/-- add multiples of rows of U -/
def red : Nat → Po → Po
  | 0, p => p
  | n + 1, p => if p = [] then p else red n (pnf (p ++ (h.pick p).flatMap fun t => pmul [t.1] (rowU U X t.2)))
def rest (r : List Nat) : Po := let p := rowL L X h r; if p = [] then p else red U X h 5 (pnf (p ++ rowU U X (h.rm (r.headD 0))))
def rowOk (r : List Nat) : Bool := rest U L X h r = []
/-- A = expansions of words of U; views 1..nt of U (the tables) are not read -/
def sub (A : Array (Option Po)) : Bool := let X := fun u => A.getD u none; let ok := (Array.range 4096).map (vok U L h nt)
  same (view U 0) id && same (SlotProgramsModel.ap L.view 0) id && U.fo.all (·.all (·.2.1 < 4096)) && (List.range A.size).all (defOk U X h) &&
  L.form.all (·.all fun e => e.2.1 = 0 || isC X h e.1 || decide (e.1 % 4096 < 52 ∧ h.al e.1 ≠ 0) && ok.getD e.2.1 false) &&
  L.rows.all (rowOk U L X h) && (List.range (2 ^ L.inb * (L.ct.size / 128 + 1) * 2)).all (callOk U L X h)
/-! U's own rows: slot i < n lifts by call c1 + i, and idle calls may follow; hints: bit views bv, words xw (i, t) = x, y, u, z, u', z', rows fr -/
variable (c1 n la lb nl : Nat) (h0 h1 : Q) (bv : Nat → Nat) (xw : Nat → Nat → Nat) (fr : Po → Nat)
def wv (w : Nat) : Po := xp (fun _ => none) w
def bp (w b : Nat) : Po := if bv b = 0 then [] else [([4096 * w + bv b], 1)]
def mo (a : Po) (w o : Nat) : Nat → Po
  | 0 => a
  | j + 1 => pmul (mo a w o j) (([], 1) :: psc (of (2 ^ 2 ^ j) + 1) (bp bv w (o + j)))
def hasP (p : Po) : Bool := let q := pnf p; rowU U (fun _ => none) (fr q) = q
def lookOk (lv : Po) (w a s u z t nk : Nat) (d : List Nat) : Bool := pnf (xp X u) = pnf (mo bv [([], 1)] w a 7) && pnf (xp X z) = pnf (mo bv lv w (a + 7) s) &&
  (List.range d.length).all fun j => hasP U fr (pmul lv (wv d[j]!) ++ (List.range nk).flatMap fun k => pmul (bp bv z k) [([4096 * u + (t + d.length * k + j)], 1)])
def slotOk (i : Nat) : Bool := let x := U.ca[c1 + i]!; let a := i % 8 * 16; let lv := bp bv (xw i 0) (a + 15); let s := nl + 1 + 4 * i
  ctr U x = (0, 0x0a00000040#64) && hasP U fr (wv x[0]! ++ [([], h0)]) && hasP U fr (wv x[1]! ++ [([], h1)]) &&
  hasP U fr (wv x[6]! ++ wv x[8]! ++ wv s) && hasP U fr (wv x[7]! ++ wv x[9]! ++ wv (s + 1)) &&
  lookOk U X bv fr lv (xw i 1) a lb (xw i 2) (xw i 3) (1 + 2 * 2 ^ la) nl [x[2]!, x[3]!, s + 2, s + 3] &&
  lookOk U X bv fr lv (xw i 0) a la (xw i 4) (xw i 5) 1 (2 ^ la) [x[4]!, x[5]!]
/-- 2^la ≤ 128 anchors, nl ≤ 128 list places -/
def lift (A : Array (Option Po)) : Bool := let X := fun u => A.getD u none
  same (view U 0) id && U.fo.all (·.all (·.2.1 < 4096)) && (List.range A.size).all (defOk U X h) && decide (c1 + n ≤ U.ca.size ∧ la ≤ 7 ∧ lb ≤ 7 ∧ nl ≤ 128) &&
  (List.range 128).all (fun b => decide (bv b = 0 ∧ nl ≤ b ∧ 2 ^ la ≤ b) || decide (nt < bv b ∧ bv b < 4096) && same (view U (bv b)) fun x => if x.bit b then 1 else 0) &&
  (List.range n).all (slotOk U X c1 la lb nl h0 h1 bv xw fr) &&
  (List.range nl).all fun k => hasP U fr (((List.range n).flatMap fun i => pmul (bp bv (xw i 3) k) (wv (xw i 2))) ++ wv (k + 1))
end NodeLayerPrograms
