import TowerProofs.SealTopDefinitions
import TowerProofs.ReferenceTranscripts
import Std.Data.HashMap
/-! The native check of seal and top: a first pass only PROPOSES values, roots, nonces and paths from the bytes; the second makes every call and tests every instruction. Definitions only. -/
namespace TowerProofs.GSeal.ImagePinning
open TowerField Rows SlotProgramsModel ReferenceVerifier
abbrev P := OP In Out Bool
/-- the layout data of one statement (FStmt at x) -/
structure Ly where
  sid : D → In
  lh : ℕ
  (lst stm : List K)
  skip : ℕ
  (dp nw : ℕ → ℕ)
def _root_.TowerProofs.GSeal.FStmt.ly (N : FStmt) (x : N.X) : Ly := ⟨N.sid x, N.lh x, N.lst x, N.stm x, N.skip x, N.dp x, N.nw x⟩
def z4 : D := ⟨0, 0, 0, 0⟩
def dOf (d : List K) : D := ⟨d.getD 0 0, d.getD 1 0, d.getD 2 0, d.getD 3 0⟩
def mk (t : K) (cv : D) (d : List K) : In := ⟨cv, ⟨t, d.getD 8 0, d.getD 9 0, d.getD 10 0⟩, dOf d, dOf (d.drop 4)⟩
def nd (t : K) (cv a b : D) : In := ⟨cv, ⟨t, 0, 0, 0⟩, a, b⟩
@[macro_inline] def gd (c : Prop) [Decidable c] (p : P) : P := if c then p else .ret false
def posI (tv : ℕ → List (List Q) → Q) (ρ : ℕ → Q) (q : ℕ × LV) : ℕ := Nat.ofBits (fun i : Fin q.2.length => decide (den tv ρ (g q.2 i) = 1)) + 2 ^ q.2.length * q.1
/-! ### the verified pass -/
def lt : ℕ → ℕ → List K → (D → P) → P
  | 0, i, w, k => let z := nd (tg 6 0 0 0 0 i) (dOf w) (dOf (w.drop 4)) (dOf (w.drop 8)); gd (kind z = 6 ∧ tree z = 0 ∧ ht z = 0 ∧ ix z = i ∧ z.cv.l ++ w8 z = w) <| .ask z fun y => k y.lo
  | h + 1, i, w, k => let up := fun a b => let z := nd (tg 6 0 (h + 1) 0 0 i) z4 a b; gd (kind z = 6 ∧ tree z = 0 ∧ ht z = h + 1 ∧ ix z = i) <| .ask z fun y => k y.lo
    if w.length ≤ 12 * 2 ^ h then lt h (2 * i) w (up · z4) else lt h (2 * i) (w.take (12 * 2 ^ h)) fun a => lt h (2 * i + 1) (w.drop (12 * 2 ^ h)) (up a)
def fls (k : D → ℕ → List K → P) : ℕ → D → ℕ → List K → P
  | 0, st, ci, pe => k st ci pe
  | n + 1, st, ci, pe => let u := mk (tg 1 0 0 0 0 ci) st (pe.take 8); gd (kind u = 1 ∧ ix u = ci ∧ w8 u = pe.take 8) <| .ask u fun y => fls k n y.lo (ci + 1) (pe.drop 8)
def mor (ρ : ℕ → Q) (z : In) (v n : ℕ) (k : Unit → P) : ℕ → ℕ → P
  | 0, _ => k ()
  | m + 1, j => .ask (setJ z (j + 1)) fun y => gd (j < 255 ∧ ∀ t < 4, 1 + 4 * j + t < n → (toQ (y.lo.l ++ y.hi.l)).getD t 0 = ρ (v + (1 + 4 * j + t))) <| mor ρ z v n k m (j + 1)
def cl (l i : ℕ) (k : List K → D → P) : ℕ → List K → List K → D → P
  | 0, _, w, cv => k w cv
  | n + 1, d, w, cv => let z := mk (tg 4 l n 0 0 i) cv d; gd (kind z = 4 ∧ tree z = l ∧ ix z = i ∧ jj z = 0 ∧ ht z = n) <| .ask z fun y => cl l i k n (d.drop 11) (w ++ w11 z) y.lo
def col (l i : ℕ) (sd : D) (d : List K) (k : List K → D → P) : P := let n := (d.length - 1) / 11; let z := mk (tg 4 l n 1 0 i) sd d
  gd (kind z = 4 ∧ tree z = l ∧ ix z = i ∧ jj z ≠ 0 ∧ ht z = n) <| .ask z fun y => cl l i k n (d.drop 11) (w11 z) y.lo
def clb (l i : ℕ) (k : D → P) : ℕ → ℕ → List K → D → P
  | 0, _, _, c => k c
  | n + 1, h, s, c => let z := nd (tg 5 l (h + 1) 0 0 (i / 2 ^ (h + 1))) z4 (if i.testBit h then dOf s else c) (if i.testBit h then c else dOf s)
    gd (kind z = 5 ∧ tree z = l ∧ ht z = h + 1 ∧ ix z = i / 2 ^ (h + 1)) <| .ask z fun y => clb l i k n (h + 1) (s.drop 4) y.lo
instance (r k l h) : Decidable (Rt r k l h) := by unfold Rt; infer_instance
variable (L : Ly) (tv : ℕ → List (List Q) → Q) (ρ : ℕ → Q) (sd : D)
def qrs (l nw : ℕ) (r : In) (k : List (List K) → P) : List (ℕ × LV) → ℕ → List (List K) → P
  | [], _, a => k a
  | q :: qs, v, a => let i := posI tv ρ q; let c := fl (vals ρ v nw)
    col l i sd c fun w d => clb l i (fun e => gd (e = r.m0 ∧ i < 2 ^ L.dp l ∧ w.take (L.nw l) = c ∧ 0 < L.dp l ∧ Rt r 5 l (L.dp l)) <| qrs l nw r k qs (v + nw) a.tail) (L.dp l) 0 (a.headD []) d
def rootZ (st : D) (ci : ℕ) (d : D) (t : K) : In := nd (tg 9 0 0 0 0 ci) st d ⟨t, 0, 0, 0⟩
def endZ (st : D) (ci G : ℕ) (r u : List K) : In := mk (tg 2 0 0 0 G ci) st ((r ++ [0, 0, 0, 0, 0, 0]).take 6 ++ u)
def pad (pe : List K) : List K := List.replicate ((8 - pe.length % 8) % 8) 0
/-- a = proposals (roots, nonces, lag words, siblings) in the order of use -/
def go : List ReferenceVerifier.Ins → List (List K) → D → ℕ → List K → List In → ℕ → P
  | [], _, _, _, _, _, nr => .ret (2 ≤ nr)
  | .snd v n :: l, a, st, ci, pe, rts, nr => go l a st ci (pe ++ fl (vals ρ v n)) rts nr
  | .lag n :: l, a, st, ci, pe, rts, nr => gd ((a.headD []).length = 2 * n) <| go l a.tail st ci (pe ++ a.headD []) rts nr
  | .stm u v n :: l, a, st, ci, pe, rts, nr => gd (u = 1 ∧ nr = 1 ∧ (a.headD []).length = L.skip ∧ toQ L.stm = vals ρ v n) <| go l a.tail st ci (pe ++ a.headD []) rts 2
  | .com :: l, a, st, ci, pe, rts, nr => fls (fun st ci r => let z := rootZ st ci (dOf (a.headD [])) (tg 5 rts.length (L.dp rts.length) 0 0 0)
      gd (nr ≠ 1 ∧ r = [] ∧ kind z = 9 ∧ ix z = ci) <| .ask z fun y => go l a.tail y.lo (ci + 1) [] (rts ++ [z]) (nr + 1)) ((pe.length + 7) / 8) st ci (pe ++ pad pe)
  | .coin e v n :: l, a, st, ci, pe, rts, nr => fls (fun st ci r => let z := endZ st ci e r (a.headD [])
      gd (kind z = 2 ∧ jj z = 0 ∧ ix z = ci ∧ (w8 z).take r.length = r) <| .ask z fun y => gd ((∀ i < e, (q2 y.hi.c y.hi.d).bit i = false) ∧ q2 y.hi.a y.hi.b = ρ v) <|
        mor ρ z v n (fun _ => go l a.tail y.lo (ci + 1) [] rts nr) ((n + 2) / 4) 0) (pe.length / 8) st ci pe
  | .opn t nw qs v :: l, a, st, ci, pe, rts, nr => match rts[t - 1]? with
    | some r => gd (t ≠ 1 ∧ 2 ≤ nr) <| qrs L tv ρ sd (t - 1) nw r (fun a => go l a st ci pe rts nr) qs v a
    | none => .ret false
  | .chk _ :: l, a, st, ci, pe, rts, nr | .nz _ :: l, a, st, ci, pe, rts, nr => go l a st ci pe rts nr
/-! ### the proposing pass: any program in the monad M -/
structure M (α : Type) where
  run : (α → P) → P
  ok : ∀ B k, (run k).Runs B true → ∃ a, (k a).Runs B true
instance : Monad M where
  pure a := ⟨fun k => k a, fun _ _ h => ⟨a, h⟩⟩
  bind x f := ⟨fun k => x.run fun a => (f a).run k, fun B k h => have ⟨a, h⟩ := x.ok B _ h; (f a).ok B k h⟩
def call (z : In) : M Out := ⟨.ask z, fun _ _ h => by cases h with | ask _ h => exact ⟨_, h⟩⟩
def need (c : Bool) : M Unit := ⟨fun k => if c then k () else .ret false, fun _ _ h => by split at h; exacts [⟨_, h⟩, nomatch h]⟩
def le (b : ByteArray) (o : ℕ) : ℕ → UInt64
  | 0 => 0
  | n + 1 => (b.get! o).toUInt64 ||| le b (o + 1) n <<< 8
def lanes (b : ByteArray) (o n : ℕ) : List K := (List.range n).map fun i => (le b (o + 8 * i) 8).toBitVec
def absorb (st : D) (ci : ℕ) (pe : List K) : M (D × ℕ × List K) := do
  let mut s := (st, ci, pe)
  for _ in [0:pe.length / 8] do s := ((← call (mk (tg 1 0 0 0 0 s.2.1) s.1 (s.2.2.take 8))).lo, s.2.1 + 1, s.2.2.drop 8)
  return s
/-- wire rules: bytes of a nonce, an all-ones nonce is followed by 4 bytes, columns of a level (absent nodes are zero and not sent) -/
structure Wr where
  nb : ℕ → ℕ
  esc : Bool
  n : ℕ → ℕ
/-- distinct columns in rising order, then the missing siblings height by height; gives the bytes read, the columns and all nodes -/
def opens (b : ByteArray) (N o l nw : ℕ) (ps : List ℕ) : M (ℕ × Std.HashMap ℕ (List K) × Std.HashMap (ℕ × ℕ) D) := do
  let mut o := o; let mut cs : Std.HashMap ℕ (List K) := {}; let mut ns : Std.HashMap (ℕ × ℕ) D := {}; let mut u := (ps.mergeSort (· ≤ ·)).eraseReps
  for i in u do
    let c := lanes b o (2 * nw); o := o + 16 * nw; let n := (2 * nw - 1) / 11; let mut d := sd
    for k in [0:n + 1] do d := (← call (mk (tg 4 l (n - k) (k = 0 : Bool).toNat 0 i) d (c.drop (11 * k)))).lo
    cs := cs.insert i c; ns := ns.insert (0, i) d
  for h in [0:L.dp l] do
    u := (u.map (· / 2)).eraseReps
    for i in u do
      for j in [2 * i, 2 * i + 1] do if !ns.contains (h, j) && j <<< h < N then ns := ns.insert (h, j) (dOf (lanes b o 4)); o := o + 32
      ns := ns.insert (h + 1, i) (← call (nd (tg 5 l (h + 1) 0 0 i) z4 (ns.getD (h, 2 * i) z4) (ns.getD (h, 2 * i + 1) z4))).lo
  return (o, cs, ns)
/-- bytes of a nonce -/
def nbA (e : ℕ) : ℕ := if e = 0 then 0 else if e ≤ 10 then 2 else if e ≤ 18 then 3 else 4
def parse (w : Wr) (ref : List ReferenceVerifier.Ins) (b : ByteArray) : M (Array Q × List (List K)) := do
  let mut r : Array Q := #[]; let mut a : Array (List K) := #[]; let mut o := 0; let mut s : D × ℕ × List K := (sd, 0, []); let mut nr := 0; let mut lg := 0
  for i in ref do
    match i with
    | .snd _ n => let y := lanes b o (2 * n); o := o + 16 * n; r := r ++ toQ y; s := (s.1, s.2.1, s.2.2 ++ y)
    | .lag n | .stm _ _ n =>
      let k := if let .lag _ := i then n else L.skip / 2; let y := fl ((List.range' lg k).map Q.of); lg := lg + k; a := a.push y; s := (s.1, s.2.1, s.2.2 ++ y)
      if let .stm .. := i then r := r ++ toQ L.stm
    | .com => let d := lanes b o 4; o := o + 32; a := a.push d; s ← absorb s.1 s.2.1 (s.2.2 ++ pad s.2.2); s := ((← call (rootZ s.1 s.2.1 (dOf d) (tg 5 nr (L.dp nr) 0 0 0))).lo, s.2.1 + 1, []); nr := nr + 1
    | .coin e _ n =>
      s ← absorb s.1 s.2.1 s.2.2; let k := w.nb e; let mut c := le b o k; o := o + k
      if w.esc ∧ k < 4 ∧ c.toNat + 1 = 256 ^ k then c := le b o 4; o := o + 4; need (256 ^ k ≤ c.toNat + 1)
      let u := [c.toBitVec]; a := a.push u
      let z := endZ s.1 s.2.1 e s.2.2 u; let y ← call z; need (y.hi.c.toNat % 2 ^ e = 0 ∧ o ≤ b.size); r := r.push (q2 y.hi.a y.hi.b); s := (y.lo, s.2.1 + 1, [])
      for j in [0:(n + 2) / 4] do let y ← call (setJ z (j + 1)); r := r ++ (toQ (y.lo.l ++ y.hi.l)).take (n - 1 - 4 * j)
    | .opn t nw qs _ =>
      let ps := qs.map (posI tv (r.getD · 0)); let x ← opens L sd b (w.n (t - 1)) o (t - 1) nw ps; o := x.1
      for p in ps do r := r ++ toQ (x.2.1.getD p []); a := a.push ((List.range (L.dp (t - 1))).flatMap fun h => (x.2.2.getD (h, (p >>> h) ^^^ 1) z4).l)
    | _ => pure ()
  need (o = b.size); return (r, a.toList)
/-- The check; test = the equations of ref on the values -/
def checkRef (nb : Wr) (test : (ℕ → Q) → Bool) (ref : List ReferenceVerifier.Ins) (b : ByteArray) : P := lt L.lh 0 L.lst fun d => .ask (L.sid d) fun y =>
  (parse L tv y.lo nb ref b).run fun x => gd (test (x.1.getD · 0)) <| go L tv (x.1.getD · 0) y.lo ref x.2 y.lo 0 [] [] 0
end TowerProofs.GSeal.ImagePinning
