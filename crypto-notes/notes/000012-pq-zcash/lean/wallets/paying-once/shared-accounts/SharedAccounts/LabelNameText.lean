import SharedAccounts.FoundingScenes
/-! Name under the label, lane text under lz (check 153); the fingerprint carries X. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
/-- the lane's side, as in the recursive design: nt words of terms; hi drops a label's low bytes; lz the digest of terms and keys; LK seed label terms; ok = check 74 on t, n, text; pr = Pair's test of terms -/
structure Txt (W : Type) where
  nt : Nat
  hi : W → W
  lz : List W → W
  LK : W → W → List W → W
  ok : U → Nat → List W → Bool
  pr : List W → Bool
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (KL : W → W × W) (d : Nat) (sd : W) (m : Mask W) (X : Txt W)
def lzOf (tx : List W) : W := o.H DomainTagNumber.acc (zero o :: o.num (7 : Nat) :: tx)
def lbOf (nm y : W) : W := o.H DomainTagNumber.acc [zero o, o.num (8 : Nat), nm, y]
/-- text = name, the hosts' word, then (if there is a lane) terms and a lane key a place; the first two open the label -/
def Txt.names (label : W) : List W → Bool | nm :: y :: _ => X.hi label == X.hi (lbOf o nm y) | _ => false
def Txt.dig (tx : List W) : W := if tx.length ≤ 2 then zero o else X.lz (tx.drop 2)
def Txt.terms (tx : List W) : List W := (tx.drop 2).take X.nt
/-- the device puts in its own lane key -/
def Jn.text (J : Jn W) (tx : List W) : List W := tx.set (2 + X.nt + J.p) (X.LK sd J.label (X.terms tx))
def Jn.withText (J : Jn W) (tx : List W) : Jn W := { J with lz := X.dig o (J.text sd X tx) }
def sealTx (A : W) (y : Op W) (tx : List W) : List W := tx.zipIdx.map fun w => m.x w.1 (sealPad o y.vf A (5 + 3 * y.lv.length + w.2))
def readTx (h : Hd W) (y : Op W) : List W := (List.range (if y.lz = zero o then 2 else 2 + X.nt + y.lv.length)).map fun j => let k := 5 + 3 * y.lv.length + j
  m.x ((m.post h.memo).getD k (zero o)) (sealPad o y.vf (h.As.getLastD (zero o)) k)
/-- check 153: the sealed text opens label and lz -/
def txOk (h : Hd W) (y : Op W) : Bool := X.names o y.label (readTx o m X h y) && y.lz == X.dig o (readTx o m X h y)
def pressFx (chk q b nk) := (pressFd o P KL d sd m chk q b nk).filter fun _ => P.off (.slot 153) || (opn o d m (findKey o sd) q.hd).all (txOk o m X q.hd)
end LedgerRules.ChainCircuits
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {D : List (Call W)} {d : Nat} {m : Mask W} {KL : W → W × W} {X : Txt W}
variable (o X) in
/-- no clash of two texts in the high bytes of the label -/
def NmInj (a b : List W) : Prop := ∀ l, X.names o l a = true → X.names o l b = true → a.take 2 = b.take 2
theorem NmInj.head {a b l} (h : NmInj o X a b) (x : X.names o l a = true) (y : X.names o l b = true) : a.head? = b.head? := by
  have := congrArg head? (h l x y); simpa [head?_take] using this
variable (o) in
def nmC (nm y : W) : Call W := (DomainTagNumber.acc, [zero o, o.num (8 : Nat), nm, y])
/-- listed calls whose values do not clash under hi give it -/
theorem Cx.nmInj (c : Cx o P D) {n y a n' y' b} (u : nmC o n y ∈ D) (v : nmC o n' y' ∈ D) (h : X.hi (lbOf o n y) = X.hi (lbOf o n' y') → lbOf o n y = lbOf o n' y') : NmInj o X (n :: y :: a) (n' :: y' :: b) := fun l p q => by
  simp only [Txt.names, beq_iff_eq] at p q
  simpa using (c.nc.args u v (h (p.symm.trans q))).2
def ups (f : W → W → W) (z : W) : Nat → List W → List W | 0, l => l | g + 1, l => ups f z g (AppendTrees.up f z l)
theorem root_ups (f : W → W → W) (z : W) (e) : ∀ g l, AppendTrees.root f z (e + g) l = AppendTrees.root f z e (ups f z g l)
  | 0, _ => rfl
  | g + 1, l => by rw [← Nat.add_assoc, AppendTrees.root_up, root_ups f z e g]; rfl
/-- equal words on the two screens: one address fingerprint, one X -/
theorem fp_link (c : Cx o P D) {t fp X fp' X'} (a : (t, [fp, X]) ∈ D) (b : (t, [fp', X']) ∈ D) (e : o.H t [fp, X] = o.H t [fp', X']) : fp = fp' ∧ X = X' := c.two a b e
end LedgerRules.Safe
namespace LedgerRules.Safe.SetupScenes
open LedgerRules.ChainCircuits List
set_option maxRecDepth 100000
/-- toy lane: two words of terms, the first 69 + t; keys distinct; Pair refuses a last term 1 -/
def XT : Txt Nat := ⟨2, (· / 256), lzOf o, fun s _ _ => 70 + s, fun t n l => l.head? == some (69 + t.toNat) && l.length == 2 + n && l.Nodup, (·.getLast? != some 1)⟩
def tx0 : List Nat := [70, 69, 71, 72, 81, 82, 83]
/-- the honest F with a text appended, true or junk in word j: does seed 12 press, and does it read the text back? a = 10: no lane -/
def txRun (off : Nat) (j : Nat) (a := 9) : Option Bool := do
  let tx := if a = 9 then tx0 else tx0.take 2
  let f := (← (← scene 0 a).Lf.getLast?).1; let y ← opn o 2 xm (findKey o 12) f.q.hd
  let q := { f.q with hd.memo := f.q.hd.memo ++ (sealTx o xm (f.q.hd.As.getLastD 0) y tx).set j 99 }
  let _ ← pressFx o (dev off) KL 2 12 xm XT chkO q f.b f.nk
  pure (readTx o xm XT q.hd y == tx)
theorem del_text : txRun 0 9 = some true ∧ txRun 0 9 10 = some true ∧ [0, 6].all (fun j => txRun 0 j == none && txRun 153 j == some false) = true := by decide +kernel
def txData : Option (Fp Nat × Op Nat × Jn Nat) := do
  let s ← scene 0 9; let f := (← s.Lf.getLast?).1; let y ← opn o 2 xm (findKey o 12) f.q.hd
  pure ({ f with q.hd.memo := f.q.hd.memo ++ sealTx o xm (f.q.hd.As.getLastD 0) y tx0 }, y, (← s.js.getLast?).2)
end LedgerRules.Safe.SetupScenes
#print axioms LedgerRules.Safe.Cx.nmInj
#print axioms LedgerRules.Safe.SetupScenes.del_text
