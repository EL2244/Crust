import TowerProofs.FastFieldTest
import TowerProofs.Blake2bInstance
/-! The same check under a function G, faster on long lists: the list tree on an array, in tasks; the statement's words made once; positions read off sparse views. -/
namespace TowerProofs.GSeal.ImagePinning
open TowerField Rows SlotProgramsModel ReferenceVerifier
def aplF (M : Array Q) (x : Q) : ℕ → Q
  | 0 => 0
  | n + 1 => if M.getD n 0 = 0 ∨ !x.bit n then aplF M x n else aplF M x n + M.getD n 0
def posF (tv : ℕ → List (List Q) → Q) (ρ : ℕ → Q) (q : ℕ × LV) : ℕ := Nat.ofBits (fun i : Fin q.2.length => decide ((match g q.2 i with | .view M (.var n) => aplF M (ρ n) 128 | t => den tv ρ t) = 1)) + 2 ^ q.2.length * q.1
@[csimp] theorem pos_fast : @posI = @posF := by
  have : ∀ M x n, aplF M x n = Q.apl (M.getD · 0) x n := fun M x n => by induction n with | zero => rfl | succ n ih => rw [aplF, Q.apl, ih]; split_ifs <;> simp_all
  funext tv ρ q; unfold posI posF; congr 2; funext i; congr 2; split
  · next h => rw [h, this]; rfl
  · rfl
variable (G : In → Out)
def upR (h i : ℕ) (a b : D) : Option D := let z := nd (tg 6 0 (h + 1) 0 0 i) z4 a b; if kind z = 6 ∧ tree z = 0 ∧ ht z = h + 1 ∧ ix z = i then some (G z).lo else none
/-- the root over lanes o .. o + n -/
def ltR (a : Array K) : ℕ → ℕ → ℕ → ℕ → Option D
  | 0, i, o, n => let w := (a.extract o (o + n)).toList; let z := nd (tg 6 0 0 0 0 i) (dOf w) (dOf (w.drop 4)) (dOf (w.drop 8)); if kind z = 6 ∧ tree z = 0 ∧ ht z = 0 ∧ ix z = i ∧ z.cv.l ++ w8 z = w then some (G z).lo else none
  | h + 1, i, o, n => let m := 12 * 2 ^ h; if n ≤ m then (ltR a h (2 * i) o n).bind (upR G h i · z4) else
    let t := if 10 ≤ h then Task.spawn fun _ => ltR a h (2 * i + 1) (o + m) (n - m) else .pure (ltR a h (2 * i + 1) (o + m) (n - m)); (ltR a h (2 * i) o m).bind fun x => t.get.bind (upR G h i x)
theorem lt_run (a : Array K) : ∀ h i o n k, o + n ≤ a.size → (lt h i ((a.toList.drop o).take n) k).run G = (ltR G a h i o n).elim false fun d => (k d).run G
  | 0, i, o, n, k, _ => by simp only [lt, ltR, gd, Array.toList_extract, List.extract, Nat.add_sub_cancel_left]; split <;> rfl
  | h + 1, i, o, n, k, u => by
    have up : ∀ x y, (gd (kind (nd (tg 6 0 (h + 1) 0 0 i) z4 x y) = 6 ∧ tree (nd (tg 6 0 (h + 1) 0 0 i) z4 x y) = 0 ∧ ht (nd (tg 6 0 (h + 1) 0 0 i) z4 x y) = h + 1 ∧ ix (nd (tg 6 0 (h + 1) 0 0 i) z4 x y) = i) (.ask (nd (tg 6 0 (h + 1) 0 0 i) z4 x y) fun y => k y.lo)).run G =
      (upR G h i x y).elim false fun d => (k d).run G := fun x y => by simp only [gd, upR]; split <;> rfl
    simp only [lt, ltR, show ((a.toList.drop o).take n).length = n by simp; omega, apply_ite Task.get, Task.spawn, ite_self]; split
    · rw [lt_run a h _ _ _ _ u]; cases ltR G a h (2 * i) o n; rfl; exact up ..
    · rw [List.take_take, min_eq_left (by omega), List.drop_take, List.drop_drop, lt_run a h _ _ _ _ (by omega)]; cases ltR G a h (2 * i) o _; rfl
      rw [Option.elim_some, lt_run a h _ _ _ _ (by omega)]; cases ltR G a h (2 * i + 1) _ _; rfl; exact up ..
variable (L : Ly) (S : List Q) (tv : ℕ → List (List Q) → Q) (ρ : ℕ → Q) (sd : D)
def qrsF (l nw : ℕ) (r : In) (k : List (List K) → P) : List (ℕ × LV) → ℕ → List (List K) → P
  | [], _, a => k a
  | q :: qs, v, a => let i := posI tv ρ q; let c := fl (vals ρ v nw)
    col l i sd c fun w d => clb l i (fun e => gd (e = r.m0 ∧ i < 2 ^ L.dp l ∧ w.take (L.nw l) = c ∧ 0 < L.dp l ∧ Rt r 5 l (L.dp l)) <| qrsF l nw r k qs (v + nw) a.tail) (L.dp l) 0 (a.headD []) d
def goF : List ReferenceVerifier.Ins → List (List K) → D → ℕ → List K → List In → ℕ → P
  | [], _, _, _, _, _, nr => .ret (2 ≤ nr)
  | .snd v n :: l, a, st, ci, pe, rts, nr => goF l a st ci (pe ++ fl (vals ρ v n)) rts nr
  | .lag n :: l, a, st, ci, pe, rts, nr => gd ((a.headD []).length = 2 * n) <| goF l a.tail st ci (pe ++ a.headD []) rts nr
  | .stm u v n :: l, a, st, ci, pe, rts, nr => gd (u = 1 ∧ nr = 1 ∧ (a.headD []).length = L.skip ∧ S = vals ρ v n) <| goF l a.tail st ci (pe ++ a.headD []) rts 2
  | .com :: l, a, st, ci, pe, rts, nr => fls (fun st ci r => let z := rootZ st ci (dOf (a.headD [])) (tg 5 rts.length (L.dp rts.length) 0 0 0)
      gd (nr ≠ 1 ∧ r = [] ∧ kind z = 9 ∧ ix z = ci) <| .ask z fun y => goF l a.tail y.lo (ci + 1) [] (rts ++ [z]) (nr + 1)) ((pe.length + 7) / 8) st ci (pe ++ pad pe)
  | .coin e v n :: l, a, st, ci, pe, rts, nr => fls (fun st ci r => let z := endZ st ci e r (a.headD [])
      gd (kind z = 2 ∧ jj z = 0 ∧ ix z = ci ∧ (w8 z).take r.length = r) <| .ask z fun y => gd ((∀ i < e, (SlotProgramsModel.q2 y.hi.c y.hi.d).bit i = false) ∧ SlotProgramsModel.q2 y.hi.a y.hi.b = ρ v) <|
        mor ρ z v n (fun _ => goF l a.tail y.lo (ci + 1) [] rts nr) ((n + 2) / 4) 0) (pe.length / 8) st ci pe
  | .opn t nw qs v :: l, a, st, ci, pe, rts, nr => match rts[t - 1]? with
    | some r => gd (t ≠ 1 ∧ 2 ≤ nr) <| qrsF L tv ρ sd (t - 1) nw r (fun a => goF l a st ci pe rts nr) qs v a
    | none => .ret false
  | .chk _ :: l, a, st, ci, pe, rts, nr | .nz _ :: l, a, st, ci, pe, rts, nr => goF l a st ci pe rts nr
def parseF (w : Wr) (ref : List ReferenceVerifier.Ins) (b : ByteArray) : M (Array Q × List (List K)) := do
  let mut r : Array Q := #[]; let mut a : Array (List K) := #[]; let mut o := 0; let mut s : D × ℕ × List K := (sd, 0, []); let mut nr := 0; let mut lg := 0
  for i in ref do
    match i with
    | .snd _ n => let y := lanes b o (2 * n); o := o + 16 * n; r := r ++ toQ y; s := (s.1, s.2.1, s.2.2 ++ y)
    | .lag n | .stm _ _ n =>
      let k := if let .lag _ := i then n else L.skip / 2; let y := fl ((List.range' lg k).map Q.of); lg := lg + k; a := a.push y; s := (s.1, s.2.1, s.2.2 ++ y)
      if let .stm .. := i then r := r ++ S
    | .com => let d := lanes b o 4; o := o + 32; a := a.push d; s ← absorb s.1 s.2.1 (s.2.2 ++ pad s.2.2); s := ((← call (rootZ s.1 s.2.1 (dOf d) (tg 5 nr (L.dp nr) 0 0 0))).lo, s.2.1 + 1, []); nr := nr + 1
    | .coin e _ n =>
      s ← absorb s.1 s.2.1 s.2.2; let k := w.nb e; let mut c := le b o k; o := o + k
      if w.esc ∧ k < 4 ∧ c.toNat + 1 = 256 ^ k then c := le b o 4; o := o + 4; need (256 ^ k ≤ c.toNat + 1)
      let u := [c.toBitVec]; a := a.push u
      let z := endZ s.1 s.2.1 e s.2.2 u; let y ← call z; need (y.hi.c.toNat % 2 ^ e = 0 ∧ o ≤ b.size); r := r.push (SlotProgramsModel.q2 y.hi.a y.hi.b); s := (y.lo, s.2.1 + 1, [])
      for j in [0:(n + 2) / 4] do let y ← call (setJ z (j + 1)); r := r ++ (toQ (y.lo.l ++ y.hi.l)).take (n - 1 - 4 * j)
    | .opn t nw qs _ =>
      let ps := qs.map (posI tv (r.getD · 0)); let x ← opens L sd b (w.n (t - 1)) o (t - 1) nw ps; o := x.1
      for p in ps do r := r ++ toQ (x.2.1.getD p []); a := a.push ((List.range (L.dp (t - 1))).flatMap fun h => (x.2.2.getD (h, (p >>> h) ^^^ 1) z4).l)
    | _ => pure ()
  need (o = b.size); return (r, a.toList)
/-- L.stm is not read; S stands for its words -/
def checkRefR (nb : Wr) (test : (ℕ → Q) → Bool) (ref : List ReferenceVerifier.Ins) (b : ByteArray) : Bool := let a := L.lst.toArray; (ltR G a L.lh 0 0 a.size).elim false fun d => let y := G (L.sid d)
  ((parseF L S tv y.lo nb ref b).run fun x => gd (test (x.1.getD · 0)) <| goF L S tv (x.1.getD · 0) y.lo ref x.2 y.lo 0 [] [] 0).run G
theorem checkRefR_eq (nb test ref b) : checkRefR G { L with stm := [] } (toQ L.stm) tv nb test ref b = (checkRef L tv nb test ref b).run G := by
  have q : ∀ ρ sd l nw r k qs v a, qrsF { L with stm := [] } tv ρ sd l nw r k qs v a = qrs L tv ρ sd l nw r k qs v a := fun ρ sd l nw r k qs => by induction qs <;> simp only [qrsF, qrs, *, implies_true]
  have g : ∀ ρ sd l, goF { L with stm := [] } (toQ L.stm) tv ρ sd l = go L tv ρ sd l := fun ρ sd l => by
    induction l with | nil => rfl | cons x l ih => funext a st ci pe rts nr; cases x <;> simp only [goF, go, ih, q] <;> rfl
  have := lt_run G L.lst.toArray L.lh 0 0 L.lst.toArray.size (fun d => .ask (L.sid d) fun y => (parse L tv y.lo nb ref b).run fun x => gd (test (x.1.getD · 0)) <| go L tv (x.1.getD · 0) y.lo ref x.2 y.lo 0 [] [] 0) (by omega)
  simp only [List.drop_zero, List.size_toArray, List.take_length] at this
  rw [checkRef, this, checkRefR]; simp only [g]; rfl
#print axioms checkRefR_eq
end TowerProofs.GSeal.ImagePinning
