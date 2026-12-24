import TowerBytes.TwoLaneImageTest
import TowerProofs.FastListCheck
/-! The resident check: the block test on one frame of bytes, with tables shared by all formats. -/
namespace TowerProofs.ByteImages.FTwoLanes.Im
open SlotProgramsModel SliceQuantum ReferenceVerifier GSeal.ImagePinning Leaf
variable (I : Im) (ptr : Tm → ℕ) (pa : Array Q → ℕ)
def preF (w : W.PW) (a : AW) (o : Bool) (i : ℕ) : GD 1 × Wr × List ReferenceVerifier.Ins × ((ℕ → Q) → Bool) := let d := I.gd (tvOf fun _ => I.R.P) i; let r := d.ref (); let s := cps ptr pa r {} []; let nd := sub s.1
  (d, I.wire i, r, if I.top i ∨ I.su i 4 = 0 then (testF nd · w a o s) else (test (lift d.tv) · s))
/-- every format once -/
def memo (a : AW) : Array (Thunk (GD 1 × Wr × List ReferenceVerifier.Ins × ((ℕ → Q) → Bool))) := let w := W.pw I.R.P; let o := a.ok w; (Array.range I.nf).map fun i => .mk fun _ => I.preF ptr pa w a o i
def look (q : Array (Thunk (GD 1 × Wr × List ReferenceVerifier.Ins × ((ℕ → Q) → Bool)))) (i : ℕ) := match q[i]? with | some x => x.get | none => I.pre ptr pa i
attribute [local irreducible] cps gd wire W.pw in
theorem look_eq (a) : I.look ptr pa (I.memo ptr pa a) = I.pre ptr pa := funext fun i => by
  unfold look memo; by_cases h : i < I.nf <;> simp only [Array.getElem?_map, Array.getElem?_range, h, if_true, if_false, Option.map_some, Option.map_none, Thunk.get, preF, pre, testF_eq]
/-- the first top (k = 0) or seal with room for n listed words -/
def fit (k n : ℕ) : Option ℕ := (List.range I.nf).find? fun i => I.top i = (k = 0) ∧ n ≤ if k = 0 then I.room i else 2 * I.room i
/-- objects: kind (0 top, 1 seal, 2 and 3 leaf of lane 0, 1), anchors, bytes of the list, bytes of the proof (u32 each), list, proof -/
def objs (b : ByteArray) : ℕ → ℕ → Option (List (ℕ × ByteArray) × List Ob)
  | 0, o => if o = b.size then some ([], []) else none
  | c + 1, o => let k := r32 b o; let nt := r32 b (o + 4); let p := o + 16 + r32 b (o + 8); let e := p + r32 b (o + 12)
    if b.size < e ∨ (p - o - 16) % 32 ≠ 0 ∨ 3 < k ∨ k ≠ 0 ∧ nt ≠ 0 ∨ 2 ^ 15 < nt then none else (objs b c e).bind fun r => if 2 ≤ k then if p = o + 48 then some ((k - 2, b.extract (o + 16) e) :: r.1, r.2) else none else
      (I.fit k ((p - o - 16) / 32 - nt)).map fun i => (r.1, (i, nt, items (b.extract (o + 16) p), b.extract p e) :: r.2)
/-- count (u32, 1 .. 65,536), objects, nothing after -/
def frame (b : ByteArray) := if r32 b 0 = 0 ∨ 65536 < r32 b 0 then none else I.objs b (r32 b 0) 4
variable (q : ℕ → GD 1 × Wr × List ReferenceVerifier.Ins × ((ℕ → Q) → Bool))
def chkR (e : Ob) : Bool := let p := q e.1; let d := p.1; let nt := e.2.1; let L := e.2.2.1; let b := e.2.2.2; let n := (L.length - nt) / d.k
  decide (e.1 < I.nf ∧ (L.length = d.k * n + nt ∧ n < 2 ^ 32 ∧ nt < 2 ^ 24) ∧ d.adm n L ∧ 32 ≤ b.size ∧ 0 < n ∧ ⟨0, 0, 0, 0⟩ ∉ L.take (d.k * n) ∧ I.least e.1 n ∧ (I.top e.1 → b.size < 2 ^ 18 + 32)) && checkRefR gB (lyLanes { d with stm := fun _ _ => [] } (GSeal.ImagePinning.d32 b 0) n nt L) (d.stm n L) d.tv p.2.1 p.2.2.2 p.2.2.1 (b.extract 32 b.size)
attribute [local irreducible] checkRef checkRefR in
theorem block_run (lf ev) : (I.block q lf ev).run gB = (lf.all (fun b => b.1 < 2 && KeccakPrograms.ByteWires.leafOk (I.kp b.1) b.2) && ev.all (I.chkR q)) := by
  have g : ∀ (c : Prop) [Decidable c] p, (GSeal.ImagePinning.gd c p).run gB = (decide c && p.run gB) := fun c _ p => by unfold GSeal.ImagePinning.gd; split <;> simp [*, OP.run]
  have b : ∀ (p : GSeal.ImagePinning.P) (f : Bool → GSeal.ImagePinning.P), (p.bind f).run gB = (f (p.run gB)).run gB := fun p f => by induction p with | ret => rfl | ask _ _ ih => exact ih _
  rw [block, g, Bool.decide_coe]; congr 1
  induction ev with
  | nil => rfl
  | cons e l ih => rw [chks, b, g, ih, Bool.decide_coe, List.all_cons, chk, g, ← checkRefR_eq]; simp only [lyLanes, toQ_fl']; rfl
/-- The verdict -/
def score (b : ByteArray) : Bool := (I.frame b).elim false fun r => r.1.all (fun b => b.1 < 2 && KeccakPrograms.ByteWires.leafOk (I.kp b.1) b.2) && r.2.all (I.chkR q)
/-- it is the verdict of the block test -/
theorem score_eq (a b) : I.score (I.look ptr pa (I.memo ptr pa a)) b = (I.frame b).elim false fun r => (I.block (I.pre ptr pa) r.1 r.2).run gB := by simp only [look_eq, score, block_run]
theorem score_ok {a b} (h : I.score (I.look ptr pa (I.memo ptr pa a)) b = true) : ∃ r, I.frame b = some r ∧ (I.block (I.pre ptr pa) r.1 r.2).Runs (fun g => g.2 = gB g.1) true := by
  rw [score_eq] at h; cases e : I.frame b <;> rw [e] at h; cases h
  exact ⟨_, rfl, (show _ = true from h) ▸ run_runs _ _⟩
#print axioms score_ok
end TowerProofs.ByteImages.FTwoLanes.Im
