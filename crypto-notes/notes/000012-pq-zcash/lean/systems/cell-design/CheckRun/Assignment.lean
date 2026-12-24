import CheckRun.Gadget
import CellSpec.CellWithSignature
import CellSpec.TransactionBalance
import CellSpec.AbsenceNode
import CircuitAlgebra.ProgramSoundness
/-! Evaluates the hypotheses and conclusions of the soundness theorems on honest assignments that the prototypes export (`assign.rs`).
Arguments: circuit files NAME, with the assignments NAME.w0 and, for a cell, NAME.w1 and the file `signature` beside them; or the file `wide`. -/
namespace Assignment
open TowerField RowChecker Leaf CircuitFile
/-! The same functions, compiled over the fast field product. -/
def lcvF (w : Nat → K) (l : Lc) : T := l.foldr (fun e s => fadd (fmul e.2 ⟨w e.1, 0#64, 0#64⟩) s) T.zero
@[csimp] theorem lcv_fast : @lcv = @lcvF := by funext w l; induction l <;> simp_all [lcv, lcvF]
def dotvF (w : Nat → K) (l : List (Lc × Lc)) : T := l.foldr (fun e s => fadd (fmul (lcv w e.1) (lcv w e.2)) s) T.zero
@[csimp] theorem dotv_fast : @dotv = @dotvF := by funext w l; induction l <;> simp_all [dotv, dotvF]
instance (g : Glue) (w) : Decidable (g.Sat w) := by unfold Glue.Sat; infer_instance
instance (z) : Decidable (Block.Sat z) :=
  have : Decidable (Block.AluRel z) := decidable_of_iff (_ ∧ _ ∧ (∀ i < 64, 2 ≤ i → (z 191).getLsbD i = false) ∧ _)
    (and_congr_right' (and_congr_right' (and_congr_left' ⟨fun h i a => if b : i < 64 then h i b a else BitVec.getLsbD_of_ge _ _ (by omega), fun h i _ => h i⟩)))
  have : Decidable (Block.TraceRel z ∧ Block.HashRel z ∧ Block.SelRel z ∧ Block.AluRel z) := by unfold Block.TraceRel Block.HashRel Block.SelRel; infer_instance
  decidable_of_iff _ (Block.sat_iff z).symm
instance (z) : Decidable (Cell.Full z) := by unfold Cell.Full Cell.SatHi; infer_instance
def blocks (zb cap : Nat) (p : Nat → Prop) [DecidablePred p] : Decidable (∀ b, zb ≤ b → b < cap → p b) :=
  decidable_of_iff (∀ b < cap, zb ≤ b → p b) ⟨fun h b x y => h b y x, fun h b x y => h b y x⟩
instance (o zb cap g w) : Decidable (Valid o zb cap g w) := by unfold Valid; have := blocks zb cap fun b => Block.Sat (blk w b); infer_instance
instance (o zb cap g w) : Decidable (ClearedLeafRows.ValidW o zb cap g w) := by
  unfold ClearedLeafRows.ValidW; have := blocks zb cap fun b => Block.Sat (blk w b) ∨ Wide.Sat (blk w b); infer_instance
/-- the hypotheses of cell_sound on the assignment -/
def CellValid (o zb cap : Nat) (g : Glue) (w : Wv) : Prop := w o = 1#64 ∧ (∀ b, zb ≤ b → b < cap → Cell.Full (blk w b)) ∧ g.Sat w
instance (o zb cap g w) : Decidable (CellValid o zb cap g w) := by unfold CellValid; have := blocks zb cap fun b => Cell.Full (blk w b); infer_instance
section
open PreimageSigRows
instance (P σ n) : Decidable (StepOk P σ n) := by unfold StepOk; infer_instance
instance (P σ j) : Decidable (Query P σ j) := by unfold Query NodeOk; infer_instance
instance (P ak m σ B) : Decidable (HashHalf P ak m σ B) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _) ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, fun h => ⟨h.chain, h.bind, h.sq, h.bits, h.path⟩⟩
end
section
variable (P : Cell.Par) (Vf : Dg → Dg → (Nat → K) → Prop) [∀ a m σ, Decidable (Vf a m σ)]
instance (s : Cell.Scope) : Decidable s.ok := by unfold Cell.Scope.ok; infer_instance
instance (s : Cell.State) : Decidable s.ok := by unfold Cell.State.ok; infer_instance
instance (n a p r) : Decidable (Cell.Member P n a p r) := by unfold Cell.Member; infer_instance
instance (x a nf cm A s s') : Decidable (Cell.Step P Vf x a nf cm A s s') :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩,
    fun q => ⟨q.S1, q.S2, q.O, q.A1, q.A2, q.A3, q.A4, q.B⟩⟩
instance (x u) : Decidable (Cell.Rel P Vf x u) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _) ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, fun q => ⟨q.shape, q.start, q.act0, q.act1, q.fin⟩⟩
instance (y x u) : Decidable (Cell.Accept P Vf y x u) := by unfold Cell.Accept; infer_instance
end
instance (P c d out n0 r0 n1 r1 u0 u1) : Decidable (ClearedLeafRows.ClearingLeaf P c d out n0 r0 n1 r1 u0 u1) := by
  unfold ClearedLeafRows.ClearingLeaf ClearedLeafRows.X ClearedLeafRows.PathOk; infer_instance

def words (path : String) : IO (Array K) := load (counted (UInt64.toBitVec <$> word)) path
def flip (a : Array K) (i : Nat) : Array K := a.modify i (· ^^^ 1)
def yes (p : Prop) [Decidable p] (s : String) : Except String Unit := if p then pure () else throw s

/-- The two cells of one transaction. B is the first of the signature check's index bits. -/
def cells (P : Cell.Par) (f : File) (Γ : Cell.Gd) (B : Nat) (a : Array (Array K)) : Except String String := do
  let R := tableK f.g; let m := index R
  let (ex, _) ← Cell.check P f.o f.zb f.cap R f.fresh (finder m) Γ
  let mut out := []
  for v in a do
    let w := (v.getD · 0); let (x, u) := ex w
    yes (CellValid f.o f.zb f.cap f.g w) "constraints"
    yes (Cell.Accept P (PreimageSigRows.HashHalf P · · · B) (fun j => w (f.o + j)) x u ∧ (vd (f.o + 1)).e w = Cell.Hstmt P x.l) "relation"
    let v' := flip v (f.o + 8)
    yes (¬ CellValid f.o f.zb f.cap f.g (v'.getD · 0)) "changed word"
    -- HashHalf reads every call of the signature check, through its block or its output
    let σ := (Array.range (256 * 331)).map u.a0.sig
    let holds (c : Nat) : Bool := let t := flip σ c; PreimageSigRows.HashHalf P u.a0.ak u.a0.msg (fun i => if i < t.size then t[i]! else u.a0.sig i) B
    yes ((List.range' 1 330).all fun k => !holds (256 * k + 168) || !holds (256 * k + 184)) "free call"
    out := out ++ [s!"cell {x.i.toNat} of {x.m.toNat}: in {u.a0.val} {u.a1.val}, out {u.a0.v'.toNat} {u.a1.v'.toNat}, fee {x.phi.toNat}, threshold {u.a0.t.toNat}, needed {u.s0.need} {u.s1.need} {u.s2.need}"]
  let x := fun i => (ex (a[i]!.getD · 0)).1
  yes ((x 0).lkOut = (x 1).lkIn ∧ (x 0).lkOut ≠ Z ∧ (x 0).sh = (x 1).sh ∧ (x 0).h = (x 1).h ∧ (x 0).root = (x 1).root ∧ (x 0).phi = (x 1).phi) "link"
  pure s!"constraints, relation, hash calls of the signatures and link hold; {"; ".intercalate out}"

/-- One slot of a wide merge circuit; the derived words of each block are filled in first. -/
def clearing (P : Cell.Par) (f : File) (v : Array K) : Except String String := do
  let R := tableK f.g; let m := index R; let cap := v.size / 256; let c := f.params[0]!
  let ((d, out, ex), _) ← ClearedLeafRows.checkX P f.o f.zb cap R f.fresh (finder m) c f.params[1]!
  let v := (Array.range cap).flatMap fun b => (Wide.fill (blk (v.getD · 0) b)).toArray
  let w := (v.getD · 0); let u := ex w
  yes (ClearedLeafRows.ValidW f.o f.zb cap f.g w) "constraints"
  yes (ClearedLeafRows.ClearingLeaf P c (d.e w) (out.e w) u.nf0 u.rt0 u.nf1 u.rt1 u.u0 u.u1 ∧ out.e w ≠ d.e w ∧ u.rt0 ≠ Z ∧ u.rt1 ≠ Z) "relation"
  pure s!"constraints of {cap} blocks and relation hold; cleared, with paths of {u.u0.n} and {u.u1.n} levels"

/-- The model of the wide block against the prover's matrices: both sides are linear in the block, and are compared on random blocks. -/
def wide (a : Array K) : Except String String := do
  for t in [0:a.size / 1024] do
    let z := blk (a.getD · 0) (4 * t); let rows := (Wide.fin z).2.reverse.toArray
    let code (q : Nat) : Wide.R3 := let m k := Bits.half (blk (a.getD · 0) (4 * t + k)) q; (m 1, m 2, m 3)
    let model (q : Nat) : Wide.R3 :=
      if q < 448 then (if q % 32 < 24 then rows.getD ((q / 32 * 4 + q % 4) * 6 + q % 32 / 4) (0, 0, 0) else (0, 0, 0))
      else if q < 472 then (Bits.half (Wide.selA z) (q - 448), Bits.half (Wide.selB z) (q - 448), 0)
      else if 480 ≤ q ∧ q < 488 then (0, 0, Wide.outR z (q - 480)) else if 488 ≤ q ∧ q < 496 then (0, 0, Wide.hiR z (q - 488)) else (0, 0, 0)
    yes ((List.range 512).map code = (List.range 512).map model) "rows"
  pure s!"the model's rows equal the prover's on {a.size / 1024} random blocks"

def program (f : File) (prog : List Instr) (v : Array K) : Except String String := do
  let R := table f.g; let m := index R; let w := (v.getD · 0)
  yes (check f.o f.zb f.cap R f.order (finder m) prog) "row missing"
  yes (Valid f.o f.zb f.cap f.g w) "constraints"
  let t := tapes w f.o f.zb f.cap R f.order (finder m) prog ⟨#[], 0, true⟩
  let accepts (p : List K) := Accepts (fun j => w (f.o + j)) prog p t.2.1 t.2.2
  yes (accepts t.1) "program"
  let changed := (List.range 16).filter fun i => !accepts (t.1.modify (i * t.1.length / 16) (· ^^^ 1))
  pure s!"constraints hold and the program accepts; it refuses {changed.length} of 16 changes of one bit"
end Assignment

open Assignment CircuitFile RowChecker in
def main (args : List String) : IO Unit := args.forM fun path => do
  if stem path = "wide" then return ← report path (wide (← words path))
  let f ← load file path; let v ← words (path ++ ".w0"); let p := f.params
  report path <| ← if (stem path).startsWith "cell" then do
      let Γ := gadget (← load file ((path.dropEnd (stem path).length).toString ++ "signature")); let R := PreimageSigRows.tab Γ; let m := index R
      let B := ((List.range Γ.nw).find? fun b => (List.range' b 144).all fun n => let v := var (2 ^ 25 + n); finder m (mulR v v v) < R.size).getD 0
      pure (cells (par p[0]! p[1]! p[2]! p[3]! (p.extract 4)) f Γ B #[v, ← words (path ++ ".w1")])
    else if (stem path).startsWith "clearing" then pure (clearing (par 0 0 0 0 #[]) f v)
    else
      let s := p.extract 18
      let child : Shape := ⟨s[0]!, s[1]!, s[2]!, s[3]! == 1, s[4]!, s[5]!, s[6]!, s[7]!, (chunks 4 (s.extract 8)).map fun l => ⟨l[0]!, l[1]!, l[2]!, l[3]!⟩⟩
      pure (program f (nodeProg ⟨p[0]!, p[1]!, p[2]!, p[3]! == 1, ⟨p[4]!, p[5]!, p[6]!⟩, none, child, p.extract 10 14, p.extract 14 18⟩) v)
