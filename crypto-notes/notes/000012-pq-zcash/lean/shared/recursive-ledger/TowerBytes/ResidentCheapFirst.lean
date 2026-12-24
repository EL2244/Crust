import TowerBytes.ResidentCheck
/-! The resident check with its cheap tests first: count, lengths, guards, words that stand in two objects; then the proofs. -/
namespace TowerProofs.ByteImages.FTwoLanes.Im
open SlotProgramsModel SliceQuantum ReferenceVerifier GSeal.ImagePinning Leaf
variable (I : Im) (q : ℕ → GD 1 × Wr × List ReferenceVerifier.Ins × ((ℕ → Q) → Bool))
def grd (e : Ob) : Bool := let d := (q e.1).1; let nt := e.2.1; let L := e.2.2.1; let b := e.2.2.2; let n := (L.length - nt) / d.k
  decide (e.1 < I.nf ∧ (L.length = d.k * n + nt ∧ n < 2 ^ 32 ∧ nt < 2 ^ 24) ∧ d.adm n L ∧ 32 ≤ b.size ∧ 0 < n ∧ ⟨0, 0, 0, 0⟩ ∉ L.take (d.k * n) ∧ I.least e.1 n ∧ (I.top e.1 → b.size < 2 ^ 18 + 32))
def prf (e : Ob) : Bool := let p := q e.1; let d := p.1; let nt := e.2.1; let L := e.2.2.1; let b := e.2.2.2; let n := (L.length - nt) / d.k
  checkRefR gB (lyLanes { d with stm := fun _ _ => [] } (GSeal.ImagePinning.d32 b 0) n nt L) (d.stm n L) d.tv p.2.1 p.2.2.2 p.2.2.1 (b.extract 32 b.size)
/-- no listed word (anchors apart) stands in two objects; repeats inside one list are the ledger's -/
def fresh (r : List (ℕ × ByteArray) × List Ob) : Bool := let w := r.1.map (fun b => [itemB b.2]) ++ r.2.map fun e => e.2.2.1.take (e.2.2.1.length - e.2.1)
  w.length < 2 || (w.foldl (fun (s : Option (Std.HashSet (List ℕ))) l => s.bind fun s => let k := l.map fun y => y.l.map (·.toNat); if k.any s.contains then none else some (s.insertMany k)) (some {})).isSome
/-- The verdict, at most c objects -/
def scoreCount (c : ℕ) (b : ByteArray) : Bool := r32 b 0 ≤ c && (I.frame b).elim false fun r => (r.1.all (fun b => b.2.size = (I.kp b.1).rl) && r.2.all (I.grd q) && fresh r) &&
  (r.1.all (fun b => b.1 < 2 && KeccakPrograms.ByteWires.leafOk (I.kp b.1) b.2) && r.2.all (prf q))
attribute [local irreducible] checkRefR fresh in
/-- it is score, less the frames with too many objects or a repeated word -/
theorem scoreCount_eq (c b) : I.scoreCount q c b = (r32 b 0 ≤ c && (I.frame b).any fresh && I.score q b) := by
  rw [scoreCount, score, Bool.and_assoc]; congr 1; cases I.frame b; rfl
  have z : ∀ R b, KeccakPrograms.ByteWires.leafOk R b = true → b.size = R.rl := fun R b h => by_contra fun n => by rw [KeccakPrograms.ByteWires.leafOk, KeccakPrograms.ByteWires.check, if_pos n] at h; cases h
  rw [Bool.eq_iff_iff]
  simp only [Option.elim, Option.any, show ∀ e, I.chkR q e = (I.grd q e && prf q e) from fun _ => rfl, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.2, h.2.1, fun e m => ⟨h.1.1.2 e m, h.2.2 e m⟩⟩, fun h => ⟨⟨⟨fun x m => z _ _ (h.2.1 x m).2, fun e m => (h.2.2 e m).1⟩, h.1⟩, h.2.1, fun e m => (h.2.2 e m).2⟩⟩
#print axioms scoreCount_eq
end TowerProofs.ByteImages.FTwoLanes.Im
