import Region.RegionColumns
import RecursiveVerifier.Shapes
import RecursiveGate.WideOpening
/-! The opening for the id with a region. -/
namespace RegionReader
open TowerField RecursiveVerifier RecursiveVerifier.ProductDecider LedgerRules.BackendDecider CompiledCircuits RowChecker
variable {d : ByteArray} {v : ℕ → K}
theorem nar_mvc (c) : nar d v (mvc d c) = v c := by unfold nar mvc; split; rw [if_pos (by omega), Nat.add_sub_cancel]; next h => rw [if_neg (not_or.1 h).2, if_neg (not_or.1 h).1]
theorem lcv_mv : ∀ l : Lc, lcv (nar d v) (l.map fun e => (mvc d e.1, e.2)) = lcv v l
  | [] => rfl
  | _ :: l => by simp only [List.map, lcv, nar_mvc, lcv_mv l]
theorem mv_holds {r : Row} (h : r.Holds v) : (mv d r).Holds (nar d v) := (holds_norm ..).2 (by
  unfold Row.Holds at h ⊢; rw [lcv_mv, ← h]; generalize r.ps = p; induction p with | nil => rfl | cons _ _ i => simp only [List.map, dotv, lcv_mv, i])
theorem ev_cg {y z : ℕ → K} (h : ∀ j < 256, y j = z j) : ∀ l, Bits.ev y l = Bits.ev z l
  | [] => rfl
  | _ :: l => by rw [Bits.ev, Bits.ev, ev_cg h l, Bits.col, Bits.col, h _ (Nat.mod_lt _ (by omega))]
theorem ev_0 : ∀ l, Bits.ev (fun _ => 0) l = false
  | [] => rfl
  | _ :: l => by rw [Bits.ev, ev_0 l]; simp [Bits.col]
theorem _root_.RecursiveVerifier.Sx.Ok.reg {x : Sx} (h : x.Ok) (z : x.s.rg = true) : ∃ w : Shw, w.s = x.s ∧ w.okR ∧ x.isRight = false := by
  obtain ⟨e, -⟩ | ⟨w, e, -, -, g⟩ | ⟨w, e, k, r, -⟩ := h.cases; exacts [(nomatch z.symm.trans (Sx.no_rg e)), (g ((Sx.un_s e).1 ▸ z)).elim, ⟨w, (Sx.un_s e).1, k, r⟩]
/-- true calls on all blocks, the moved rows, the relation -/
theorem open_reg {s : Shp} {k b x cap} (e : blkEq k = true) (o : cOk b s.zb s.nb = true) (l : cap ≤ 2 ^ s.nb ∧ s.nb ≤ 20 ∧ 0 < b0 s.rx ∧ RegionReader.s s.rx + 5 = s.nb) (r : RowsR s (kr k) (Gm b) x v) (one : x.getD 0 0 = 1#64) : let w := nar s.rx v
    (w 168 = 1#64 ∧ (∀ j < cap, Leaf.BK Leaf.RealLg (blk w j)) ∧ (∀ q ∈ tableC b, (mv s.rx q).Holds w) ∧ (glueC b).Sat (fun c => w (c + 2 ^ 28)) ∧ HoldsC s.rx fun c => w (c + 2 ^ 28)) ∧ ∀ j < 8, w (168 + j) = x.getD j 0 := by
  have p : ∀ j < 8, nar s.rx v (168 + j) = x.getD j 0 := fun j a => by rw [nar, if_neg (by omega), if_neg (by simp [inC, show (168 + j) / 256 = 0 by omega]; omega)]; exact r.1.1 j a
  refine ⟨⟨(p 0 (by omega)).trans one, fun j a => blk_bk e fun y u => ?_, fun q m => mv_holds (tableC_holds (RecursiveGate.glue_of o r.1) q m), by simpa only [nar, Nat.le_add_left, if_true, Nat.add_sub_cancel] using And.intro (RecursiveGate.glue_of o r.1) (show HoldsC s.rx v from fun k m => r.2.2 k (by rwa [show s.nb - RegionReader.s s.rx = 5 by omega]))⟩, p⟩
  have := Nat.pow_le_pow_right two_pos l.2.1
  by_cases n : b0 s.rx ≤ j % 2 ^ RegionReader.s s.rx ∧ j % 2 ^ RegionReader.s s.rx < b1 s.rx
  · simp only [ev_cg (y := blk (nar s.rx v) j) (z := fun _ => 0) fun i m => by rw [blk, nar, if_neg (by omega), if_pos (by rwa [inC, decide_eq_true_eq, show (256 * j + i) / 256 = j by omega])], ev_0]; rfl
  · simpa only [ev_cg (y := blk (nar s.rx v) j) (z := blk v j) fun i m => by rw [blk, nar, if_neg (by omega), if_neg (by rwa [inC, decide_eq_true_eq, show (256 * j + i) / 256 = j by omega])]; rfl, kr, pm, u, Nat.reduceLT, and_self, if_true] using r.2.1 j (by omega) n y u
#print axioms open_reg
end RegionReader
