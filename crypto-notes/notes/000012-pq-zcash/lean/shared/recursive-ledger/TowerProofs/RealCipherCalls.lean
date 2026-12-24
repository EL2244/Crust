import CellCircuit.BuiltFieldClosure
/-! A real call of the cell (RealLg) is a call of the cipher E. -/
namespace TowerProofs.BlakeCipher
open Leaf hiding Out
theorem rounds_len : ∀ n s m, (_root_.BlakeCompression.rounds n s m).length = s.length
  | 0, _, _ => rfl
  | n + 1, s, m => by rw [_root_.BlakeCompression.rounds, rounds_len n]; simp [_root_.BlakeCompression.round, _root_.BlakeCompression.g]
theorem real_E {t lf k p q lo hi y} (h : RealLg t lf k p q lo hi) (e : outp (cvI k) y = ⟨cvI lo, cvI hi⟩) : y = Rows.E (mkIn t lf k p q) := by
  obtain ⟨rfl, rfl⟩ := h
  refine (outp (cvI k)).injective (e.trans ?_)
  have a : BitVec.ofNat 32 (lf.toNat % 2 ^ 32) = lf.extractLsb' 0 32 := by apply BitVec.eq_of_toNat_eq; simp
  have b : BitVec.ofNat 32 (lf.toNat / 2 ^ 32) = lf.extractLsb' 32 32 := by apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]
  have c : ∀ (x : BitVec 64) (u v : BitVec 32), (v ^^^ x.extractLsb' 32 32) ++ (u ^^^ x.extractLsb' 0 32) = (v ++ u) ^^^ x := fun x u v => by
    rw [← BitVec.xor_append]; congr 1; ext i h; simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']; split <;> simp [← BitVec.getLsbD_eq_getElem] <;> congr 1 <;> omega
  have l := rounds_len 7 (RowChecker.flat ((mkIn t lf k p q).cv.l ++ (mkIn t lf k p q).ct.l)) (RowChecker.flat ((mkIn t lf k p q).m0.l ++ (mkIn t lf k p q).m1.l))
  have iv : RowChecker.flat ((mkIn t lf k p q).cv.l ++ (mkIn t lf k p q).ct.l) = RowChecker.flat k.l ++ _root_.BlakeCompression.IV.take 4 ++ [t.extractLsb' 0 32, t.extractLsb' 32 32, lf.extractLsb' 0 32, lf.extractLsb' 32 32] := by
    rw [show _root_.BlakeCompression.IV.take 4 = RowChecker.flat [0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64] by decide]; rfl
  have m : (List.range 8).map ((p.l ++ q.l).getD · 0) = (mkIn t lf k p q).m0.l ++ (mkIn t lf k p q).m1.l := rfl
  have v : ∀ z : List (BitVec 32), _root_.BlakeCompression.rd (RowChecker.flat k.l) 0 :: _root_.BlakeCompression.rd (RowChecker.flat k.l) 1 :: _root_.BlakeCompression.rd (RowChecker.flat k.l) 2 :: _root_.BlakeCompression.rd (RowChecker.flat k.l) 3 :: _root_.BlakeCompression.rd (RowChecker.flat k.l) 4 :: _root_.BlakeCompression.rd (RowChecker.flat k.l) 5 :: _root_.BlakeCompression.rd (RowChecker.flat k.l) 6 ::
    _root_.BlakeCompression.rd (RowChecker.flat k.l) 7 :: _root_.BlakeCompression.rd _root_.BlakeCompression.IV 0 :: _root_.BlakeCompression.rd _root_.BlakeCompression.IV 1 :: _root_.BlakeCompression.rd _root_.BlakeCompression.IV 2 :: _root_.BlakeCompression.rd _root_.BlakeCompression.IV 3 :: z = RowChecker.flat k.l ++ _root_.BlakeCompression.IV.take 4 ++ z := fun _ => rfl
  simp only [Leaf.cmp, _root_.Cell.cmpHi, Rows.E, _root_.BlakeCompression.compress, _root_.BlakeCompression.compressIV, a, b, m, v, ← iv]
  generalize _root_.BlakeCompression.rounds 7 _ _ = s at l ⊢
  replace l : s.length = 16 := l
  match s, l with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ =>
    refine congrArg₂ Rows.Out.mk ?_ ?_ <;> refine congr (congr (congr (congrArg Rows.D.mk ?_) ?_) ?_) ?_ <;> first | exact BitVec.xor_append.symm | exact c ..
#print axioms real_E
end TowerProofs.BlakeCipher
