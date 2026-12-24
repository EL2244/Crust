import UnpinnedLevels.HonestTableNamed
import UnpinnedLevels.HonestProofTest
import RecursiveGate.WideTreeColumns
/-! The trees built at an unpinned shape have honest columns. -/
open Finset
set_option linter.deprecated false
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier HonestCodewords
open LedgerRules.BackendDecider hiding Sp Tr
open HiddenFolds (ek)
open RecursiveVerifier.NodeText.WideChildren (lq)
/-- tree 0 as a pinned shape with an idle pin; N = extra points -/
def z0 (w : Shw) (N : ℕ) : Shp := { w.s with kk := 0, mm := 0, H := w.l0.k, mh := w.l0.m, mq := w.l0.m + 1, r := 0, As := 0, t0 := w.l0.t, d0 := w.l0.d, t1 := N, d1 := 0 }
theorem dU_eq : ∀ {r n}, chainU r n → dU (r.getLastD n).k (r.map lq) = n.k ∧ n.k ≤ 2 ^ n.m
  | [], _, k => ⟨rfl, k.2.1.1⟩
  | _ :: _, _, k => ⟨by rw [List.getLastD_cons, List.map_cons, dU, (dU_eq k.2.2.2.2).1]; exact k.2.1.symm, k.1.2.1.1⟩
theorem trU_ok {p : NodeText.Sp} (l : np p ≤ 2 ^ 24) {ky rr rt} {g : Ws} {L : ℕ → ℕ → List K} (o) : ∀ r n j M f, chainU r n → let y := trU (pts p) ky rr g (r.getLastD n).k (r.map lq) j M
    y.2 = true → (∀ i < n.k, ProductDecider.φ (M.getD i 0) = f i) → (∀ i, L (j + i) = fun X => ml ((y.1.getD i o).L X)) → ColU ⟨rt, fun l => bv (rr l), [], bv g⟩ L r n.k j f ∧ ∀ i m, r[i]? = some m → (y.1.getD i o).t = m.t ∧ (y.1.getD i o).d = m.d
  | [], n, j, M, f, c => fun h y _ => ⟨fun i v => by
    simp only [List.map_nil, trU, Nat.all_eq_finRange_all, List.all_eq_true, decide_eq_true_eq] at h; rw [← y i v, h ⟨i, v⟩ (List.mem_finRange _), φ_e3], nofun⟩
  | u :: r, n, j, M, f, c => fun h y e => by
    have q := dU_eq c.2.2.2.2
    simp only [List.map_cons, List.getLastD_cons, trU, q.1, Bool.and_eq_true, decide_eq_true_eq, pts, HonestCodewords.tab, Array.size_ofFn] at h e ⊢
    have := trU_ok l (rt := rt) o r u (j + 1) _ (fun i => mle (Rn u.R (dE (bv (rr j)))) fun ρ => f (ρ + 2 ^ u.R * i)) c.2.2.2.2 h.2 (fun i v => (fold_eq le_rfl v).trans (mle_cg fun a m => by
      have m : a < 2 ^ u.R := by simpa [Rn, lq] using m
      exact (if_pos m).trans (y _ (by rw [c.2.1]; show a + 2 ^ u.R * i < _; nlinarith)))) fun i => by rw [add_assoc, add_comm 1]; exact e (i + 1)
    exact ⟨⟨(show L j = _ from e 0) ▸ col_of l q.2 h.1 (c.2.1 ▸ y), this.1⟩, fun i m v => by cases i; cases v; exacts [⟨rfl, rfl⟩, this.2 _ _ v]⟩
/-- THE COLUMNS of all trees are honest; strata and depths are the shape's -/
theorem colsU {w : Shw} {P : Pu} {N d rt} (k : w.okU) (p : P.s = NodeText.sp (z0 w N) d ∧ P.r = w.ls.map lq ∧ P.q = (w.ls.getLastD w.l0).k) (o) (h : P.Y.2 = true) :
    ColsU ⟨rt, fun l => bv (P.rr l), [], bv P.h⟩ (bv P.hx.e) (bv P.hx.l3) w (fun a i => (P.t a i).toBitVec) (fun l X => ml ((P.Y.1.getD l o).L X)) ∧ ∀ i m, (w.l0 :: w.ls)[i]? = some m → (P.Y.1.getD i o).t = m.t ∧ (P.Y.1.getD i o).d = m.d := by
  simp only [Pu.Y, p.1, p.2.1, p.2.2, Bool.and_eq_true] at h ⊢
  have c := cols (S := z0 w N) (sl := rdS P.sl) (rt 0) (rt 0) h.1; have e : 2 ^ (z0 w N).kk * (2 ^ (z0 w N).mm * (z0 w N).H) = w.l0.k := by simp [z0]
  have := fun T => trU_ok (of_decide_eq_true (Bool.and_eq_true_iff.1 h.1).1).1 (rt := rt) (L := fun l X => ml ((List.getD (T :: _) l o).L X)) o _ _ 1 _ (fU ⟨rt, fun l => bv (P.rr l), [], bv P.h⟩ (bv P.hx.l3) w fun a i => (P.t a i).toBitVec) k.1 h.2
    (fun i v => by have := c.f 0 one_pos i (by simpa [z0] using v); rw [fU, TowerProofs.trunc, if_pos v]; generalize fold1 _ _ _ = M at this ⊢; simp only [t1, NodeText.sp, z0, pow_zero, one_mul, zero_add, mul_zero, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, reduceIte] at this; exact this) fun i => by rw [add_comm]; rfl
  exact ⟨⟨e ▸ c.c0, (this _).1⟩, fun i m v => by cases i; cases v; exacts [⟨rfl, rfl⟩, (this o).2 _ _ v]⟩
#print axioms colsU
end RecursiveGate
