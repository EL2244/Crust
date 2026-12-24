import Join.ShortTypes
import Join.SingleSlotNode
import Join.WideOneSlotNode
/-! Tops with cl ≤ 8 steps a climb: exact tables with as many calls as the format's types have. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace LoggedLedger.Frame
/-- The calls of a top: nB blocks of the one string, cl steps for each of w rounds, and nq columns of cb blocks with paths of ten steps. -/
def TopCall (cb nq nB w cl : ℕ) (c : ℕ × ℕ × ℕ) (b : ℕ) : Prop := (c = (1, w - 1, 0) ∧ b < nB) ∨ (∃ i < w, ∃ k < cl, c = (1, i, k + 1) ∧ b = 0) ∨
  (∃ q < nq, c = (2, q, 0) ∧ b < cb) ∨ ∃ q < nq, ∃ k < 10, c = (2, q, k + 1) ∧ b = 0
/-- Their numbers: columns, paths, the string, then the climbs step by step. -/
def topNum (cb nq nB w : ℕ) : ℕ × ℕ × ℕ → ℕ → ℕ
  | (2, q, 0), b => cb * q + b
  | (2, q, k + 1), _ => cb * nq + 10 * q + k
  | (_, _, 0), b => cb * nq + 10 * nq + b
  | (_, i, k + 1), _ => cb * nq + 10 * nq + nB + w * k + i
variable {cb nq nB w cl : ℕ} {c c' : ℕ × ℕ × ℕ} {b b' : ℕ} (o : TopCall cb nq nB w cl c b)
  (h : (cb, nq, nB, w) ∈ [(15, 32, 1101, 8), (8, 23, 539, 6), (17, 32, 1141, 8), (9, 23, 548, 6)])
include o h
theorem TopCall.lt : topNum cb nq nB w c b < cb * nq + 10 * nq + nB + w * cl := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    rcases o with ⟨rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ <;> simp only [topNum] <;> omega
theorem TopCall.inj (o' : TopCall cb nq nB w cl c' b') (e : topNum cb nq nB w c b = topNum cb nq nB w c' b') : c = c' ∧ b = b' := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    rcases o with ⟨rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ <;>
    rcases o' with ⟨rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ <;>
    simp only [topNum] at e <;> simp only [Prod.mk.injEq, true_and, and_true] <;> omega
end LoggedLedger.Frame
namespace LoggedLedger.NarrowNodeRig.Rig
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame
variable {B K' K1 ι : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] {T : Rig B K' C.K ι} {ev : C.Cl → C.K} {D : Std C} {R : Kit (bytes C)} {id : C.Ty}
/-- The four-slot merge proof at j = 31, with cl steps a climb, has an exact table of 1,901 + 8 cl calls. -/
theorem IsFour.top {ch sl ls} (h : T.IsFour ch sl ev ls D R id) (r0 : (bytes C).Rec) {cl : ℕ} (l : cl ≤ 8) :
    ∃ (c : Kin (bytesB T.sy T.P.p D R h.h) (T.NN T.p1) [id] fun _ _ => True) (t : Tab B C.K _ _ _ (Fin (1901 + 8 * cl)) Sc) (m : t.Has ub2 c.all),
      c.lay ⟨0, one_pos⟩ = h.nf.upto h.h cl ∧ m.Exact := by
  have k : ∀ c b, (h.nf.neatTo h.h cl).Ok Fin.val c b → TopCall 15 32 1101 8 cl c b := fun c b o => let ⟨x, y⟩ := h.nf.ok_to h.h l o
    (h.kinds x).imp_right (.imp_left fun ⟨i, u, k, _, e, z⟩ => ⟨i, u, k, y i k e, e, z⟩)
  obtain ⟨t, m, x⟩ := h.nf.table h.h l (M := T.NN T.p1) h.ver r0 (ub := ub2) sc4 (fun _ => some (.inr (.inr ()))) (by
    rintro e (φ | φ | φ)
    exacts [φ.elim, φ.elim, (if_congr (sc4_63 e) rfl rfl).trans (by
      rcases e with _ | _ | _ | _; exacts [if_neg nofun, if_neg nofun, if_neg nofun, if_pos rfl])])
    (fun e _ n => ⟨.inr (.inr true), by_contra fun x => n (if_neg (Ne.symm x))⟩) (by
      rintro _ _ (w | w | w) _ _ _ _ x
      exacts [w.elim, w.elim, congrArg _ (funext fun n => x n rfl)])
    Fin.valEmbedding (n := 1901 + 8 * cl) (topNum 15 32 1101 8) (fun c b o => (k c b o).lt (by simp)) (by omega)
    fun c c' b b' o o' => (k c b o).inj (by simp) (k c' b' o')
  exact ⟨_, t, m, rfl, x⟩
/-- The one-slot merge proof at j = 31, with cl steps a climb, has an exact table of 953 + 6 cl calls. -/
theorem IsOne.top {κ1 : Fin 4 → K1} {ch c0} (h : T.IsOne κ1 ch ev c0 D R id) (r0 : (bytes C).Rec) {cl : ℕ} (l : cl ≤ 8) :
    ∃ (c : Kin (bytesB T.sy T.P.p D R h.h) (T.NN T.p1) [id] fun _ _ => True) (t : Tab B C.K _ _ _ (Fin (953 + 6 * cl)) Sc) (m : t.Has ub2 c.all),
      c.lay ⟨0, one_pos⟩ = h.nf.upto h.h cl ∧ m.Exact := by
  have k : ∀ c b, (h.nf.neatTo h.h cl).Ok Fin.val c b → TopCall 8 23 539 6 cl c b := fun c b o => let ⟨x, y⟩ := h.nf.ok_to h.h l o
    (h.kinds x).imp_right (.imp_left fun ⟨i, u, k, _, e, z⟩ => ⟨i, u, k, y i k e, e, z⟩)
  obtain ⟨t, m, x⟩ := h.nf.table h.h l (M := T.NN T.p1) h.ver r0 (ub := ub2) sc1 (fun _ => some (.inr (.inr ()))) (by
    rintro e (φ | φ | φ)
    exacts [φ.elim, φ.elim, (if_congr (sc1.injective.eq_iff (b := .inr (.inr true))) rfl rfl).trans (by
      rcases e with _ | _ | _ | _; exacts [if_neg nofun, if_neg nofun, if_neg nofun, if_pos rfl])])
    (fun e _ n => ⟨.inr (.inr true), by_contra fun x => n (if_neg (Ne.symm x))⟩) (by
      rintro _ _ (w | w | w) _ _ _ _ x
      exacts [w.elim, w.elim, congrArg _ (funext fun n => x n rfl)])
    Fin.valEmbedding (n := 953 + 6 * cl) (topNum 8 23 539 6) (fun c b o => (k c b o).lt (by simp)) (by omega)
    fun c c' b b' o o' => (k c b o).inj (by simp) (k c' b' o')
  exact ⟨_, t, m, rfl, x⟩
end LoggedLedger.NarrowNodeRig.Rig
namespace LoggedLedger.WideNodeRig.Rig
open LoggedLedger.NarrowNodeRig TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame
variable {B K' K1 ι : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] {T : Rig B K' C.K ι} {ev : C.Cl → C.K} {D : Std C} {R : Kit (bytes C)} {id : C.Ty}
/-- The four-slot merge proof at j = 35, with cl steps a climb, has an exact table of 2,005 + 8 cl calls. -/
theorem IsFour.top {ch sl ls} (h : T.IsFour ch sl ev ls D R id) (r0 : (bytes C).Rec) {cl : ℕ} (l : cl ≤ 8) :
    ∃ (c : Kin (bytesB T.sy T.P.p D R h.h) (T.NN T.p1) [id] fun _ _ => True) (t : Tab B C.K _ _ _ (Fin (2005 + 8 * cl)) Sc) (m : t.Has ub2 c.all),
      c.lay ⟨0, one_pos⟩ = h.nf.upto h.h cl ∧ m.Exact := by
  have k : ∀ c b, (h.nf.neatTo h.h cl).Ok Fin.val c b → TopCall 17 32 1141 8 cl c b := fun c b o => let ⟨x, y⟩ := h.nf.ok_to h.h l o
    (h.kinds x).imp_right (.imp_left fun ⟨i, u, k, _, e, z⟩ => ⟨i, u, k, y i k e, e, z⟩)
  obtain ⟨t, m, x⟩ := h.nf.table h.h l (M := T.NN T.p1) h.ver r0 (ub := ub2) sc4 (fun _ => some (.inr (.inr ()))) (by
    rintro e (φ | φ | φ)
    exacts [φ.elim, φ.elim, (if_congr (sc4_63 e) rfl rfl).trans (by
      rcases e with _ | _ | _ | _; exacts [if_neg nofun, if_neg nofun, if_neg nofun, if_pos rfl])])
    (fun e _ n => ⟨.inr (.inr true), by_contra fun x => n (if_neg (Ne.symm x))⟩) (by
      rintro _ _ (w | w | w) _ _ _ _ x
      exacts [w.elim, w.elim, congrArg _ (funext fun n => x n rfl)])
    Fin.valEmbedding (n := 2005 + 8 * cl) (topNum 17 32 1141 8) (fun c b o => (k c b o).lt (by simp)) (by omega)
    fun c c' b b' o o' => (k c b o).inj (by simp) (k c' b' o')
  exact ⟨_, t, m, rfl, x⟩
/-- The one-slot merge proof at j = 35, with cl steps a climb, has an exact table of 985 + 6 cl calls. -/
theorem IsOne.top {κ1 : Fin 4 → K1} {ch c0} (h : T.IsOne κ1 ch ev c0 D R id) (r0 : (bytes C).Rec) {cl : ℕ} (l : cl ≤ 8) :
    ∃ (c : Kin (bytesB T.sy T.P.p D R h.h) (T.NN T.p1) [id] fun _ _ => True) (t : Tab B C.K _ _ _ (Fin (985 + 6 * cl)) Sc) (m : t.Has ub2 c.all),
      c.lay ⟨0, one_pos⟩ = h.nf.upto h.h cl ∧ m.Exact := by
  have k : ∀ c b, (h.nf.neatTo h.h cl).Ok Fin.val c b → TopCall 9 23 548 6 cl c b := fun c b o => let ⟨x, y⟩ := h.nf.ok_to h.h l o
    (h.kinds x).imp_right (.imp_left fun ⟨i, u, k, _, e, z⟩ => ⟨i, u, k, y i k e, e, z⟩)
  obtain ⟨t, m, x⟩ := h.nf.table h.h l (M := T.NN T.p1) h.ver r0 (ub := ub2) sc1 (fun _ => some (.inr (.inr ()))) (by
    rintro e (φ | φ | φ)
    exacts [φ.elim, φ.elim, (if_congr (sc1.injective.eq_iff (b := .inr (.inr true))) rfl rfl).trans (by
      rcases e with _ | _ | _ | _; exacts [if_neg nofun, if_neg nofun, if_neg nofun, if_pos rfl])])
    (fun e _ n => ⟨.inr (.inr true), by_contra fun x => n (if_neg (Ne.symm x))⟩) (by
      rintro _ _ (w | w | w) _ _ _ _ x
      exacts [w.elim, w.elim, congrArg _ (funext fun n => x n rfl)])
    Fin.valEmbedding (n := 985 + 6 * cl) (topNum 9 23 548 6) (fun c b o => (k c b o).lt (by simp)) (by omega)
    fun c c' b b' o o' => (k c b o).inj (by simp) (k c' b' o')
  exact ⟨_, t, m, rfl, x⟩
end LoggedLedger.WideNodeRig.Rig
