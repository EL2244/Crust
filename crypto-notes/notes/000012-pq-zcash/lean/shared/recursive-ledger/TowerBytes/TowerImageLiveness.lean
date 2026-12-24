import TowerBytes.TowerImageTest
import TowerBytes.NativeLiveness
/-! Liveness on the image: stamps that the mempool check admits can be merged, cut, lifted and wrapped, down to the relation of the image's own programs. -/
namespace TowerProofs.ByteImages.MergeTowerImage
open SlotProgramsModel SlotProgramsModel.ChainGlue
open Rows (E)
theorem rows_ren {VT μ P tv x W} (h : renOk VT μ P = true) (r : (ren VT μ P).Rows tv x W) : P.Rows tv x W := by
  simp only [renOk, vOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, Array.all_eq_true_iff_forall_mem] at h
  have f : ∀ w, (ren VT μ P).fv w = P.fv w := fun w => funext₂ fun s p => by
    simp only [Prog.fv, ren, Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases e : P.form[s[p]?.getD 0]? with
    | none => rfl
    | some l =>
      have := h.2 l (Array.mem_of_getElem? e); clear e; simp only [Option.map_some, Option.getD_some]
      induction l with
      | nil => rfl
      | cons t l i => rw [List.map_cons, SlotProgramsModel.tsum, SlotProgramsModel.tsum, i fun t m => this t (.tail _ m), ap, ap, (h.1 _ (this t (.head _))).2]
  refine ⟨r.1, fun l m => ?_, fun c m => f _ ▸ r.2.2 c m⟩
  rw [← r.2.1 l m]; clear m; induction l with | nil => rfl | cons p l i => rw [Prog.rowv, Prog.rowv, i, f]; rfl
theorem runs {α} {a : α} : ∀ {p : OP Rows.In Rows.Out α}, p.run E = a → p.Runs (fun g => g.2 = E g.1) a
  | .ret _, h => h ▸ .ret
  | .ask .., h => .ask rfl (runs h)
namespace Im
variable (I : Im) {σ : Type} (a : Ad σ) (fd : ℕ → Q × Q) (l : ℕ → Prog → PG Fm → (ℕ → ℕ) × List (Ins Fm × Fm × ℕ))
def kd (x : ℕ) : Kid := ⟨r32 (I.rc x) 0, if x = 0 then 2 ^ (I.gg 0 + 5) else 2, [fd x], a.body x⟩
/-- format x as the child of program x -/
def liveFormat (x : ℕ) : Bool := let T := I.T.getD x ListProofImage.e0; let P := ren a.VT (a.ν x) T; let c := I.kd a fd x; let τ := P.tb; let y := a.AT (x + 1) τ
  let v := if x = I.r then (Top.m c).pg a.u.bv else if x = 0 then txtB (I.uk a) true c (fd x) else txtM (I.uk a) (2 ^ (I.gg 0 + 3 + x)) c (fd x); let z := l x P v
  (renOk a.VT (a.ν x) T && P.wf && Full.full τ z.1 y.1 y.2 v z.2 (a.sf (x + 1))) && (x = 0 || noPub c.body && I.V[x - 1]?.all fun R => okN R a.VT (a.μ x) (a.inv x) (a.ix x) (a.A x) 2 (last c (fd x)))
def live : Bool := (okA (I.uk a) a.VT && hw I.s 4 < 16 && 4 ≤ I.gg 0 && 0 < I.r) && SliceQuantum.tasks ((List.range (I.r + 1)).map fun x _ => I.liveFormat a fd l x)
def pub (N : List Q) (i : ℕ) : Q := N.getD (i - 1) 0
theorem stm_eq (b L) : I.stm b L = hI E (I.uk a) (ch E (I.uk a) L) b := by
  have : hsh (I.cv 0) = hI E (I.uk a) := funext₂ fun _ _ => by simp only [hsh, hF, out4, p2, h0, LF2, uk, List.tail_cons, List.getD_cons_zero, List.getD_cons_succ]
  simp only [stm, this, ch]
theorem run_det {α} {a : α} {p : OP Rows.In Rows.Out α} (h : p.Runs (fun g => g.2 = E g.1) a) : p.run E = a := by
  induction h with | ret => rfl | ask m _ i => dsimp only at m; subst m; exact i
variable {I a fd l} (h : I.live a fd l = true)
theorem stamp1 {x b L p} (m : x ≤ I.r) (s : (I.stamp x [(b, L)] p).run E = true) : L.length ≤ 2 ^ (I.gg 0 + 2 + x) ∧ ∃ R, I.V[x - 1]? = some R ∧ (nodeCheck R I.tv [(I.stm b L).1, (I.stm b L).2] p).Runs (fun g => g.2 = E g.1) true := by
  simp only [stamp, List.map, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq, if_neg (Nat.not_lt.2 m), Nat.min_eq_left m, node, run] at s
  split_ifs at s with u <;> try cases s
  split at s; exacts [⟨u.2, _, ‹_›, runs s⟩, nomatch s]
include h
attribute [local irreducible] okN Full.full renOk Prog.wf noPub okA nodeCheck stm
theorem part (x) (m : x ≤ I.r) : (okA (I.uk a) a.VT = true ∧ (I.uk a).spd < 16 ∧ 4 ≤ I.gg 0 ∧ 0 < I.r) ∧ I.liveFormat a fd l x = true := by
  simp only [live, Bool.and_eq_true, decide_eq_true_eq, SliceQuantum.tasks_iff, List.forall_mem_map, List.mem_range, and_assoc] at h; exact ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2 x (by omega)⟩
/-- two admitted stamps of rank x on ordered cells (head = last pushed), any ordered part T of their union, an anchor at or over both -/
theorem merge {α β} [LinearOrder β] {κ : α → β} (w : α → Q × Q) {x b b' p p' rt hr sp} {e : Q} {C D T : List α} (x0 : 0 < x) (m : x < I.r) (sC : Fall κ C) (sD : Fall κ D) (sT : Fall κ T) (s : ∀ x ∈ T, x ∈ C ∨ x ∈ D)
    (le : BitVec.toNat e < 2 ^ 64) (i : (I.stamp x [(b, C.map w)] p).run E = true) (j : (I.stamp x [(b', D.map w)] p').run E = true) : let an := anc E (I.uk a) e rt hr sp; let N := I.stm an (T.reverse.map w)
    NearF E (I.uk a) an sp b → NearF E (I.uk a) an sp b' → ∃ W, (I.T.getD x ListProofImage.e0).Rows I.tv (pub [N.1, N.2]) W := fun u v => by
  obtain ⟨⟨ha, sd, -⟩, k⟩ := part h x m.le; obtain ⟨c, R, q, i⟩ := stamp1 m.le i; obtain ⟨d, _, q', j⟩ := stamp1 m.le j; cases q.symm.trans q'
  simp only [liveFormat, if_neg m.ne, if_neg x0.ne', q, Option.all_some, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, x0.ne', false_or] at k
  have n : (I.kd a fd x).ns = 2 := if_neg x0.ne'; rw [List.length_map] at c d; rw [I.stm_eq a] at i j
  exact (merge_live (P := ren ..) (n ▸ k.2.2) k.2.1 k.1.1.2 ha sd w k.1.2 n (by rw [show I.gg 0 + 3 + x = I.gg 0 + 2 + x + 1 by omega, pow_succ]; omega) sC sD sT s le u v i j (I.stm_eq a ..).symm 0).imp fun _ r => rows_ren k.1.1.1 r.1
/-- an admitted stamp of the last rank is a client of the wraps' program -/
theorem close {b L p} (i : (I.stamp I.r [(b, L)] p).run E = true) : ∃ W, (I.T.getD I.r ListProofImage.e0).Rows I.tv (pub (ListProofImage.dig (r32 (I.rc I.r) 0) [(I.stm b L).1, (I.stm b L).2])) W := by
  obtain ⟨⟨-, -, -, x0⟩, k⟩ := part h _ le_rfl; obtain ⟨-, R, q, i⟩ := stamp1 le_rfl i
  simp only [liveFormat, if_true, q, Option.all_some, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, x0.ne', false_or] at k
  have n : (I.kd a fd I.r).ns = 2 := if_neg x0.ne'
  refine (wrap_live (P := ren ..) (S := [_, _]) (n ▸ k.2.2) k.2.1 k.1.1.2 k.1.2 rfl n.symm i (fun d g => ?_) 0).imp fun _ r => rows_ren k.1.1.1 r.1
  have := run_det g.2.1; simp only [kd] at this
  match d, g.1 with | [y, z], _ => rw [ListProofImage.dig, this]; simp [pub, dq, d2, q2_eta]
/-- a batch whose proof passes the rank-0 text txtB; any set t of slots that open -/
theorem base {S rt hr sp} {e : Q} {D b : ℕ → Q × Q} {t : ℕ → Bool} (ls : S.length = 2 ^ (I.gg 0 + 5)) (le : BitVec.toNat e < 2 ^ 64) : let u := I.uk a; let an := anc E u e rt hr sp
    let N := I.stm an (((List.range (2 ^ (I.gg 0 + 3))).filter t).map fun j => hI E u (D j) (SlotProgramsModel.pr S (2 * j + 1))).reverse
    (∀ j, NearF E u an sp (b j)) → (∀ j, t j → hI E u (D j) (b j) = SlotProgramsModel.pr S (2 * j)) → Has E ⟨a.VT, I.tv, pub [N.1, N.2]⟩ S (I.kd a fd 0) (fd 0) S → ∃ W, (I.T.getD 0 ListProofImage.e0).Rows I.tv (pub [N.1, N.2]) W := by
  obtain ⟨⟨ha, sd, g, x0⟩, k⟩ := part h 0 (Nat.zero_le _); obtain ⟨j, g⟩ := Nat.exists_eq_add_of_le g
  simp only [liveFormat, if_neg x0.ne, if_true, Bool.and_eq_true] at k
  rw [show 2 ^ (I.gg 0 + 3) = 128 * 2 ^ j by rw [g]; ring]; intro u an N v q p
  exact (wit (P := ren ..) k.1.1.2 k.1.2 (fun _ hf => txtB_sim hf _ _ _ _) (txtB_can (ϖ := ⟨a.VT, _, _⟩) ha sd ls (show 2 ^ (I.gg 0 + 5) / 4 = _ by rw [g, show 2 ^ (4 + j + 5) = 4 * (128 * 2 ^ j) by ring]; omega) le v (fun j _ => q j) p (I.stm_eq a ..).symm) 0).imp fun _ r => rows_ren k.1.1.1 r.1
#print axioms merge
#print axioms close
#print axioms base
end Im
end TowerProofs.ByteImages.MergeTowerImage
