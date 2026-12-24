import MergedToy.PinTables
import Join.PressWorld
/-! The hash of the kit: the sponge on the proofs' calls and the ledger's H on calls of the domain 77, which no proof makes. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace MergedToy
open LoggedLedger TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame LoggedLedger.ApprovalProof LoggedLedger.ApprovalProof.Plan WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.NarrowNodeRig 
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
section
variable {C : Car} (D : Std C) {h h' : Byte × Str → Wd 64} (e : ∀ x, x.1 ≠ 77 → h x = h' x) (id : C.Ty)
theorem tot_dom {ok x j} (n : x.1 ≠ 77) : (tot ok x j).1 ≠ 77 := by unfold tot; split_ifs; exacts [n, by show (0 : Byte) ≠ 77; decide]
include e
theorem inp_eq : ∀ τ, D.w.inp h id τ = D.w.inp h' id τ ∧ (D.w.inp h id τ).1 ≠ 77
  | .first y t => by
    rw [Wire.inp, Wire.inp, Wire.R, Wire.R, Wire.hb, Wire.hb, e _ (by show (31 : Byte) ≠ 77; decide), Wire.s0]
    exact ⟨rfl, by cases D.w.node id <;> (show (_ : Byte) ≠ 77; simp [Wire.fr])⟩
  | .next τ m => by
    obtain ⟨a, b⟩ := inp_eq τ
    rw [Wire.inp, Wire.inp, ← a, Wire.Mh, Wire.Mh, Wire.hb, Wire.hb, e _ (by show (31 : Byte) ≠ 77; decide), Wire.s1, Wire.s1, Wire.hb, Wire.hb,
      e (D.w.emb _) b]
    exact ⟨rfl, tot_dom (by cases D.w.node id <;> (show (_ : Byte) ≠ 77; simp [Wire.fr]))⟩
theorem top_eq (i) : ∀ (ys) k s j, s.1 ≠ 77 → h (LoggedLedger.top h (D.w.nd id i) k s j ys) = h' (LoggedLedger.top h' (D.w.nd id i) k s j ys)
  | [], _, _, _, n => e _ n
  | y :: ys, k, s, j, n => by
    rw [LoggedLedger.top, LoggedLedger.top, ← e s n]
    refine top_eq i ys _ _ _ ?_
    rw [Wire.nd]; cases D.w.node id; exacts [by show (31 : Byte) ≠ 77; decide, tot_dom (by show (20 : Byte) ≠ 77; decide)]
theorem D_eq (τ) : D.w.D h id τ = D.w.D h' id τ := by
  rw [Wire.D, Wire.D, Wire.hb, Wire.hb, top_eq D e id _ _ _ (D.w.emb _) _ (inp_eq D e id τ).2, (inp_eq D e id τ).1]
theorem climb_eq : ∀ (ys) k x j, climbH h (D.w.encNode id) k x j ys = climbH h' (D.w.encNode id) k x j ys
  | [], _, _, _ => rfl
  | y :: ys, k, x, j => by
    rw [climbH, climbH, e _ (by rw [Wire.encNode]; cases D.w.node id; exacts [by show (31 : Byte) ≠ 77; decide, by show (18 : Byte) ≠ 77; decide]), climb_eq ys]
theorem leaf_eq (z) : h (D.w.encLeaf id z) = h' (D.w.encLeaf id z) :=
  e _ (tot_dom (by cases D.w.node id <;> (show (_ : Byte) ≠ 77; simp [Wire.fr])))
end
variable (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) (V : Side K) (w0 : V.par.Wit) (r : NRow)
noncomputable def mix (x : Byte × Str) : Wd 64 := if x.1 = 77 then V.H x.2 else hB T.sy T.P.p x
theorem mix_eq (x : Byte × Str) (n : x.1 ≠ 77) : hB T.sy T.P.p x = mix T V x := (if_neg n).symm
noncomputable abbrev S0 := kit T V w0 r (mix T V) (gam T V w0 r) (sl T V w0 r)
noncomputable abbrev SK := WideNodeRig.Rig.sizes (S0 T V w0 r) (fun _ => 402) (S0 T V w0 r).kind (S0 T V w0 r).emb (S0 T V w0 r).slice
noncomputable abbrev sys := (framed (SK T V w0 r) (std T V).w).sys
theorem acc_iff (h Γ s) (x : (bytes (car T V)).Rec) (b) : (framed (kit T V w0 r h Γ s) (std T V).w).sys.Accepts x b b.col ↔
    (framed (R0 T V w0 r) (std T V).w).sys.Accepts x b b.col := by
  have a1 : ∀ h Γ s hd st nv, (framed (kit T V w0 r h Γ s) (std T V).w).sys.Accepts ⟨.one, hd, st, nv⟩ b b.col ↔ ((std T V).w.Shape .one hd none (b.τ 5) ∧
      T.Zs1 (C := car T V) (b.τ 5)) ∧ (n1 T V fun _ => 0).acc hd b.col (Function.invFun id (nv 0)) (b.τ 5) (Rec.past (C := bytes (car T V)) ⟨.one, hd, st, nv⟩ 5) (st 5).ρ :=
    fun _ _ _ _ _ _ => and_congr (and_congr_left' (by rw [if_neg (by simp [Kit.leaf, Rec.pre])]; rfl))
      ⟨fun a => a _ (mem_singleton_self _), fun a _ m => mem_singleton.mp m ▸ a⟩
  have a2 : ∀ h Γ s hd st nv, (framed (kit T V w0 r h Γ s) (std T V).w).sys.Accepts ⟨.grp, hd, st, nv⟩ b b.col ↔ ((std T V).w.Shape .grp hd (some 0) (b.τ 6) ∧
      True) ∧ (tp T V w0 r).acc hd b.col (b.τ 6) (Rec.past (C := bytes (car T V)) ⟨.grp, hd, st, nv⟩ 6) (st 6).ρ :=
    fun _ _ _ _ _ _ => and_congr (and_congr_left' (by rw [if_pos (by rfl)]; rfl)) Iff.rfl
  have a3 : ∀ h Γ s hd st nv, (framed (kit T V w0 r h Γ s) (std T V).w).sys.Accepts ⟨.app, hd, st, nv⟩ b b.col ↔ ((std T V).w.Shape .app hd (some 0) (b.τ 2) ∧
      True) ∧ (ap T V w0).acc hd b.col (b.τ 2) (Rec.past (C := bytes (car T V)) ⟨.app, hd, st, nv⟩ 2) (st 2).ρ :=
    fun _ _ _ _ _ _ => and_congr (and_congr_left' (by rw [if_pos (by rfl)]; rfl)) Iff.rfl
  obtain ⟨_ | _ | _, hd, st, nv⟩ := x
  · exact (a1 h Γ s hd st nv).trans (a1 (hB T.sy T.P.p) (fun _ => 0) (fun _ _ _ => b0 T V) hd st nv).symm
  · exact (a2 h Γ s hd st nv).trans (a2 (hB T.sy T.P.p) (fun _ => 0) (fun _ _ _ => b0 T V) hd st nv).symm
  · exact (a3 h Γ s hd st nv).trans (a3 (hB T.sy T.P.p) (fun _ => 0) (fun _ _ _ => b0 T V) hd st nv).symm
def lst : Mt → ℕ | .one => 5 | .grp => 6 | .app => 2
theorem last_eq (h Γ s id) : (framed (kit T V w0 r h Γ s) (std T V).w).sys.last id = lst id := by cases id <;> rfl
noncomputable def ps : Mt → Cg T → Finset ℕ | .one => (n1 T V fun _ => 0).pos | .grp => (tp T V w0 r).pos | .app => (ap T V w0).pos
theorem pos_eq (h Γ s id) : (framed (kit T V w0 r h Γ s) (std T V).w).sys.pos id = ps T V w0 r id := by cases id <;> rfl
theorem chk_iff (h Γ s) (x : (bytes (car T V)).Rec) (b) : (framed (kit T V w0 r h Γ s) (std T V).w).sys.Check x b ↔
    (∀ i ≤ lst x.id, (x.st i).d = (std T V).w.D h x.id (b.τ i)) ∧ (∀ p ∈ ps T V w0 r x.id (x.st (lst x.id)).ρ, (b.path p).length = (R0 T V w0 r).depth x.id ∧
      climbH h ((std T V).w.encNode x.id) 0 (h ((std T V).w.encLeaf x.id (b.salt p, b.col p))) p (b.path p) = (R0 T V w0 r).cap x.id b.rt p) ∧
    (framed (R0 T V w0 r) (std T V).w).sys.Accepts x b b.col := by
  rw [← acc_iff T V w0 r h Γ s, Sys.Check, Sys.rpos, last_eq, pos_eq]
theorem SK_eq : SK T V w0 r = S0 T V w0 r := rfl
/-- Check does not see the change of hash, weights or slices. -/
theorem check_iff {x : (bytes (car T V)).Rec} {b : (bytes (car T V)).Body} :
    (framed (R0 T V w0 r) (std T V).w).sys.Check x b ↔ (sys T V w0 r).Check x b := by
  have a := chk_iff T V w0 r (hB T.sy T.P.p) (fun _ => 0) (fun _ _ _ => b0 T V) x b
  have c := chk_iff T V w0 r (mix T V) (gam T V w0 r) (sl T V w0 r) x b
  simp only [D_eq (std T V) (mix_eq T V), climb_eq (std T V) (mix_eq T V), leaf_eq (std T V) (mix_eq T V)] at a
  exact a.trans c.symm
end MergedToy
