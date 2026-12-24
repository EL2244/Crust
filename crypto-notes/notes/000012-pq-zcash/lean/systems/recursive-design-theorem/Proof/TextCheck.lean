import Proof.ReadPrimitives
import Validator.InnerShared
import LedgerRules.ChildRowsAccept
/-! What the check of a text says; acceptance on a set of calls. -/
set_option linter.deprecated false
namespace ReadStatement.InnerProofs
open CompiledCircuits TowerField List
open Leaf (BK Gate d4)
theorem run_eq {β} (A : Alg β) (t) : run A t = cata A t := Subtype.property (p := fun v => v = cata A t) _
theorem cata_ev (σ) : ∀ t, cata (evA σ) t = t.ev ⟨σ, RecursiveGate.RootCheck.noC, fun _ _ => []⟩
  | .nil => rfl
  | .cons h t => by rw [cata, cata_ev σ h, cata_ev σ t]; rfl
  | .app _ t | .out _ t => by rw [cata, cata_ev σ t]; rfl
theorem in_ev {P} {ρ ρ' : Env} (e : ∀ i, P i = true → ρ.v i = ρ'.v i) : ∀ t, cata (inA P) t = true → t.ev ρ = t.ev ρ'
  | .nil, _ => rfl
  | .cons h t, a => by have a := Bool.and_eq_true_iff.1 a; rw [Tm.ev, Tm.ev, in_ev e h a.1, in_ev e t a.2]
  | .out _ t, a => by rw [Tm.ev, Tm.ev, in_ev e t a]
  | .app o t, a => by have ⟨a, b⟩ := Bool.and_eq_true_iff.1 a; rw [Tm.ev, Tm.ev, in_ev e t a]; cases o <;> first | rfl | (cases b; done) | simp only [sem, e _ b]
variable {f g : ReadStatement.Cf} {z σ τ : ℕ → K} {C : Set Call} {X : Tx} {y : Item}
theorem bk_iff : bk f z = true ↔ BK (RecursiveGate.gr (cf f)) z := by
  have e : z 191 >>> 2 = 0 ↔ ∀ i, 2 ≤ i → (z 191).getLsbD i = false := ⟨fun h i l => by simpa [Nat.add_sub_cancel' l] using congrArg (·.getLsbD (i - 2)) h, fun h => BitVec.eq_of_getLsbD_eq fun i _ => by simp [h]⟩
  simp only [bk, BK, Gate, Block.SelRel, Block.AluRel, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, all_eq_true, mem_range, e, and_assoc, ← Bool.not_eq_true, ← imp_iff_not_or]
  refine and_congr_left' (imp_congr_right fun _ => ⟨fun ⟨a, b⟩ => ⟨_, Prod.ext (congrArg toD a).symm rfl, fun h => congrArg toD (b h)⟩, fun ⟨_, a, b⟩ => ⟨(congrArg (ofD ·.1) a).symm, fun h => b h ▸ (congrArg (ofD ·.2) a).symm⟩⟩)
theorem bk_on (e : (z 167).getLsbD 56 = true → g (cal z) = f (cal z)) : bk g z = bk f z := by unfold bk; cases h : (z 167).getLsbD 56; rfl; rw [e h]
theorem bk_cg (e : ∀ j, 166 ≤ j → j < 193 → σ j = τ j) : cal σ = cal τ ∧ bk f σ = bk f τ := by
  have c : cal σ = cal τ := by simp only [cal, d4, e, Nat.reduceLeDiff, Nat.reduceLT, Nat.reduceAdd, le_refl]
  refine ⟨c, ?_⟩; unfold bk Block.cin
  rw [c, all_congr rfl fun u => by rw [e (180 + _) (by omega) (by omega)], show range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] from rfl]
  simp only [all_cons, Block.inW, d4, e, Nat.reduceLeDiff, Nat.reduceLT, Nat.reduceAdd, if_true, if_false, all_nil]; rfl
theorem sig_item {n c} (h : dom c = true) : sig ((item n τ).getD · 0) c = τ c := by
  simp only [sig, h, if_true]; simp only [dom, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rw [item, getD_append_right _ _ _ _ (Nat.le_add_right 16 _), show length _ = 16 from rfl, Nat.add_sub_cancel_left, getD_eq_getElem _ _ (by simp; omega), getElem_map, getElem_range]
  refine congrArg τ ?_; unfold col; split <;> omega
/-- the check, as a statement -/
def Chk (X : Tx) (f : ReadStatement.Cf) (σ : ℕ → K) : Prop := X.fit = true ∧ σ 168 = 1#64 ∧ (∀ q ∈ X.rq, Holds σ q) ∧ (∀ b ∈ X.bl, bk f (RowChecker.blk σ b) = true) ∧
  (∀ c, ∀ v ∈ X.zs.ev ⟨σ, c, fun _ _ => []⟩, v = 0) ∧ ∀ j < 8, σ (204 + 6 * j) = 0 ∨ σ (204 + 6 * j) = 1
theorem fit_sp (h : X.fit = true) : X.ok = true ∧ (∀ q ∈ X.rq, (∀ e ∈ q.2, dom e.1 = true) ∧ ∀ p ∈ q.1, (∀ e ∈ p.1, dom e.1 = true) ∧ ∀ e ∈ p.2, dom e.1 = true) ∧ (∀ b ∈ X.bl, dom (256 * b + 166) = true) ∧ cata (inA dom) X.zs = true := by
  simp only [Tx.fit, Bool.and_eq_true, all_eq_true, run_eq] at h; exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem chk_iff : X.chk f σ = true ↔ Chk X f σ := by
  simp only [Tx.chk, Chk, Bool.and_eq_true, all_eq_true, decide_eq_true_eq, mem_range, run_eq, cata_ev, and_assoc]
  exact and_congr_right fun h => and_congr_right' (and_congr_right' (and_congr_right' (and_congr_left' ⟨fun a c => in_ev (ρ := ⟨σ, RecursiveGate.RootCheck.noC, fun _ _ => []⟩) (ρ' := ⟨σ, c, fun _ _ => []⟩) (fun _ _ => rfl) _ (fit_sp h).2.2.2 ▸ a, fun a => a _⟩)))
theorem Chk.cg (h : Chk X f τ) (e : ∀ c, dom c = true → σ c = τ c) : Chk X f σ ∧ X.calls σ = X.calls τ := by
  obtain ⟨a, b, c, d, p, q⟩ := h; obtain ⟨-, r, s, t⟩ := fit_sp a
  have v : ∀ x : CompiledCircuits.Kv, (∀ e ∈ x, dom e.1 = true) → ev σ x = ev τ x := fun x => by induction x with | nil => exact fun _ => rfl | cons u x i => exact fun m => by rw [ev, ev, e _ (m _ (.head _)), i fun _ n => m _ (.tail _ n)]
  have w : ∀ x : List (CompiledCircuits.Kv × CompiledCircuits.Kv), (∀ p ∈ x, (∀ e ∈ p.1, dom e.1 = true) ∧ ∀ e ∈ p.2, dom e.1 = true) → dot σ x = dot τ x := fun x => by
    induction x with | nil => exact fun _ => rfl | cons u x i => exact fun m => by rw [dot, dot, v _ (m _ (.head _)).1, v _ (m _ (.head _)).2, i fun _ n => m _ (.tail _ n)]
  have k : ∀ b ∈ X.bl, ∀ j, 166 ≤ j → j < 193 → RowChecker.blk σ b j = RowChecker.blk τ b j := fun b m j l n => e _ (by
    have := s b m; simp only [dom, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this ⊢; omega)
  refine ⟨⟨a, (e _ rfl).trans b, fun q m => (w _ (r q m).2).trans ((c q m).trans (v _ (r q m).1).symm), fun b m => (bk_cg (k b m)).2.trans (d b m), fun c => in_ev (ρ := ⟨τ, c, _⟩) (ρ' := ⟨σ, c, _⟩) (fun i h => (e i h).symm) _ t ▸ p c,
    fun j l => e (204 + 6 * j) (by interval_cases j <;> rfl) ▸ q j l⟩, ?_⟩
  erw [Tx.calls, filter_congr fun b m => congrArg (·.getLsbD 56) (k b m 167 (by omega) (by omega))]
  exact map_congr_left fun b m => (bk_cg (f := f) (k b (mem_filter.1 m).1)).1
def Tx.out (X : Tx) (f : ReadStatement.Cf) (σ : ℕ → K) : Shown := ⟨kd (X.kind + (σ 247).toNat), X.ds.map fun b => ofD (d4 σ (256 * b + 184)), X.cx.map (⟨σ ·⟩) ++ said f (X.calls σ)⟩
theorem acc_iff {s} : X.acc f y = some s ↔ Chk X f (sig (y.getD · 0)) ∧ s = X.out f (sig (y.getD · 0)) := by
  rw [Tx.acc, ← chk_iff, Option.ite_none_right_eq_some, Option.some_inj, eq_comm (b := s), show (fun i => y.toArray.getD i 0) = (y.getD · 0) from funext fun i => by simp]; rfl
theorem said_eq : ∀ {l}, said f l = said g l ↔ ∀ u ∈ l, f u = g u
  | [] => by simp [said]
  | u :: l => by
    rw [forall_mem_cons, ← said_eq, said, said, flatMap_cons, flatMap_cons]
    refine ⟨fun h => (append_inj h rfl).imp_left fun h => ?_, fun h => by rw [h.1]; exact congrArg _ h.2⟩
    beta_reduce at h; generalize f u = a, g u = b at h; obtain ⟨⟨⟩, ⟨⟩⟩ := a; obtain ⟨⟨⟩, ⟨⟩⟩ := b; simpa [W.l, and_assoc] using h
/-- accepted whatever is answered outside C: the check holds and reads calls of C only -/
theorem on_iff {s} : On f C (X.acc · y = some s) ↔ X.acc f y = some s ∧ ∀ u ∈ X.calls (sig (y.getD · 0)), u ∈ C := by
  classical
  simp only [On, acc_iff]
  refine ⟨fun h => ⟨h f fun _ _ => rfl, fun u m => by_contra fun n => ?_⟩, fun ⟨⟨c, e⟩, h⟩ g a => ⟨⟨c.1, c.2.1, c.2.2.1, fun b m => (bk_on fun o => a (h _ (mem_map_of_mem (mem_filter.2 ⟨m, o⟩)))).trans (c.2.2.2.1 b m), c.2.2.2.2⟩,
    by rw [e, Tx.out, Tx.out, said_eq.2 fun u m => a (h u m)]⟩⟩
  have := said_eq.1 (append_cancel_left (congrArg (·.ctx) ((h f fun _ _ => rfl).2.symm.trans (h (fun v => if v ∈ C then f v else ({ (f v).1 with a := (f v).1.a + 1 }, (f v).2)) fun _ m => if_pos m).2))) u m
  simpa [n] using congrArg (·.1.a) this
end ReadStatement.InnerProofs
