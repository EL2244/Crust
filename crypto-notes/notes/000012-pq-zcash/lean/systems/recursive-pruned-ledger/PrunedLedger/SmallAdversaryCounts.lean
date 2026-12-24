import PrunedLedger.ClosedPayeeMemos
import Ledger.PlaySizeBounds
/-! The counting premises of enc_memo_closed on a small adversary -/
namespace PrunedLedger.MemoHops
open Hide Function LedgerResults
variable {N G U n q d : Nat}
theorem E2.Wr.mono {p : E2 G} : ∀ {n q q' d}, p.Wr N n q d → q ≤ q' → p.Wr N n q' d := by
  induction p with
  | ret => exact fun _ _ => trivial
  | coin k ih => exact fun h l v => ih v (h v) l
  | dec _ _ k ih => exact fun h l => ⟨h.1, fun v => ih v (h.2 v) l⟩
  | ask c k ih => exact fun h l => ⟨h.1.trans l, fun v => ih v (h.2 v) (by omega)⟩
  | pay _ _ _ _ _ _ _ _ k ih => exact fun h l => ⟨h.1, h.2.1, h.2.2.1.trans l, fun a e => ih a e (h.2.2.2 a e) (by omega)⟩
  | field _ _ _ _ k ih => exact fun h l => ⟨h.1, h.2.1.trans l, fun v => ih v (h.2.2 v) (by omega)⟩
def Gd (N U n : Nat) (a : E2 G) (q : Nat) : Prop := a.Wr N n q 0 ∧ ∀ ke o l, (a.inst ke o l).Once U []
theorem Gd.mono {a : E2 G} {q'} (h : Gd N U n a q) (l : q ≤ q') : Gd N U n a q' := ⟨h.1.mono l, h.2⟩
theorem gd_look {c π} {k : Nat → Table Tag → E2 G} (h : ∀ v π, Gd N U n (k v π) q) : Gd N U n (lookE c π k) (q + c.args.length) := by
  unfold lookE; split
  · exact (h _ _).mono (by omega)
  · rename_i x _ e
    have : x.2.length = c.args.length := by cases c <;> simp [pub] at e; rw [← e.2]; rfl
    exact ⟨⟨by omega, fun v => (h v _).1.mono (by omega)⟩, fun _ _ _ v => (h v _).2 _ _ _⟩
  · exact ⟨fun v => (h v _).1.mono (by omega), fun _ _ _ v => (h v _).2 _ _ _⟩
mutual
def wz : T → Nat | .h _ a => wzs a | _ => 0
def wzs : List T → Nat | [] => 0 | x :: a => wz x + wzs a + 1
end
mutual
theorem gd_ev : ∀ (x : T) {π q} {k : Nat → Table Tag → E2 G}, (∀ v π, Gd N U n (k v π) q) → Gd N U n (evE x π k) (q + wz x)
  | .w _, _, _, _, h => h _ _ | .atom _, _, _, _, h => gd_look h
  | .h _ a, _, _, _, h => gd_evs a fun _ _ => gd_look h
theorem gd_evs : ∀ (a : List T) {π q} {k : List Nat → Table Tag → E2 G}, (∀ v π, Gd N U n (k v π) (q + v.length)) →
    Gd N U n (evEs a π k) (q + wzs a)
  | [], _, _, _, h => h _ _
  | x :: a, _, q, _, h => (gd_ev x fun _ _ => gd_evs a (q := q + 1) fun _ _ => (h _ _).mono (by simp; omega)).mono (by rw [wzs]; omega)
end
/-- p shows or decodes c terms of size ≤ 9999 and then is some q in S -/
def Walk (S : Play Tag → Prop) : Play Tag → Nat → Prop
  | .shw (.w v) k, c + 1 => 0 ≤ 0 ∧ ∀ _ : Nat, Walk S (k v) c
  | .shw x k, c + 1 => wz x ≤ 9999 ∧ ∀ v, Walk S (k v) c
  | .dec (.h t a) k, c + 1 => wz (.h t a) ≤ 9999 ∧ ∀ v, Walk S (k v) c
  | p, _ => S p
theorem walk_gd {Q : M.Kem} (c) : ∀ p, Walk (fun p => PLift (∀ π, Gd (G := G) N U n (hd Q N p π) q) |> Nonempty) p c →
    ∀ π, Gd (G := G) N U n (hd Q N p π) (q + 9999 * c) := by
  induction c with
  | zero => intro p h; unfold Walk at h; split at h <;> first | contradiction | exact h.some.down
  | succ c ih =>
    intro p h π; unfold Walk at h; split at h
    · cases ‹c + 1 = _›; exact (ih _ (h.2 0) π).mono (by omega)
    · cases ‹c + 1 = _›; exact (gd_ev _ fun v => ih _ (h.2 v)).mono (by have := h.1; omega)
    · cases ‹c + 1 = _›; exact (gd_ev (.h _ _) fun v => ih _ (h.2 v)).mono (by have := h.1; omega)
    · exact (h.some.down π).mono (by omega)
def smallPlan : Pair 2 := .plan fun s => if s then (1, ⟨[], [(.addr 1 3, 37)], .addr 0 2, 3, 2, -40, 77, [], 9, [9]⟩, .fresh 1)
  else (0, ⟨[], [(.addr 0 1, 35)], .addr 0 2, 5, 3, -40, 77, [], 8, [9]⟩, .fresh 0)
def small (_ : Fin 2 → Nat) : AdvM 2 2 := .move smallPlan fun _ =>
  .entry (fun s => some (if s then ⟨0, 0, 1, 6, 8, 70⟩ else ⟨0, 0, 0, 4, 8, 71⟩)) fun e => .out (e.getD 1 0 % 2 = 0)
open Lean Elab Tactic Meta in
/-- builds one step of the proof term; the kernel checks it at the end -/
elab "wstep" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars (← g.getType)))
  if t.isConstOf ``True then g.assign (mkConst ``True.intro); replaceMainGoal [] else
  unless t.isAppOf ``And do throwError "end"
  let a := t.appFn!.appArg!; let m ← mkFreshExprSyntheticOpaqueMVar t.appArg!
  g.assign (mkApp4 (mkConst ``And.intro) a t.appArg!
    (mkApp3 (mkConst ``Nat.le_of_ble_eq_true) a.appFn!.appArg! a.appArg! (← mkEqRefl (mkConst ``true))) m)
  replaceMainGoal [(← m.mvarId!.intro1).2]
theorem last_gd {Q : M.Kem} (hN : 0 < N) (i : Fin 2) {a b c d e f g h j l} {k : Nat → Bool} : Nonempty (PLift (∀ π, Gd (G := 2) N 2 1
    (hd Q N (sys (i :: i :: a :: b :: c :: d :: e :: f :: g :: h :: j :: l) fun v => .ret (k v)) π) 80)) := ⟨⟨fun π => by
  simp only [sys, dec, hd, encodek, call, i.2, dite_true]
  exact ⟨⟨by simp [Nat.mod_lt _ hN], le_rfl, le_rfl, fun _ _ => trivial⟩, fun _ _ _ => ⟨i.2, fun _ _ => trivial⟩⟩⟩⟩
set_option maxRecDepth 100000 in
theorem small_gd (Q : M.Kem) (hN : 0 < N) (t ke) : Gd N 2 1 (ledger rows (toy .Q 2) Q N 3 small t ke) (80 + 9999 * 60) := by
  refine walk_gd 60 _ ?_ _
  cases t <;> repeat wstep
  exacts [last_gd hN 0, last_gd hN 1]
set_option maxRecDepth 100000 in
theorem small_sm (Q : M.Kem) (t ke o τ) : Small (play rows (toy .Q 2) (((small ke).fix Q o [] τ).side rows t)) 99999 := by
  obtain ⟨b, e⟩ : ∃ b, (small ke).fix Q o [] τ = .move smallPlan fun _ => .out b := by
    iterate 12 (cases τ; · exact ⟨_, rfl⟩); rename_i τ
    exact ⟨_, rfl⟩
  rw [e]; cases t <;> repeat wstep
end PrunedLedger.MemoHops
