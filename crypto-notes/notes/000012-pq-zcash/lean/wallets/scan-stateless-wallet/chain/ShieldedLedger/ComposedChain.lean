import ShieldedLedger.IntegrityEvents
import ShieldedLedger.CellCompleteness
import ShieldedLedger.PrunedValidator
/-! The composed chain: cells + consensus + the pruned validator over queued tries (QT). `Led.filed` is a ghost here:
    CoreOK never reads it. Every QT chain is a native-set chain (refine); a natively valid tx has evidence (evidence; no byte cap modelled). -/
namespace ShieldedLedgerModel
open Tm

def qtFiles (P : Params) (h : Nat) : QS → List Tm → List Ev → Option QS
  | q, [], [] => some q
  | q, x :: l, e :: es => if e.h = h then (qtFile P q x e).bind fun q' => qtFiles P h q' l es else none
  | _, _, _ => none
/-- chi per key inserted, at most half the block's burn (rounded down) -/
def updateReward (chi e : Nat) (l : List Item) : Nat := min (chi * (l.map (·.n)).sum) (e / 2)
theorem updateReward_le (chi e l) : 2 * updateReward chi e l ≤ e := by unfold updateReward; omega

/-- an event with its exclusion evidence and update items -/
structure QEvt where
  e : Evt
  evs : List Ev := []
  its : List Item := []
def qstep (P : Params) (E : Env) (s : Led) (q : QS) (x : QEvt) : Option QS :=
  match x.e with
  | .tx tx => qtFiles P tx.h q tx.nfs x.evs
  | .transparent _ _ => some q
  | .close _ _ _ _ cl => if cl = updateReward E.chi s.bburn.toNat x.its then qtEnd P q x.its else none
/-- the test on claim is switched off: the payout formula replaces it -/
def rulesQT : Rules := { claim := false }
inductive QSteps (P : Params) (E : Env) : Led × QS → Led × QS → Prop
  | refl (s) : QSteps P E s s
  | step {s0 s q q'} (x : QEvt) : QSteps P E s0 (s, q) → CoreOK rulesQT E s x.e → qstep P E s q x = some q' →
      QSteps P E s0 (apply {} E s x.e, q')
abbrev QReach (P : Params) (E : Env) (s : Led × QS) : Prop := QSteps P E ({}, QS.init) s
def qrun (P : Params) (E : Env) : Led × QS → List QEvt → Option (Led × QS)
  | s, [] => some s
  | s, x :: l => if CoreOK rulesQT E s.1 x.e then (qstep P E s.1 s.2 x).bind fun q' => qrun P E (apply {} E s.1 x.e, q') l else none
theorem qrun_steps {P E} : ∀ (l : List QEvt) {s0 s s'}, QSteps P E s0 s → qrun P E s l = some s' → QSteps P E s0 s'
  | [], _, _, _, h, hr => by cases hr; exact h
  | x :: l, _, _, _, h, hr => by
    unfold qrun at hr; split at hr
    · obtain ⟨q', h1, h2⟩ := Option.bind_eq_some_iff.1 hr
      exact qrun_steps l (.step x h ‹_› h1) h2
    · cases hr

theorem files_sound {P h} (hP : P.ok) : ∀ {l es q log q'}, Inv P q log → qtFiles P h q l es = some q' →
    (l.Nodup ∧ ∀ x ∈ l, x ≠ z ∧ x ∉ log) ∧ Inv P q' (log ++ l) ∧ q'.t = q.t
  | [], [], _, _, _, I, hq => by cases hq; simpa using I
  | [], _ :: _, _, _, _, _, hq => by simp [qtFiles] at hq
  | _ :: _, [], _, _, _, _, hq => by simp [qtFiles] at hq
  | x :: l, e :: es, q, log, q', I, hq => by
    simp only [qtFiles] at hq
    split at hq
    case isFalse => cases hq
    obtain ⟨q1, h1, h2⟩ := Option.bind_eq_some_iff.1 hq
    obtain ⟨a, b⟩ := file_sound hP I h1
    obtain ⟨⟨c, d⟩, f, g⟩ := files_sound hP b h2
    refine ⟨⟨List.nodup_cons.2 ⟨fun m => (d x m).2 (by simp), c⟩, fun y hy => ?_⟩, by simpa using f, g.trans (file_height h1)⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨fun e => b.1.1 (by simp [e]), a⟩
    · exact ⟨(d y hy).1, fun m => (d y hy).2 (by simp [m])⟩
theorem files_complete {P : Params} {h} (hP : P.ok) (h1 : h % P.g = 0) : ∀ {l q log}, Inv P q log → h < q.t → q.t ≤ h + P.G →
    l.Nodup → (∀ x ∈ l, x ≠ z ∧ x ∉ log) → ∃ es q', qtFiles P h q l es = some q'
  | [], q, _, _, _, _, _, _ => ⟨[], q, rfl⟩
  | x :: l, q, log, I, h2, h3, nd, f => by
    obtain ⟨e, q1, a, b⟩ := file_complete I (f x (by simp)).1 (f x (by simp)).2 h1 h2 h3
    rw [List.nodup_cons] at nd
    have ht := file_height b
    obtain ⟨es, q', c⟩ := files_complete hP h1 (file_sound hP I b).2 (ht ▸ h2) (ht ▸ h3) nd.2 fun y hy =>
      ⟨(f y (by simp [hy])).1, fun m => (List.mem_append.1 m).elim (f y (by simp [hy])).2
        fun m => nd.1 (List.mem_singleton.1 m ▸ hy)⟩
    exact ⟨e :: es, q', by simp [qtFiles, a, b, c]⟩

theorem cells_rq {E P m} : ∀ i l, CellsOK rulesQT E P m i l ↔ CellsOK {} E P m i l
  | _, [] => Iff.rfl
  | i, _ :: l => and_congr Iff.rfl (and_congr Iff.rfl (cells_rq (i+1) l))
theorem mint_rq (t) : ∀ j l, mintLeaves rulesQT t j l = mintLeaves {} t j l
  | _, [] => rfl
  | j, (_, _) :: l => by simp only [mintLeaves, mint_rq t (j+1) l]; rfl
theorem core_rq_tx {E s tx} : CoreOK rulesQT E s (.tx tx) ↔ CoreOK {} E s (.tx tx) :=
  and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (cells_rq _ _))))

structure CInv (P : Params) (s : Led × QS) : Prop where
  inv : Inv P s.2 s.1.filed
  t : s.2.t = s.1.ctx.length

theorem qstep_sound {P E s q q' x} (hP : P.ok) (I : CInv P (s, q)) (hc : CoreOK rulesQT E s x.e) (hq : qstep P E s q x = some q') :
    StepOK {} E s x.e ∧ CInv P (apply {} E s x.e, q') := by
  obtain ⟨e, evs, its⟩ := x
  cases e with
  | tx tx =>
    obtain ⟨a, b, c⟩ := files_sound hP I.inv hq
    exact ⟨⟨core_rq_tx.1 hc, fun _ => a⟩, b, c.trans I.t⟩
  | transparent => cases hq; exact ⟨⟨hc, fun _ => trivial⟩, I.inv, I.t⟩
  | close mints xout lay b cl =>
    simp only [qstep] at hq
    split at hq
    case isFalse => cases hq
    rename_i hcl
    have := updateReward_le E.chi s.bburn.toNat its
    obtain ⟨a, b⟩ := end_sound' hP I.inv hq
    obtain ⟨c1, c2, c3, ⟨c4, _⟩, c5, c6, c7⟩ := hc
    rw [mint_rq] at c7
    have ht : q.t = s.ctx.length := I.t
    exact ⟨⟨⟨c1, c2, c3, ⟨c4, fun _ => by omega⟩, c5, c6, c7⟩, fun _ => trivial⟩, a,
      by simp [apply, b, ht]⟩

theorem qsteps_refine {P E s s'} (hP : P.ok) (I : CInv P s) (h : QSteps P E s s') : Steps {} E s.1 s'.1 ∧ CInv P s' := by
  induction h with
  | refl => exact ⟨.refl _, I⟩
  | step x _ hc hq ih => have := qstep_sound hP ih.2 hc hq; exact ⟨.step _ ih.1 this.1, this.2⟩
theorem cinv_init (P) : CInv P ({}, QS.init) := ⟨Inv_init P, rfl⟩
/-- soundness: a chain the pruned validator accepts is a chain of the native set -/
theorem refine {P E s} (hP : P.ok) (h : QReach P E s) : Reach {} E s.1 := (qsteps_refine hP (cinv_init P) h).1
/-- completeness: a transaction valid with the native set has evidence in every reachable QT state -/
theorem evidence {P E s tx} (hP : P.ok) (hg : P.g = 8) (hG : 64 ≤ P.G) (h : QReach P E s) (hs : StepOK {} E s.1 (.tx tx)) :
    ∃ evs q', CoreOK rulesQT E s.1 (.tx tx) ∧ qstep P E s.1 s.2 ⟨.tx tx, evs, []⟩ = some q' := by
  have I := (qsteps_refine hP (cinv_init P) h).2
  have ⟨_, c2, c3, c4, _⟩ := hs.1
  have := c3 rfl; have := I.t
  obtain ⟨es, q', c⟩ := files_complete hP (h := tx.h) (hg ▸ c2) I.inv (by omega) (by omega) (hs.2 rfl).1 (hs.2 rfl).2
  exact ⟨es, q', core_rq_tx.2 hs.1, c⟩

/-- the integrity statement for the composed model -/
structure Integrity (E : Env) (s : Led) : Prop where
  filed_once : s.filed.Nodup
  leaves_distinct : s.leaves.Nodup
  nf_leaf_iff : ∀ (i j : Nat) g g' (o o' : Opening), s.leaves[i]? = some (o.lam g) → s.leaves[j]? = some (o'.lam g') →
    (o.nf g = o'.nf g' ↔ i = j)
  solvent : s.pool = ((s.unspent.map valOf).sum : Nat)
  supply : s.pool + s.ext + s.burnt + s.bburn + s.fees = (((List.range s.ctx.length).map E.subsidy).sum : Nat)
  nonneg : 0 ≤ s.burnt ∧ 0 ≤ s.bburn ∧ 0 ≤ s.fees
  txid_once : (s.acc.map (·.2.2.txid E)).Nodup
  log : s.filed = s.acc.flatMap (·.2.2.nfs)
  cover : ∀ r ∈ s.acc, r.2.1 = s.c r.2.2.h ∧ ∃ sc, Cover E r.1 r.2.1.2 r.2.2 sc
theorem integrity {E s} (h : Reach {} E s) : Integrity E s where
  filed_once := (linv h).filed
  leaves_distinct := (linv h).leaves
  nf_leaf_iff _ _ _ _ _ _ hi hj := ⟨fun e => Decidable.byContradiction fun ne => leaf_nf_distinct h hi hj ne e,
    fun e => (nf_unique (Option.some.inj (hi.symm.trans (e ▸ hj)))).1⟩
  solvent := (solvency h).1
  supply := issued_eq h ▸ supply h
  nonneg := (burn_nonneg h).2
  txid_once := (txid_once h).1
  log := (linv h).log
  cover r hr := ⟨(acc_ctx h r hr).2, cover h r hr⟩
theorem integrity_qt {P E s} (hP : P.ok) (h : QReach P E s) : Integrity E s.1 := integrity (refine hP h)

theorem qsteps_trans {P E a b c} (h : QSteps P E a b) (h' : QSteps P E b c) : QSteps P E a c := by
  induction h' with
  | refl => exact h
  | step x _ hc hq ih => exact .step x ih hc hq
/-- end to end: inputs that were leaves when block h was open, with unfiled nf and a signed plan, are spendable
    under the pruned validator, whatever their age and whatever was pruned -/
theorem spendable_qt {P E s0 s fg fa fm} {T : Live.Plan} {tx0 : Tx} (hP : P.ok) (hg : P.g = 8) (hG : 64 ≤ P.G)
    (r0 : QReach P E s0) (r1 : QSteps P E s0 s) (hf : fg ∈ E.algs ∧ E.Vf fg fa fm = true)
    (hne : tx0.cells ≠ []) (hm : tx0.cells.length ≤ 2048)
    (hn : tx0.nfs = T.acts.map (·.nf)) (hc : tx0.cms = T.acts.map (·.cm))
    (hs : Live.Signed E (tx0.sh E) 0 T) (hbal : (Live.sIn T.acts : Int) - Live.sOut T.acts = tx0.pub)
    (hpub : -2^51 < tx0.pub ∧ tx0.pub < 2^51) (hnd : tx0.nfs.Nodup)
    (h : Nat) (h8 : h % 8 = 0) (h0 : s0.1.ctx.length ≤ h) (hw : s.1.ctx.length ≤ h + 64 ∧ h + 11 ≤ s.1.ctx.length)
    (hd : ∀ r ∈ T, Live.Dl h r.1.D ∧ (r.1.lo = 0 → tx0.phi E (s.1.c h).2 ≤ r.1.cap))
    (hb : ∀ x ∈ T.acts, openingOK {} E x ∧ (x.o.val = 0 ∨ x.o.lam x.alg ∈ s0.1.leaves) ∧ outputOK {} x)
    (hnew : ∀ x ∈ tx0.nfs, x ∉ s.1.filed) :
    ∃ tx evs q', tx.txid E = tx0.txid E ∧ QReach P E (apply {} E s.1 (.tx tx), q') ∧
      qstep P E s.1 s.2 ⟨.tx tx, evs, []⟩ = some q' := by
  have st := (qsteps_refine hP (qsteps_refine hP (cinv_init P) r0).2 r1).1
  obtain ⟨tx, a, _, _, _, _, ok⟩ := Live.spendable hf hne hm hn hc hs hbal hpub hnd s.1 h h8 hw hd
    (fun x hx => ⟨(hb x hx).1, (hb x hx).2.1.imp id fun m => roots_complete st m h0 (by omega), (hb x hx).2.2⟩) hnew
  obtain ⟨evs, q', c, d⟩ := evidence hP hg hG (qsteps_trans r0 r1) ok
  exact ⟨tx, evs, q', a, .step ⟨.tx tx, evs, []⟩ (qsteps_trans r0 r1) c d, d⟩
end ShieldedLedgerModel
