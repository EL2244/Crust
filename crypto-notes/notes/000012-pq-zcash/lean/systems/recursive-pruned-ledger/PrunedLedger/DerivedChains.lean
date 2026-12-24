import PrunedLedger.RepeatedOutputs
import PrunedLedger.TokenStepForgeries
import PrunedLedger.ChainSupply
import PrunedLedger.HostRunLemmas
/-! Chains whose stamps have derivations with all kinds of step: pay, val, mix, the steps on caches, copy, and a preimage
of the public constant τ in place of a witness (the simulation trapdoor). -/
namespace PrunedLedger.M
variable (T : Table) (H : Hash Nat) (S : Scheme Nat) (G : Tokens) (dc : Nat)
/-- a step, a copy of an earlier output or of 0, or any word v on a call c with the value τ -/
inductive XStep | step (s : Step) | copy (v : Nat) | trap (c : Call) (v : Nat)
def XStep.out : XStep → Nat | .step s => s.out H dc | .copy v | .trap _ v => v
def XDer (r : Row) (τ : Nat) : List XStep → Prop
  | [] => True
  | .step s :: l => s.Ok T H S G dc r (l.map (·.out H dc)) ∧ XDer r τ l
  | .copy v :: l => v ∈ 0 :: l.map (·.out H dc) ∧ XDer r τ l
  | .trap c _ :: l => c.val H = τ ∧ XDer r τ l
def steps (l : List XStep) : List Step := l.filterMap fun | .step s => some s | _ => none
def traps (l : List XStep) : List Call := l.filterMap fun | .trap c _ => some c | _ => none
structure XStamp where (h ℓ : Nat) (forms : List Form) (ot : Form → Nat) (ds : List XStep)
def XStamp.plain (s : XStamp) : Stamp := ⟨s.h, s.ℓ, s.forms, s.ot, steps s.ds⟩
structure XChain where (ch : Chain) (st : List XStamp) (κs : List Nat)
def XChain.plain (d : XChain) : DChain := ⟨d.ch, d.st.map (·.plain), d.κs⟩
/-- accepted: N4, N6, the public rules of each form, and a derived stamp for each form that is no mint -/
def XChain.Ok (τ : Nat) (d : XChain) : Prop := N4 T.P d.ch ∧ N6 d.ch ∧
  (∀ s ∈ d.st, s.ℓ ≤ s.h ∧ s.h ≤ d.ch.length ∧ XDer T H S G dc (T.row s.h) τ s.ds ∧
    H .it [s.plain.W T H, an T H d.ch s.ℓ] ∈ s.ds.map (·.out H dc)) ∧
  ∀ x ∈ forms d.ch, (∃ κ ∈ d.κs, IsMint H x.2 κ) ∨ Pub T x.1 x.2 ∧ ∃ s ∈ d.st, s.h = x.1 ∧ x.2 ∈ s.forms
/-- some step names a preimage of τ -/
def XChain.Trapped (τ : Nat) (d : XChain) : Prop := ∃ s ∈ d.st, ∃ c ∈ traps s.ds, c.val H = τ
variable {T H S G dc}
def XStep.toC : XStep → Step ⊕ Nat | .step s => .inl s | .copy v | .trap _ v => .inr v
theorem toC_out (l : List XStep) : (l.map (·.toC)).map (LedgerResults.outC H dc) = l.map (·.out H dc) := by
  rw [List.map_map]; exact List.map_congr_left fun x _ => by cases x <;> rfl
theorem toC_steps (l : List XStep) : (l.map (·.toC)).filterMap (·.getLeft?) = steps l := by
  rw [List.filterMap_map]; exact List.filterMap_congr fun x _ => by cases x <;> rfl
theorem XDer.toC {r τ} : ∀ {l}, XDer T H S G dc r τ l → (∃ c ∈ traps l, c.val H = τ) ∨
    LedgerResults.DerC (T := T) H S G dc r (l.map (·.toC))
  | [], _ => .inr trivial
  | .trap c _ :: _, k => .inl ⟨c, .head _, k.1⟩
  | .step _ :: l, k | .copy _ :: l, k => k.2.toC.imp_right fun d => ⟨toC_out l ▸ k.1, d⟩
theorem XChain.ok {τ} {d : XChain} (C : Clean H (d.plain.calls T H dc)) (k : d.Ok T H S G dc τ) (no : ¬ d.Trapped H τ) :
    d.plain.Ok T H S G dc := by
  refine ⟨k.1, k.2.1, List.forall_mem_map.2 fun s m => ?_, fun x m => (k.2.2.2 x m).imp_right
    fun ⟨a, s, q, e⟩ => ⟨a, _, List.mem_map_of_mem q, e⟩⟩
  obtain ⟨a, b, c, e⟩ := k.2.2.1 s m
  have sc := d.plain.sc (T := T) (H := H) (dc := dc) (fun _ a => a) (List.mem_map_of_mem m)
  have := upTo_iff.1 (LedgerResults.copy_zero_free (T := T) H S G dc (T.row s.h) (s.ds.map (·.toC)))
  rw [toC_steps, toC_out] at this
  obtain ⟨p, q⟩ := this (C.mono fun _ y => sc (List.mem_append_right _ y)) (c.toC.resolve_left fun t => no ⟨s, m, t⟩)
  exact ⟨a, b, p, (List.mem_cons.1 (q e)).resolve_left (C.2 _ (sc (.head _)))⟩
theorem meetsPairs_nz {ch : WChain} (C : Clean H (calls T H ch)) (m : MeetsPairs H ch) (f) : 0 ∉ F T.P ch.pub f := fun z => by
  obtain ⟨y, hy, z⟩ := F_shows z
  obtain ⟨x, hx, rfl⟩ := of_mem_pub hy
  obtain ⟨p, hp, z⟩ := mem_shows.1 z
  obtain ⟨j, hj, hp⟩ := List.mem_flatMap.1 (m x hx ▸ hp)
  have := pairs_nz C (P := T.at x.1) (x := x.2.inst (T.at x.1) 0 j) (w := x.2.v j)
    (fun c q => List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx, List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨j, hj, List.mem_of_mem_tail q⟩))))⟩)) p hp
  exact z.elim this.1 this.2
end PrunedLedger.M
namespace PrunedLedger.LedgerResults
open M
variable {T : Table} (hT : T.Ok) (H : Hash Nat) (S : Scheme Nat) (G : Tokens) (Q : Kem) (dc : Nat)
/-- copies and the trapdoor: an accepted chain names a preimage of τ, or is derived by its other steps alone -/
theorem trapdoor_chain (τ) (d : XChain) : UpTo H (d.plain.calls T H dc)
    (d.Ok T H S G dc τ → d.Trapped H τ ∨ d.plain.Ok T H S G dc) :=
  upTo_iff.2 fun C k => or_iff_not_imp_left.2 (d.ok C k)
include hT
theorem caches_sound (r ds) (ch : WChain) : let D := derCalls T H dc r ds ++ M.calls T H ch
    UpTo H D (MeetsPairs H ch → Der T H S G dc r ds → (∀ c, .cache c ∈ ds → (c.cache H).Sound T H D ch.pub) ∧
      ∀ x w sp c, .pay x w sp c ∈ ds → OnChain T H ch.pub x.an → Absent T H ch.pub x.e w) :=
  upTo_iff.2 fun C m d =>
    have E := env hT C (List.subset_append_of_subset_right _ (List.subset_append_left ..))
    have z := meetsPairs_nz (C.mono (List.subset_append_right ..)) m
    ⟨fun _ => cache_sound E z d (List.subset_append_left ..),
      fun _ _ _ _ p ⟨_, a, b⟩ => d.absent E z (List.subset_append_left ..) p a b⟩
/-- a chain whose cells have pay or val steps at anchors at or below their blocks is witnessed, whatever the roots are -/
theorem supply_witnessed (d : DChain) : UpTo H (d.calls T H dc) (d.Paid T H S G dc → M.Wd T H (d.wit T H)) :=
  upTo_iff.2 fun C k => d.wd' hT C k fun _ a => a
/-- **Supply integrity from accepted blocks.** The witnesses are read from the steps. An accepted chain names a preimage of τ, or every version balances, spends notes made earlier, no note is spent twice, nonces and commitments do not repeat, and the pool is the value of the unspent notes and covers any credited notes. -/
theorem supply_chain (τ) (d : XChain) (Ns : List (Full Nat)) : let w := d.plain.wit T H
    UpTo H (d.plain.all T H dc ++ Ns.flatMap (·.calls H (epochs T.P w))) (d.Ok T H S G dc τ → d.Trapped H τ ∨
      w.pub = d.ch ∧ (∀ x ∈ forms w, Bal H x.2) ∧
      (∀ x ∈ forms w, ∀ N ∈ x.2.ins, ∃ y ∈ forms w, y.1 < x.1 ∧ N.tri H ∈ y.2.makes H) ∧
      (((spent w).map (·.cm H)).Nodup ∧ ((spent w).map (·.mk' H)).Nodup) ∧
      (((made H w).map (·.ψ)).Nodup ∧ ((made H w).map (·.cm H)).Nodup) ∧
      Apart H w.pub ∧ (pool w.pub = val (·.v) (unspent H w) ∧ Covers T.P H w.pub Ns)) :=
  upTo_iff.2 fun C k => or_iff_not_imp_left.2 fun no =>
    have s : d.plain.calls T H dc ⊆ _ := fun _ m => List.mem_append_left _ (List.mem_append_left _ m)
    ⟨d.plain.wit_pub, upTo_iff.1 (supply_balance_rows hT H _ Ns) (C.mono (by intro; simp [DChain.all]; tauto))
      (d.plain.wd hT C (d.ok (C.mono s) k no) s)⟩
/-- delivery_run_outputs, delivery_fingerprint and the sum of delivery_accept_scan for a run, under the account's key or a host's one-time key, on a form of a derived chain -/
theorem delivery_derived_chain (d : DChain) (R : Press) (ps vs) (b : Acct) (k par : Nat) (y : Pay) : let a := R.acct H
    UpTo H (d.all T H dc ++ R.calls T H ++ (y.fpCalls H (parOf R.eff) ++ (b.str H Q par k).fpCalls H par))
    (d.Ok T H S G dc → R.Seen T H → D5 H Q a (T.rowOf R.eff) R.toRun ps → parOf R.eff ∈ vs →
      ∀ x ∈ forms (d.wit T H), R.eff.tx H = x.2.eff.tx H →
      let shown := fun o : Note Nat × Nat => (displayed H a R.eff ps o.1).isSome
      let list := fun a => scan H Q a x.2.toForm vs
      (x.2.outs H = (outsOf R.toRun).map (·.1.tri H) ∧
        ((change H a x.2.toForm).tri H = x.2.change ∧ ∃ k, (k, change H a x.2.toForm) ∈ list a) ∧
        (∀ o ∈ outsOf R.toRun, Void o.1 ∨ shown o ∨ ∃ k, (k, o.1) ∈ list a) ∧
        val (·.v) x.2.ins = val (·.1.v) ((outsOf R.toRun).filter shown) + val (·.1.v) ((outsOf R.toRun).filter (!shown ·)) +
          x.2.change.v + x.2.eff.vb + x.2.fee ∧ ∀ f ∈ R.lastFee, x.2.fee ≤ f.cap) ∧
      ∀ o ∈ outsOf R.toRun, displayed H a R.eff ps o.1 = some y → y.fp H (parOf R.eff) = (b.str H Q par k).fp H par →
        let key := b.pair H Q par (b.pick H par k); let c := y.enc H Q a par (cmOf H o.1) o.2
        (k, o.1) ∈ list b ∨ y.ke = key.1 ∧ Q.dec key.2 c.1 ≠ some c.2) := upTo_iff.2 fun C w o d5 v x m e =>
  have ⟨r, s⟩ := ran hT C (by intro; simp [DChain.all]; tauto) (by intro; simp; tauto)
    (d.wd hT C w (by intro; simp [DChain.all]; tauto)) m o e d5 v
  ⟨upTo_iff.1 (delivery_run_outputs H Q _ _ vs (hT.at _) 0 _ _ ps) (C.mono s) r, fun u => upTo_iff.1
    (delivery_fingerprint H Q _ _ vs (hT.at _) 0 _ _ ps b k par y u) (C.mono (List.append_subset.2 ⟨s, List.subset_append_right ..⟩)) r⟩
end PrunedLedger.LedgerResults
