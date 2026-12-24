import ShieldedLedger.IntegrityEvents
import ShieldedLedger.ExampleBuilders
/-! Chains across upgrades: the event at height t runs under En t (alg, branch, tree depth, Vf, bmin, chi may all change).
    Anchors may lie before an upgrade height. -/
namespace ShieldedLedgerModel
open Tm

inductive BSteps (En : Nat → Env) : Led → Led → Prop
  | refl (s) : BSteps En s s
  | step {s s'} (e) : BSteps En s s' → StepOK {} (En s'.ctx.length) s' e → BSteps En s (apply {} (En s'.ctx.length) s' e)
abbrev BReach (En : Nat → Env) (s : Led) : Prop := BSteps En {} s

/-- the level tweak: a path of another depth opens no note -/
theorem depth_eq {d d0 k f g} {o : Opening} (h0 : 0 < d0) (h : noteAt d k (noteTree d0 f 0) = some (o.lam g)) : d = d0 := by
  cases d0 with
  | zero => omega
  | succ d0 =>
    cases d with
    | zero => simp [noteAt, noteTree, Opening.lam, leafT] at h
    | succ d =>
      simp only [noteAt, noteTree] at h
      split at h
      · omega
      · cases h

structure BInv (En : Nat → Env) (s : Led) : Prop where
  leaves : s.leaves.Nodup
  shape : ∀ l ∈ s.leaves, Shape s.filed s.ctx.length l
  filed : s.filed.Nodup
  opens : ∀ x ∈ s.filed, ∃ g, ∃ o : Opening, x = o.nf g ∧ (o.val = 0 ∨ o.lam g ∈ s.leaves)
  roots : ∀ c ∈ s.ctx, ∀ d k g (o : Opening), noteAt d k c.1 = some (o.lam g) → o.lam g ∈ s.leaves
  log : s.filed = s.acc.flatMap (·.2.2.nfs)
  acc : ∀ r ∈ s.acc, TxFacts (En r.1) (r.2.2.P (En r.1) r.2.1) r.2.2.acts ∧ r.2.2.h + 11 ≤ r.1 ∧ r.1 ≤ r.2.2.h + 64
  pool : s.pool + sumV (s.filed.map lamOf) = sumV s.leaves
  supply : s.pool + s.ext + s.burnt + s.bburn + s.fees = s.issued

theorem bact_src {En E s tx} (I : BInv En s) (h : CoreOK {} E s (.tx tx)) {x} (hx : x ∈ tx.acts) :
    x.nf = x.o.nf x.alg ∧ (x.o.val = 0 ∨ x.o.lam x.alg ∈ s.leaves) := by
  have L := (core_facts h).loc x hx
  refine ⟨L.nf, L.src.imp id fun hs => ?_⟩
  have hh : tx.h < s.ctx.length := by have := h.2.2.2.1; omega
  exact I.roots _ (c_mem hh) _ _ _ _ hs

theorem binv_step {En s e} (hd : ∀ t, 0 < (En t).depth) (I : BInv En s) (h : StepOK {} (En s.ctx.length) s e) :
    BInv En (apply {} (En s.ctx.length) s e) := by
  obtain ⟨hc, hf⟩ := h
  have hf := hf rfl
  cases e with
  | tx tx =>
    have F := core_facts hc
    obtain ⟨o1, o2, o3⟩ := out_facts F
    have t3 := (tail_facts _ F.loc).2.2
    have bal := F.bal
    change (outLeaves (tx.phi (En s.ctx.length) (s.c tx.h).2) tx.cms).map rhoOf = tx.nfs at o1
    change sumV (outLeaves (tx.phi (En s.ctx.length) (s.c tx.h).2) tx.cms) + tx.phi (En s.ctx.length) (s.c tx.h).2 = _ at o2
    change ∀ l ∈ outLeaves (tx.phi (En s.ctx.length) (s.c tx.h).2) tx.cms, _ at o3
    change sumV (tx.nfs.map lamOf) = _ at t3
    change _ = tx.pub at bal
    have rin : ∀ l ∈ outLeaves (tx.phi (En s.ctx.length) (s.c tx.h).2) tx.cms, rhoOf l ∈ tx.nfs :=
      fun l hl => o1 ▸ List.mem_map_of_mem hl
    constructor <;> simp only [apply]
    · refine List.nodup_append.2 ⟨I.leaves, nodup_of_map rhoOf (o1 ▸ hf.1), fun x hx y hy e => ?_⟩
      subst e
      rcases I.shape x hx with ⟨_, _, _, hr⟩ | ⟨c, mu, h, j, e, _⟩
      · exact (hf.2 _ (rin x hy)).2 hr
      · obtain ⟨c', amt, e'⟩ := o3 x hy
        rw [e] at e'; simp [leafT] at e'
    · intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · exact (I.shape l hl).imp (fun ⟨c, amt, e, hr⟩ => ⟨c, amt, e, List.mem_append_left _ hr⟩) id
      · obtain ⟨c, amt, e⟩ := o3 l hl
        exact .inl ⟨c, amt, e, List.mem_append_right _ (rin l hl)⟩
    · exact List.nodup_append.2 ⟨I.filed, hf.1, fun x hx y hy e => (hf.2 y hy).2 (e ▸ hx)⟩
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨g, o, e, ho⟩ := I.opens x hx
        exact ⟨g, o, e, ho.imp id (List.mem_append_left _)⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        have := bact_src I hc hy
        exact ⟨_, y.o, this.1, this.2.imp id (List.mem_append_left _)⟩
    · exact fun c hcm d k g o hx => List.mem_append_left _ (I.roots c hcm d k g o hx)
    · simp [I.log]
    · intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · exact I.acc r hr
      · rw [List.mem_singleton] at hr; subst hr
        exact ⟨F, hc.2.2.2.1, hc.2.2.1 rfl⟩
    · have := I.pool
      simp only [List.map_append, sumV_append]; omega
    · have := I.supply; omega
  | transparent xin xout =>
    exact { I with supply := by have := I.supply; simp only [apply]; omega }
  | close mints xout lay b cl =>
    obtain ⟨m1, m2, m3⟩ := mint_facts s.ctx.length mints 0
    obtain ⟨_, _, _, _, cb, _, ls, _⟩ := hc
    have cb := cb rfl
    constructor <;> simp only [apply]
    · refine List.nodup_append.2 ⟨I.leaves, m1, fun x hx y hy e => ?_⟩
      subst e
      obtain ⟨c', mu', k, e', _⟩ := m3 x hy
      rcases I.shape x hx with ⟨_, _, e, _⟩ | ⟨c, mu, h, j, e, _⟩ <;>
        (rw [e] at e'; simp [leafT] at e')
      omega
    · intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · exact (I.shape l hl).imp id fun ⟨c, mu, h, j, e, hr⟩ => ⟨c, mu, h, j, e, by simp; omega⟩
      · obtain ⟨c, mu, k, e, _⟩ := m3 l hl
        exact .inr ⟨c, mu, _, k, e, by simp⟩
    · exact I.filed
    · intro x hx
      obtain ⟨g, o, e, ho⟩ := I.opens x hx
      exact ⟨g, o, e, ho.imp id (List.mem_append_left _)⟩
    · intro c hcm d k g o hx
      rcases List.mem_append.1 hcm with hcm | hcm
      · exact List.mem_append_left _ (I.roots c hcm d k g o hx)
      · rw [List.mem_singleton] at hcm; subst hcm
        have e := depth_eq (hd _) hx; subst e
        exact ((lay_sound hx).elim (ls _) .inr).resolve_right (lam_ne_empty _ _)
    · exact I.log
    · exact I.acc
    · have := I.pool
      simp only [sumV_append]; omega
    · have := I.supply; omega

theorem binv {En s} (hd : ∀ t, 0 < (En t).depth) (h : BReach En s) : BInv En s := by
  induction h with
  | refl => constructor <;> simp
  | step e _ hs ih => exact binv_step hd ih hs

variable {En : Nat → Env} {s : Led}
theorem b_solvency (hd : ∀ t, 0 < (En t).depth) (h : BReach En s) : s.pool = ((s.unspent.map valOf).sum : Nat) := by
  have I := binv hd h
  have lams : (s.filed.map lamOf).Nodup := nodup_map_on I.filed fun x hx y hy e => by
    obtain ⟨_, o, rfl, _⟩ := I.opens x hx
    obtain ⟨_, o', rfl, _⟩ := I.opens y hy
    exact (nf_unique e).1
  have := sumV_split _ _ I.leaves lams fun l hl => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
    obtain ⟨_, o, rfl, ho⟩ := I.opens x hx
    exact ho
  have p := I.pool
  change sumV s.leaves = sumV s.unspent + _ at this
  change s.pool = (sumV s.unspent : Nat)
  omega
/-- neither a txid nor the same effect under another branch runs twice -/
theorem b_once (hd : ∀ t, 0 < (En t).depth) (h : BReach En s) :
    (s.acc.map (·.2.2.nfs)).Nodup ∧ (s.acc.map fun r => r.2.2.txid (En r.1)).Nodup := by
  have I := binv hd h
  have ne : ∀ r ∈ s.acc, r.2.2.nfs ≠ [] := fun r hr => by simpa [Tx.nfs] using (I.acc r hr).1.ne
  refine ⟨nodup_of_flatMap (fun _ _ e => e) _ (I.log ▸ I.filed) ne, nodup_of_flatMap (fun _ _ e => ?_) _ (I.log ▸ I.filed) ne⟩
  simp only [Tx.txid, Tx.eff, Tm.H.injEq, Tm.p.injEq, true_and] at e
  exact enc_inj e.2.1
theorem b_cover (hd : ∀ t, 0 < (En t).depth) (h : BReach En s) : ∀ r ∈ s.acc, ∃ sc, Cover (En r.1) r.1 r.2.1.2 r.2.2 sc :=
  fun r hr => facts_cover ((binv hd h).acc r hr).1 ((binv hd h).acc r hr).2.2
namespace SanityChains
def bplay (En : Nat → Env) (s : Led) : Script → Option Led
  | [] => some s
  | f :: l => if StepOK {} (En s.ctx.length) s (f {} s) then bplay En (apply {} (En s.ctx.length) s (f {} s)) l else none
theorem bplay_steps {En} : ∀ (l) {s0 s s'}, BSteps En s0 s → bplay En s l = some s' → BSteps En s0 s'
  | [], _, _, _, h, hr => by simp [bplay] at hr; exact hr ▸ h
  | f :: l, _, _, _, h, hr => by
    unfold bplay at hr; split at hr
    · exact bplay_steps l (.step _ h ‹_›) hr
    · cases hr
def up8 (old new : Env) : Nat → Env := fun t => if t < 8 then old else new
def bp : Plan := { acts := [ac a1 700 A (sc 0 1 72 16) true (some (a 2, 0)), ac (dummy A 1) 0 W (sc 0 1 72 16) false none] }
def preE : Env := { E0 with depth := 2, branch := a 98 }
/-- tree rebuilt (depth 2 -> 3) and new branch at height 8: a note of block 0 is spent under anchor 8, not under anchor 0 -/
theorem b_sane : (bplay (up8 preE E0) {} (funding ++ wait 8 ++ [bp.at 8])).any (fun s => sound s && spent a1 s) = true := by decide +kernel
theorem b_pre_upgrade_anchor : (bplay (up8 preE E0) {} (funding ++ wait 8 ++ [bp.at 0])).isNone = true := by decide +kernel
/-- bmin raised at an upgrade, anchor before it: the miner's share exceeds phi, supply exceeds the subsidies -/
theorem neg_bmin : (bplay (up8 E0 { E0 with bmin := 40 }) {} (funding.take 8 ++ wait 3 40 ++ [bp.at 0, close [] 40])).any
    (fun s => decide (s.burnt < 0 ∧ s.issued < owed s + s.ext)) = true := by decide +kernel
end SanityChains
end ShieldedLedgerModel
