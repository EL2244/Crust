import ShieldedLedger.LedgerInvariants
/-! Witness-free integrity events: they read the chain, openings supplied by anyone, and Vf. -/
namespace ShieldedLedgerModel
open Tm

theorem keyAt_tree (f : Nat → Tm) : ∀ (d o i : Nat) {x}, keyAt d i (keyTree d f o) = some x → x = f (o + i)
  | 0, o, i, x, h => by simp [keyAt, keyTree] at h; simp [h.1, h.2]
  | d+1, o, i, x, h => by
    simp only [keyAt, keyTree, ite_true] at h
    split at h
    · exact keyAt_tree f d o i h
    · rw [keyAt_tree f d _ _ h]; congr 1; omega

theorem honest_leaf {keys fill i ak} (h : keyAt 4 i (honestKr keys fill) = some (H .pl ak)) : keys[i]? = some ak := by
  have := keyAt_tree _ 4 0 i h
  simp only [Nat.zero_add] at this
  split at this <;> simp_all

/-- under an honestly built kr, rising indices are distinct enrolled keys -/
theorem quorum_keys {E g t keys fill m} (hk : keys.Nodup) (h : Quorum E g t (honestKr keys fill) m) :
    ∃ aks : List Tm, aks.length = t ∧ aks.Nodup ∧ ∀ k ∈ aks, k ∈ keys ∧ E.Vf g k m = true := by
  obtain ⟨ks, a, b, c⟩ := h
  refine ⟨ks.map (·.2), by simpa using a, ?_, fun k hk => ?_⟩
  · rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {x y} hx hy lt e => ?_) b
    have h1 := honest_leaf (c x hx).1
    have h2 := honest_leaf (c y hy).1
    obtain ⟨li, _⟩ := List.getElem?_eq_some_iff.1 h1
    have := (List.Nodup.getElem?_inj li hk).1 (h1.trans (e ▸ h2.symm))
    omega
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
    exact ⟨List.mem_of_getElem? (honest_leaf (c x hx).1), (c x hx).2⟩

theorem len_le : ∀ (l L : List Tm), l.Nodup → (∀ x ∈ l, x ∈ L) → l.length ≤ L.length
  | [], _, _, _ => by simp
  | x :: l, L, hn, h => by
    rw [List.nodup_cons] at hn
    have hx := h x (by simp)
    have := len_le l (L.erase x) hn.2 fun y hy =>
      (List.mem_erase_of_ne (fun e : y = x => hn.1 (e ▸ hy))).2 (h y (by simp [hy]))
    rw [List.length_erase_of_mem hx] at this
    have := List.length_pos_of_mem hx
    simp; omega

/-- an account: keys, leaked keys, the devices' log; EUF is the field `euf` -/
structure Acct (E : Env) where
  alg : Nat
  t : Nat
  keys : List Tm
  fill : Nat → Tm
  leaked : List Tm
  log : Tm → Tm → Prop
  nodup : keys.Nodup
  euf : ∀ k ∈ keys, k ∉ leaked → ∀ m, E.Vf alg k m = true → log k m
def Acct.owns {E} (W : Acct E) (g : Nat) (o : Opening) : Prop := g = W.alg ∧ o.t = W.t ∧ o.kr = honestKr W.keys W.fill
/-- t members, less the leaked ones, logged m -/
def Acct.approved {E} (W : Acct E) (m : Tm) : Prop :=
  ∃ hs : List Tm, hs.Nodup ∧ W.t ≤ hs.length + W.leaked.length ∧ ∀ k ∈ hs, k ∈ W.keys ∧ k ∉ W.leaked ∧ W.log k m

theorem quorum_approved {E} (W : Acct E) {g o m} (ho : W.owns g o) (h : Quorum E g o.t o.kr m) : W.approved m := by
  rw [ho.1, ho.2.1, ho.2.2] at h
  obtain ⟨aks, a, b, c⟩ := quorum_keys W.nodup h
  refine ⟨aks.filter (· ∉ W.leaked), b.filter _, ?_, fun k hk => ?_⟩
  · have h1 := len_le (aks.filter (· ∈ W.leaked)) W.leaked (b.filter _) (fun x hx => by simpa using (List.mem_filter.1 hx).2)
    have h2 : ∀ l : List Tm, l.length = (l.filter (· ∉ W.leaked)).length + (l.filter (· ∈ W.leaked)).length := by
      intro l; induction l with
      | nil => rfl
      | cons x l ih => by_cases e : x ∈ W.leaked <;> simp [e] at ih ⊢ <;> omega
    have := h2 aks; omega
  · have := List.mem_filter.1 hk
    have hl : k ∉ W.leaked := by simpa using this.2
    exact ⟨(c k this.1).1, hl, W.euf k (c k this.1).1 hl m (c k this.1).2⟩
theorem approved_one {E} (W : Acct E) {m} (hon : W.leaked.length < W.t) (h : W.approved m) :
    ∃ k ∈ W.keys, k ∉ W.leaked ∧ W.log k m := by
  obtain ⟨hs, _, b, c⟩ := h
  cases hs with
  | nil => simp at b; omega
  | cons k _ => exact ⟨k, c k (by simp)⟩

/-- a cover of a transaction mined at height ht with price b; no witness field is read -/
structure Cover (E : Env) (ht b : Nat) (tx : Tx) (sc : Nat → Sc) : Prop where
  ok : ∀ a, a < tx.nfs.length → (sc a).ok
  mem : ∀ a, a < tx.nfs.length → (sc a).lo ≤ a ∧ a ≤ (sc a).hi ∧ (sc a).hi < tx.nfs.length
  part : ∀ a c, a < tx.nfs.length → (sc a).lo ≤ c → c ≤ (sc a).hi → sc c = sc a
  dl : ∀ a, a < tx.nfs.length → ht ≤ (sc a).D ∧ tx.h + 64 ≤ (sc a).D ∧ (sc a).D ≤ tx.h + 1216
  fee : (sc 0).lo = 0 ∧ tx.phi E b ≤ (sc 0).cap ∧ ∀ c ∈ tx.cms[0]?, (sc 0).cap ≤ vOf c
  opens : ∀ a, a < tx.nfs.length → ∃ g, ∃ o : Opening, tx.nfs[a]? = some (o.nf g)
  quorum : ∀ a g (o : Opening), tx.nfs[a]? = some (o.nf g) →
    g ∈ E.algs ∧ 1 ≤ o.t ∧ Quorum E g o.t o.kr (msgT (tx.sh E) (sc a))
  rho : ∀ (a : Nat) v rho rcm pk, tx.cms[a]? = some (cmT v rho rcm pk) → tx.nfs[a]? = some rho

theorem facts_cover {E ht c tx} (F : TxFacts E (Tx.P E tx c) tx.acts) (age : ht ≤ tx.h + 64) :
    ∃ sc, Cover E ht c.2 tx sc := by
  obtain ⟨sc, T⟩ := F.tile
  have len : tx.nfs.length = tx.acts.length := by simp [Tx.nfs]
  have pos : 0 < tx.acts.length := List.length_pos_iff.2 F.ne
  have loc : ∀ a (h : a < tx.acts.length), Local E _ tx.acts[a] := fun a h => F.loc _ (List.getElem_mem h)
  refine ⟨sc, len ▸ T.ok, len ▸ T.mem, len ▸ T.part, fun a h => ?_, ⟨?_, T.fee.1, fun x hx => ?_⟩,
    fun a h => ?_, fun a g o h => ?_, fun a v rho rcm pk h => ?_⟩
  · have h1 : tx.h + 64 ≤ _ := T.dl a (len ▸ h)
    exact ⟨by omega, h1, T.dlHi a (len ▸ h)⟩
  · have := (T.mem 0 pos).1; omega
  · have := T.fee.2
    simp [Tx.cms, pos] at hx this
    rw [← hx, (loc 0 pos).cm]; exact this
  · rw [len] at h
    exact ⟨tx.acts[a].alg, tx.acts[a].o, by simp [Tx.nfs, h, ← (loc a h).nf]⟩
  · obtain ⟨ha, e⟩ := List.getElem?_eq_some_iff.1 h
    rw [len] at ha
    simp only [Tx.nfs, List.getElem_map] at e
    rw [(loc a ha).nf] at e
    obtain ⟨e1, e2⟩ := lam_inj (nf_inj e)
    have := T.quorum a ha
    simp only [getElem!_pos, ha, e1, e2] at this
    exact ⟨e1 ▸ (loc a ha).alg, this⟩
  · obtain ⟨ha, e⟩ := List.getElem?_eq_some_iff.1 h
    simp only [Tx.cms, List.getElem_map, List.length_map] at e ha
    rw [(loc a ha).cm] at e
    simp only [cmT, Tm.H.injEq, Tm.p.injEq] at e
    simp [Tx.nfs, ha, e.2.2.2.1]

/-- every accepted transaction has a cover -/
theorem cover {E s} (h : Reach {} E s) : ∀ r ∈ s.acc, ∃ sc, Cover E r.1 r.2.1.2 r.2.2 sc :=
  fun r hr => facts_cover ((linv h).acc r hr).1 ((linv h).acc r hr).2.2

/-- ranges of a cover are equal or disjoint -/
theorem Cover.disjoint {E ht b tx sc} (C : Cover E ht b tx sc) {i j} (hi : i < tx.nfs.length) (hj : j < tx.nfs.length) :
    sc i = sc j ∨ (sc i).hi < (sc j).lo ∨ (sc j).hi < (sc i).lo := by
  have a := C.mem i hi; have b := C.mem j hj
  by_cases h : (sc i).hi < (sc j).lo ∨ (sc j).hi < (sc i).lo
  · exact .inr h
  · left
    have h1 := C.part i (max (sc i).lo (sc j).lo) hi (by omega) (by omega)
    have h2 := C.part j (max (sc i).lo (sc j).lo) hj (by omega) (by omega)
    exact h1.symm.trans h2

/-- no theft, no burn: a nullifier that opens under W (real note, future note or dummy) is filed only by a
    transaction that shows it, inside a range that W approved on that transaction's sighash, by the deadline -/
theorem no_burn {E s} (h : Reach {} E s) (W : Acct E) {g} {o : Opening} (ho : W.owns g o) (hf : o.nf g ∈ s.filed) :
    ∃ r ∈ s.acc, ∃ a sc, r.2.2.nfs[a]? = some (o.nf g) ∧ Sc.ok sc ∧ sc.lo ≤ a ∧ a ≤ sc.hi ∧ r.1 ≤ sc.D ∧
      (sc.lo = 0 → r.2.2.phi E r.2.1.2 ≤ sc.cap) ∧ W.approved (msgT (r.2.2.sh E) sc) := by
  rw [(linv h).log] at hf
  obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hf
  obtain ⟨sc, C⟩ := cover h r hr
  obtain ⟨a, ha, e⟩ := List.getElem_of_mem hx
  have e : r.2.2.nfs[a]? = some (o.nf g) := by simp [ha, e]
  refine ⟨r, hr, a, sc a, e, C.ok a ha, (C.mem a ha).1, (C.mem a ha).2.1, (C.dl a ha).1, fun l0 => ?_,
    quorum_approved W ho (C.quorum a g o e).2.2⟩
  rw [← C.part a 0 ha (by omega) (by omega)]; exact C.fee.2.1

/-- no_burn with what the approved message fixes: any transaction that the signers were shown under that message has the
    mined transaction's nullifiers, commitments, envelopes and transparent part, and the same scope -/
theorem no_theft {E s} (h : Reach {} E s) (W : Acct E) (hon : W.leaked.length < W.t) {g} {o : Opening} (ho : W.owns g o)
    (hf : o.nf g ∈ s.filed) :
    ∃ r ∈ s.acc, o.nf g ∈ r.2.2.nfs ∧ ∃ k ∈ W.keys, k ∉ W.leaked ∧ ∃ sc, Sc.ok sc ∧ W.log k (msgT (r.2.2.sh E) sc) ∧ r.1 ≤ sc.D ∧
      ∀ (tx : Tx) sc', Sc.ok sc' → msgT (r.2.2.sh E) sc = msgT (tx.sh E) sc' → sc' = sc ∧ tx.nfs = r.2.2.nfs ∧ tx.cms = r.2.2.cms ∧
        tx.rest = r.2.2.rest ∧ tx.xd = r.2.2.xd ∧ tx.xin = r.2.2.xin ∧ tx.xout = r.2.2.xout ∧ tx.nX = r.2.2.nX := by
  obtain ⟨r, hr, a, sc, h1, ok, _, _, hD, _, ap⟩ := no_burn h W ho hf
  obtain ⟨k, hk, hl, lg⟩ := approved_one W hon ap
  refine ⟨r, hr, List.mem_of_getElem? h1, k, hk, hl, sc, ok, lg, hD, fun tx sc' ok' e => ?_⟩
  obtain ⟨e1, e2⟩ := msg_inj ok ok' e
  obtain ⟨e3, e4⟩ := sh_txid e1
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := txid_eff e3
  exact ⟨e2.symm, a1.symm, a2.symm, a3.symm, a4.symm, e4.symm, a5.symm, a6.symm⟩
/-- a valid version stays valid for its life unless an accepted transaction shares an nf under that nf's own quorum -/
theorem block_cases {E s s' tx} (h : Reach {} E s) (hs : StepOK {} E s (.tx tx)) (h' : Steps {} E s s')
    (age : s'.ctx.length ≤ tx.h + 64) :
    StepOK {} E s' (.tx tx) ∨ ∃ x ∈ tx.acts, ∃ r ∈ s'.acc, ∃ a sc, r.2.2.nfs[a]? = some x.nf ∧ Sc.ok sc ∧ sc.lo ≤ a ∧ a ≤ sc.hi ∧
      r.1 ≤ sc.D ∧ 1 ≤ x.o.t ∧ Quorum E x.alg x.o.t x.o.kr (msgT (r.2.2.sh E) sc) := by
  by_cases free : ∀ x ∈ tx.nfs, x ∉ s'.filed
  · exact .inl (stays_valid hs h' rfl age free)
  · right
    have : ∃ x ∈ tx.nfs, x ∈ s'.filed := by simpa using free
    obtain ⟨y, hy, hf⟩ := this
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have hr' := steps_trans h h'
    rw [(linv hr').log] at hf
    obtain ⟨r, hr, hm⟩ := List.mem_flatMap.1 hf
    obtain ⟨sc, C⟩ := cover hr' r hr
    obtain ⟨a, ha, e⟩ := List.getElem_of_mem hm
    have e : r.2.2.nfs[a]? = some x.nf := by simp [ha, e]
    have q := C.quorum a _ x.o (((core_facts hs.1).loc x hx).nf ▸ e)
    exact ⟨x, hx, r, hr, a, sc a, e, C.ok a ha, (C.mem a ha).1, (C.mem a ha).2.1, (C.dl a ha).1, q.2⟩
/-- why block_cases and no_burn state Sc.ok: the packed word of (hi + 4096, D - 1) is the same, so without it a quorum on a range
    that ends before a would also be one on a range that holds a. With it the message fixes the range (msg_inj). -/
theorem range_needs_ok {E g t kr sh} {sc : Sc} {a ht : Nat} (lo : sc.lo ≤ a) (ha : a < 4096) (hd : ht < sc.D)
    (q : Quorum E g t kr (msgT sh sc)) :
    ∃ sc' : Sc, ¬ sc'.ok ∧ sc'.lo ≤ a ∧ a ≤ sc'.hi ∧ ht ≤ sc'.D ∧ Quorum E g t kr (msgT sh sc') :=
  ⟨{ sc with hi := sc.hi + 4096, D := sc.D - 1 }, fun h => by have : sc.hi + 4096 < 4096 := h.2.1; omega, lo,
    by show a ≤ sc.hi + 4096; omega, by show ht ≤ sc.D - 1; omega, by
    have : msgT sh { sc with hi := sc.hi + 4096, D := sc.D - 1 } = msgT sh sc := by
      simp only [msgT, Sc.enc]; congr 4; omega
    rw [this]; exact q⟩

/-- once every scope that W logged on a transaction showing nf has expired, nf is never filed -/
theorem expiry {E s s'} (h' : Steps {} E s s') (W : Acct E) (hon : W.leaked.length < W.t) {g}
    {o : Opening} (ho : W.owns g o) (free : o.nf g ∉ s.filed)
    (dead : ∀ k (tx : Tx) (sc : Sc), k ∉ W.leaked → sc.ok → W.log k (msgT (tx.sh E) sc) → o.nf g ∈ tx.nfs → sc.D < s.ctx.length) :
    o.nf g ∉ s'.filed := by
  induction h' with
  | refl => exact free
  | @step s1 e h1 hs ih =>
    cases e with
    | transparent => exact ih
    | close => exact ih
    | tx tx =>
      intro hf
      rcases List.mem_append.1 hf with hf | hf
      · exact ih hf
      · obtain ⟨sc, C⟩ := facts_cover (core_facts hs.1) (hs.1.2.2.1 rfl)
        obtain ⟨a, ha, e⟩ := List.getElem_of_mem hf
        have e : tx.nfs[a]? = some (o.nf g) := by simp [ha, e]
        obtain ⟨k, _, k2, k3⟩ := approved_one W hon (quorum_approved W ho (C.quorum a g o e).2.2)
        have := dead k tx _ k2 (C.ok a ha) k3 hf
        have := (C.dl a ha).1
        have := (mono h1).2.2.1.length_le
        omega

theorem sumV_le (S L : List Tm) (hL : L.Nodup) (hS : S.Nodup) (h : ∀ x ∈ S, x ∈ L) : sumV S ≤ sumV L := by
  have := sumV_split S L hL hS fun x hx => .inr (h x hx); omega
/-- distinct opened leaves with unfiled nf are worth at most the pool -/
theorem opened_le_pool {E s} (h : Reach {} E s) (os : List (Nat × Opening)) (hn : os.Nodup)
    (ho : ∀ o ∈ os, o.2.lam o.1 ∈ s.leaves ∧ o.2.nf o.1 ∉ s.filed) : ((os.map (·.2.val)).sum : Nat) ≤ s.pool := by
  have h1 := sumV_le (os.map fun o => o.2.lam o.1) s.unspent ((linv h).leaves.filter _)
    (nodup_map_on hn fun x _ y _ e => Prod.ext (lam_inj e).1 (lam_inj e).2) fun x hx => by
      obtain ⟨o, hm, rfl⟩ := List.mem_map.1 hx
      exact (unspent_iff h).2 (ho o hm)
  have h2 : sumV (os.map fun o => o.2.lam o.1) = (os.map (·.2.val)).sum := by
    simp only [sumV, List.map_map]; rfl
  rw [(solvency h).1, ← h2]; exact Int.ofNat_le.2 h1
end ShieldedLedgerModel
