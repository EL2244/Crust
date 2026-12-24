import ShieldedLedger.GhostSetUnread
import ShieldedLedger.DigestWireExamples
/-! Attacks on the model's rules, as tests. "Accepted" = passes with ALL rules on. -/
namespace ShieldedLedgerModel.AdversarialChains
open ShieldedLedgerModel Tm ShieldedLedgerModel.SanityChains
abbrev Refused (log : Log) (sc : Script) : Prop := (play {} (env log) {} sc).isNone = true

/-! ## Accepted under all rules -/
/-- Shared ak: msg names no policy. ONE signature of a 11 spends V, an account with the same pol and
    another nk (no second row), and counts in a 2-of-2 whose other key is leaked. Only the device rule that opens EVERY action of the range guards this. -/
def V2 : Opening := mint (acct 1 kV 35) 500 1
def G2 : Opening := mint (acct 2 [a 1, a 11] 36) 400 2
def pShare : Plan := { acts := [ac v1 1000 V r03 true sigV, ac V2 900 A r03 false none,
  ac G2 0 A r03 true (some (a 1, 0)), ac (dummy (acct 2 [a 1, a 11] 36) 1) 0 A r03 false (some (a 11, 1))] }
theorem acc_shared_ak : Holds {} [(a 11, pShare.msg r03)] (close ([v1, V2, G2].map mintOf) :: wait 10 ++ [pShare.at 0])
    fun s => sound s && spent v1 s && spent V2 s && spent G2 s := by decide +kernel
/-- cap may be spent whole by padding n_X -/
def sCap := sc 0 1 64 416
def pPad : Plan := { pay sCap with nX := 50 }
theorem acc_cap_whole : Holds {} [(a 11, pPad.msg sCap)] (funding ++ [pPad.at 0])
    fun s => sound s && s.fees == 408 && s.bburn == 8 := by decide +kernel
/-- two approved tries with disjoint inputs are both mined (only Build's retry rule stops it) -/
def pRetry : Plan := { acts := [ac v2 600 V r01 true sigV, ac (dummy V 2) 300 W r01 false none] }
theorem acc_disjoint_retry : Holds {} [(a 11, (pay r01).msg r01), (a 11, pRetry.msg r01)] (funding ++ [(pay r01).at 0, pRetry.at 0])
    fun s => sound s && s.acc.length == 2 := by decide +kernel
/-- a far D is a post-dated cheque: no witness now, one later -/
def sFar := sc 0 1 5000 16
def tFar (h : Nat) : Tx := (pay sFar).tx h (Wire.sign (pay sFar).sh (pay sFar).acts)
def eFar := env [(a 11, (pay sFar).msg sFar)]
theorem acc_postdated : ¬ CellsOK {} eFar ((tFar 0).P eFar Wire.ctx0) 1 0 (tFar 0).cells ∧
    CellsOK {} eFar ((tFar 4000).P eFar Wire.ctx0) 1 0 (tFar 4000).cells := by decide +kernel
/-- one cell alone has a witness with no signature (so events name all m cells) ... -/
def stL : St := { u := 2^62, opn := 1, sc := r03, pol := V.pol 7 }
def cL : Cell := { a0 := ac v1 1000 A r03 false none, a1 := ac (dummy V 1) 0 A r03 false none, stIn := stL, lkIn := lkT z stL }
theorem acc_lone_cell : CellOK {} E0 ⟨0, 32, 0, Wire.ctx0.1, a 5⟩ 1 2 cL := by decide +kernel
/-- ... but no chain files v1 while V signs nothing -/
def accV (log : Log) : Acct (env log) where
  alg := 7
  t := 1
  keys := kV
  fill i := a (200 + i)
  leaked := []
  log k m := (k, m) ∈ log
  nodup := by decide
  euf k hk _ m h := by
    obtain rfl : k = a 11 := by simpa [kV] using hk
    simpa [env, corrupt] using h
theorem lone_never {s} (h : Reach {} E0 s) : v1.nf 7 ∉ s.filed :=
  stays_unspent' h (accV []) (by decide) ⟨rfl, rfl, rfl⟩ fun _ _ _ _ _ _ l => nomatch l
/-- a net-zero inner cell repeats the state, so unindexed salts would repeat the link -/
def r05 := sc 0 5 64 48
def pEq : Plan := { acts := [ac a1 700 A r05 true sigA] ++ [1, 2, 3, 4, 5].map fun k => ac (dummy A k) 0 A r05 false none }
theorem acc_equal_states : Holds {} [] (funding ++ [pEq.at 0]) sound ∧
    ((pEq.tx 0 pEq.acts).cells.map (·.stIn))[1]? = ((pEq.tx 0 pEq.acts).cells.map (·.stIn))[2]? := by decide +kernel
/-- carry oracle: provability depends on the received u -/
theorem acc_carry_oracle : balanceOK { u := 300 } (ac (dummy V 1) 300 W r01 true none) ∧ ¬ balanceOK { u := 299 } (ac (dummy V 1) 300 W r01 true none) := by
  decide +kernel

/-! ## Refused -/
/-- overlapping approvals of one sh are never both used -/
theorem overlap {E ht b tx sc} (C : Cover E ht b tx sc) {i j} (hi : i < tx.nfs.length) (hj : j < tx.nfs.length)
    (h1 : (sc j).lo ≤ (sc i).hi) (h2 : (sc i).lo ≤ (sc j).hi) : sc i = sc j :=
  (C.disjoint hi hj).resolve_right (by omega)
/-- V pressed [0,1] and [1,2] on one sh: NO witness spends V's notes at actions 0 and 2 -/
theorem overlap_V {sh s} (h : Reach {} (env [(a 11, msgT sh (sc 0 1 64 32)), (a 11, msgT sh (sc 1 2 64 0))]) s) :
    ∀ r ∈ s.acc, ¬ (r.2.2.nfs[0]? = some (v1.nf 7) ∧ r.2.2.nfs[2]? = some (v2.nf 7)) := by
  intro r hr ⟨e0, e2⟩
  obtain ⟨f, C⟩ := cover h r hr
  have l2 := (List.getElem?_eq_some_iff.1 e2).1
  have key : ∀ i (o : Opening), i < r.2.2.nfs.length → (accV _).owns 7 o → r.2.2.nfs[i]? = some (o.nf 7) →
      f i = sc 0 1 64 32 ∨ f i = sc 1 2 64 0 := fun i o li ho e => by
    obtain ⟨k, _, _, lg⟩ := approved_one (accV _) (Nat.zero_lt_one) (quorum_approved _ ho (C.quorum i 7 o e).2.2)
    simp only [accV, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at lg
    exact lg.imp (fun g => (msg_inj (C.ok i li) (by decide) g.2).2) fun g => (msg_inj (C.ok i li) (by decide) g.2).2
  have m0 := C.mem 0 (by omega); have m2 := C.mem 2 l2
  have d := C.disjoint (i := 0) (by omega) l2
  rcases key 0 v1 (by omega) ⟨rfl, rfl, rfl⟩ e0 with p | p <;> rcases key 2 v2 l2 ⟨rfl, rfl, rfl⟩ e2 with q | q <;>
    simp [p, q, sc] at m0 m2 d
/-- V's signed cell [2,3] behind another cell 0 (links need no sh; no lift) -/
def joint (to : Opening) : Plan := { acts := [ac a1 700 A (sc 0 1 64 32) true sigA, ac (dummy A 1) 600 to r01 false none,
  ac v1 400 V r23 true sigV, ac (dummy V 1) 0 V r23 false none] }
theorem splice : Holds {} [(a 11, (joint W).msg r23)] (funding ++ [(joint W).at 0]) sound ∧
    Refused [(a 11, (joint W).msg r23)] (funding ++ [(joint A).at 0]) := by decide +kernel
/-- cells of two versions do not mix (h and s are in d) -/
theorem no_mix {P P' i m w li lo s s'} (h : Wire.stmt {} P i m w li lo s = Wire.stmt {} P' i m w li lo s') :
    P.h % 2^64 = P'.h % 2^64 ∧ P.root = P'.root ∧ s = s' := by
  simp only [Wire.stmt, Wire.wd, Tm.H.injEq, Tm.p.injEq, Tm.n.injEq, true_and] at h
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.2⟩
/-- one msg fixes the transaction fields, X, pub, and phi as a function of b (sh binds X by definition of the model) -/
theorem msg_fixes {E} {x y : Tx} {s t} (h : msgT (x.sh E) s = msgT (y.sh E) t) :
    x.nfs = y.nfs ∧ x.cms = y.cms ∧ x.xd = y.xd ∧ x.pub = y.pub ∧ ∀ b, x.phi E b = y.phi E b := by
  obtain ⟨p, q⟩ := sh_txid (Tm.p.inj (Tm.H.inj h).2).1
  obtain ⟨a1, a2, _, a4, a5, a6⟩ := txid_eff p
  have := congrArg List.length a1
  simp only [Tx.nfs, Tx.acts, List.length_map, Live.actsOf_len] at this
  exact ⟨a1, a2, a4, by simp [Tx.pub, q, a5], fun b => by rw [Tx.phi, Tx.phi, a6, show x.cells.length = y.cells.length by omega]⟩
/-- a message signed on a hash other than a sighash, or with cap = 0, is dead on chain: the tag differs, and cap = 0 < phi -/
theorem attest_tag {E d x s t} {tx : Tx} (hd : d ≠ .sh) : msgT (H d x) s ≠ msgT (tx.sh E) t := fun h =>
  hd (Tm.H.inj (Tm.p.inj (Tm.H.inj h).2).1).1
theorem attest_cap {E ht b tx f} (C : Cover E ht b tx f) (ne : tx.cells ≠ []) (hb : 0 < b) : 0 < (f 0).cap := by
  have := Nat.mul_pos (List.length_pos_iff.2 ne) hb
  have := C.fee.2.1; unfold Tx.phi at this; omega
theorem attest_blind : Refused [(a 11, (pay r01).msg (sc 0 1 64 0))] (funding ++ [(pay (sc 0 1 64 0)).at 0]) := by decide +kernel
/-- a mint leaf at height and index 2^64 - 1 (an address-proof leaf) is on no chain shorter than 2^64 - 1 -/
theorem addr_leaf {E s c} (h : Reach {} E s) (short : s.ctx.length < 2^64) : leafT c 1 1 (2^64 - 1) (2^64 - 1) ∉ s.leaves := fun m => by
  rcases (linv h).shape _ m with ⟨_, _, e, _⟩ | ⟨_, _, _, _, e, lt⟩ <;>
    simp only [leafT, Tm.H.injEq, Tm.p.injEq, Tm.n.injEq] at e <;> omega
/-- payer proof: under any root, an action that opens a leaf forces that leaf's quorum on the sighash -/
theorem payer_sound {E P l g} {o : Opening} (ne : l ≠ []) (h : CellsOK {} E P l.length 0 l) {x} (hx : x ∈ actsOf l)
    (e : x.o.lam x.alg = o.lam g) : ∃ s, 1 ≤ o.t ∧ Quorum E g o.t o.kr (msgT P.sh s) := by
  obtain ⟨f, T⟩ := (cells_facts ne h).tile
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := T.quorum i hi
  simp only [getElem!_pos, hi, (lam_inj e).1, (lam_inj e).2] at this
  exact ⟨_, this⟩
/-- address proof: pub = 1 under a one-leaf root forces the quorum of that leaf's policy (all cells are needed) -/
theorem addr_sound {E P l g} {o : Opening} (ne : l ≠ []) (h : CellsOK {} E P l.length 0 l) (pub : P.pub = 1)
    (root : P.root = noteTree E.depth ([o.lam g].getD · emptyT) 0) : ∃ s, 1 ≤ o.t ∧ Quorum E g o.t o.kr (msgT P.sh s) := by
  have F := cells_facts ne h
  have ex : ∀ A : List Act, 0 < (A.map (·.o.val)).sum → ∃ x ∈ A, 0 < x.o.val := by
    intro A; induction A with
    | nil => simp
    | cons y A ih =>
      intro p
      by_cases c : 0 < y.o.val
      · exact ⟨y, by simp, c⟩
      · obtain ⟨x, a1, a2⟩ := ih (by simp only [List.map_cons, List.sum_cons] at p; omega); exact ⟨x, by simp [a1], a2⟩
  obtain ⟨x, hx, p⟩ := ex (actsOf l) (by have := F.bal; omega)
  have := (F.loc x hx).src.resolve_left (by omega)
  rw [root] at this
  exact payer_sound ne h hx (List.mem_singleton.1 ((lay_sound this).resolve_right (lam_ne_empty _ _)))
/-- a mined cell that carries a cm made beside W's nf was approved by W -/
theorem copied_cm {E s} (h : Reach {} E s) (W : Acct E) {g v rcm pk} {o : Opening} (ho : W.owns g o) :
    ∀ r ∈ s.acc, cmT v (o.nf g) rcm pk ∈ r.2.2.cms → ∃ s', W.approved (msgT (r.2.2.sh E) s') := by
  intro r hr m
  obtain ⟨f, C⟩ := cover h r hr
  obtain ⟨i, e⟩ := List.getElem?_of_mem m
  exact ⟨_, quorum_approved W ho (C.quorum i g o (C.rho i _ _ _ _ e)).2.2⟩
/-- the parent is mined at another price; the child approved for phi = 16 dies, the note (phi = 48) lives -/
def kid (amt : Nat) : Plan := { acts := [ac (outNote pAnchor.acts[0]! V amt) (700 - amt) V (sc 0 1 88 48) true sigV,
  ac (dummy V 9) 0 V r01 false none] }
def lK (amt : Nat) : Log := lAnchor ++ [(a 11, (kid amt).msg (sc 0 1 88 48))]
def par : Script := funding.take 1 ++ wait 18 24 ++ [pAnchor.at 8] ++ wait 16 24
theorem child_reanchored : Refused (lK 16) (par ++ [(kid 16).at 24]) ∧ Refused (lK 16) (par ++ [(kid 48).at 24]) ∧
    Holds {} (lK 48) (par ++ [(kid 48).at 24]) sound := by decide +kernel
/-- tries that share an input exclude each other -/
theorem retry_excl {E s s' x y nf} (h' : Steps {} E (apply {} E s (.tx x)) s') (hx : nf ∈ x.nfs) (hy : nf ∈ y.nfs) :
    ¬ StepOK {} E s' (.tx y) := fun ok =>
  ((ok.2 rfl).2 nf hy).2 ((mono h').2.1.subset (List.mem_append_right _ hx))
/-- the packed word aliases only at hi >= 4,096, which the range check refuses -/
theorem alias (sh) : msgT sh (sc 0 1 72 16) = msgT sh (sc 0 4097 71 16) ∧ ¬ (sc 0 4097 71 16).ok := ⟨rfl, by decide⟩
/-- anchor edges: t = h + 10, off-grid h, a note younger than the anchor -/
theorem anchors : Refused l1 (funding.take 10 ++ [p1.at 0]) ∧ Refused lAnchor (funding ++ wait 4 ++ [pAnchor.at 4]) ∧
    Refused lClaim (funding ++ [p1.at 0] ++ wait 8 ++ [pClaim.at 8]) := by decide +kernel
/-- the anchor byte decodes uniquely -/
theorem anchor_byte {t h h' : Nat} (a1 : h % 8 = 0 ∧ t ≤ h + 64 ∧ h + 11 ≤ t) (a2 : h' % 8 = 0 ∧ t ≤ h' + 64 ∧ h' + 11 ≤ t)
    (e : h / 8 % 256 = h' / 8 % 256) : h = h' := by omega
/-- half of a block's burn stays burned; a cell burns at least the minimum burn, so self-fill always loses -/
theorem burn_floor {E s m x l b c} (h : Reach {} E s) (hs : StepOK {} E s (.close m x l b c)) :
    s.bburn ≤ 2 * ((apply {} E s (.close m x l b c)).burnt - s.burnt) := by
  have := hs.1.2.2.2.1.2 rfl; have := (burn_nonneg h).2.2.1
  simp only [apply]; omega
theorem self_fill {E b} (tx : Tx) (hb : E.bmin ≤ b) : tx.share E + tx.cells.length * E.bmin ≤ tx.phi E b := by
  have := Nat.mul_le_mul_left tx.cells.length hb
  unfold Tx.share Tx.phi; omega
/-- an item is paid once; over- and under-claims, and a claim with no item, are refused; in a block with no burn it pays 0 -/
def cl (c : Nat) (its : List Item) : Led → QEvt := fun s => { e := close [] 8 c {} s, its }
def bInit : QScript := lift funding ++ [qtx p1 0 [evZ 0, evZ 0]]
theorem burn_claim_games : ([bInit ++ [cl 4 [it2, it2]], bInit ++ [cl 4 [it2], cl 0 [it2]], bInit ++ [cl 5 [it2]], bInit ++ [cl 0 [it2]],
    bInit ++ [cl 4 []], bInit ++ [cl 0 [], cl 4 [it2]]].all fun s => (go PQ s).isNone) = true ∧
    (go PQ (bInit ++ [cl 0 [], cl 0 [it2]])).isSome = true := by decide +kernel
/-- rt' != 0 follows in the term model (H != 0); a real zero hash output needs the explicit test -/
theorem root_nonzero {P E s} (hP : P.ok) (h : QReach P E s) (x) : (s.2.sh x).root ≠ z :=
  ((qsteps_refine hP (cinv_init P) h).2.inv.2 x).root.ne_z
/-- negative: a rewind that restores (root, F) and kept pairs but not the dropped keys files twice -/
def lossy (s : Led × QS) : Led × QS := (s.1, ⟨s.2.t, fun x => { s.2.sh x with win := [] }⟩)
theorem neg_undo : (((go PQ (bInit ++ lift (wait 8))).bind fun s => qplay PQ (env lq) (lossy s) [qtx (pv 8) 8 [evZ 8, evZ 8]]).any
    fun s => insolvent s.1) = true ∧ (go PQ (bInit ++ lift (wait 8) ++ [qtx (pv 8) 8 [evZ 8, evZ 8]])).isNone = true := by decide +kernel
end ShieldedLedgerModel.AdversarialChains
