import ShieldedLedger.DigestWire
import ShieldedLedger.IntegrityEvents
import ShieldedLedger.ExampleBuilders
/-! Digest level: cover from CellProofs, sanity, and fields left out of x or d'. -/
namespace ShieldedLedgerModel.Wire
open ShieldedLedgerModel Tm ShieldedLedgerModel.SanityChains

/-- witness-free in, witness-free out -/
theorem wire_cover {E Q} {w : WTx} {c rt ht} (N : Native (w.skel.P E c) w.cells.length) (ne : w.cells ≠ [])
    (age : ht ≤ w.h + 64) (h : CellProofs {} E Q w c rt) : ∃ sc, Cover E ht c.2 w.skel sc := by
  obtain ⟨tx, e, a1, a2, a3, _, a5, a6, ok⟩ := wire_sound N h
  obtain ⟨sc, C⟩ := facts_cover (ht := ht) (cells_facts (fun e => ne (by rw [← a1, e]; rfl)) ok) (a6 ▸ age)
  have p : tx.phi E c.2 = w.skel.phi E c.2 := e ▸ congrArg Pub.phi (fill_pub (E := E) a1 c).2.2.2.2.1
  have a6 : tx.h = w.skel.h := a6
  exact ⟨sc, a2 ▸ C.ok, a2 ▸ C.mem, a2 ▸ C.part, a6 ▸ a2 ▸ C.dl, p ▸ a3 ▸ C.fee, a2 ▸ C.opens, a5 ▸ a2 ▸ C.quorum, a3 ▸ a2 ▸ C.rho⟩

abbrev Via (M : Mask) (E : Env) (w : WTx) (c : Tm × Nat) (ps : List (Pub × Nat × Nat × Cell)) : Prop :=
  ∀ i ∈ List.range w.cells.length, ∀ x ∈ w.cells[i]?, ∃ q ∈ ps, CellOK {} E q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
    w.d M E c i x = stmt M q.1 q.2.1 q.2.2.1 (pubOf q.2.2.2) q.2.2.2.lkIn q.2.2.2.lkOut w.s
theorem via {M E Q w c rt} (ps) (h : Via M E w c ps) : CellProofs M E Q w c rt := fun i x hx => by
  obtain ⟨q, _, h1, h2⟩ := h i (by simpa using (List.getElem?_eq_some_iff.1 hx).1) x hx
  exact .inl (h2 ▸ .cell _ _ _ _ _ h1)

def ctx0 : Tm × Nat := (noteTree 3 ([v1.lam 7].getD · emptyT) 0, 8)
def sign (sh : Tm) (l : List Act) : List Act := l.map fun x => { x with msg := msgT sh x.sc }
def proofs (tx : Tx) (c : Tm × Nat) : List (Pub × Nat × Nat × Cell) :=
  tx.cells.zipIdx.map fun x => (tx.P E0 c, x.2, tx.cells.length, x.1)

/-- V spends its mint over two cells -/
def pV : Plan := { acts := [ac v1 600 V (sc 0 3 64 40) true (some (a 11, 0)), ac (dummy V 1) 300 W (sc 0 3 64 40) false none,
  ac (dummy V 2) 0 V (sc 0 3 64 40) false none, ac (dummy V 3) 0 V (sc 0 3 64 40) false none], xout := 100, nX := 1 }
def tV := pV.tx 0 (sign pV.sh pV.acts)
def eV := env [(a 11, pV.msg (sc 0 3 64 40))]
def wV := wireOf tV (a 77)
theorem sane (Q rt) : CellProofs {} eV Q wV ctx0 rt ∧ Native (wV.skel.P eV ctx0) wV.cells.length :=
  ⟨via (proofs tV ctx0) (by decide +kernel), by decide +kernel⟩

/-- sh not in x: the same proofs pass with the transparent output redirected -/
def wSh : WTx := { wV with xd := a 666 }
theorem neg_sh (Q rt) : CellProofs { sh := false } eV Q wSh ctx0 rt ∧ ¬ CellProofs {} eV Q wSh ctx0 rt := by
  refine ⟨via (proofs tV ctx0) (by decide +kernel), fun h => ?_⟩
  obtain ⟨s, C⟩ := wire_cover (ht := 0) (by decide +kernel) (by decide +kernel) (by decide) h
  obtain ⟨aks, l, _, k⟩ := quorum_keys (keys := kV) (by decide) (C.quorum 0 7 v1 (by decide +kernel)).2.2
  match aks, l with
  | [x], _ =>
    obtain ⟨k1, k2⟩ := k x (by simp)
    obtain rfl : x = a 11 := by simpa [kV] using k1
    have : msgT (wSh.skel.sh eV) (s 0) = pV.msg (sc 0 3 64 40) := by simpa [eV, env, corrupt] using k2
    exact absurd (Tm.p.inj (Tm.H.inj this).2).1 (by decide +kernel)

theorem over {Q rt w c} (N : Native (WTx.skel w |>.P eV c) w.cells.length) (ne : w.cells ≠ [])
    (hv : ∃ x ∈ w.skel.cms[0]?, vOf x < w.skel.phi eV c.2) : ¬ CellProofs {} eV Q w c rt := fun h => by
  obtain ⟨s, C⟩ := wire_cover (ht := 0) N ne (Nat.zero_le _) h
  obtain ⟨x, hx, lt⟩ := hv
  have := C.fee.2.1; have := C.fee.2.2 x hx; omega
/-- phi not in x: a fee of 5,000 is charged on an output of 600 under a cap of 40 -/
theorem neg_phi (Q rt) : CellProofs { phi := false } eV Q wV (ctx0.1, 1000) rt ∧ ¬ CellProofs {} eV Q wV (ctx0.1, 1000) rt :=
  ⟨via (proofs tV ctx0) (by decide +kernel), over (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
/-- all fields in x, but phi >= 2^64 not refused natively: the word wraps (shown with b outside the bound b < 2^36; a native bound phi < 2^51 refuses it) -/
theorem neg_wrap (Q rt) : CellProofs {} eV Q wV (ctx0.1, 2^64 + 8) rt ∧ 2^64 < wV.skel.phi eV (2^64 + 8) :=
  ⟨via (proofs tV ctx0) (by decide +kernel), by decide +kernel⟩

/-- i and m not in x: one deposit of 100 funds two closed cells (outputs 200, no input of value) -/
def l1 := [ac (dummy A 1) 100 A (sc 0 1 64 40) true (some (a 2, 0)), ac (dummy A 2) 0 A (sc 0 1 64 40) false none]
def l2 := [ac (dummy A 3) 100 A (sc 0 1 64 40) true (some (a 2, 0)), ac (dummy A 4) 0 A (sc 0 1 64 40) false none]
def wIM : WTx := { cells := (cellsOf id 0 {} (l1 ++ l2)).map pubOf, xin := 100, nX := 1, links := [z] }
def pIM := [l1, l2].flatMap fun l =>
  (cellsOf id 0 (initSt (-100)) (sign (wIM.skel.sh E0) l)).map fun c => (wIM.skel.P E0 ctx0, 0, 1, c)
theorem neg_im (Q rt) : CellProofs { i := false, m := false } E0 Q wIM ctx0 rt ∧ (wIM.skel.cms.map vOf).sum = 200 ∧
    ¬ CellProofs {} E0 Q wIM ctx0 rt := by
  refine ⟨via pIM (by decide +kernel), by decide +kernel, fun h => ?_⟩
  have hp := (h 1 _ rfl).elim id fun ⟨_, _, hp⟩ => (cleared_iff.1 hp).1
  obtain ⟨c, _, e, _, ok⟩ := stmt_sound (by decide +kernel) (by decide) hp
  have := (ok.2.2.1 (by decide)).1
  rw [e] at this; cases this

/-- links not in x: cell 1 opens a richer state; 100 in, 200 out -/
def pL : Plan := { acts := l1 ++ l2.map ({ · with sc := sc 2 3 64 0 }), xin := 100, nX := 1, tam := fun s => { s with u := s.u + 100 } }
def tL := pL.tx 0 (sign pL.sh pL.acts)
theorem neg_lk (Q rt) : CellProofs { lk := false } E0 Q (wireOf tL z) ctx0 rt ∧ (tL.cms.map vOf).sum = 200 ∧
    (tL.acts.map fun x => valOf (lamOf x.nf)).sum = 0 :=
  ⟨via (proofs tL ctx0) (by decide +kernel), by decide +kernel⟩

/-- i alone not in x (m = 4): V signed [2,3] only; its note is spent at action 4 by a cell proved as i = 1 -/
def aI (k lo : Nat) (v : Nat) := [ac (dummy A k) v A (sc lo (lo+1) 64 (if lo = 0 then 64 else 0)) true (some (a 2, 0)),
  ac (dummy A (k+1)) 0 A (sc lo (lo+1) 64 0) false none]
def vI (o : Opening) (k : Nat) := [ac o 0 V (sc 2 3 64 0) true (some (a 11, 0)), ac (dummy V k) 0 V (sc 2 3 64 0) false none]
def pI : Plan := { acts := aI 1 0 1000 ++ vI (dummy V 5) 6 ++ vI v1 7 ++ aI 3 6 0 }
def tI := ({ pI with tam := fun s => { u := s.u } } : Plan).tx 0 (sign pI.sh pI.acts)
def qI := (proofs tI ctx0).map fun q => if q.2.1 = 2 then
  (q.1, 1, q.2.2.1, { q.2.2.2 with lkOut := lkT (a 503) (q.2.2.2.out E0 1) }) else q
theorem neg_i (Q rt) : CellProofs { i := false } (env [(a 11, pI.msg (sc 2 3 64 0))]) Q (wireOf tI z) ctx0 rt ∧
    tI.nfs[4]? = some (v1.nf 7) :=
  ⟨via qI (by decide +kernel), by decide +kernel⟩

/-- nf not in d': a leaf is cleared under a root that holds nf -/
theorem neg_clnf {E Q d nf} (hd : Proven { clNf := false } E Q d) :
    Proven { clNf := false } E Q (clT { clNf := false } d nf (leafOf [nf]) nf z) ∧
    ¬ Proven {} E Q (clT {} d nf (leafOf [nf]) nf z) := by
  refine ⟨.cl d (nf ∥ nf) _ z _ ⟨[], nf, z, z⟩ ⟨[], z, z, z⟩ hd (fun _ => ⟨?_, by simp⟩) (absurd rfl ·), fun h => ?_⟩
  · have : nf ≠ nf ∥ nf := fun e => by have := congrArg sizeOf e; simp at this
    simp [xCheck, xCheckD, climb, leafOf, leaf3, this]
  · obtain ⟨p, hp⟩ := (cl_iff.1 h).2.1
    exact xCheck_sound (.leaf _ [nf] (by simp)) (hp (by simp [leafOf, leaf3, leafD])).1 (by simp)

end ShieldedLedgerModel.Wire
