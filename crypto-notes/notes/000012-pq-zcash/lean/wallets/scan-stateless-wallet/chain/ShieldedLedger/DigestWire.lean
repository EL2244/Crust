import ShieldedLedger.CellTiling
import ShieldedLedger.PrunedValidator
/-! Digest level: the validator sees a witness-free transaction and a set of proven digests. -/
namespace ShieldedLedgerModel.Wire
open ShieldedLedgerModel Tm

/-- which fields enter the digests (all, in the theorems) -/
structure Mask where
  i : Bool := true
  m : Bool := true
  phi : Bool := true
  sh : Bool := true
  lk : Bool := true
  clNf : Bool := true
def opt (b : Bool) (x : Tm) : Tm := if b then x else z
/-- 64-bit words; pub in two's complement -/
def wd (k : Nat) : Tm := n (k % 2^64)
def tc (p : Int) : Tm := n (p % 2^64).toNat

structure WCell where
  (nf0 nf1 cm0 cm1 : Tm)
  deriving DecidableEq
def pubOf (c : Cell) : WCell := ⟨c.a0.nf, c.a1.nf, c.a0.cm, c.a1.cm⟩
def toCell (w : WCell) : Cell := { a0 := { nf := w.nf0, cm := w.cm0 }, a1 := { nf := w.nf1, cm := w.cm1 } }

/-- d = H_stmt(x) -/
def stmt (M : Mask) (P : Pub) (i m : Nat) (w : WCell) (li lo s : Tm) : Tm :=
  H .stmt (n 1 ∥ opt M.i (wd i) ∥ opt M.m (wd m) ∥ wd P.h ∥ opt M.phi (wd P.phi) ∥ tc P.pub ∥ P.root ∥ opt M.sh P.sh ∥
    w.nf0 ∥ w.nf1 ∥ w.cm0 ∥ w.cm1 ∥ opt M.lk li ∥ opt M.lk lo ∥ s)
def clT (M : Mask) (d nf0 r0 nf1 r1 : Tm) : Tm := H .cl (d ∥ opt M.clNf nf0 ∥ r0 ∥ opt M.clNf nf1 ∥ r1)
def updT (rt rt' kd : Tm) (k c : Nat) : Tm := H .upd (rt ∥ rt' ∥ kd ∥ n k ∥ n c)
abbrev XOK (Q : Params) (r nf : Tm) (p : Path) : Prop := r ≠ z → xCheck Q.dig Q.c r nf p = true ∧ p.sibs.length ≤ 17

/-- digests that have a witness. The level-1 node may take ANY proven child and any (nf, root). -/
inductive Proven (M : Mask) (E : Env) (Q : Params) : Tm → Prop
  | cell (P i m c s) : CellOK {} E P i m c → Proven M E Q (stmt M P i m (pubOf c) c.lkIn c.lkOut s)
  | cl (d nf0 r0 nf1 r1 p0 p1) : Proven M E Q d → XOK Q r0 nf0 p0 → XOK Q r1 nf1 p1 →
      Proven M E Q (clT M d nf0 r0 nf1 r1)
  | upd (rt rt' keys ws c) : uRun true Q.dig c rt keys ws = some rt' →
      Proven M E Q (updT rt rt' (kdc keys) keys.length c)

structure WTx where
  cells : List WCell
  rest : Tm := z
  xd : Tm := z
  xin : Nat := 0
  xout : Nat := 0
  nX : Nat := 0
  h : Nat := 0
  s : Tm := z
  links : List Tm := []
def WTx.fill (w : WTx) (cs : List Cell) : Tx := ⟨cs, w.rest, w.xd, w.xin, w.xout, w.nX, w.h⟩
/-- empty witnesses: txid, sh, pub, phi read only public fields -/
def WTx.skel (w : WTx) : Tx := w.fill (w.cells.map toCell)
/-- boundary j: zero at both ends, else the one wire field -/
def WTx.lk (w : WTx) (j : Nat) : Tm := if j = 0 ∨ j = w.cells.length then z else w.links.getD (j-1) z
def WTx.d (M : Mask) (E : Env) (w : WTx) (c : Tm × Nat) (i : Nat) (x : WCell) : Tm :=
  stmt M (w.skel.P E c) i w.cells.length x (w.lk i) (w.lk (i+1)) w.s
/-- rt nf = root of nf's shard after block h -/
def WTx.d' (M : Mask) (E : Env) (w : WTx) (c : Tm × Nat) (rt : Tm → Tm) (i : Nat) (x : WCell) (e0 e1 : Bool) : Tm :=
  clT M (w.d M E c i x) x.nf0 (opt e0 (rt x.nf0)) x.nf1 (opt e1 (rt x.nf1))
def CellProofs (M : Mask) (E : Env) (Q : Params) (w : WTx) (c : Tm × Nat) (rt : Tm → Tm) : Prop :=
  ∀ i x, w.cells[i]? = some x → Proven M E Q (w.d M E c i x) ∨ ∃ e0 e1, Proven M E Q (w.d' M E c rt i x e0 e1)
/-- what the validator must know natively so that words do not wrap -/
abbrev Native (P : Pub) (m : Nat) : Prop := m ≤ 2048 ∧ P.h < 2^64 ∧ P.phi < 2^64 ∧ -2^51 < P.pub ∧ P.pub < 2^51

variable {E : Env} {Q : Params}

theorem inv {M t} (h : Proven M E Q t) :
    (∃ P i m c s, CellOK {} E P i m c ∧ t = stmt M P i m (pubOf c) c.lkIn c.lkOut s) ∨
    (∃ d nf0 r0 nf1 r1 p0 p1, Proven M E Q d ∧ XOK Q r0 nf0 p0 ∧ XOK Q r1 nf1 p1 ∧ t = clT M d nf0 r0 nf1 r1) ∨
    (∃ rt rt' keys ws c, uRun true Q.dig c rt keys ws = some rt' ∧ t = updT rt rt' (kdc keys) keys.length c) := by
  cases h with
  | cell P i m c s h => exact .inl ⟨P, i, m, c, s, h, rfl⟩
  | cl d a b c e p q h1 h2 h3 => exact .inr (.inl ⟨d, a, b, c, e, p, q, h1, h2, h3, rfl⟩)
  | upd a b c d e h => exact .inr (.inr ⟨a, b, c, d, e, h, rfl⟩)

/-- a proven statement digest has a cell witness for exactly that statement -/
theorem stmt_sound {P i m w li lo s} (N : Native P m) (hi : i < m) (h : Proven {} E Q (stmt {} P i m w li lo s)) :
    ∃ c, pubOf c = w ∧ c.lkIn = li ∧ c.lkOut = lo ∧ CellOK {} E P i m c := by
  rcases inv h with ⟨P', i', m', c, s', hc, e⟩ | ⟨_, _, _, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, e⟩
  · have r := hc.1
    obtain ⟨h1, f1, p1, r1, s1⟩ := P
    obtain ⟨h2, f2, p2, r2, s2⟩ := P'
    obtain ⟨w0, w1, w2, w3⟩ := w
    simp only [stmt, opt, wd, tc, pubOf, ite_true, Tm.H.injEq, Tm.p.injEq, Tm.n.injEq, true_and, Native] at e r N
    obtain ⟨e1, e2, e3, e4, e5, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := e
    obtain ⟨rfl, rfl, rfl, rfl⟩ : i = i' ∧ m = m' ∧ h1 = h2 ∧ f1 = f2 := by omega
    obtain rfl : p1 = p2 := by omega
    exact ⟨c, rfl, rfl, rfl, hc⟩
  · simp [stmt, clT] at e
  · simp [stmt, updT] at e

theorem cl_iff {d nf0 r0 nf1 r1} : Proven {} E Q (clT {} d nf0 r0 nf1 r1) ↔
    Proven {} E Q d ∧ (∃ p, XOK Q r0 nf0 p) ∧ ∃ p, XOK Q r1 nf1 p := by
  refine ⟨fun h => ?_, fun ⟨h1, ⟨p1, h2⟩, p2, h3⟩ => .cl _ _ _ _ _ p1 p2 h1 h2 h3⟩
  rcases inv h with ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, p, q, a, b, c, e⟩ | ⟨_, _, _, _, _, _, e⟩
  · simp [stmt, clT] at e
  · simp only [clT, opt, ite_true, Tm.H.injEq, Tm.p.injEq, true_and] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
    exact ⟨a, ⟨p, b⟩, q, c⟩
  · simp [clT, updT] at e

theorem node_iff {nf h r p} : evOK Q nf ⟨h, r, .node r p⟩ = true ↔ XOK Q r nf p := by
  simp only [evOK, decide_eq_true_eq, implies_true, true_and]

/-- a cleared leaf is proven iff the cell is and each bit e_j = 1 has the queued trie's node evidence under the anchor's root -/
theorem cleared_iff {w : WTx} {c rt i x e0 e1} : Proven {} E Q (w.d' {} E c rt i x e0 e1) ↔
    Proven {} E Q (w.d {} E c i x) ∧
    (e0 = true → ∃ p, evOK Q x.nf0 ⟨w.h, rt x.nf0, .node (rt x.nf0) p⟩ = true) ∧
    (e1 = true → ∃ p, evOK Q x.nf1 ⟨w.h, rt x.nf1, .node (rt x.nf1) p⟩ = true) := by
  have k : ∀ (e : Bool) r nf, (∃ p, XOK Q (opt e r) nf p) ↔ (e = true → ∃ p, XOK Q r nf p) := by
    intro e r nf
    cases e
    · exact ⟨fun _ h => (by cases h), fun _ => ⟨⟨[], z, z, z⟩, fun h => absurd rfl h⟩⟩
    · exact ⟨fun h _ => h, fun h => h rfl⟩
  simp only [WTx.d', cl_iff, node_iff, k]

theorem glue {P m} (L : Nat → Tm) : ∀ (l : List WCell) (i : Nat),
    (∀ k x, l[k]? = some x → ∃ c, pubOf c = x ∧ c.lkIn = L (i+k) ∧ c.lkOut = L (i+k+1) ∧ CellOK {} E P (i+k) m c) →
    ∃ cs : List Cell, cs.map pubOf = l ∧ CellsOK {} E P m i cs ∧ ∀ c ∈ cs.head?, c.lkIn = L i
  | [], _, _ => ⟨[], rfl, trivial, by simp⟩
  | x :: l, i, h => by
    obtain ⟨c, a1, a2, a3, a4⟩ := h 0 x rfl
    obtain ⟨cs, b1, b2, b3⟩ := glue (P := P) (m := m) L l (i+1) fun k y hy => by
      have := h (k+1) y (by simpa using hy)
      rwa [show i + (k+1) = i + 1 + k by omega] at this
    exact ⟨c :: cs, by simp [a1, b1], ⟨a4, fun _ c' hc => a3.trans (b3 c' hc).symm, b2⟩, by simpa using a2⟩

theorem skel_core : ∀ cs : List Cell,
    (actsOf ((cs.map pubOf).map toCell)).map (·.nf) = (actsOf cs).map (·.nf) ∧
    (actsOf ((cs.map pubOf).map toCell)).map (·.cm) = (actsOf cs).map (·.cm)
  | [] => ⟨rfl, rfl⟩
  | c :: l => by
    have := skel_core l
    simp only [actsOf, List.map_cons, List.flatMap_cons, List.map_append] at this ⊢
    rw [this.1, this.2]; exact ⟨rfl, rfl⟩

theorem fill_pub {w : WTx} {cs} (e : cs.map pubOf = w.cells) (c) :
    (w.fill cs).nfs = w.skel.nfs ∧ (w.fill cs).cms = w.skel.cms ∧ (w.fill cs).txid E = w.skel.txid E ∧
    (w.fill cs).sh E = w.skel.sh E ∧ (w.fill cs).P E c = w.skel.P E c ∧ cs.length = w.cells.length := by
  have k := skel_core cs
  rw [e] at k
  have a : (w.fill cs).nfs = w.skel.nfs := k.1.symm
  have b : (w.fill cs).cms = w.skel.cms := k.2.symm
  have l : cs.length = w.cells.length := by simp [← e]
  have f : (w.fill cs).eff E = w.skel.eff E := by simp only [Tx.eff, a, b]; rfl
  have s : (w.fill cs).sh E = w.skel.sh E := by simp only [Tx.sh, f]; rfl
  refine ⟨a, b, by simp only [Tx.txid, f], s, ?_, l⟩
  simp only [Tx.P, s]
  simp [Tx.phi, Tx.pub, WTx.skel, WTx.fill, l]

/-- CellProofs on digests gives the witnessed transaction of the base model, with the wire's public fields -/
theorem wire_sound {w : WTx} {c rt} (N : Native (w.skel.P E c) w.cells.length) (h : CellProofs {} E Q w c rt) :
    ∃ tx : Tx, tx = w.fill tx.cells ∧ tx.cells.map pubOf = w.cells ∧ tx.nfs = w.skel.nfs ∧ tx.cms = w.skel.cms ∧
      tx.txid E = w.skel.txid E ∧ tx.sh E = w.skel.sh E ∧ tx.h = w.h ∧
      CellsOK {} E (tx.P E c) tx.cells.length 0 tx.cells := by
  obtain ⟨cs, a, b, _⟩ := glue (E := E) (P := w.skel.P E c) (m := w.cells.length) w.lk w.cells 0 fun k x hx => by
    have hp : Proven {} E Q (w.d {} E c k x) := (h k x hx).elim id fun ⟨_, _, hp⟩ => (cleared_iff.1 hp).1
    simpa using stmt_sound N (List.getElem?_eq_some_iff.1 hx).1 hp
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fill_pub (E := E) a c
  refine ⟨w.fill cs, rfl, a, f1, f2, f3, f4, rfl, ?_⟩
  rw [f5]; show CellsOK _ _ _ cs.length 0 cs
  rw [f6]; exact b

def wireOf (tx : Tx) (s : Tm) : WTx :=
  ⟨tx.cells.map pubOf, tx.rest, tx.xd, tx.xin, tx.xout, tx.nX, tx.h, s, (tx.cells.drop 1).map (·.lkIn)⟩

theorem cells_idx {P m} : ∀ (l : List Cell) (i k : Nat) (c : Cell), CellsOK {} E P m i l → l[k]? = some c →
    CellOK {} E P (i+k) m c ∧ ∀ c', l[k+1]? = some c' → c.lkOut = c'.lkIn
  | [], _, _, _, _, h => by simp at h
  | x :: l, i, 0, c, h, e => by
    simp at e; subst e
    exact ⟨h.1, fun c' hc => h.2.1 rfl c' (by cases l <;> simp_all)⟩
  | x :: l, i, k+1, c, h, e => by
    have := cells_idx l (i+1) k c h.2.2 (by simpa using e)
    rw [show i + 1 + k = i + (k+1) by omega] at this
    exact ⟨this.1, fun c' hc => this.2 c' (by simpa using hc)⟩

/-- converse: a witnessed transaction has a wire form with m - 1 links whose digests are all proven, for any salt -/
theorem wire_complete {tx : Tx} {c s} (h : CellsOK {} E (tx.P E c) tx.cells.length 0 tx.cells) :
    (wireOf tx s).links.length = tx.cells.length - 1 ∧ (wireOf tx s).skel.txid E = tx.txid E ∧
    ∀ i x, (wireOf tx s).cells[i]? = some x → Proven {} E Q ((wireOf tx s).d {} E c i x) := by
  obtain ⟨_, _, f3, _, f5, f6⟩ := fill_pub (E := E) (w := wireOf tx s) (cs := tx.cells) rfl c
  refine ⟨by simp [wireOf], f3.symm, fun i x hx => ?_⟩
  simp only [wireOf, List.getElem?_map, Option.map_eq_some_iff] at hx
  obtain ⟨cl, hc, rfl⟩ := hx
  obtain ⟨a, b⟩ := cells_idx _ 0 i cl h hc
  rw [Nat.zero_add] at a
  have lt := (List.getElem?_eq_some_iff.1 hc).1
  have mid : ∀ j c', tx.cells[j+1]? = some c' → (wireOf tx s).lk (j+1) = c'.lkIn := by
    intro j c' hj
    have := (List.getElem?_eq_some_iff.1 hj).1
    have ne : ¬ (j + 1 = tx.cells.length) := by omega
    simp [WTx.lk, wireOf, ne, List.getD, hj]
  have l1 : (wireOf tx s).lk i = cl.lkIn := by
    cases i with
    | zero => exact (a.2.1 rfl).1.symm
    | succ j => exact mid j cl hc
  have l2 : (wireOf tx s).lk (i+1) = cl.lkOut := by
    by_cases e : i + 1 = tx.cells.length
    · rw [(a.2.2.2.2.2.1 e).2.2]; simp [WTx.lk, wireOf, e]
    · have : i + 1 < tx.cells.length := by omega
      have g := List.getElem?_eq_getElem this
      rw [mid i _ g, b _ g]
  unfold WTx.d
  rw [← f5, ← f6, l1, l2]
  exact .cell _ _ _ _ _ a

end ShieldedLedgerModel.Wire
