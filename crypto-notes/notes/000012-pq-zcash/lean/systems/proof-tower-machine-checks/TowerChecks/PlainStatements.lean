import LedgerRules.QuadSlotBytes
import LedgerRules.SigBytesLayout
import LedgerRules.ByteBridge
import LedgerRules.CircuitMaps
/-! The transaction statement, the signature statement and the history reads in plain words, at the fixed parameters; chid, the chain id, is their digest, used as a domain word. Definitions only. -/
namespace Kit
open LedgerRules.ChainCircuits
def M : U := 2100000000000000
def chid : W4 := ByteBridge.hash (tagBlock 1 .z 2 0 ++ [⟨0, 12, 25, 32⟩, ⟨M, 0, 0, 0⟩])
/-- BLAKE3 of the 64-byte block of tag t, then the words xs -/
def H (t : Nat) (xs : List W4) : W4 := ByteBridge.hash (tagBlock 1 chid 0 t ++ xs)
def num (a : U) : W4 := ⟨a, 0, 0, 0⟩
def bits (l : List Bool) : U := .ofNat (ofBits l)
def climb (t : Nat) (x : W4) (p : List (Bool × W4)) : W4 := p.foldl (fun c s => H t (if s.1 then [s.2, c] else [c, s.2])) x
/-! The signature statement. au = avk, al = γ, blinds = β, m = tx, k = j; a leaf holds a key and its upgrade word uw. -/
def Sgn (sg : List (ChainSigSet.Sig TowerField.K)) (k m : W4) : Prop := ∃ g ∈ sg, ChainSigSet.verify CompiledCircuits.realC (.of CompiledCircuits.realC (encW chid) ChainSigSet.std) (encW k) (encW m) g = true
structure SOk (y : W4) (x : SPub W4 U) (w : SWit W4 U Bool) (sg : W4 → W4 → Prop) : Prop where
  item : y = H 26 [x.A, x.m, num x.k, x.Ap]
  S1 : w.blinds.length = 4 ∧ x.A = H 16 [H 13 (w.al :: w.blinds.map fun b => H 1 [w.au, b]), w.rest]
  S2 : w.lo ≤ x.k ∧ x.k < w.hi
  S3 : ∃ rt hv t k uw p k' uw' p', w.auth = [⟨[rt, hv], [t], [], []⟩, ⟨[k, uw], [], [], p⟩, ⟨[k', uw'], [], [], p'⟩] ∧ p.length = 4 ∧ p'.length = 4 ∧
    w.au = H 192 [⟨t, 1, 4, 0⟩, rt, hv] ∧ climb 193 (H 194 [k, uw]) p = rt ∧ climb 193 (H 194 [k', uw']) p' = rt ∧
    t ≤ 2 ∧ (1 < t → bits (p.map (·.1)) < bits (p'.map (·.1))) ∧ sg k (H 20 [x.m, ⟨w.lo, w.hi, 0, 0⟩]) ∧ sg k' (H 20 [x.m, ⟨w.lo, w.hi, 0, 0⟩])
/-! The transaction statement. A position has o = ak, z = θ; a spend x = nk, f = ψ, t = rcm, r = it clears; an output x = s, f = κ. -/
abbrev Ps := Pos W4 U Bool
def psi (ρ : W4) (p : Ps) : W4 := if p.sp then p.f else H 9 [ρ, p.x]
def cm (ρ : W4) (p : Ps) : W4 := H 5 [if p.sp then H 4 [p.t, H 3 [p.o, H 2 [p.x]]] else p.f, psi ρ p, num p.v]
def mk (p : Ps) : W4 := H 6 [p.x, p.o, p.t, p.f]
def nf (mk : W4) (e : U) : W4 := H 7 [mk, .z, num e]
def birth (p : Ps) : U := bits ((p.path.drop 37).map (·.1))
def cell (rk B ρ : W4) (s : U) (owed : Bool) (last : U) : W4 := H 16 [rk, H 15 [B, ρ, ⟨s, bits [owed], last, 0⟩]]
variable (x : VPub W4 U Bool) (w : VWit W4 U Bool)
/-- (in use, position) -/
def qs : List (Bool × Ps) := (x.g.map (·.1)).zip w.pos
def clear : Bool := (qs x w).foldl (fun c q => c || (q.1 && (q.2.sp && q.2.r))) w.cu
def sum : U := (qs x w).foldl (fun s q => if q.1 then if q.2.sp then s + q.2.v else s - q.2.v else s) (w.prev.s - x.vbal) - if x.last then w.w else 0
def acts : W4 := H 14 ((qs x w).map (fun q => if q.1 then H (if q.2.sp then 10 else 11) [q.2.z, cm w.rho q.2] else .z) ++ [if x.last then H 12 [w.kF, ⟨w.w, w.cap, 0, 0⟩] else .z])
/-- port j of the history proof: in use, key, lowest epoch read -/
def port (j : Nat) : Bool × W4 × U := let r := w.hist.getD j ⟨[], [], [], []⟩; (r.bs.getD 0 false, r.ws.getD 0 .z, r.ns.getD 0 0)
structure VOut (y : W4) : Prop where
  item : y = H 27 [H 25 (⟨bits (x.first :: x.last :: x.hasU :: x.g.map (·.1)), 0, x.vbal, x.fee⟩ :: x.Ap :: x.A :: x.u :: x.cmF :: num x.x :: x.g.flatMap fun g => [g.2.1, g.2.2]), x.anc]
  len : x.g.length = 4 ∧ w.pos.length = 4 ∧ ∀ p ∈ w.pos, p.path.length = 57
  V1 : x.anc = H 17 [num w.e, w.rt, w.hr, w.sp] ∧ x.x = w.e
  V2 : x.Ap = cell w.prev.rk w.prev.b w.prev.rho w.prev.s w.prev.owed w.prev.x1
  V3 : x.A = cell (H 13 (w.al :: w.pos.map (·.o))) (acts x w) w.rho (sum x w) ((w.nw || w.prev.owed) && !clear x w) w.x1
  V4 : (x.first → w.nw) ∧ (w.nw → w.prev.owed = false) ∧ (w.nw = false → w.rho = w.prev.rho) ∧ (clear x w → w.rho = H 34 [w.tr, w.gr]) ∧
    (w.cu → w.gr = x.u ∧ x.hasU) ∧ ∀ q ∈ x.g.zip w.pos, q.1.1 → q.2.sp → q.2.r → w.gr = cm w.rho q.2
  V5 : w.e ≤ w.x1 ∧ x.fee ≤ w.cap ∧ w.cap ≤ w.w ∧ w.w ≤ M ∧ (x.last → x.cmF = H 5 [w.kF, x.A, num (w.w - x.fee)]) ∧ ∀ q ∈ x.g.zip w.pos, q.2.v ≤ M
  V6 : ∀ q ∈ x.g.zip w.pos, q.1.1 → q.1.2 = if q.2.sp then (nf (mk q.2) w.e, nf (mk q.2) (w.e + 1)) else (cm w.rho q.2, psi w.rho q.2)
  V7 : ∀ q ∈ x.g.zip w.pos, q.1.1 → q.2.sp → climb 18 (cm w.rho q.2) q.2.path = w.rt
  V8 : ∀ q ∈ qs x w, q.1 → q.2.sp → birth q.2 < w.e → ∃ j < 8, ∃ lo ≤ birth q.2, port w j = (true, kaB 1 chid (mk q.2), lo)
/-- X = the statement of the history proof, as 64-bit words: root, then (key, lo, in use) a port -/
def w4 (X : Nat → U) (i : Nat) : W4 := ⟨X i, X (i + 1), X (i + 2), X (i + 3)⟩
def Shows (X : Nat → U) : Prop := w4 X 0 = w.hr ∧ ∀ j < 8, (X (11 + 6 * j), w4 X (6 + 6 * j), X (10 + 6 * j)) = (bits [(port w j).1], (port w j).2)
/-! History. One read: the record (prev, e, lo, f, q 14), blocks q 0 (a leaf) to q 14 of four words. -/
structure Rd where
  (prev ka : W4)
  (e lo f : U)
  q : Nat → Fin 4 → W4
def node (l : Nat) (q : Fin 4 → W4) : W4 := QuadByteHash.p12 (l4 chid ++ ([q 0, q 1, q 2, q 3].flatMap l4 ++ [if l = 0 then posL else posN]))
structure Rd.Ok (r : Rd) (c : W4) : Prop where
  link : c = QuadByteHash.p12 (l4 r.prev ++ ([r.q 14 0, r.q 14 1, r.q 14 2, r.q 14 3].flatMap l4 ++ [posC r.e r.lo r.f]))
  wid : r.e.toNat < 2 ^ 24 ∧ r.lo.toNat < 2 ^ 24 ∧ r.f.toNat < 2 ^ 8
  up : ∀ l < 14, (∃ i, r.q (l + 1) i = node l (r.q l)) ∨ 0 < l ∧ r.q (l + 1) = r.q l
  gap : ∃ i : Fin 3, (r.q 0 i.castSucc).toNat < (finB r.ka r.e).toNat ∧ (finB r.ka r.e).toNat < (r.q 0 i.succ).toNat
/-- reads of rs with key ka lead from the record hr down to r -/
inductive Run (rs : List Rd) (hr ka : W4) : Rd → Prop
  | first {r} : r ∈ rs → r.ka = ka → r.Ok hr → Run rs hr ka r
  | next {u r} : Run rs hr ka u → r ∈ rs → r.ka = ka → r.Ok u.prev → Run rs hr ka r
def Reads (rs : List Rd) (X : Nat → U) : Prop := ∀ j < 8, X (11 + 6 * j) = 1 → ∃ r, Run rs (w4 X 0) (w4 X (6 + 6 * j)) r ∧ r.lo = X (10 + 6 * j)
end Kit
