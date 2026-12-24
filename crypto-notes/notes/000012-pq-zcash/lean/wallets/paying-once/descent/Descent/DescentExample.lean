import Descent.Descent
import LedgerRules.SafeNonVacuity
/-! Non-vacuity on a story with a hash with collisions: the payment spends an output and a fee note of lower bodies. Kernel-checked. -/
namespace LedgerRules.NoteDescent.CollisionStory
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Demo List
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4000
abbrev o := kitL.o
abbrev P := kitL.P
abbrev Z := ZZ kitL (sty kitL)
abbrev D := D1 kitL (sty kitL) []
abbrev F : Fam o P (HS kitL) := .const box (NS kitL) kitL.ok
theorem cx : Cx o P D := ⟨BT.nc (t := tW) (by decide +kernel), kitL.num, kitL.ok⟩
theorem fee : ∃ z ∈ Z, ∃ a ∈ z.sps o P, ∃ y ∈ Z, y.t < z.t ∧ y.A o (y.c - 1) = a.p.f ∧ y.b.cmF = a.cm o P := by
  have k : ∃ z ∈ Z, ∃ a ∈ z.sps o P, ∃ r ∈ Z, 0 < r.c ∧ a.p.f = r.A o (r.c - 1) := by decide +kernel
  obtain ⟨z, mz, a, ma, r, mr, l, e⟩ := k
  have H := good_oneWord.chain.1
  exact ⟨z, mz, a, ma, desc_fee (F := F) cx (H.fam cx) (H.body z mz).1 (H.body z mz).2 ma (e ▸ (H.body r mr).1.AT cx (by omega))⟩
theorem lane : ∃ z ∈ Z, ∃ a ∈ z.sps o P, ∃ r ∈ Z, ∃ y ∈ Z, y.t < z.t ∧ (∃ x' ∈ F.mks y, x'.cm o = a.cm o P ∧ x'.psi = a.p.f) ∧ r.b.coin ≠ 0 ∧ r.b.coin = y.b.coin := by
  have k : ∃ z ∈ Z, ∃ a ∈ z.sps o P, ∃ r ∈ Z, (r.sps o P).length = 0 ∧ ∃ x ∈ r.mks o P, a.p.f = x.psi := by decide +kernel
  obtain ⟨z, mz, a, ma, r, mr, l, x, mx, e⟩ := k
  have H := good_oneWord.chain.1
  exact ⟨z, mz, a, ma, r, mr, desc_lane (F := F) cx (H.fam cx) (H.body z mz).1 (H.body z mz).2 ma (H.body r mr).1 mx e (length_eq_zero_iff.1 l)⟩
theorem signed : ∃ z ∈ Z, Signed F (· ∈ (sty kitL).log) (kA kitL).au z := by
  have k : (∀ x ∈ noteC o (nA kitL (sty kitL)), x ∈ D) ∧ (∀ x ∈ keyC o (kA kitL), x ∈ D) ∧ (nA kitL (sty kitL)).pk = (kA kitL).pk o P ∧
    ∃ z ∈ Z, (nA kitL (sty kitL)).cm o ∈ z.roots o P := by decide +kernel
  obtain ⟨a, b, p, z, mz, g⟩ := k
  exact ⟨z, mz, (ground (F := F) cx (good_oneWord.chain.1.body z mz).1 a b p g).2⟩
theorem kid : ∃ z ∈ Z, ∃ r ∈ Z, r.sps o P ≠ [] ∧ ∃ y ∈ Z, y.t < z.t ∧ y.b.m o P = r.b.m o P := by
  have k : ∃ z ∈ Z, ∃ a ∈ z.sps o P, ∃ r ∈ Z, 0 < (r.sps o P).length ∧ r.b.coin = 0 ∧ ∃ x ∈ r.mks o P, a.p.f = x.psi ∧
      (∀ b ∈ r.sps o P, ∃ j ∈ [0, 1], (∀ w ∈ keyC o (key kitL 1 j), w ∈ D) ∧ (key kitL 1 j).au = (kA kitL).au ∧ (b.note o P).pk = (key kitL 1 j).pk o P) ∧
      ∀ y ∈ Z, (∃ x' ∈ y.mks o P, x'.psi = x.psi) → y.b.m o P = r.b.m o P := by decide +kernel
  obtain ⟨z, mz, a, ma, r, mr, l, nl, x, mx, e, ow, fr⟩ := k
  have H := good_oneWord.chain.1
  exact ⟨z, mz, r, mr, length_pos_iff.1 l, kid_on (F := F) cx (H.fam cx) (H.body z mz).1 (H.body z mz).2 ma (H.body r mr).1 mx e nl
    (fun b m => let ⟨_, _, u⟩ := ow b m; ⟨_, u⟩) fun y m _ => fr y m⟩
theorem out : ∃ z ∈ Z, ∃ a ∈ z.sps o P, ∃ n j, ∃ y ∈ Z, y.t < z.t ∧ (a.cm o P, a.p.f) ∈ y.b.pairs ∧ n ∈ (y.mv o P).ins ∧
    Signed F (· ∈ (sty kitL).log) (key kitL 1 j).au y := by
  have k : ∃ z ∈ Z, ∃ a ∈ z.sps o P, ∃ r ∈ Z, ∃ i ∈ [0, 1], ∃ b ∈ r.outs o P, ∃ n ∈ (sty kitL).old, ∃ j ∈ [0, 1],
      a.p.f = o.H DomainTagNumber.pad [o.H DomainTagNumber.r [(r.vw i).tr, n.cm o], b.p.x] ∧ n.pk = (key kitL 1 j).pk o P ∧ (∀ w ∈ noteC o n, w ∈ D) ∧ (∀ w ∈ keyC o (key kitL 1 j), w ∈ D) ∧
      (DomainTagNumber.r, [(r.vw i).tr, n.cm o]) ∈ D ∧ (DomainTagNumber.pad, [o.H DomainTagNumber.r [(r.vw i).tr, n.cm o], b.p.x]) ∈ D := by decide +kernel
  obtain ⟨z, mz, a, ma, r, _, i, _, b, _, n, _, j, _, e, pk, nc, kc, rD, pD⟩ := k
  have H := good_oneWord.chain.1
  exact ⟨z, mz, a, ma, n, j, desc_out (F := F) cx (H.fam cx) (H.body z mz).1 (H.body z mz).2 ma nc kc pk rD pD e⟩
#print axioms kid
#print axioms out
#print axioms fee
#print axioms lane
#print axioms signed
end LedgerRules.NoteDescent.CollisionStory
