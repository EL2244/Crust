import CircuitCheck.ValueProof
/-! The checker for the Signer gadget and for the facts OK and PART. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace SealedCell.Check
open TowerField RowChecker Leaf Cell
variable [X : Ctx] (P : Cell.Par) (Γ : Gd)
/-- BLAKE3 and the Hankel map, with "the rows Γ hold" as the signature check -/
abbrev env : Env := real P (Γ.Sat X.BS)
structure Tally where
  (need last : Kv)
  ak : D (D Kv)
def Tally.v (s : Tally) (w : Wv) : Ok := ⟨nn s.need w, nn s.last w, ⟨s.ak.a.e w, s.ak.b.e w, s.ak.c.e w, s.ak.d.e w⟩⟩
omit X in theorem ok_word (a b : K) (ha : a.toNat < 256) (hb : b.toNat < 256) :
    8 ^^^ kmul a (.twoPow 64 8) ^^^ kmul b (.twoPow 64 16) = n64 (8 + 2 ^ 8 * a.toNat + 2 ^ 16 * b.toNat) := by
  apply n64_of
  rw [BitVec.toNat_xor, BitVec.toNat_xor, sc_nat a 8 (by omega) (by omega), sc_nat b 16 (by omega) (by omega), show (8 : K).toNat = 8 from rfl,
    xadd _ _ 8 (by omega), xadd _ _ 16 (by omega)]; omega
omit X in theorem part_word (a : K) (ha : a.toNat < 2 ^ 32) : 4 ^^^ kmul a (.twoPow 64 32) = n64 (4 + 2 ^ 32 * a.toNat) := by
  apply n64_of; rw [BitVec.toNat_xor, sc_nat a 32 (by omega) (by omega), show (4 : K).toNat = 4 from rfl, xadd _ _ 32 (by omega)]; omega
def okG (msg : D Kv) (s : Tally) : G (D Kv) fun r w => (s.v w).rng → r.e w = SealedCell.ev (env P Γ) (okQ (msg.e w) (s.v w)) := do
  let ⟨r, h⟩ ← Cell.HG P "st" ([ck 8 ^^^ s.need.sc (.twoPow 64 8) ^^^ s.last.sc (.twoPow 64 16)] ++ msg.l ++ s.ak.a.l ++ s.ak.b.l ++ s.ak.c.l ++ s.ak.d.l)
  pure ⟨r, by sp; intro a; simp only [ev_app, ev_l, ev_cons, ev_nil, e_xor, e_sc, e_ck] at h; rw [okQ, real_H, h, ok_word _ _ a.1 a.2]; rfl⟩
def partG (cov : Kv) (M R : D Kv) : G (D Kv) fun r w => nn cov w < 2 ^ 32 → r.e w = SealedCell.ev (env P Γ) (partQ (nn cov w) (M.e w) (R.e w)) := do
  let ⟨r, h⟩ ← Cell.HG P "st" ([ck 4 ^^^ cov.sc (.twoPow 64 32)] ++ M.l ++ R.l)
  pure ⟨r, by sp; intro a; simp only [ev_app, ev_l, ev_cons, ev_nil, e_xor, e_sc, e_ck] at h; rw [partQ, real_H, h, part_word _ a]⟩
def snG (l r : D Kv) : G (D Kv) fun y w => y.e w = SealedCell.ev (env P Γ) (snQ (l.e w) (r.e w)) := do
  let ⟨y, h⟩ ← Cell.HG P "st" (l.l ++ r.l); pure ⟨y, by sp; rw [snQ, real_H, h, ev_app, ev_l, ev_l]⟩
/-- a signature check on a key digest and a message of its own -/
structure Checked where
  (kd msg : D Kv)
  sig : Wv → Nat → K
  h : ∀ w, V w → Γ.Sat X.BS (kd.e w) (msg.e w) (sig w)
def checkedG : M (Checked Γ) := do
  let kd ← ncd; let m ← ncd; let ⟨ρ, h⟩ ← gadG Γ kd m; pure ⟨vrd kd, vrd m, fun w c => w (ρ c), h⟩
omit X in theorem idx_word : ∀ a b c d : Bool, (kmul (bitK a) 1 ^^^ kmul (bitK b) 2 ^^^ kmul (bitK c) 4 ^^^ kmul (bitK d) 8 : K).toNat =
  0 + 2 ^ 0 * a.toNat + 2 ^ 1 * b.toNat + 2 ^ 2 * c.toNat + 2 ^ 3 * d.toNat := by decide +kernel
structure Seat where
  (t idx : Kv)
  (kr pol top : D Kv)
  (uw : Wv → Dg) (path : Wv → Path2) (mask : Wv → Cell.Mask)
/-- the policy, and the climb from a member's leaf -/
def seatG (kd : D Kv) : G Seat fun r w => let E := env P Γ
    r.pol.e w = SealedCell.ev E (com2 E "pol" (polM E (r.t.e w) (r.kr.e w)) (r.mask w)) ∧ nn r.idx w = idxOf (r.path w) 4 ∧ nn r.idx w < 16 ∧
    r.top.e w = SealedCell.climb E pn (SealedCell.ev E (plQ (kd.e w) (r.uw w))) (r.path w) 4 ∧ nn r.t w < 16 := do
  let t ← nw; let kr ← nd; let ⟨p0, h0⟩ ← Cell.HG P "pol" ([ck (n64 P.alg), t] ++ kr.l); let ⟨pol, h1⟩ ← comN P "pol" p0; let ⟨t1⟩ ← below t 4
  let uw ← nd; let ⟨l, hl⟩ ← Cell.HG P "pl" (kd.l ++ uw.l)
  let ⟨a, ha⟩ ← keyG P 0 l; let ⟨b, hb⟩ ← keyG P 1 a.2.2; let ⟨c, hc⟩ ← keyG P 2 b.2.2; let ⟨d, hd⟩ ← keyG P 3 c.2.2
  pure ⟨⟨t, a.1.v.sc 1 ^^^ b.1.v.sc 2 ^^^ c.1.v.sc 4 ^^^ d.1.v.sc 8, kr, pol.1, d.2.2, uw.e,
      fun w i => [(a.1.b w, a.2.1 w), (b.1.b w, b.2.1 w), (c.1.b w, c.2.1 w), (d.1.b w, d.2.1 w)].getD i default, pol.2.e⟩, by
    sp; simp only [ev_app, ev_l, ev_cons, ev_nil, e_ck] at h0 hl
    have e := idx_word (a.1.b w) (b.1.b w) (c.1.b w) (d.1.b w)
    simp only [nn, e_xor, e_sc, a.1.h w hw, b.1.h w hw, c.1.h w hw, d.1.h w hw, e]
    refine ⟨by rw [real_com2, h1, h0]; rfl, rfl, ?_, by rw [hd, hc, hb, ha, hl]; rfl, t1⟩
    cases a.1.b w <;> cases b.1.b w <;> cases c.1.b w <;> cases d.1.b w <;> decide⟩
def signerG (k : Checked Γ) (msg : D Kv) (s : Tally) : G (Tally × (Wv → Sg)) fun r w =>
    SgRel (env P Γ) (msg.e w) (r.2 w) (s.v w) (r.1.v w) ∧ ((s.v w).rng → (r.1.v w).rng) := do
  let act ← bit; let ⟨q, hq⟩ ← seatG P Γ k.kd; let ⟨c1⟩ ← eqIfD act q.top q.kr; let ⟨c2⟩ ← eqIfD act k.msg msg
  let new ← bit; let ⟨st, hst⟩ ← andB act new; let ⟨c3⟩ ← eqIf st s.need (ck 0); let ⟨c4⟩ ← eqIfD (act.xor st) q.pol s.ak.a
  let ⟨n1, hn1⟩ ← selk st s.need q.t; let ⟨l1, hl1⟩ ← gate st.not s.last
  let ⟨c5⟩ ← geIf act n1 (ck 1); let ⟨c6⟩ ← geIf act q.idx l1; let ⟨nx, hnx⟩ ← add q.idx (ck 1)
  let ⟨n2, hn2⟩ ← sub n1 act.v; let ⟨l2, hl2⟩ ← selk act l1 nx
  let ⟨a, ha⟩ ← seld st s.ak.a q.pol; let ⟨b, hb⟩ ← seld st s.ak.b s.ak.a; let ⟨c, hc⟩ ← seld st s.ak.c s.ak.b; let ⟨d, hd⟩ ← seld st s.ak.d s.ak.c
  pure ⟨(⟨n2, l2, a, b, c, d⟩, fun w => ⟨act.b w, new.b w, q.t.e w, q.kr.e w, k.kd.e w, q.uw w, q.path w, k.sig w, q.mask w⟩), by
    sp; obtain ⟨q1, q2, q3, q4, q5⟩ := hq; have v : act.b w → (env P Γ).Vf (k.kd.e w) (msg.e w) (k.sig w) := fun z => c2 z ▸ k.h w hw
    have := (n1.e w).isLt
    replace hn1 := congrArg BitVec.toNat hn1; replace hl1 := congrArg BitVec.toNat hl1; replace hl2 := congrArg BitVec.toNat hl2
    replace c3 := fun z => congrArg BitVec.toNat (c3 z)
    simp only [SgRel, Sg.pol, Tally.v, Ok.rng, ha, hb, hc, hd, ← q1, ← q2, ← q4, xor_b, not_b, hst, act.h w hw, nn, zi, e_ck, show BitVec.toNat (1 : K) = 1 from rfl] at *
    generalize (env P Γ).Vf (k.kd.e w) (msg.e w) (k.sig w) = ok at *
    revert v c1 c3 c4 c5 c6 hn1 hl1 hn2 hl2
    cases act.b w <;> cases new.b w <;> simp [bitK] <;> intros <;> refine ⟨?_, by omega⟩ <;> and_intros <;>
      first | omega | assumption⟩
end SealedCell.Check
