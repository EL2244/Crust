import CircuitCheck.Signer
import CellSpec.AbsenceGadgets
/-! The checkers for the applications of Au0, Au and J. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace SealedCell.Check
open TowerField RowChecker Leaf Cell
variable [X : Ctx] (P : Cell.Par) (Γ : Gd)
/-- run f on the blocks from b on, and come back; b is advice -/
def atBlock {α} (b : Nat) (f : M α) : M α := do
  let s ← get; set { s with nh := b, na := b }; let a ← f; modify fun t => { t with nh := s.nh, na := s.na }; pure a
def Tally.zero : Tally := ⟨ck 0, ck 0, cd Z, cd Z, cd Z, cd Z⟩
/-- copy i gives the first block of the i-th signature check -/
def au0G (copy : Nat → Nat) : G (D Kv × (Wv → Dg × List (Sg × Ok) × Ok)) fun r w => let E := env P Γ; let u := r.2 w
    r.1.e w = Z ∨ SgRun E u.1 u.2.1 .empty u.2.2 ∧ u.2.1.length = 4 ∧ r.1.e w = SealedCell.ev E (au0Out E u.1 u.2.2) := do
  let msg ← nd
  let k1 ← atBlock (copy 0) (checkedG Γ); let ⟨s1, h1⟩ ← signerG P Γ k1 msg .zero
  let k2 ← atBlock (copy 1) (checkedG Γ); let ⟨s2, h2⟩ ← signerG P Γ k2 msg s1.1
  let k3 ← atBlock (copy 2) (checkedG Γ); let ⟨s3, h3⟩ ← signerG P Γ k3 msg s2.1
  let k4 ← atBlock (copy 3) (checkedG Γ); let ⟨s4, h4⟩ ← signerG P Γ k4 msg s3.1
  let ⟨o, ho⟩ ← okG P Γ msg s4.1; let ⟨y, hy⟩ ← snG P Γ (cd Z) o; let keep ← bit; let ⟨r, hr⟩ ← seld keep (cd Z) y
  pure ⟨(r, fun w => (msg.e w, [(s1.2 w, s1.1.v w), (s2.2 w, s2.1.v w), (s3.2 w, s3.1.v w), (s4.2 w, s4.1.v w)], s4.1.v w)), by
    sp; have z : Tally.zero.v w = .empty := by simp [Tally.zero, Tally.v, Ok.empty, nn]
    rw [z] at h1; rw [hr]; split
    · exact .inr ⟨⟨h1.1, h2.1, h3.1, h4.1, rfl⟩, rfl, by rw [hy, e_cd, ho (h4.2 (h3.2 (h2.2 (h1.2 ⟨by decide, by decide⟩)))), au0Out]⟩
    · exact .inl (e_cd ..)⟩
open ClearedLeafRows in
def nonzeroIf (g : Bit) (d : D Kv) : C fun w => g.b w → d.e w ≠ Z := do
  let a ← many nw 6; let ⟨h⟩ ← reqF [((d.a, d.b, d.c), (a 0, a 1, a 2)), (k3 d.d, (a 3, a 4, a 5))] (k3 g.v)
  pure ⟨by
    sp; intro b z; simp only [D.e, Z, D.mk.injEq] at z; have := congrArg T.c0 h
    simp [dotF, F3.e, k3, z, fadd, fmul, T.zero, g.h w hw, b, bitK] at this⟩
def pickW (b0 b1 c : Bit) (p q r s y : Kv) : C fun w => c.b w = (b0.b w && b1.b w) →
    y.e w = if b1.b w then if b0.b w then s.e w else r.e w else if b0.b w then q.e w else p.e w := do
  let ⟨h⟩ ← req [(b0.v, p ^^^ q), (b1.v, p ^^^ r), (c.v, p ^^^ q ^^^ r ^^^ s)] (y ^^^ p)
  pure ⟨by
    sp; intro e; simp only [Leaf.dot, e_xor, b0.h w hw, b1.h w hw, c.h w hw, e] at h; revert h
    generalize p.e w = p, q.e w = q, r.e w = r, s.e w = s, y.e w = y
    cases b0.b w <;> cases b1.b w <;> simp [bitK] <;> intro h <;> refine BitVec.eq_of_getLsbD_eq fun i _ => ?_ <;>
      have := congrArg (·.getLsbD i) h <;> simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at this <;> revert this <;>
      cases p.getLsbD i <;> cases q.getLsbD i <;> cases r.getLsbD i <;> cases s.getLsbD i <;> cases y.getLsbD i <;> simp⟩
/-- y is one of four digests -/
def pickG (k : D (D Kv)) (y : D Kv) : C fun w => y.e w ∈ [k.a.e w, k.b.e w, k.c.e w, k.d.e w] := do
  let b0 ← bit; let b1 ← bit; let ⟨c, hc⟩ ← andB b0 b1
  let ⟨p⟩ ← pickW b0 b1 c k.a.a k.b.a k.c.a k.d.a y.a; let ⟨q⟩ ← pickW b0 b1 c k.a.b k.b.b k.c.b k.d.b y.b
  let ⟨r⟩ ← pickW b0 b1 c k.a.c k.b.c k.c.c k.d.c y.c; let ⟨s⟩ ← pickW b0 b1 c k.a.d k.b.d k.c.d k.d.d y.d
  pure ⟨by sp; simp only [D.e, p hc, q hc, r hc, s hc]; cases b0.b w <;> cases b1.b w <;> simp⟩
def openG (k : D (D Kv)) (b : Bit) (rk : D Kv) : G (Wv → Dg × Dg × Cell.Mask) fun r w =>
    (b.b w → rk.e w = SealedCell.ev (env P Γ) (com2 (env P Γ) "rk" ((r w).1.l ++ (r w).2.1.l) (r w).2.2)) ∧
    (r w).1 ∈ [k.a.e w, k.b.e w, k.c.e w, k.d.e w] ∧ (r w).2.1 ∈ [k.a.e w, k.b.e w, k.c.e w, k.d.e w] := do
  let y0 ← nd; let y1 ← nd; let ⟨h, hh⟩ ← Cell.HG P "rk" (y0.l ++ y1.l); let ⟨p⟩ ← pickG k y0; let ⟨q⟩ ← pickG k y1
  let ⟨c, hc⟩ ← comN P "rk" h; let ⟨e⟩ ← eqIfD b c.1 rk
  pure ⟨fun w => (y0.e w, y1.e w, c.2.e w), by sp; exact ⟨fun z => by rw [real_com2, ← e z, hc, hh, ev_app, ev_l, ev_l], p, q⟩⟩
/-- the union of two disjoint sets of cells -/
def unionG (a b : Kv) : G Kv fun r w => nn a w &&& nn b w = 0 ∧ nn r w = nn a w ||| nn b w := do
  let ⟨x, hx⟩ ← alu a b (ck 0); let ⟨z⟩ ← eqk x.2.2 (ck 0)
  pure ⟨a ^^^ b ^^^ x.2.2, by
    sp; rw [e_ck] at z; have e := hx.1; rw [z] at e
    simp only [nn, e_xor, z, ← BitVec.toNat_and, ← BitVec.toNat_or, ← e]
    refine ⟨rfl, congrArg _ (BitVec.eq_of_getLsbD_eq fun i _ => ?_)⟩
    have := congrArg (·.getLsbD i) e; simp at this ⊢; revert this; cases (a.e w).getLsbD i <;> cases (b.e w).getLsbD i <;> simp⟩
structure Closing where
  (close : Bit) (mask : Kv)
  k : Wv → Fin 3
  op : Nat → Wv → Dg × Dg × Cell.Mask
def pick3 (a b c : Dg) : Fin 3 → Dg := fun i => [a, b, c].getD i Z
/-- step 3 of Au -/
def closeG (m0 m1 m2 msg : D Kv) (rk : Nat → D Kv) (s : Tally) : G Closing fun r w => let E := env P Γ
    nn r.mask w < 2 ^ 32 ∧ (r.close.b w = false → nn r.mask w = 0) ∧
    (r.close.b w → (s.v w).need = 0 ∧ msg.e w = SealedCell.ev E (msgQ (pick3 (m0.e w) (m1.e w) (m2.e w) (r.k w)) (nn r.mask w)) ∧
      ∀ i, (nn r.mask w).testBit i → (rk i).e w = SealedCell.ev E (com2 E "rk" ((r.op i w).1.l ++ (r.op i w).2.1.l) (r.op i w).2.2) ∧
        ((r.op i w).1 ≠ Z ∧ (r.op i w).1 ∈ (s.v w).ak.l) ∧ (r.op i w).2.1 ≠ Z ∧ (r.op i w).2.1 ∈ (s.v w).ak.l) := do
  let k0 ← bit; let k1 ← bit; let k2 ← bit; let ⟨o1⟩ ← nand k0 k1; let ⟨o2⟩ ← nand (k0.xor k1) k2; let close := (k0.xor k1).xor k2
  let b ← many bit 32; let mask := pw b 0 0 1 32
  let ⟨z1⟩ ← eqIf close.not mask (ck 0); let ⟨z2⟩ ← eqIf close s.need (ck 0)
  let ⟨x, hx⟩ ← seld k1 m0 m1; let ⟨y, hy⟩ ← seld k2 x m2; let ⟨g, hg⟩ ← Cell.HG P "msg" (y.l ++ [mask]); let ⟨z3⟩ ← eqIfD close g msg
  let r1 ← bit; let ⟨a1, h1⟩ ← seld r1 s.ak.b s.ak.a; let r2 ← bit; let ⟨a2, h2⟩ ← seld r2 s.ak.c s.ak.a; let r3 ← bit; let ⟨a3, h3⟩ ← seld r3 s.ak.d s.ak.a
  let ⟨n0⟩ ← nonzeroIf close s.ak.a; let ⟨n1⟩ ← nonzeroIf close a1; let ⟨n2⟩ ← nonzeroIf close a2; let ⟨n3⟩ ← nonzeroIf close a3
  let ⟨op, ho⟩ ← each _ (fun i => openG P Γ ⟨s.ak.a, a1, a2, a3⟩ (b i) (rk i)) 32
  pure ⟨⟨close, mask, fun w => if k2.b w then 2 else if k1.b w then 1 else 0, op⟩, by
    sp
    have bit : ∀ i, (nn mask w).testBit i = (decide (i < 32) && (b i).b w) := fun i => by
      rw [nn, BitVec.testBit_toNat, pw_bit hw]; by_cases c : i < 32 <;> simp [c]; omega
    refine ⟨Nat.lt_pow_two_of_testBit _ fun i hi => by rw [bit]; simp; omega, fun c => by rw [nn, z1 (by simpa using c), e_ck]; rfl, fun c => ⟨?_, ?_, fun i hi => ?_⟩⟩
    · simp only [Tally.v, nn, z2 c, e_ck]; rfl
    · rw [msgQ, real_H, ← z3 c, hg, ev_app, ev_l, hy, hx, ← n64_of _ _ rfl]; cases k2.b w <;> cases k1.b w <;> rfl
    · rw [bit, Bool.and_eq_true, decide_eq_true_eq] at hi; obtain ⟨e, p, q⟩ := ho i hi.1
      have key : ∀ y ∈ [s.ak.a.e w, a1.e w, a2.e w, a3.e w], y ≠ Z ∧ y ∈ (s.v w).ak.l := by
        simp only [List.forall_mem_cons, Tally.v, D.l]
        refine ⟨⟨n0 c, by simp⟩, ⟨n1 c, ?_⟩, ⟨n2 c, ?_⟩, ⟨n3 c, ?_⟩, nofun⟩
        · rw [h1]; split <;> simp
        · rw [h2]; split <;> simp
        · rw [h3]; split <;> simp
      exact ⟨e hi.2, key _ p, key _ q⟩⟩
def auG (kid : D Kv) : G (D Kv × (Wv → AWit)) fun r w => AuRel (env P Γ) (kid.e w) (r.2 w) ∧ r.1.e w = SealedCell.ev (env P Γ) ((r.2 w).out (env P Γ)) := do
  let rk ← many nd 32; let ⟨R, hR⟩ ← Cell.HG P "R" ((List.range 32).flatMap fun i => (rk i).l)
  let m0 ← nd; let m1 ← nd; let m2 ← nd; let ⟨S, hS⟩ ← Cell.HG P "sc" (m0.l ++ m1.l ++ m2.l)
  let onp ← bit; let ono ← bit; let p ← nd; let o ← nd; let ⟨y, hy⟩ ← snG P Γ p o; let ⟨b, hb⟩ ← andB onp ono
  let ⟨c1⟩ ← eqIfD ((b.xor onp).xor ono) y kid
  let cov ← nw; let ⟨c2⟩ ← below cov 32; let ⟨pt, hpt⟩ ← partG P Γ cov S R; let ⟨c3⟩ ← eqIfD onp pt p; let ⟨c4⟩ ← eqIf onp.not cov (ck 0)
  let msg ← nd; let need ← nw; let last ← nw; let ⟨c5⟩ ← below need 8; let ⟨c6⟩ ← below last 8
  let a0 ← nd; let a1 ← nd; let a2 ← nd; let a3 ← nd; let s : Tally := ⟨need, last, a0, a1, a2, a3⟩
  let ⟨ok, hok⟩ ← okG P Γ msg s; let ⟨c7⟩ ← eqIfD ono ok o
  let ⟨d0⟩ ← eqIfD ono.not a0 (cd Z); let ⟨d1⟩ ← eqIfD ono.not a1 (cd Z); let ⟨d2⟩ ← eqIfD ono.not a2 (cd Z); let ⟨d3⟩ ← eqIfD ono.not a3 (cd Z)
  let ⟨d4⟩ ← eqIf ono.not need (ck 0); let ⟨d5⟩ ← eqIf ono.not last (ck 0)
  let k ← checkedG Γ; let ⟨t, ht⟩ ← signerG P Γ k msg s
  let ⟨c, hc⟩ ← closeG P Γ m0 m1 m2 msg rk t.1
  let ⟨u, hu⟩ ← unionG cov c.mask; let ⟨pt', hpt'⟩ ← partG P Γ u S R; let ⟨ok', hok'⟩ ← okG P Γ msg t.1
  let keep ← bit; let ⟨o', ho'⟩ ← seld keep (cd Z) ok'; let ⟨r, hr⟩ ← snG P Γ pt' o'
  pure ⟨(r, fun w => ⟨p.e w, o.e w, msg.e w, pick3 (m0.e w) (m1.e w) (m2.e w), c.k w, fun i => (rk i).e w, onp.b w, ono.b w, c.close.b w, keep.b w,
      nn cov w, nn c.mask w, s.v w, t.1.v w, t.2 w, fun i => c.op i w⟩), by
    sp; have rg : (s.v w).rng := ⟨c5, c6⟩
    have eR : R.e w = SealedCell.ev (env P Γ) (rQ fun i => (rk i).e w) := by rw [rQ, real_H, hR, ev_flat]; rfl
    have eS : S.e w = SealedCell.ev (env P Γ) (scQ (pick3 (m0.e w) (m1.e w) (m2.e w))) := by rw [scQ, real_H, hS]; rfl
    refine ⟨⟨fun z => ?_, ?_, ?_, ht.1, fun z => ?_⟩, ?_⟩
    · rw [← hy]; refine (c1 ?_).symm; simp only [xor_b, hb]; revert z; cases onp.b w <;> cases ono.b w <;> simp
    · dsimp only [AWit.M, AWit.R]; split
      · next z => exact ⟨by rw [← c3 z, hpt c2, eR, eS], c2⟩
      · next z => rw [nn, c4 (by simpa using z), e_ck]; rfl
    · dsimp only; split
      · next z => exact ⟨by rw [← c7 z, hok rg], rg⟩
      · next z =>
        have z : ono.not.b w := by simpa using z
        simp only [s, Tally.v, nn, d0 z, d1 z, d2 z, d3 z, d4 z, d5 z, e_cd, e_ck]; rfl
    · obtain ⟨a, b, c⟩ := hc.2.2 z; exact ⟨a, hc.1, b, by rw [Nat.and_comm]; exact hu.1, c⟩
    · have e : nn u w = if c.close.b w then nn cov w ||| nn c.mask w else nn cov w := by
        rw [hu.2]; split
        · rfl
        · next z => rw [hc.2.1 (by simpa using z), Nat.or_zero]
      rw [hr, hpt' (by rw [hu.2]; exact Nat.or_lt_two_pow c2 hc.1), ho', hok' (ht.2 rg), e_cd, e, eR, eS]; rfl⟩
def joinG (k1 k2 : D Kv) : G (D Kv × (Wv → JWit)) fun r w => JRel (env P Γ) (k1.e w) (k2.e w) (r.2 w) ∧ r.1.e w = SealedCell.ev (env P Γ) ((r.2 w).out (env P Γ)) := do
  let S ← nd; let R ← nd; let c1 ← nw; let c2 ← nw
  let ⟨r1⟩ ← below c1 32; let ⟨p1, h1⟩ ← partG P Γ c1 S R; let o1 ← nd; let ⟨y1, g1⟩ ← snG P Γ p1 o1; let ⟨e1⟩ ← eqd y1 k1
  let ⟨r2⟩ ← below c2 32; let ⟨p2, h2⟩ ← partG P Γ c2 S R; let o2 ← nd; let ⟨y2, g2⟩ ← snG P Γ p2 o2; let ⟨e2⟩ ← eqd y2 k2
  let ⟨u, hu⟩ ← unionG c1 c2; let ⟨p, hp⟩ ← partG P Γ u S R; let ⟨r, hr⟩ ← snG P Γ p (cd Z)
  pure ⟨(r, fun w => ⟨o1.e w, o2.e w, S.e w, R.e w, nn c1 w, nn c2 w⟩), by
    sp; exact ⟨⟨by rw [← e1, g1, h1 r1]; rfl, by rw [← e2, g2, h2 r2]; rfl, r1, r2, hu.1⟩,
      by rw [hr, hp (by rw [hu.2]; exact Nat.or_lt_two_pow r1 r2), hu.2, e_cd]; rfl⟩⟩
end SealedCell.Check
