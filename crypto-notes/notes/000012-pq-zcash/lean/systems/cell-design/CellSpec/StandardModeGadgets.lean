import CellSpec.SignatureGadget
import CellSpec.HighRowRelation
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Cell
open TowerField RowChecker Leaf
class HB [X : Ctx] : Prop where h : ∀ z, X.BS z → HiRel z
variable [X : Ctx] (P : Par)
abbrev MK := D Kv × D Kv × D Kv
def MK.l (s : MK) : List Kv := s.1.l ++ s.2.1.l ++ s.2.2.l
def MK.e (s : MK) (w : Wv) : Mask := (s.1.e w, s.2.1.e w, s.2.2.e w)
def nm : M MK := do let a ← nd; let b ← nd; let c ← nd; pure (a, b, c)
def hankK (q : Nat) : List Kv → Kv
  | [] => ck 0
  | x :: s => x.sc (P.a q) ^^^ hankK (q + 1) s
omit X in theorem e_hank (w) (s : List Kv) : ∀ q, (hankK P q s).e w = hank P q (ev w s) := by
  induction s with
  | nil => intro q; exact e_ck ..
  | cons x s ih => intro q; rw [hankK, ev_cons, hank, e_xor, e_sc, ih]; congr 1; kf; ring
/-- y = the four fresh first words -/
def comG (dom : String) (m y : D Kv) (s : MK) : G (D Kv) fun r w => r.e w = Com P dom (m.e w) (s.e w) := do
  let ⟨r, h⟩ ← HG P dom (y.l ++ s.l)
  let ⟨t⟩ ← eqd ⟨m.a ^^^ hankK P 0 s.l, m.b ^^^ hankK P 1 s.l, m.c ^^^ hankK P 2 s.l, m.d ^^^ hankK P 3 s.l⟩ y
  pure ⟨r, by sp; rw [h, ev_app, ev_l, ← t]; simp only [D.e, e_xor, e_hank]; rfl⟩
def comN (dom : String) (m : D Kv) : G (D Kv × MK) fun r w => r.1.e w = Com P dom (m.e w) (r.2.e w) := do
  let y ← nd; let s ← nm; let ⟨r, h⟩ ← comG P dom m y s; pure ⟨(r, s), h⟩
/-- wired mask: the tie reads the blocks' own input words -/
def comW (dom : String) (m : D Kv) (s : MK) : G (D Kv) fun r w => r.e w = Com P dom (m.e w) (s.e w) := do
  let y ← nd; let b := (← get).nh; let t : MK := (vd (256*b+172), vd (256*b+424), vd (256*b+428))
  let ⟨a1⟩ ← eqd t.1 s.1; let ⟨a2⟩ ← eqd t.2.1 s.2.1; let ⟨a3⟩ ← eqd t.2.2 s.2.2; let ⟨r, h⟩ ← comG P dom m y t
  pure ⟨r, fun w hw => by beta_reduce at *; rw [h w hw, MK.e, a1 w hw, a2 w hw, a3 w hw]; rfl⟩
def prf33 (k lam : D Kv) (j : Nat) : G (D Kv) fun r w => r.e w = prf (k.e w) (lam.e w) j := do
  let ⟨r, h⟩ ← KHG k 33 (lam.l ++ [ck (n64 j)]); pure ⟨r, by sp; simpa only [prf, ev_app, ev_l, ev_cons, ev_nil, e_ck] using h⟩
def xorK (x y : D Kv) : D Kv := ⟨x.a ^^^ y.a, x.b ^^^ y.b, x.c ^^^ y.c, x.d ^^^ y.d⟩
omit X in theorem e_xorK (x y w) : (xorK x y).e w = xorD (x.e w) (y.e w) := by simp only [xorK, xorD, D.e, e_xor]
def climbG (leaf : D Kv) : (n : Nat) → G (D Kv × (Wv → List (Bool × Dg))) fun r w => (r.2 w).length = n ∧ ∀ t, node P (leaf.e w) (fun l => (r.2 w ++ t).getD l default) n = r.1.e w
  | 0 => pure ⟨(leaf, fun _ => []), fun _ _ => ⟨rfl, fun _ => rfl⟩⟩
  | n+1 => do
    let ⟨x, hx⟩ ← climbG leaf n; let ⟨y, hy⟩ ← binG P "nt" x.1
    pure ⟨(y.2.2, fun w => x.2 w ++ [(y.1.b w, y.2.1 w)]), by
      sp; refine ⟨by simp [hx.1], fun t => ?_⟩
      rw [node, List.append_assoc, hx.2, hy, ← hx.1]; simp⟩
variable [Y : HB]
/-- the 64 B output block at counter 0 of a 33 B keyed input -/
def xofG (k p q : D Kv) : G (D Kv × D Kv) fun r w => r.1.e w = cmp 0 33 27 (k.e w) ((p.e w).l ++ (q.e w).l) ∧ r.2.e w = cmpHi 0 33 27 (k.e w) ((p.e w).l ++ (q.e w).l) := do
  let b := (← get).nh
  let ⟨r, h⟩ ← block (ck 0) (ck 0x8100001b00000021) k p q
  if hb : X.zb ≤ b ∧ b < X.cap then
    let ⟨hk⟩ ← eqd (vd (256*b+176)) k; let ⟨hp⟩ ← eqd (vd (256*b+168)) p; let ⟨hq⟩ ← eqd (vd (256*b+172)) q
    let ⟨ht⟩ ← eqk (vr (256*b+166)) (ck 0); let ⟨hc⟩ ← eqk (vr (256*b+167)) (ck 0x8100001b00000021)
    pure ⟨(r.1, vd (256*b+180)), by
      sp; refine ⟨by simpa only [e_ck] using h.1 33 27 (by rw [e_ck]; decide), ?_⟩
      rw [← hk, ← hp, ← hq]; simp only [vd, D.e, e_vr, D.l, e_ck] at ht hc ⊢
      have s := Y.h _ (hw.2.2.2 b hb.1 hb.2) (by simp only [blk, hc]; decide) (by simp only [blk, hc]; decide)
      have a : flat [w (256*b+180), w (256*b+181), w (256*b+182), w (256*b+183)] = (List.range 8).map fun i => BlakeCompression.rd (BlakeCompression.rounds 7 (flat [w (256*b+176), w (256*b+177), w (256*b+178), w (256*b+179)] ++ BlakeCompression.IV.take 4 ++
          [(w (256*b+166)).extractLsb' 0 32, (w (256*b+166)).extractLsb' 32 32, (w (256*b+167)).extractLsb' 0 32 &&& 0xff#32, (w (256*b+167)).extractLsb' 32 32 &&& 0xff#32])
          (flat [w (256*b+168), w (256*b+169), w (256*b+170), w (256*b+171), w (256*b+172), w (256*b+173), w (256*b+174), w (256*b+175)])) (i + 8) ^^^ BlakeCompression.rd (flat [w (256*b+176), w (256*b+177), w (256*b+178), w (256*b+179)]) i := s
      rw [ht, hc, show (0x8100001b00000021 : K).extractLsb' 0 32 &&& 0xff#32 = .ofNat 32 33 by decide, show (0x8100001b00000021 : K).extractLsb' 32 32 &&& 0xff#32 = .ofNat 32 27 by decide] at a
      unfold cmpHi; refine Eq.trans ?_ (congrArg (fun x => ofL (unflat x)) a)
      simp [flat, unflat, join, ofL, -BitVec.extractLsb'_zero]⟩
  else throw "xof"
omit X Y in theorem hi8 (t len fl k) (m : List K) : cmpHi t len fl k m = cmpHi t len fl k ((ofL m).l ++ (ofL (m.drop 4)).l) := by
  unfold cmpHi; simp [List.range, List.range.loop, ofL, D.l]
def xof96G (k lam : D Kv) : G MK fun r w => r.e w = xof96 (k.e w) (lam.e w) := do
  let ⟨a, ha⟩ ← xofG k lam (cd ⟨3, 0, 0, 0⟩); let ⟨b, hb⟩ ← cmpG (ck 1) 33 27 k (lam.l ++ [ck 3])
  pure ⟨(a.1, a.2, b), by
    sp; simp only [MK.e, ha.1, ha.2, hb, e_cd, ev_app, ev_l, ev_cons, ev_nil, e_ck]
    show _ = (cmp 0 33 27 (k.e w) ((lam.e w).l ++ [3]), cmpHi 0 33 27 (k.e w) ((lam.e w).l ++ [3]), cmp 1 33 27 (k.e w) ((lam.e w).l ++ [3]))
    rw [cmp8 0 33 27 _ (_ ++ [3]), hi8 0 33 27 _ (_ ++ [3])]; rfl⟩
end Cell
