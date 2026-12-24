import CellSpec.KeyedAbsence
import CellSpec.CellSpend
import DigestLedgerStamps.LevelGadgets
/-! Trie updates in the keyed-data mode: the relation, and the checker for one insertion. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace ClearedLeafRows.SharedGadgets.Keyed
open TowerField RowChecker Leaf Cell
open KeyedTrie (leaf tweak Sibs slot others child putG routeG)
def Zl : Dg := leaf (Z, Z, Z)
def node (i : Nat) (c : Nat → Dg) : Dg :=
  h (tweak 3 i) (h (tweak 0 i) (c 0) ((c 1).l ++ (c 2).l)) ((h (tweak 1 i) (c 3) ((c 4).l ++ (c 5).l)).l ++ (h (tweak 2 i) (c 6) ((c 7).l ++ Z.l)).l)
/-- The trie root R_i. The first argument is the number of digits left. -/
def R : Nat → Nat → List Dg → Dg
  | 0, _, L => leaf (L.getD 0 Z, L.getD 1 Z, L.getD 2 Z)
  | f+1, i, L => if L.length ≤ 3 then R 0 i L else node i fun j => R f (i + 1) (L.filter (digit · i = j))
/-- the node over eight empty leaves, and the siblings in it of the leaf at digit d -/
def E (i : Nat) : Dg := node i fun _ => Zl
def part (i q : Nat) : Dg := h (tweak q i) Zl (Zl.l ++ (if q = 2 then Z else Zl).l)
def blank (i d : Nat) : Sibs := ((Zl, if d / 3 = 2 then Z else Zl), part i (if d / 3 = 0 then 1 else 0), part i (if d / 3 = 2 then 1 else 2))
/-- other siblings than the empty ones that open the all-empty node: a collision -/
def Coll (i : Nat) (l : Sibs) (d : Nat) : Prop := l ≠ blank i d ∧ KeyedTrie.up i d l Zl = E i
def newSub (i : Nat) (lf : Lf) (k : Dg) : Dg :=
  if lf.1 = Z then leaf (put lf 0 k) else if lf.2.1 = Z then leaf (put lf 1 k) else if lf.2.2 = Z then leaf (put lf 2 k)
  else R (86 - i) i [lf.1, lf.2.1, lf.2.2, k]
def InsW (c d : Nat) (rt k rt' : Dg) (u : KeyedTrie.Wit) : Prop := KeyedTrie.Absent c d rt k u ∧
  (Canon u.leaf → (∃ i < c + d, Coll i (u.p i) (digit k i)) ∨ rt' = KeyedTrie.reroot c u.n k u.p (newSub (c + u.n) u.leaf k) u.n)
theorem R_small (f i L) (h : L.length ≤ 3) : R f i L = leaf (L.getD 0 Z, L.getD 1 Z, L.getD 2 Z) := by cases f <;> simp [R, h]
theorem R_chain (f i k0 k1 k2 k) (h0 : digit k0 i = digit k i) (h1 : digit k1 i = digit k i) (h2 : digit k2 i = digit k i) :
    KeyedTrie.up i (digit k i) (blank i (digit k i)) (R f (i + 1) [k0, k1, k2, k]) = R (f + 1) i [k0, k1, k2, k] := by
  have := digit_lt k i; have e : R f (i + 1) [] = Zl := R_small _ _ _ (by simp)
  rw [R, if_neg (by simp)]; simp only [node, List.filter_cons, List.filter_nil, h0, h1, h2]; generalize digit k i = j at *
  interval_cases j <;> simp [e] <;> rfl
theorem child_ok (f i j : Nat) (k0 k1 k2 k x : Dg) (e01 e02 e03 e12 e13 e23 : Bool) (D0 D1 D2 D3 : Nat) (d0 : digit k0 i = D0) (d1 : digit k1 i = D1) (d2 : digit k2 i = D2) (d3 : digit k i = D3)
    (a1 : e01 = decide (D0 = D1)) (a2 : e02 = decide (D0 = D2)) (a3 : e03 = decide (D0 = D3)) (a4 : e12 = decide (D1 = D2)) (a5 : e13 = decide (D1 = D3)) (a6 : e23 = decide (D2 = D3))
    (df : ¬ (D0 = D3 ∧ D1 = D3 ∧ D2 = D3))
    (h : dx x Zl = dx (gt (true && decide (j = D0)) (dx (leaf (k0, dx (gt e01 k1) (dx (gt (e02 ^^ (e01 && e02)) k2) (dx (gt (e03 ^^ ((e01 ^^ e02) && e03)) k) Z)), dx (gt (e01 && e02) k2) (dx (gt ((e01 ^^ e02) && e03) k) Z))) Zl))
      (dx (gt (!e01 && decide (j = D1)) (dx (leaf (k1, dx (gt e12 k2) (dx (gt (e13 ^^ (e12 && e13)) k) Z), dx (gt (e12 && e13) k) Z)) Zl))
      (dx (gt ((!e02 && !e12) && decide (j = D2)) (dx (leaf (k2, dx (gt e23 k) Z, Z)) Zl))
      (dx (gt (((!e03 && !e13) && !e23) && decide (j = D3)) (dx (leaf (k, Z, Z)) Zl)) Z)))) :
    x = R f (i + 1) ([k0, k1, k2, k].filter (digit · i = j)) := by
  simp only [List.filter_cons, List.filter_nil, d0, d1, d2, d3]; subst a1 a2 a3 a4 a5 a6; clear d0 d1 d2 d3
  by_cases c0 : D0 = j <;> by_cases c1 : D1 = j <;> by_cases c2 : D2 = j <;> by_cases c3 : D3 = j <;>
    first | exact absurd (by omega) df | (simp [c0, c1, c2, c3, eq_comm (a := j), dx_can, dx_eqZ] at h ⊢; rw [R_small _ _ _ (by simp)]; exact h)
variable [X : Ctx]
def hLG (x : D3) : G (D Kv) fun r w => r.e w = leaf (e3 x w) := KeyedTrie.leafG x
def h3G (t : Kv) (a b c : D Kv) : G (D Kv) fun r w => r.e w = h (t.e w) (a.e w) ((b.e w).l ++ (c.e w).l) := do
  let ⟨r, e⟩ ← hG t a (b.l ++ c.l); pure ⟨r, by sp; rw [e, ev_app, ev_l, ev_l]⟩
omit X in theorem tweak_level : ∀ q < 4, ∀ i < 85, tweak q 0 ^^^ n64 i = tweak q i := by decide +kernel
def childG (H : Nat → Nat → Bit) (N : Nat → D Kv) (j : Nat) (x : D Kv) : C fun w => dx (x.e w) Zl =
    dx (gt ((H 0 j).b w) (dx ((N 0).e w) Zl)) (dx (gt ((H 1 j).b w) (dx ((N 1).e w) Zl)) (dx (gt ((H 2 j).b w) (dx ((N 2).e w) Zl)) (dx (gt ((H 3 j).b w) (dx ((N 3).e w) Zl)) Z))) := do
  let z := cd Zl; let ⟨h⟩ ← mixG [(H 0 j, xd (N 0) z), (H 1 j, xd (N 1) z), (H 2 j, xd (N 2) z), (H 3 j, xd (N 3) z)] (xd x z)
  pure ⟨by sp; simpa only [z, mixv, e_xd, e_cd] using h⟩
def startG (k : D3) (nf : D Kv) (z0 z1 z2 : Bit) (g0 g1 g2 g3 : Nat → Bit) (lv : Kv) : G (D Kv) fun r w =>
    z0.b w = decide (k.1.e w = Z) → z1.b w = decide (k.2.1.e w = Z) → z2.b w = decide (k.2.2.e w = Z) → Canon (e3 k w) → ∀ i,
    (k.2.2.e w ≠ Z → i < 85 ∧ lv.e w = n64 i ∧ digit (k.1.e w) i = dv g0 w ∧ digit (k.2.1.e w) i = dv g1 w ∧ digit (k.2.2.e w) i = dv g2 w ∧ digit (nf.e w) i = dv g3 w ∧
      ¬ (dv g0 w = dv g3 w ∧ dv g1 w = dv g3 w ∧ dv g2 w = dv g3 w)) → r.e w = newSub i (e3 k w) (nf.e w) := do
  let ⟨e01, a1⟩ ← eqG g0 g1; let ⟨e02, a2⟩ ← eqG g0 g2; let ⟨e03, a3⟩ ← eqG g0 g3; let ⟨e12, a4⟩ ← eqG g1 g2; let ⟨e13, a5⟩ ← eqG g1 g3; let ⟨e23, a6⟩ ← eqG g2 g3
  let ⟨a, ha⟩ ← andB e01 e02; let ⟨bb, hbb⟩ ← andB (e01.xor e02) e03; let ⟨cq, hcq⟩ ← andB e12 e13; let ⟨dd, hdd⟩ ← andB e03.not e13.not; let ⟨f2, hf2⟩ ← andB e02.not e12.not; let ⟨f3, hf3⟩ ← andB dd e23.not
  let x0 ← nd3; let ⟨n0, hn0⟩ ← hLG x0; let ⟨s00⟩ ← eqd x0.1 k.1; let ⟨s01⟩ ← mixG [(e01, k.2.1), (e02.xor a, k.2.2), (e03.xor bb, nf)] x0.2.1; let ⟨s02⟩ ← mixG [(a, k.2.2), (bb, nf)] x0.2.2
  let x1 ← nd3; let ⟨n1, hn1⟩ ← hLG x1; let ⟨s10⟩ ← eqd x1.1 k.2.1; let ⟨s11⟩ ← mixG [(e12, k.2.2), (e13.xor cq, nf)] x1.2.1; let ⟨s12⟩ ← mixG [(cq, nf)] x1.2.2
  let x2 ← nd3; let ⟨n2, hn2⟩ ← hLG x2; let ⟨s20⟩ ← eqd x2.1 k.2.2; let ⟨s21⟩ ← mixG [(e23, nf)] x2.2.1; let ⟨s22⟩ ← eqd x2.2.2 (cd Z)
  let x3 ← nd3; let ⟨n3, hn3⟩ ← hLG x3; let ⟨s30⟩ ← mixG [(z2, k.1), (z0.xor z2.not, nf)] x3.1; let ⟨s31⟩ ← mixG [(z2, k.2.1), (z0.xor z1, nf)] x3.2.1; let ⟨s32⟩ ← mixG [(z1.xor z2, nf)] x3.2.2
  let ⟨h0, q0⟩ ← hotG b1 (g0 0) g0; let ⟨m1, p1⟩ ← andB e01.not (g1 0); let ⟨h1, q1⟩ ← hotG e01.not m1 g1
  let ⟨m2, p2⟩ ← andB f2 (g2 0); let ⟨h2, q2⟩ ← hotG f2 m2 g2; let ⟨m3, p3⟩ ← andB f3 (g3 0); let ⟨h3', q3⟩ ← hotG f3 m3 g3
  let y0 ← nd; let y1 ← nd; let y2 ← nd; let ⟨o0, r0⟩ ← h3G (ck (tweak 0 0) ^^^ lv) y0 y1 y2
  let y3 ← nd; let y4 ← nd; let y5 ← nd; let ⟨o1, r1⟩ ← h3G (ck (tweak 1 0) ^^^ lv) y3 y4 y5
  let y6 ← nd; let y7 ← nd; let ⟨o2, r2⟩ ← h3G (ck (tweak 2 0) ^^^ lv) y6 y7 (cd Z); let ⟨nn', r3⟩ ← h3G (ck (tweak 3 0) ^^^ lv) o0 o1 o2
  let Y := fun j => [y0, y1, y2, y3, y4, y5, y6, y7].getD j y7
  let ⟨ch⟩ ← allC _ (fun j => childG (fun a => [h0, h1, h2, h3'].getD a h0) (fun a => [n0, n1, n2, n3].getD a n0) j (Y j)) 8
  let ⟨r, hr⟩ ← seld z2.not n3 nn'
  pure ⟨r, by
    sp; intro c0 c1 c2 cn i hs
    simp only [e3, mixv, e_ck, e_cd, e_xor, xor_b, not_b, Canon, List.getD_cons_zero, List.getD_cons_succ, s00, s01, s02, s10, s11, s12, s20, s21, s22, s30, s31, s32, ha, hbb, hcq, c0, c1, c2] at hn0 hn1 hn2 hn3 hr cn ch ⊢
    rw [hr]; unfold newSub; by_cases z : k.2.2.e w = Z
    · rw [hn3]; by_cases u : k.1.e w = Z
      · simp [u, z, cn.1 u, put]
      · by_cases v : k.2.1.e w = Z <;> simp [u, v, z, put]
    · have v : ¬ k.2.1.e w = Z := fun a => z (cn.2 a)
      have u : ¬ k.1.e w = Z := fun a => v (cn.1 a)
      obtain ⟨hi, hl, d0, d1, d2, d3, df⟩ := hs z
      have n3' : n3.e w = leaf (nf.e w, Z, Z) := by rw [hn3]; simp [u, v, z]
      have K : ∀ j < 8, (Y j).e w = R (85 - i) (i + 1) ([k.1.e w, k.2.1.e w, k.2.2.e w, nf.e w].filter (digit · i = j)) := fun j hj =>
        child_ok _ i j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d0 d1 d2 d3 a1 a2 a3 a4 a5 a6 df (by
          rw [ch j hj, q0 rfl j hj, q1 p1 j hj, q2 p2 j hj, q3 p3 j hj, hn0, hn1, hn2, n3', hf3, hf2, hdd]; rfl)
      dsimp only; rw [if_neg u, if_neg v, if_neg z, if_pos (by simp [z]), show 86 - i = 85 - i + 1 by omega, R, if_neg (by simp), node]
      rw [← K 0 (by omega), ← K 1 (by omega), ← K 2 (by omega), ← K 3 (by omega), ← K 4 (by omega), ← K 5 (by omega), ← K 6 (by omega), ← K 7 (by omega),
        r3, r0, r1, r2]
      simp (disch := omega) only [e_xor, e_ck, e_cd, hl, tweak_level]; rfl⟩
omit X in theorem both_zero {u v c d : K} (a : u ^^^ v = 0#64) (b : kmul u c ^^^ kmul v d = 0#64) (n : c ^^^ d ≠ 0#64) : u = 0#64 ∧ v = 0#64 := by
  obtain rfl := xz.1 a
  have : kmul u (c ^^^ d) = 0#64 := by rw [← b]; kf; ring
  have := ((kmul_eq_zero ..).1 this).resolve_right n; exact ⟨this, this⟩
/-- one word of each child: the selected ones differ by x + y, and two independent sums leave no room for the others -/
def sameW (e a0 a1 a2 b0 b1 b2 x y : Kv) : C fun w =>
    (e.e w = 3 → a0.e w = x.e w → b0.e w = y.e w → a1.e w = b1.e w ∧ a2.e w = b2.e w) ∧ (e.e w = 12 → a1.e w = x.e w → b1.e w = y.e w → a0.e w = b0.e w ∧ a2.e w = b2.e w) ∧
    (e.e w = 48 → a2.e w = x.e w → b2.e w = y.e w → a0.e w = b0.e w ∧ a1.e w = b1.e w) := do
  let ⟨s⟩ ← eqk ((a0 ^^^ b0) ^^^ (a1 ^^^ b1) ^^^ (a2 ^^^ b2)) (x ^^^ y)
  let ⟨t⟩ ← enf e (x ^^^ y) ((a0 ^^^ b0).sc 3 ^^^ (a1 ^^^ b1).sc 12 ^^^ (a2 ^^^ b2).sc 48)
  pure ⟨by
    sp; simp only [e_xor, e_sc] at s t
    refine ⟨?_, ?_, ?_⟩ <;> intro he p q <;> rw [he] at t <;> rw [← p, ← q] at s t <;> replace s := congrArg iK s <;> replace t := congrArg iK t <;>
      simp only [iK_xor, iK_mul] at s t
    · exact (both_zero (c := 12) (d := 48) (by kf; linear_combination s) (by kf; linear_combination -t) (by decide)).imp xz.1 xz.1
    · exact (both_zero (c := 3) (d := 48) (by kf; linear_combination s) (by kf; linear_combination -t) (by decide)).imp xz.1 xz.1
    · exact (both_zero (c := 3) (d := 12) (by kf; linear_combination s) (by kf; linear_combination -t) (by decide)).imp xz.1 xz.1⟩
def sameG (e : Kv) (a b : D3) (x y : D Kv) : C fun w => ∀ p < 3, e.e w = slot p → child a p w = x.e w → child b p w = y.e w → others a p w = others b p w := do
  let ⟨h0⟩ ← sameW e a.1.a a.2.1.a a.2.2.a b.1.a b.2.1.a b.2.2.a x.a y.a; let ⟨h1⟩ ← sameW e a.1.b a.2.1.b a.2.2.b b.1.b b.2.1.b b.2.2.b x.b y.b
  let ⟨h2⟩ ← sameW e a.1.c a.2.1.c a.2.2.c b.1.c b.2.1.c b.2.2.c x.c y.c; let ⟨h3⟩ ← sameW e a.1.d a.2.1.d a.2.2.d b.1.d b.2.1.d b.2.2.d x.d y.d
  pure ⟨by
    sp; intro p hp he u v; interval_cases p <;> simp only [child, others, D.e, D.mk.injEq, Prod.mk.injEq, if_true, if_false, OfNat.ofNat_ne_zero, one_ne_zero, OfNat.ofNat_ne_one] at u v ⊢
    · simp only [h0.1 he u.1 v.1, h1.1 he u.2.1 v.2.1, h2.1 he u.2.2.1 v.2.2.1, h3.1 he u.2.2.2 v.2.2.2, and_self]
    · simp only [h0.2.1 he u.1 v.1, h1.2.1 he u.2.1 v.2.1, h2.2.1 he u.2.2.1 v.2.2.1, h3.2.1 he u.2.2.2 v.2.2.2, and_self]
    · simp only [h0.2.2 he u.1 v.1, h1.2.2 he u.2.1 v.2.1, h2.2.2 he u.2.2.1 v.2.2.1, h3.2.2 he u.2.2.2 v.2.2.2, and_self]⟩
structure LS where
  (o o2 : D Kv)
  L : Wv → Sibs
def lvlG (i : Nat) (k lf start : D Kv) (b2 b1 b0 on on' u : Bit) (x : LS) : G LS fun y w => i < 85 → digit (k.e w) i = dg (b2.b w) (b1.b w) (b0.b w) → (on'.b w → on.b w) →
    y.o.e w = KeyedTrie.up i (digit (k.e w) i) (y.L w) (if on'.b w then x.o.e w else if on.b w then lf.e w else Zl) ∧ (on.b w = false → y.o.e w = E i) ∧
    y.o2.e w = if u.b w then KeyedTrie.up i (digit (k.e w) i) (y.L w) (x.o2.e w) else start.e w := do
  let ⟨r, hr⟩ ← routeG i b2 b1 b0
  let z := Zl; let zo : D Kv := ⟨on.not.v.sc z.a, on.not.v.sc z.b, on.not.v.sc z.c, on.not.v.sc z.d⟩
  let cur ← nd; let ⟨hc⟩ ← mixG [(on', x.o), (on.xor on', lf)] (xd cur zo)
  let ⟨a0, h0⟩ ← putG r.t r.e cur; let ⟨a1, h1⟩ ← putG (ck (tweak 3 i)) r.f a0.1; let ⟨c0, g0⟩ ← putG r.t r.e x.o2; let ⟨c1, g1⟩ ← putG (ck (tweak 3 i)) r.f c0.1
  let ⟨em⟩ ← eqIfD on.not a1.1 (cd (E i)); let ⟨s0⟩ ← sameG r.e a0.2 c0.2 cur x.o2; let ⟨s1⟩ ← sameG r.f a1.2 c1.2 a0.1 c0.1
  let ⟨o2, ho⟩ ← seld u start c1.1
  pure ⟨⟨a1.1, o2, fun w => let d := dg (b2.b w) (b1.b w) (b0.b w); (others a0.2 (d % 3) w, others a1.2 (d / 3) w)⟩, by
    sp; intro hi hd mo
    have ez : zo.e w = gt (!on.b w) Zl := by simp only [zo, z, D.e, e_sc, on.not.h w hw, not_b]; cases on.b w <;> simp [bitK, Z]
    simp only [e_ck, e_cd, not_b, e_xd, mixv, xor_b, ez] at em hc
    have ec : cur.e w = if on'.b w then x.o.e w else if on.b w then lf.e w else Zl := by revert mo hc; cases on.b w <;> cases on'.b w <;> simp [dx_eqZ]
    have m3 := Nat.mod_lt (dg (b2.b w) (b1.b w) (b0.b w)) (show 0 < 3 by omega)
    have h0 := h0 _ m3 hr.1; have h1 := h1 _ hr.2.2.1 hr.2.1; have g0 := g0 _ m3 hr.1; have g1 := g1 _ hr.2.2.1 hr.2.1
    have s0 := s0 _ m3 hr.1 h0.2 g0.2; have s1 := s1 _ hr.2.2.1 hr.2.1 h1.2 g1.2
    simp only [KeyedTrie.up, hd]
    exact ⟨by rw [h1.1, h0.1, ec, e_ck, hr.2.2.2 hi]; rfl, fun a => em (by simp [a]), by rw [ho, g1.1, g0.1, ← s0, ← s1, e_ck, hr.2.2.2 hi]; rfl⟩⟩
omit X in theorem fin_u (c d n m : Nat) (k S : Dg) (lf : Dg × Dg × Dg) (p : Nat → Sibs) (N : Nat → Dg) (hc : c + d ≤ 85) (nm : n ≤ m) (md : m ≤ d) (cn : Canon lf) (hS : S = newSub (c + m) lf k) (N0 : N 0 = S)
    (hN : ∀ t < d, N (t + 1) = if d - 1 - t < m then KeyedTrie.up (c + d - 1 - t) (digit k (c + d - 1 - t)) (p (c + d - 1 - t)) (N t) else S)
    (ch : ∀ i < c + m, c + n ≤ i → lf.2.2 ≠ Z ∧ digit lf.1 i = digit k i ∧ digit lf.2.1 i = digit k i ∧ digit lf.2.2 i = digit k i ∧ KeyedTrie.up i (digit k i) (p i) Zl = E i)
    (nc : ¬ ∃ i < c + d, Coll i (p i) (digit k i)) : N d = KeyedTrie.reroot c n k p (newSub (c + n) lf k) n := by
  have A : ∀ t ≤ d - n, N t = newSub (c + min m (d - t)) lf k := by
    intro t ht; induction t with
    | zero => rw [N0, hS, min_eq_left (by omega)]
    | succ t ih =>
      rw [hN t (by omega)]; split
      · next a =>
        obtain ⟨z, d0, d1, d2, ok⟩ := ch (c + d - 1 - t) (by omega) (by omega)
        have v : ¬ lf.2.1 = Z := fun a => z (cn.2 a)
        have u : ¬ lf.1 = Z := fun a => v (cn.1 a)
        have T : p (c + d - 1 - t) = blank (c + d - 1 - t) (digit k (c + d - 1 - t)) := by_contra fun x => nc ⟨_, by omega, x, ok⟩
        rw [ih (by omega), min_eq_right (by omega), min_eq_right (by omega)]; simp only [newSub, u, v, z, if_false]
        rw [show c + (d - t) = c + d - 1 - t + 1 by omega, T, R_chain _ _ _ _ _ _ d0 d1 d2]; congr 1 <;> omega
      · rw [hS, min_eq_left (by omega)]
  have B : ∀ j ≤ n, N (d - n + j) = KeyedTrie.reroot c n k p (newSub (c + n) lf k) j := by
    intro j hj; induction j with
    | zero => rw [Nat.add_zero, A _ (by omega), min_eq_right (by omega), show d - (d - n) = n by omega]; rfl
    | succ j ih => rw [← Nat.add_assoc, hN _ (by omega), if_pos (by omega), ih (by omega), show c + d - 1 - (d - n + j) = c + n - 1 - j by omega]; rfl
  have := B n (by omega); rwa [show d - n + n = d by omega] at this
/-- the level picked by st -/
def levelK (st : Nat → Bit) (c : Nat) : Nat → Kv
  | 0 => ck 0
  | n+1 => levelK st c n ^^^ (st n).v.sc (n64 (c + n))
theorem level_eq {w} (hw : V w) (st : Nat → Bit) (c m : Nat) : ∀ n, (∀ l < n, (st l).b w = decide (l = m)) → (levelK st c n).e w = if m < n then n64 (c + m) else 0
  | 0, _ => e_ck ..
  | n+1, h => by
    rw [levelK, e_xor, e_sc, level_eq hw st c m n fun l a => h l (by omega), (st n).h w hw, h n (by omega)]
    by_cases e : n = m
    · simp [e, bitK]
    · have : m < n + 1 ↔ m < n := by omega
      simp [e, this, bitK]
def uG (c d : Nat) (rt nf : D Kv) : G (D Kv × (Wv → KeyedTrie.Wit)) fun r w => c + d ≤ 85 → 0 < d → InsW c d (rt.e w) (nf.e w) (r.1.e w) (r.2 w) := do
  let nl := min (d + 1) (85 - c); let k ← nd3; let ⟨lf, hlf⟩ ← hLG k
  let ⟨n0⟩ ← neG k.1 nf; let ⟨n1⟩ ← neG k.2.1 nf; let ⟨n2⟩ ← neG k.2.2 nf
  let w0 ← nw; let w1 ← nw; let w2 ← nw; let ⟨z0, c0⟩ ← zG w0 k.1; let ⟨z1, c1⟩ ← zG w1 k.2.1; let ⟨z2, c2⟩ ← zG w2 k.2.2
  let ⟨B0, t0⟩ ← topG (xd k.1 nf) (3 * (c + nl)); let ⟨B1, t1⟩ ← topG (xd k.2.1 nf) (3 * (c + nl)); let ⟨B2, t2⟩ ← topG (xd k.2.2 nf) (3 * (c + nl)); let ⟨B3, t3⟩ ← topG nf (3 * (c + nl))
  let B ← bitv (2 * d); let on := fun l => if l < d then B l else bz; let up := fun l => if l < d then B (d + l) else bz
  let ⟨mo⟩ ← monoG on d; let ⟨mu⟩ ← monoG up d
  let ⟨cv⟩ ← allC _ (fun l => nand (on l) ((on l).xor (up l))) d; let ⟨nc⟩ ← allC _ (fun l => nand z2 ((on l).xor (up l))) d
  let q := fun (b : Nat → Bit) => allC _ (fun l => eqIf ((on l).xor (up l)) (dgK (b (3 * (c + l))) (b (3 * (c + l) + 1)) (b (3 * (c + l) + 2))) (ck 0)) d
  let ⟨x0⟩ ← q B0; let ⟨x1⟩ ← q B1; let ⟨x2⟩ ← q B2
  let st := fun l => (up l).xor (if l = 0 then b1 else up (l - 1)); let m := fun w => cnt (fun l => (up l).b w) d
  have hu : ∀ w, V w → m w ≤ d ∧ ∀ l, (up l).b w = decide (l < m w) := fun w hw => by
    have := cnt_spec (fun l => (up l).b w) d (mu w hw); refine ⟨this.1, fun l => ?_⟩; by_cases a : l < d
    · exact this.2 l a
    · rw [decide_eq_false (by have := this.1; simp only [m]; omega)]; simp [up, a]
  have hm : ∀ w, V w → ∀ l < nl, (st l).b w = decide (l = m w) := fun w hw l _ => by
    simp only [st, xor_b, apply_ite (fun x : Bit => x.b w), (hu w hw).2, b1_b]; rw [Bool.eq_iff_iff]; split <;> simp <;> omega
  let ⟨g0, y0⟩ ← digG nl st (fun t => B0 (3 * c + t)) m hm; let ⟨g1, y1⟩ ← digG nl st (fun t => B1 (3 * c + t)) m hm
  let ⟨g2, y2⟩ ← digG nl st (fun t => B2 (3 * c + t)) m hm; let ⟨g3, y3⟩ ← digG nl st (fun t => B3 (3 * c + t)) m hm
  let i0 ← nw; let i1 ← nw; let i2 ← nw; let ⟨df⟩ ← reqF [((dgK (g0 0) (g0 1) (g0 2), dgK (g1 0) (g1 1) (g1 2), dgK (g2 0) (g2 1) (g2 2)), (i0, i1, i2))] (k3 z2.not.v)
  let ⟨S, hS⟩ ← startG k nf z0 z1 z2 (fun i => (g0 i).xor (g3 i)) (fun i => (g1 i).xor (g3 i)) (fun i => (g2 i).xor (g3 i)) g3 (levelK st c nl)
  let ⟨g, hg⟩ ← trace _ ⟨cd Z, S, fun _ => default⟩ (fun t x => lvlG (c + d - 1 - t) nf lf S (B3 (3 * (c + d - 1 - t))) (B3 (3 * (c + d - 1 - t) + 1)) (B3 (3 * (c + d - 1 - t) + 2)) (on (d - 1 - t)) (on (d - t)) (up (d - 1 - t)) x) d
  let ⟨rr⟩ ← mixG [(on 0, xd (g d).o lf)] (xd rt lf)
  pure ⟨((g d).o2, fun w => ⟨cnt (fun l => (on l).b w) d, e3 k w, fun i => (g (c + d - i)).L w⟩), by
    sp; intro hc hd
    have cs := cnt_spec (fun l => (on l).b w) d mo; generalize cnt (fun l => (on l).b w) d = n at *
    have ho : ∀ l, (on l).b w = decide (l < n) := fun l => by
      by_cases a : l < d
      · exact cs.2 l a
      · rw [decide_eq_false (by omega)]; simp [on, a]
    have nl1 : nl = min (d + 1) (85 - c) := rfl
    generalize m w = M at hu hm y0 y1 y2 y3
    simp only [xor_b, ho, hu.2, e_xd, e_ck, mixv, BitVec.ofNat_eq_ofNat, dgK_z hw] at cv nc x0 x1 x2 hg rr t0 t1 t2
    have nm : n ≤ M := by
      by_contra a; have := cv M (by omega) (by simp; omega); simp at this; omega
    have G := fun t ht => hg.2 t ht (by omega) (by rw [t3 _ (by omega) (by omega), t3 _ (by omega) (by omega), t3 _ (by omega) (by omega)]; exact digit_eq _ _ (by omega)) (by simp; omega)
    have G' : ∀ i < c + d, c ≤ i → (g (c + d - i)).o.e w = KeyedTrie.up i (digit (nf.e w) i) ((g (c + d - i)).L w) (if i + 1 < c + n then (g (c + d - (i + 1))).o.e w else if i < c + n then lf.e w else Zl) ∧
        (c + n ≤ i → (g (c + d - i)).o.e w = E i) := fun i a b => by
      have := G (c + d - 1 - i) (by omega)
      rw [show c + d - 1 - (c + d - 1 - i) = i by omega, show c + d - 1 - i + 1 = c + d - i by omega, show c + d - 1 - i = c + d - (i + 1) by omega] at this
      have e1 : (d - (c + d - (i + 1)) < n) = (i + 1 < c + n) := propext (by omega)
      have e2 : (d - 1 - (c + d - (i + 1)) < n) = (i < c + n) := propext (by omega)
      simp only [decide_eq_true_eq, decide_eq_false_iff_not, e1, e2] at this
      exact ⟨this.1, fun x => this.2.1 (by omega)⟩
    refine ⟨⟨cs.1, ?_, n0, n1, n2⟩, fun cn => or_iff_not_imp_left.2 fun nco => ?_⟩
    · have A : ∀ j ≤ n, KeyedTrie.reroot c n (nf.e w) (fun i => (g (c + d - i)).L w) (lf.e w) j = if j = 0 then lf.e w else (g (d - n + j)).o.e w := by
        intro j hj; induction j with
        | zero => rfl
        | succ j ih =>
          rw [KeyedTrie.reroot, ih (by omega), if_neg (Nat.succ_ne_zero j), show d - n + (j + 1) = c + d - (c + n - 1 - j) by omega, (G' _ (by omega) (by omega)).1]; congr 1; split
          · rw [if_neg (by omega), if_pos (by omega)]
          · rw [if_pos (by omega), show c + d - (c + n - 1 - j + 1) = d - n + j by omega]
      dsimp only; rw [← hlf, A n (by omega)]; split
      · rw [decide_eq_false (by omega)] at rr; simp only [gt_f, dx_Z, dx_eqZ] at rr; rw [rr]
      · rw [show d - n + n = d by omega]; rw [decide_eq_true (by omega)] at rr; simpa [dx_can] using rr.symm
    · refine fin_u c d n M _ (S.e w) _ _ (fun t => (g t).o2.e w) hc nm hu.1 cn (hS c0 c1 c2 cn _ fun z => ?_) (by rw [hg.1]) (fun t ht => ?_) (fun i a b => ?_) nco
      · have dn : ¬ (((g0 0).b w = false ∧ (g0 1).b w = false ∧ (g0 2).b w = false) ∧ ((g1 0).b w = false ∧ (g1 1).b w = false ∧ (g1 2).b w = false) ∧ ((g2 0).b w = false ∧ (g2 1).b w = false ∧ (g2 2).b w = false)) := by
          intro ⟨a, b, e⟩; have := congrArg T.c0 df
          simp [dotF, F3.e, k3, (dgK_z hw ..).2 a, (dgK_z hw ..).2 b, (dgK_z hw ..).2 e, fadd, fmul, T.zero, z2.not.h w hw, c2, z, bitK] at this
        have ml : M < nl := by
          by_contra a; exact dn (by simp [y0, y1, y2, a])
        have ex : ∀ i, 3 * c + (3 * M + i) = 3 * (c + M) + i := by omega
        simp only [ml, decide_true, Bool.true_and, ex] at y0 y1 y2 y3
        refine ⟨by omega, by rw [level_eq hw st c M nl hm, if_pos ml], ?_, ?_, ?_, ?_, fun ⟨a, b, e⟩ => dn ⟨dg_inj _ _ _ _ _ _ a, dg_inj _ _ _ _ _ _ b, dg_inj _ _ _ _ _ _ e⟩⟩ <;>
          simp (disch := omega) only [dv, xor_b, y0, y1, y2, y3, t0, t1, t2, t3, Nat.add_zero]
        · exact dig_dx _ _ _ (by omega)
        · exact dig_dx _ _ _ (by omega)
        · exact dig_dx _ _ _ (by omega)
        · exact digit_eq _ _ (by omega)
      · have := (G t ht).2.2; simp only [decide_eq_true_eq] at this; dsimp only; rw [this, show c + d - (c + d - 1 - t) = t + 1 by omega]
      · have C : (decide (i - c < n) ^^ decide (i - c < M)) = true := by rw [decide_eq_false (by omega), decide_eq_true (by omega)]; rfl
        have x0 := x0 (i - c) (by omega) C; have x1 := x1 (i - c) (by omega) C; have x2 := x2 (i - c) (by omega) C
        rw [show c + (i - c) = i by omega] at x0 x1 x2; simp (disch := omega) only [t0, t1, t2] at x0 x1 x2
        have D : ∀ a : Dg, tb (dx a (nf.e w)) (3 * i) = false ∧ tb (dx a (nf.e w)) (3 * i + 1) = false ∧ tb (dx a (nf.e w)) (3 * i + 2) = false → digit a i = digit (nf.e w) i := fun a h => by
          rw [dig_dx a (nf.e w) i (by omega), h.1, h.2.1, h.2.2, digit_eq _ _ (by omega)]; simp [dg]
        have := G' i (by omega) (by omega); rw [if_neg (by omega), if_neg (by omega)] at this
        exact ⟨fun z => absurd (C.symm.trans (nc (i - c) (by omega) (c2.trans (decide_eq_true z)))) (by decide), D _ x0, D _ x1, D _ x2, this.1.symm.trans (this.2 b)⟩⟩
variable (P : Cell.Par)
omit X
def chain (dom : String) (tag : Nat) (m : List K) : Dg := chainTo P dom tag m ((m.length + 7) / 8)
def keys (key : Nat → Dg) (n : Nat) : List K := (List.range n).flatMap fun i => (key i).l
def HU (rt rt' kd : Dg) (n c : Nat) : Dg := chain P "U" 3 ([n64 (n + 2 ^ 32 * c)] ++ rt.l ++ rt'.l ++ kd.l)
def Hsn (a b : Dg) : Dg := Cell.H P "sn" (a.l ++ b.l)
def Hagg (m : List K) : Dg := chain P "agg" 2 m
structure UW where
  (run key : Nat → Dg)
  wit : Nat → KeyedTrie.Wit
def U (c d n : Nat) (out : Dg) (u : UW) : Prop :=
  out = HU P (u.run 0) (u.run n) (chain P "kd" 4 (keys u.key n)) n c ∧ ∀ i < n, InsW c d (u.run i) (u.key i) (u.run (i + 1)) (u.wit i)
include X
def chainG (dom : String) (tag : Nat) (m : List Kv) : G (D Kv) fun r w => r.e w = chain P dom tag (ev w m) := do
  let ⟨r, h⟩ ← Cell.chainToG P dom tag m ((m.length + 7) / 8); pure ⟨r, by sp; rw [h, chain, ev_len]⟩
structure PR where
  t : Kv
  m : D3
  (s r0 r1 r2 : D Kv)
  (x0 x1 : Wv → KeyedTrie.Wit)
instance : Inhabited KeyedTrie.Wit := ⟨⟨0, default, default⟩⟩
instance : Inhabited PR := ⟨⟨default, default, default, default, default, default, default, default⟩⟩
instance : Inhabited UW := ⟨⟨default, default, default⟩⟩
def PR.Ok (c d : Nat) (r : PR) (w : Wv) : Prop := r.s.e w = h (r.t.e w) (r.m.1.e w) ((r.m.2.1.e w).l ++ (r.m.2.2.e w).l) ∧
  InsW c d (r.r0.e w) (r.m.2.1.e w) (r.r1.e w) (r.x0 w) ∧ InsW c d (r.r1.e w) (r.m.2.2.e w) (r.r2.e w) (r.x1 w)
def pairG (c d : Nat) : G PR fun r w => c + d ≤ 85 → 0 < d → r.Ok c d w := do
  let t ← nw; let m ← nd3; let ⟨s, hs⟩ ← h3G t m.1 m.2.1 m.2.2; let r0 ← nd; let ⟨a, ha⟩ ← uG c d r0 m.2.1; let ⟨b, hb⟩ ← uG c d a.1 m.2.2
  pure ⟨⟨t, m, s, r0, a.1, b.1, a.2, b.2⟩, by sp; exact fun x y => ⟨hs, ha x y, hb x y⟩⟩
/-- link q of the chain over the keys m is the hash call of pair q -/
def givenG (c d per : Nat) (v : Nat → PR) (m : List Kv) : (n : Nat) → G (D Kv) fun r w => n ≤ per → (∀ q < per, (v q).Ok c d w) → r.e w = chainTo P "kd" 4 (ev w m) n
  | 0 => pure ⟨cd (kd P "kd"), by sp; intro _ _; simp [Cell.chainTo]⟩
  | q+1 => do
    let ⟨s, hs⟩ ← givenG c d per v m q; let x := v q; let l := m.drop (8 * q)
    let ⟨a⟩ ← eqk x.t (ck (chainTweak 4 m.length q)); let ⟨e⟩ ← eqd x.m.1 s; let ⟨f⟩ ← eqd x.m.2.1 (lD l); let ⟨g⟩ ← eqd x.m.2.2 (lD (l.drop 4))
    pure ⟨x.s, by sp; intro n p; rw [(p q (by omega)).1, a, e, f, g, hs (by omega) p, e_lD, e_lD, ev_drop w l, ev_drop, e_ck, Cell.chainTo, ev_len, h, h, ← cmp8]⟩
omit X in theorem keys_len (key n) : (keys key n).length = 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [keys, List.range_succ, List.flatMap_append, List.length_append] at *; rw [ih]; simp [D.l]; omega
def itemG (c d per : Nat) (v : Nat → PR) : G (D Kv × (Wv → UW)) fun r w => 0 < per → (∀ q < per, (v q).Ok c d w) → U P c d (2 * per) (r.1.e w) (r.2 w) := do
  let key := fun i => if i % 2 = 1 then (v (i / 2)).m.2.2 else (v (i / 2)).m.2.1
  let ⟨s, hs⟩ ← givenG P c d per v ((List.range (2 * per)).flatMap fun i => (key i).l) per
  let ⟨l2⟩ ← allC _ (fun q => eqd (v q).r2 (v (q + 1)).r0) (per - 1)
  let ⟨o, ho⟩ ← chainG P "U" 3 ([ck (n64 (2 * per + 2 ^ 32 * c))] ++ (v 0).r0.l ++ (v (per - 1)).r2.l ++ s.l)
  pure ⟨(o, fun w => ⟨fun i => if i % 2 = 1 then (v (i / 2)).r1.e w else if i = 0 then (v 0).r0.e w else (v (i / 2 - 1)).r2.e w,
      fun i => if i % 2 = 1 then (v (i / 2)).m.2.2.e w else (v (i / 2)).m.2.1.e w, fun i => if i % 2 = 1 then (v (i / 2)).x1 w else (v (i / 2)).x0 w⟩), by
    sp; intro hp ok; have hs := hs le_rfl ok; simp only [key, ev_flat, ev_app, ev_l, ev_cons, ev_nil, e_ck, e_cd, apply_ite (fun x : D Kv => x.e w)] at hs ho
    refine ⟨?_, fun i hi => ?_⟩ <;> dsimp only
    · rw [ho, hs, if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega), show 2 * per / 2 - 1 = per - 1 by omega, HU]
      conv_rhs => arg 4; arg 2; rw [chain, keys_len, show (4 * (2 * per) + 7) / 8 = per by omega]
      rfl
    · have o := ok (i / 2) (by omega); by_cases e : i % 2 = 1
      · rw [if_pos e, if_pos e, if_pos e, if_neg (by omega), if_neg (by omega), show (i + 1) / 2 - 1 = i / 2 by omega]; exact o.2.2
      · rw [if_neg e, if_neg e, if_neg e, if_pos (show (i + 1) % 2 = 1 by omega), show (i + 1) / 2 = i / 2 by omega]; split
        · next z => subst z; exact o.2.1
        · rw [l2 _ (by omega), show i / 2 - 1 + 1 = i / 2 by omega]; exact o.2.1⟩
/-- np pairs, ni items; jump (first block of a pair) and ix (pair of item and position) are untrusted -/
def itemsG (c d per np ni : Nat) (jump : Nat → Nat → Nat) (ix : Nat → Nat → Nat) (outs : Nat → Nat) : G (Nat → Wv → UW) fun r w =>
    ∀ it < ni, U P c d (2 * per) ((vd (outs it)).e w) (r it w) :=
  if hp : c + d ≤ 85 ∧ 0 < d ∧ 0 < per ∧ 0 < np then do
    let ⟨g, hg⟩ ← each _ (fun s => do modify fun t => { t with nh := jump s t.nh }; pairG c d) np
    modify fun t => { t with nh := jump np t.nh }
    let ⟨o, ho⟩ ← each (α := Wv → UW) (fun it u w => U P c d (2 * per) ((vd (outs it)).e w) (u w)) (fun it => do
      let ⟨r, h⟩ ← itemG P c d per fun q => g (ix it q % np); let ⟨e⟩ ← eqd r.1 (vd (outs it))
      pure ⟨r.2, fun w hw => by
        have e : r.1.e w = _ := e w hw
        show U P c d (2 * per) _ _; rw [← e]; exact h w hw hp.2.2.1 fun q _ => hg w hw _ (Nat.mod_lt _ hp.2.2.2) hp.1 hp.2.1⟩) ni
    pure ⟨o, ho⟩
  else throw "shape"
omit X in
/-- an H_sn tree of height at most n over the given leaves -/
def Tr (ni : Nat) (lf : Nat → Dg) : Nat → Dg → Prop
  | 0, x => ∃ it < ni, x = lf it
  | n+1, x => ∃ a b, Tr ni lf n a ∧ Tr ni lf n b ∧ (x = a ∨ x = Hsn P a b)
omit X in
/-- the public words of an update node: H_agg([id, 1], reg, root, (0, m0)), id, level 1; m0 is the dumped constant -/
def Head (ni lg id nz : Nat) (m0 : List K) (lf : Nat → Dg) (y : Nat → K) (reg root : Dg) : Prop := Tr P ni lf lg root ∧
  (⟨y 1, y 2, y 3, y 4⟩ : Dg) = Hagg P ([n64 id, 1] ++ reg.l ++ root.l ++ (List.replicate nz 0 ++ m0)) ∧ y 5 = n64 id ∧ y 6 = 1 ∧ y 7 = 0
def headG (ni lg id nz : Nat) (m0 : List K) (outs : Nat → Nat) : G (D Kv × D Kv) fun r w => 0 < ni → Head P ni lg id nz m0 (fun it => (vd (outs it)).e w) (fun j => w (X.o + j)) (r.1.e w) (r.2.e w) := do
  let ⟨s, hs⟩ ← fold (fun n (s : Nat → D Kv) w => n ≤ lg → ∀ i < 2 ^ (lg - n), Tr P ni (fun it => (vd (outs it)).e w) n ((s i).e w)) (fun i => vd (outs (min i (ni - 1)))) (fun n s => do
    let ⟨t, ht⟩ ← each (fun i (x : D Kv) w => x.e w = (s (2 * i)).e w ∨ x.e w = Hsn P ((s (2 * i)).e w) ((s (2 * i + 1)).e w)) (fun i => do
      let b ← bit; let ⟨j, hj⟩ ← Cell.HG P "sn" ((s (2 * i)).l ++ (s (2 * i + 1)).l); let ⟨x, hx⟩ ← seld b (s (2 * i)) j
      pure ⟨x, by sp; rw [hx, hj]; split; exacts [.inr rfl, .inl rfl]⟩) (2 ^ (lg - (n + 1)))
    pure ⟨t, fun w hw ih hn i hi => by
      have e : 2 ^ (lg - n) = 2 * 2 ^ (lg - (n + 1)) := by rw [show lg - n = lg - (n + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      exact ⟨_, _, ih (by omega) _ (by omega), ih (by omega) _ (by omega), ht w hw i hi⟩⟩) lg
  let k ← nd; let ⟨d, hd⟩ ← chainG P "agg" 2 ([ck (n64 id), ck 1] ++ k.l ++ (s 0).l ++ (List.replicate nz 0 ++ m0).map ck)
  let ⟨u1⟩ ← eqd (vd (X.o + 1)) d; let ⟨u5⟩ ← eqk (vr (X.o + 5)) (ck (n64 id)); let ⟨u6⟩ ← eqk (vr (X.o + 6)) (ck 1); let ⟨u7⟩ ← eqk (vr (X.o + 7)) (ck 0)
  pure ⟨(k, s 0), by
    sp; intro hn
    have e : ∀ l : List K, ev w (l.map ck) = l := fun l => by induction l <;> simp_all
    simp only [ev_app, ev_l, ev_cons, ev_nil, e_ck, e_cd, e, e_vr] at hd u5 u6 u7; rw [hd] at u1; simp only [vd, D.e, e_vr] at u1
    exact ⟨hs (fun _ i _ => ⟨_, by omega, rfl⟩) (by omega) 0 (by simp), u1, u5, u6, u7⟩⟩
def nodeU (c d per np ni : Nat) (jump ix : Nat → Nat → Nat) (outs : Nat → Nat) (lg id nz : Nat) (m0 : List K) : G ((Nat → Wv → UW) × D Kv × D Kv) fun r w =>
    (∀ it < ni, U P c d (2 * per) ((vd (outs it)).e w) (r.1 it w)) ∧ (0 < ni → Head P ni lg id nz m0 (fun it => (vd (outs it)).e w) (fun j => w (X.o + j)) (r.2.1.e w) (r.2.2.e w)) := do
  let ⟨a, ha⟩ ← itemsG P c d per np ni jump ix outs; let ⟨b, hb⟩ ← headG P ni lg id nz m0 outs; pure ⟨(a, b), fun w hw => ⟨ha w hw, hb w hw⟩⟩
omit X
def checkN (o zb cap : Nat) (R : Array RowChecker.Row) (cols : Array Nat) (find : RowChecker.Row → Nat) (c d per np ni : Nat) (jump ix : Nat → Nat → Nat) (outs : Nat → Nat) (lg id nz : Nat) (m0 : List K) :
    Except String (((Nat → Wv → UW) × D Kv × D Kv) × Leaf.St) :=
  ((@nodeU ⟨o, zb, cap, R, cols, find, fun _ => True, false⟩ P c d per np ni jump ix outs lg id nz m0).run ⟨0, zb + 1, zb, .replicate R.size false⟩).map fun r => (r.1.1, r.2)
/-- The whole update node: its public words name an H_sn tree whose leaves are H_U values of facts U with extracted witnesses. -/
theorem unode_sound {o zb cap g cols find c d per np ni jump ix outs lg id nz m0 ex s} (h : checkN P o zb cap (tableK g) cols find c d per np ni jump ix outs lg id nz m0 = .ok (ex, s)) (hn : 0 < ni)
    (w : Wv) (hw : ValidW o zb cap g w) : (∀ it < ni, U P c d (2 * per) ((vd (outs it)).e w) (ex.1 it w)) ∧ Head P ni lg id nz m0 (fun it => (vd (outs it)).e w) (fun j => w (o + j)) (ex.2.1.e w) (ex.2.2.e w) := by
  unfold checkN at h; generalize StateT.run _ _ = r at h; cases r with
  | error => cases h
  | ok r => cases h; have := r.1.2 w ⟨hw.1, hw.bk, tableK_holds hw.2.2, fun _ _ _ => trivial⟩; exact ⟨this.1, this.2 hn⟩
end ClearedLeafRows.SharedGadgets.Keyed
#print axioms ClearedLeafRows.SharedGadgets.Keyed.unode_sound
