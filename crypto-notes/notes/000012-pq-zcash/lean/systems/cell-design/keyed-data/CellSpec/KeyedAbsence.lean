import CellSpec.AbsenceNode
/-! Absence paths and the cleared leaf in the keyed-data mode, and their checker. A level of the trie is three ternary parts under one top. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace KeyedTrie
open TowerField RowChecker Leaf Cell ClearedLeafRows
def leaf (c : Lf) : Dg := h (treeTweak 6 0) c.1 (c.2.1.l ++ c.2.2.l)
/-- parts 0 to 2, and 3 for the top -/
def tweak (part level : Nat) : K := treeTweak (8 + part) level
def put (t : K) (p : Nat) (x : Dg) (s : Dg × Dg) : Dg := if p = 0 then h t x (s.1.l ++ s.2.l) else if p = 1 then h t s.1 (x.l ++ s.2.l) else h t s.1 (s.2.l ++ x.l)
/-- the siblings in the part and those in the top -/
abbrev Sibs := (Dg × Dg) × Dg × Dg
def up (i d : Nat) (s : Sibs) (x : Dg) : Dg := put (tweak 3 i) (d / 3) (put (tweak (d / 3) i) (d % 3) x s.1) s.2
def reroot (c n : Nat) (k : Dg) (p : Nat → Sibs) (s : Dg) : Nat → Dg
  | 0 => s
  | j+1 => up (c + n - 1 - j) (digit k (c + n - 1 - j)) (p (c + n - 1 - j)) (reroot c n k p s j)
structure Wit where
  n : Nat
  leaf : Lf
  p : Nat → Sibs
def Absent (c dmax : Nat) (rt nf : Dg) (u : Wit) : Prop := u.n ≤ dmax ∧ reroot c u.n nf u.p (leaf u.leaf) u.n = rt ∧ u.leaf.1 ≠ nf ∧ u.leaf.2.1 ≠ nf ∧ u.leaf.2.2 ≠ nf
def Cleared (P : Cell.Par) (c : Nat) (d out nf0 rt0 nf1 rt1 : Dg) (u0 u1 : Wit) : Prop :=
  out = d ∨ out = Cell.H P "cl" (d.l ++ nf0.l ++ rt0.l ++ nf1.l ++ rt1.l) ∧ (rt0 ≠ Z → Absent c 17 rt0 nf0 u0) ∧ (rt1 ≠ Z → Absent c 17 rt1 nf1 u1)
variable [X : Ctx]
def slot (p : Nat) : K := n64 ([3, 12, 48].getD p 0)
def others (x : D3) (p : Nat) (w : Wv) : Dg × Dg := if p = 0 then (x.2.1.e w, x.2.2.e w) else if p = 1 then (x.1.e w, x.2.2.e w) else (x.1.e w, x.2.1.e w)
def child (x : D3) (p : Nat) (w : Wv) : Dg := if p = 0 then x.1.e w else if p = 1 then x.2.1.e w else x.2.2.e w
/-- a ternary node: its value and its three children -/
def putG (t e : Kv) (cur : D Kv) : G (D Kv × D3) fun r w => ∀ p < 3, e.e w = slot p → r.1.e w = put (t.e w) p (cur.e w) (others r.2 p w) ∧ child r.2 p w = cur.e w := do
  let x ← nd3; let ⟨r, h⟩ ← selG t e x.1 x.2.1 x.2.2 cur
  pure ⟨(r, x), by
    sp; intro p hp he; interval_cases p
    · have := h 3 (by simp) he; rw [this.1, this.2.1 rfl]; exact ⟨rfl, rfl⟩
    · have := h 12 (by simp) he; rw [this.1, this.2.2.1 rfl]; exact ⟨rfl, rfl⟩
    · have := h 48 (by simp) he; rw [this.1, this.2.2.2.1 rfl]; exact ⟨rfl, rfl⟩⟩
structure Route where (e f t : Kv)
omit X in theorem route_ok : ∀ i < 85, ∀ a b c : Bool, let d := 4 * a.toNat + 2 * b.toNat + c.toNat; let p := b && a; let f := ((c && (b ^^ p)) ^^ a) ^^ p
    tweak 0 i ^^^ kmul (bitK f) 0x4000000000000 ^^^ kmul (bitK p) 0x8000000000000 = tweak (d / 3) i := by decide +kernel
omit X in theorem slots_ok : ∀ a b c : Bool, let d := 4 * a.toNat + 2 * b.toNat + c.toNat; let p := b && a; let f := ((c && (b ^^ p)) ^^ a) ^^ p
    (if c then 15 ^^^ kmul (bitK b) 60 ^^^ kmul (bitK a) 51 ^^^ kmul (bitK p) 15 else 0) ^^^ (3 ^^^ kmul (bitK b) 51 ^^^ kmul (bitK a) 15 ^^^ kmul (bitK p) 60) = slot (d % 3) ∧
    3 ^^^ kmul (bitK f) 15 ^^^ kmul (bitK p) 51 = slot (d / 3) ∧ d / 3 < 3 := by decide +kernel
/-- the selectors of both calls and the tweak of the part, from the bits of a digit -/
def routeG (i : Nat) (a b c : Bit) : G Route fun r w => let d := 4 * (a.b w).toNat + 2 * (b.b w).toNat + (c.b w).toNat
    r.e.e w = slot (d % 3) ∧ r.f.e w = slot (d / 3) ∧ d / 3 < 3 ∧ (i < 85 → r.t.e w = tweak (d / 3) i) := do
  let ⟨p, hp⟩ ← andB b a; let ⟨q, hq⟩ ← andB c (b.xor p); let f := (q.xor a).xor p
  let ⟨e, he⟩ ← gate c (ck 15 ^^^ b.v.sc 60 ^^^ a.v.sc 51 ^^^ p.v.sc 15)
  pure ⟨⟨e ^^^ (ck 3 ^^^ b.v.sc 51 ^^^ a.v.sc 15 ^^^ p.v.sc 60), ck 3 ^^^ f.v.sc 15 ^^^ p.v.sc 51, ck (tweak 0 i) ^^^ f.v.sc 0x4000000000000 ^^^ p.v.sc 0x8000000000000⟩, by
    sp; have s := slots_ok (a.b w) (b.b w) (c.b w)
    simp only [e_xor, e_sc, e_ck, he, a.h w hw, b.h w hw, p.h w hw, f.h w hw, f, xor_b, hq, hp]
    exact ⟨s.1, s.2.1, s.2.2, fun hi => route_ok i hi _ _ _⟩⟩
def upG (i : Nat) (a b c : Bit) (x : D Kv) : G (D Kv × (Wv → Sibs)) fun r w => i < 85 → r.1.e w = up i (4 * (a.b w).toNat + 2 * (b.b w).toNat + (c.b w).toNat) (r.2 w) (x.e w) := do
  let ⟨r, hr⟩ ← routeG i a b c; let ⟨y, hy⟩ ← putG r.t r.e x; let ⟨z, hz⟩ ← putG (ck (tweak 3 i)) r.f y.1
  pure ⟨(z.1, fun w => let d := 4 * (a.b w).toNat + 2 * (b.b w).toNat + (c.b w).toNat; (others y.2 (d % 3) w, others z.2 (d / 3) w)), by
    sp; intro hi; rw [(hz _ hr.2.2.1 hr.2.1).1, (hy _ (Nat.mod_lt _ (by omega)) hr.1).1, e_ck, hr.2.2.2 hi]; rfl⟩
def leafG (x : D3) : G (D Kv) fun r w => r.e w = leaf (e3 x w) := do
  let ⟨r, h⟩ ← hG (ck (treeTweak 6 0)) x.1 (x.2.1.l ++ x.2.2.l); pure ⟨r, by sp; rw [h, e_ck, ev_app, ev_l, ev_l]; rfl⟩
def absentG (c d : Nat) (nf : D Kv) : G (D Kv × (Wv → Wit)) fun r w => c + d ≤ 85 → Absent c d (r.1.e w) (nf.e w) (r.2 w) := do
  let ⟨b, hb⟩ ← topG nf (3 * (c + d)); let k ← nd3; let ⟨lf, hlf⟩ ← leafG k
  let ⟨n0⟩ ← neG k.1 nf; let ⟨n1⟩ ← neG k.2.1 nf; let ⟨n2⟩ ← neG k.2.2 nf; let on ← bitv d; let ⟨mo⟩ ← monoG on d
  let ⟨g, hg⟩ ← trace (α := D Kv × (Wv → Sibs)) (fun t x y w => t < d → c + d ≤ 85 → let i := c + d - 1 - t
      y.1.e w = if (on (i - c)).b w then up i (digit (nf.e w) i) (y.2 w) (x.1.e w) else x.1.e w) (lf, fun _ => default) (fun t x => do
    let i := c + d - 1 - t
    let ⟨a, ha⟩ ← upG i (b (3 * i)) (b (3 * i + 1)) (b (3 * i + 2)) x.1; let ⟨y, hy⟩ ← seld (on (i - c)) x.1 a.1
    pure ⟨(y, a.2), fun w hw ht hc => by
      have hb := hb w hw; dsimp only at *
      rw [hy w hw, ha w hw (by omega), digit_eq _ _ (by omega), hb _ (by omega) (by omega), hb _ (by omega) (by omega), hb _ (by omega) (by omega)]⟩) d
  pure ⟨((g d).1, fun w => ⟨cnt (fun l => (on l).b w) d, e3 k w, fun i => (g (c + d - i)).2 w⟩), by
    sp; intro hc; obtain ⟨le, sp⟩ := cnt_spec (fun l => (on l).b w) d mo
    generalize cnt (fun l => (on l).b w) d = n at *
    refine ⟨le, ?_, n0, n1, n2⟩
    have low : ∀ t ≤ d - n, (g t).1.e w = leaf (e3 k w) := by
      intro t; induction t with
      | zero => intro _; rw [hg.1, hlf]
      | succ t ih => intro ht; rw [hg.2 t (by omega) (by omega) hc, sp _ (by omega), if_neg (by simp; omega), ih (by omega)]
    have high : ∀ j ≤ n, reroot c n (nf.e w) (fun i => (g (c + d - i)).2 w) (leaf (e3 k w)) j = (g (d - n + j)).1.e w := by
      intro j; induction j with
      | zero => intro _; exact (low _ le_rfl).symm
      | succ j ih =>
        intro hj; rw [reroot, ih (by omega), ← Nat.add_assoc, hg.2 _ (by omega) (by omega) hc, sp _ (by omega), if_pos (by simp; omega),
          show c + d - 1 - (d - n + j) = c + n - 1 - j by omega, show c + d - (c + n - 1 - j) = d - n + j + 1 by omega]
    rw [high n le_rfl, show d - n + n = d by omega]⟩
structure Out where
  (nf0 rt0 nf1 rt1 : Dg) (u0 u1 : Wit)
def clearedG (P : Cell.Par) (c : Nat) : G (D Kv × D Kv × (Wv → Out)) fun r w => let u := r.2.2 w
    c ≤ 68 → Cleared P c (r.1.e w) (r.2.1.e w) u.nf0 u.rt0 u.nf1 u.rt1 u.u0 u.u1 := do
  let d ← nd; let n0 ← nd; let r0 ← nd; let n1 ← nd; let r1 ← nd
  let ⟨s, hs⟩ ← Cell.HG P "cl" (d.l ++ n0.l ++ r0.l ++ n1.l ++ r1.l); let g ← bitv 3
  let ⟨x0, a0⟩ ← absentG c 17 n0; let ⟨b0⟩ ← eqIfD (g 1) x0.1 r0; let ⟨c0⟩ ← eqIfD (g 1).not r0 (cd Z)
  let ⟨x1, a1⟩ ← absentG c 17 n1; let ⟨b1⟩ ← eqIfD (g 2) x1.1 r1; let ⟨c1⟩ ← eqIfD (g 2).not r1 (cd Z)
  let ⟨o, ho⟩ ← seld (g 0) d s
  pure ⟨(d, o, fun w => ⟨n0.e w, r0.e w, n1.e w, r1.e w, x0.2 w, x1.2 w⟩), by
    sp; intro hc; rw [ho]; split
    · simp only [ev_app, ev_l, not_b, e_cd, Bool.not_eq_true'] at hs c0 c1
      exact .inr ⟨hs, fun z => b0 (by by_contra q; exact z (c0 (by simpa using q))) ▸ a0 (by omega), fun z => b1 (by by_contra q; exact z (c1 (by simpa using q))) ▸ a1 (by omega)⟩
    · exact .inl rfl⟩
omit X
def check (P : Cell.Par) (o zb cap : Nat) (R : Array RowChecker.Row) (cols : Array Nat) (find : RowChecker.Row → Nat) (c nh : Nat) : Except String ((D Kv × D Kv × (Wv → Out)) × Leaf.St) :=
  ((@clearedG ⟨o, zb, cap, R, cols, find, fun _ => True, false⟩ P c).run ⟨0, nh, zb, .replicate R.size false⟩).map fun r => (r.1.1, r.2)
/-- In a merge whose rows pass the checker, the child's digest d and the leaf out obey Cleared. -/
theorem clearing_sound {P o zb cap g cols find c nh d out ex s} (h : check P o zb cap (tableK g) cols find c nh = .ok ((d, out, ex), s)) (hc : c ≤ 68) (w : Wv)
    (hw : ValidW o zb cap g w) : Cleared P c (d.e w) (out.e w) (ex w).nf0 (ex w).rt0 (ex w).nf1 (ex w).rt1 (ex w).u0 (ex w).u1 := by
  unfold check at h; generalize StateT.run _ _ = r at h; cases r with
  | error => cases h
  | ok r =>
    have := r.1.2 w ⟨hw.1, hw.bk, tableK_holds hw.2.2, fun _ _ _ => trivial⟩ hc
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h; rw [h.1] at this; exact this
end KeyedTrie
#print axioms KeyedTrie.clearing_sound
