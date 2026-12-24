import CellSpec.SignatureGadget
import CellSpec.AbsenceFact
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace ClearedLeafRows
open TowerField RowChecker Leaf Cell
def cnt (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | d+1 => if f d then d + 1 else cnt f d
theorem cnt_spec (f : Nat → Bool) (d) (h : ∀ l, l + 1 < d → f (l + 1) → f l) : cnt f d ≤ d ∧ ∀ l < d, f l = decide (l < cnt f d) := by
  induction d with
  | zero => simp [cnt]
  | succ d ih =>
    have ih := ih fun l a => h l (by omega); rw [cnt]; split
    · next c =>
      refine ⟨by omega, fun l hl => ?_⟩; rw [decide_eq_true hl]
      have : ∀ k, k ≤ d → f (d - k) := by
        intro k; induction k with
        | zero => exact fun _ => c
        | succ k i => intro a; exact h _ (by omega) (by rw [show d - (k + 1) + 1 = d - k by omega]; exact i (by omega))
      have := this (d - l) (by omega); rwa [show d - (d - l) = l by omega] at this
    · next c =>
      refine ⟨by omega, fun l hl => ?_⟩; by_cases e : l = d
      · subst e; rw [decide_eq_false (by omega)]; simpa using c
      · exact ih.2 l (by omega)
def tb (k : Dg) (t : Nat) : Bool := k.nat.testBit (255 - t)
theorem tb_eq (k : Dg) (j) (hj : j < 4) (i) (hi : i < 64) : tb k (64 * j + i) = (k.rev.l.getD j 0).getLsbD (63 - i) := by
  unfold tb D.nat; rw [BitVec.testBit_toNat]; simp only [BitVec.getLsbD_append]
  interval_cases j <;> simp only [D.rev, D.l, List.getD_cons_zero, List.getD_cons_succ] <;> (repeat' split) <;> first | omega | (refine congrArg (BitVec.getLsbD _) ?_; omega)
theorem digit_eq (k : Dg) (i) (hi : i < 85) : digit k i = 4 * (tb k (3 * i)).toNat + 2 * (tb k (3 * i + 1)).toNat + (tb k (3 * i + 2)).toNat := by
  unfold digit tb; rw [if_pos hi, show 255 - 3 * i = 253 - 3 * i + 2 by omega, show 255 - (3 * i + 1) = 253 - 3 * i + 1 by omega, show 255 - (3 * i + 2) = 253 - 3 * i + 0 by omega]
  simp only [← Nat.testBit_shiftRight, Nat.toNat_testBit]; omega
theorem bits3 : ∀ a b c : Bool, let d := 4 * a.toNat + 2 * b.toNat + c.toNat; d.testBit 2 = a ∧ d.testBit 1 = b ∧ d.testBit 0 = c := by decide
variable [X : Ctx]
abbrev F3 := Kv × Kv × Kv
def F3.e (x : F3) (w : Wv) : T := ⟨x.1.e w, x.2.1.e w, x.2.2.e w⟩
def toF (x : F3) : Lc := toL x.1 ++ scale ⟨0, 1, 0⟩ (toL x.2.1) ++ scale ⟨0, 0, 1⟩ (toL x.2.2)
theorem lcv_toF {w} (h : V w) (x) : lcv w (toF x) = x.e w := by simp [toF, lcv_append, lcv_scale, lcv_toL h, fadd, fmul, kT, F3.e]
def dotF (w : Wv) : List (F3 × F3) → T
  | [] => T.zero
  | p :: l => fadd (fmul (p.1.e w) (p.2.e w)) (dotF w l)
/-- a row whose left factors are not all in K -/
def reqF (ps : List (F3 × F3)) (c : F3) : C fun w => dotF w ps = c.e w := do
  let r := normR ⟨ps.map fun p => (toF p.1, toF p.2), toF c⟩
  let j := X.find r
  if h : X.R[j]? = some r then
    modify fun s => { s with used := s.used.setIfInBounds j true }
    pure ⟨fun w hw => by
      have := (holds_norm w _).1 (hw.2.2.1 r (Array.mem_of_getElem? h))
      unfold RowChecker.Row.Holds at this; rw [lcv_toF hw] at this; show dotF w ps = c.e w; rw [← this]; clear this h
      induction ps with
      | nil => rfl
      | cons p l ih => simp only [List.map_cons, dotv, dotF, lcv_toF hw, ← ih]⟩
  else let s ← get; throw s!"F row missing at word {s.i} hash {s.nh}"
def k3 (a : Kv) : F3 := (a, ck 0, ck 0)
def IsB (a : Kv) (w : Wv) : Prop := kmul (a.e w) (a.e w) = a.e w
def bit3 (a b c : Kv) : C fun w => IsB a w ∧ IsB b w ∧ IsB c w := do
  let ⟨h⟩ ← reqF [((a, b, c), (a, b, c))] (a, c, b ^^^ c)
  pure ⟨by
    sp; simp only [dotF, fadd_zero, fmul, F3.e, T.mk.injEq, e_xor, IsB] at *; obtain ⟨x, y, z⟩ := h
    rw [kmul_comm (c.e w) (b.e w)] at x y; rw [kmul_comm (b.e w) (a.e w)] at y; rw [kmul_comm (c.e w) (a.e w)] at z
    simp only [BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at x y; refine ⟨x, ?_, y⟩
    rw [y, BitVec.xor_comm (kmul (a.e w) _), BitVec.xor_assoc (kmul (b.e w) _)] at z; simpa using z⟩
/-- n fresh bits, three to a row -/
def bitv (n : Nat) : M (Nat → Bit) := do
  let g0 ← many nw n; let g := fun i => if i < n then g0 i else ck 0
  let ⟨h⟩ ← allC _ (fun q => bit3 (g (3 * q)) (g (3 * q + 1)) (g (3 * q + 2))) ((n + 2) / 3)
  pure fun i => if hi : i < n then ⟨g i, fun w => (g i).e w == 1, fun w hw => by
    have := h w hw (i / 3) (by omega)
    have : IsB (g i) w := by
      have e : i = 3 * (i / 3) ∨ i = 3 * (i / 3) + 1 ∨ i = 3 * (i / 3) + 2 := by omega
      rcases e with e | e | e <;> rw [e] <;> simp only [this]
    rcases (kmul_idem _).1 this with e | e <;> rw [e] <;> rfl⟩ else bz
def topG (k : D Kv) (n : Nat) : G (Nat → Bit) fun b w => ∀ t < n, t < 256 → (b t).b w = tb (k.e w) t := do
  let ⟨g, h⟩ ← each (α := Nat → Bit) (fun j b w => ∀ i < 64, (b i).b w = ((k.rev.l.getD j (ck 0)).e w).getLsbD (63 - i)) (fun j => do
    let b ← bitv 64; let ⟨h⟩ ← eqk (pw (fun t => b (63 - t)) 0 0 1 64) (k.rev.l.getD j (ck 0))
    pure ⟨b, by sp; intro i hi; rw [← h, pw_bit hw, decide_eq_true (by omega), show 63 - (0 + (63 - i - 0)) = i by omega]; rfl⟩) ((n + 63) / 64)
  pure ⟨fun t => g (t / 64) (t % 64), by
    sp; intro t a b; rw [h _ (by omega) _ (by omega)]; conv_rhs => rw [show t = 64 * (t / 64) + t % 64 by omega, tb_eq _ _ (by omega) _ (by omega)]
    have : t / 64 < 4 := by omega
    generalize t / 64 = j at *; interval_cases j <;> rfl⟩
def xd (a b : D Kv) : D Kv := ⟨a.a ^^^ b.a, a.b ^^^ b.b, a.c ^^^ b.c, a.d ^^^ b.d⟩
def nzG (d : D Kv) (r : Kv) : C fun w => d.e w = Z → r.e w = 0 := do
  let i ← nd; let ⟨h⟩ ← reqF [((d.a, d.b, d.c), (i.a, i.b, i.c)), (k3 d.d, k3 i.d)] (k3 r)
  pure ⟨by sp; intro z; simp only [D.e, Z, D.mk.injEq] at z; have := congrArg T.c0 h; simpa [dotF, F3.e, k3, z, fadd, fmul, T.zero] using this.symm⟩
def neG (a b : D Kv) : C fun w => a.e w ≠ b.e w := do
  let ⟨h⟩ ← nzG (xd a b) (ck 1); pure ⟨by sp; intro e; simp only [D.e, D.mk.injEq] at e; have := h (by simp [xd, D.e, Z, e]); simp at this⟩
def monoG (b : Nat → Bit) (d : Nat) : C fun w => ∀ l, l + 1 < d → (b (l + 1)).b w → (b l).b w := do
  let ⟨h⟩ ← allC _ (fun l => imp (b (l + 1)) (b l)) (d - 1); pure ⟨by sp; exact fun l a => h l (by omega)⟩
variable (P : Cell.Par)
def e3 (x : D3) (w : Wv) : Dg × Dg × Dg := (x.1.e w, x.2.1.e w, x.2.2.e w)
def nd3 : M D3 := do let k ← nd; let p ← nd; let q ← nd; pure (k, p, q)
/-- one binary node: left, right, digest -/
def nodeG (b : Bit) (cur : D Kv) : G D3 fun r w => r.2.2.e w = hN P (r.1.e w) (r.2.1.e w) ∧ cur.e w = if b.b w then r.2.1.e w else r.1.e w := do
  let p ← nd; let q ← nd; let ⟨r, h⟩ ← selG (ck 0) (ck 12 ^^^ b.v.sc 60) (cd (kd P "qt")) p q cur
  pure ⟨(p, q, r), by
    sp; simp only [e_xor, e_sc, e_ck, e_cd, b.h w hw] at h; revert h; cases b.b w <;> intro h
    · have := h 12 (by simp) (by decide +kernel); exact ⟨this.1.trans (H64 ..), this.2.2.1 rfl⟩
    · have := h 48 (by simp) (by decide +kernel); exact ⟨this.1.trans (H64 ..), this.2.2.2.1 rfl⟩⟩
def stepG (b : Bit) (cur : D Kv) : G (D Kv × (Wv → Dg)) fun r w => r.1.e w = step P (b.b w) (cur.e w) (r.2 w) := do
  let ⟨r, h⟩ ← nodeG P b cur
  pure ⟨(r.2.2, fun w => if b.b w then r.1.e w else r.2.1.e w), by sp; rw [h.1, h.2]; cases b.b w <;> rfl⟩
def leafG (x : D3) : G (D Kv) fun r w => r.e w = hL P (e3 x w) := do let ⟨r, h⟩ ← Cell.HG P "qt" (x.1.l ++ x.2.1.l ++ x.2.2.l); pure ⟨r, by sp; simpa only [hL, e3, ev_app, ev_l] using h⟩
def xG (c d : Nat) (nf : D Kv) : G (D Kv × (Wv → XW)) fun r w => c + d ≤ 85 → ClearedLeafRows.X P c d (r.1.e w) (nf.e w) (r.2 w) := do
  let ⟨b, hb⟩ ← topG nf (3 * (c + d)); let k ← nd3; let ⟨lf, hlf⟩ ← leafG P k
  let ⟨n0⟩ ← neG k.1 nf; let ⟨n1⟩ ← neG k.2.1 nf; let ⟨n2⟩ ← neG k.2.2 nf; let on ← bitv d; let ⟨mo⟩ ← monoG on d
  let ⟨g, hg⟩ ← trace (α := D Kv × (Wv → Lvl)) (fun t x y w => t < d → c + d ≤ 85 → let i := c + d - 1 - t
      y.1.e w = if (on (i - c)).b w then up P (digit (nf.e w) i) (y.2 w) (x.1.e w) else x.1.e w) (lf, fun _ => (Z, Z, Z)) (fun t x => do
    let i := c + d - 1 - t
    let ⟨a0, h0⟩ ← stepG P (b (3 * i + 2)) x.1; let ⟨a1, h1⟩ ← stepG P (b (3 * i + 1)) a0.1; let ⟨a2, h2⟩ ← stepG P (b (3 * i)) a1.1; let ⟨y, hy⟩ ← seld (on (i - c)) x.1 a2.1
    pure ⟨(y, fun w => (a0.2 w, a1.2 w, a2.2 w)), by
      sp; intro ht hc
      have e := bits3 (tb (nf.e w) (3 * i)) (tb (nf.e w) (3 * i + 1)) (tb (nf.e w) (3 * i + 2)); dsimp only at e; rw [← digit_eq _ _ (by omega)] at e
      rw [hy, h2, h1, h0, hb _ (by omega) (by omega), hb _ (by omega) (by omega), hb _ (by omega) (by omega), up, e.1, e.2.1, e.2.2]⟩) d
  pure ⟨((g d).1, fun w => ⟨cnt (fun l => (on l).b w) d, e3 k w, fun i => (g (c + d - i)).2 w⟩), by
    sp; intro hc; have cs := cnt_spec (fun l => (on l).b w) d mo; generalize cnt _ d = n at *
    have v : ∀ t ≤ d, (g t).1.e w = reroot P c n (nf.e w) (fun i => (g (c + d - i)).2 w) (hL P (e3 k w)) (t - (d - n)) := by
      intro t ht; induction t with
      | zero => rw [hg.1, Nat.zero_sub, reroot, hlf]
      | succ t ih =>
        have := cs.1
        rw [hg.2 t ht ht hc, cs.2 _ (by omega), ih (by omega)]; by_cases e : d - n ≤ t
        · rw [if_pos (by simp; omega), show t + 1 - (d - n) = t - (d - n) + 1 by omega, reroot, show c + n - 1 - (t - (d - n)) = c + d - 1 - t by omega, show c + d - (c + d - 1 - t) = t + 1 by omega]
        · rw [if_neg (by simp; omega), show t + 1 - (d - n) = t - (d - n) by omega]
    refine ⟨cs.1, ?_, n0, n1, n2⟩
    have := cs.1; unfold PathOk; rw [v d (by omega), show d - (d - n) = n by omega]⟩
structure FW where
  (d out nf0 rt0 nf1 rt1 : Dg)
  (u0 u1 : XW)
/-- starts at the four fresh words of the child's digest d; returns d, the map leaf and the extractor -/
def clearingG (c : Nat) : G (D Kv × D Kv × (Wv → FW)) fun r w => let u := r.2.2 w
    c ≤ 68 → u.d = r.1.e w ∧ u.out = r.2.1.e w ∧ ClearingLeaf P c u.d u.out u.nf0 u.rt0 u.nf1 u.rt1 u.u0 u.u1 := do
  let d ← nd; let n0 ← nd; let r0 ← nd; let n1 ← nd; let r1 ← nd; let m := [ck (n64 c)] ++ d.l ++ n0.l ++ r0.l ++ n1.l ++ r1.l
  let ⟨s3, h3⟩ ← Cell.HG P "st" m
  let g ← bitv 3
  let ⟨x0, a0⟩ ← xG P c 17 n0; let ⟨b0⟩ ← eqIfD (g 1) x0.1 r0; let ⟨c0⟩ ← eqIfD (g 1).not r0 (cd Z)
  let ⟨x1, a1⟩ ← xG P c 17 n1; let ⟨b1⟩ ← eqIfD (g 2) x1.1 r1; let ⟨c1⟩ ← eqIfD (g 2).not r1 (cd Z)
  let ⟨o, ho⟩ ← seld (g 0) d s3
  pure ⟨(d, o, fun w => ⟨d.e w, o.e w, n0.e w, r0.e w, n1.e w, r1.e w, x0.2 w, x1.2 w⟩), by
    sp; intro hc; refine ⟨rfl, rfl, ?_⟩; unfold ClearingLeaf; simp only [m, ev_cons, ev_nil, ev_drop, ev_app, ev_l, e_ck, e_cd, not_b] at *; rw [ho]; split
    · refine .inr ⟨h3, fun z => ?_, fun z => ?_⟩
      · rw [← b0 (by by_contra a; exact z (c0 (by simpa using a)))]; exact a0 (by omega)
      · rw [← b1 (by by_contra a; exact z (c1 (by simpa using a)))]; exact a1 (by omega)
    · exact .inl rfl⟩
end ClearedLeafRows
