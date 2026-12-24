import LinkProofs.AddersShifts
import LinkProofs.FramesHeaders
/-! Headers as objects. -/
namespace PrimeDesign.CircuitLink
variable {X : Ctx} {y : Tab} {E : Env} {C : Ev → Prop}
theorem succ_nat {a n : K} (h : n = a + 1) (ha : a.toNat < 2 ^ 63) : n.toNat = a.toNat + 1 := by
  rw [h, BitVec.toNat_add]; show (_ + 1) % _ = _; omega
theorem weq {a b : Dv} (h : a.val y = b.val y) : a.w y = b.w y := congrArg swap h
theorem Der.n2 {base} (w : Wit (histFile cf)) {l r o : O} (h1 : Der E C base l) (h2 : Der E C base r) (h3 : Ok E C (PrimeDesign.step cf w (some l) (some r)) o) : Der E C base o :=
  .step w _ _ (fun _ h => by cases h; exact h1) (fun _ h => by cases h; exact h2) h3
theorem Der.n1 {base} (w : Wit (histFile cf)) {l o : O} (h1 : Der E C base l) (h2 : Ok E C (PrimeDesign.step cf w (some l) none) o) : Der E C base o :=
  .step w _ _ (fun _ h => by cases h; exact h1) (fun _ h => by cases h) h2
theorem Der.n0 {base} (w : Wit (histFile cf)) {o : O} (h1 : Ok E C (PrimeDesign.step cf w none none) o) : Der E C base o := .step w _ _ (fun _ h => by cases h) (fun _ h => by cases h) h1
section obj
variable {x : HF}
abbrev nt (y : Tab) (a : Form) : Nat := (ev y a).toNat
theorem o8 (h : ev y x.t = 8) : (x.val y).obj = .seg (x.a.w y) (nt y x.i) (nt y x.j) (x.b.w y) (x.c.w y) := by simp only [HF.val, Hd.obj, h]; rfl
theorem o9 (h : ev y x.t = 9) : (x.val y).obj = .secret (x.a.w y) (x.c.w y) (nt y x.j) (x.d.w y) := by simp only [HF.val, Hd.obj, h]; rfl
theorem o10 (h : ev y x.t = 10) : (x.val y).obj = .clearHd (x.c.w y) (x.a.w y) (nt y x.i) (nt y x.j) (x.b.w y) := by
  simp only [HF.val, Hd.obj, h]; rfl
theorem o11 (h : ev y x.t = 11) : (x.val y).obj = .liveHd (x.c.w y) (nt y x.i) (x.b.w y) := by simp only [HF.val, Hd.obj, h]; rfl
theorem o12 (h : ev y x.t = 12) : (x.val y).obj = .sph (x.c.w y) (x.a.w y) (x.e.w y) (x.b.w y) (x.d.w y) (nt y x.i) := by simp only [HF.val, Hd.obj, h]; rfl
theorem o13 (h : ev y x.t = 13) : (x.val y).obj = .ouh (x.a.w y) (x.b.w y) (nt y x.i) := by simp only [HF.val, Hd.obj, h]; rfl
theorem o14 (h : ev y x.t = 14) : (x.val y).obj = .act (x.b.w y) (.ofNat 72 (nt y x.i + 2 ^ 64 * nt y x.j)) (x.c.w y) := by simp only [HF.val, Hd.obj, h]; rfl
theorem o15 (h : ev y x.t = 15) : (x.val y).obj = .stamp (x.b.w y) (x.c.w y) := by simp only [HF.val, Hd.obj, h]; rfl
theorem o16 (h : ev y x.t = 16) : (x.val y).obj = .auths (x.d.w y) (x.e.w y) (x.c.w y) := by simp only [HF.val, Hd.obj, h]; rfl
theorem o17 (h : ev y x.t = 17) : (x.val y).obj = .range (x.c.w y) := by simp only [HF.val, Hd.obj, h]; rfl
theorem o18 (h : ev y x.t = 18) : (x.val y).obj = .bun (x.b.w y) (x.d.w y) (x.c.w y) := by simp only [HF.val, Hd.obj, h]; rfl
theorem has_of (k : X.Ok y) {base} {t : K} {o : HF} (ht : ev y x.t = t) (f : (x.val y).Fit) (d : Der E C base (x.val y).obj) (h1 : t ≠ 6 ∧ t ≠ 7 ∧ t ≠ 17 := by decide) :
    Sp (out X o x) fun _ => Has E C base (o.val y) := (out_ok k).mono fun _ e => by rw [e]; exact ⟨f, deep0 ht h1, d⟩
end obj
theorem h2_ok (w : Wd X y E C) {t a b} (ht : plain t 2 = true := by rfl) : Sp (hh X t [some a, some b]) fun r => Hs E C t [a.w y, b.w y] (r.2.w y) :=
  (hw_ok w ht).mono fun r ⟨⟨_, e, _, e', e''⟩, h⟩ => by cases e''; rw [e, e'] at h; exact h
theorem fr2 {t : Tag} (ht : plain t 2 = true := by rfl) (a b : W) : frame (t, [a, b]) = some [swap a, swap b] := fr_words ht
end PrimeDesign.CircuitLink
