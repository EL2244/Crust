import NextBlock.Proofs.LeafInterface
/-! The strings of a group are made. -/
open Finset Polynomial ClaimLayer
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 8000
set_option exponentiation.threshold 20000
namespace ByteValidator.SealProver
open ApprovalWords Tables
attribute [local irreducible] tab Xt lag ByteValidator.sum dot dotAt symsGo fit Tables.colW Tables.cx nvP Phi vv mz lay first tau zv le zero H Tables.aw Tables.cn kws
theorem shown_fill (T) (x : Stmt) (s a w) : Mk.shown T (x.fill s a).cut w = Mk.shown T x w := by unfold Mk.shown Mk.msg SealProver.msg Mk.Ph SealProver.Phi Tables.aw; rfl
theorem made' {T : Tables} (k : T.Ok) {y : Gr} (o : y.Ok T) {st as co ac} {a : ℕ → Ans} (g : ∀ j < 7, good T j (a j)) (h : T.coins 0 ((List.range 7).map a) = some co)
    (N : T.NPW = 113) (nx : y.x.nx.length = 32) {no} (ln : ∀ j, no j < 2 ^ 32) {sb : ℕ → ℕ → Str} (ls : ∀ i h, (sb i h).length = 64) :
    let i : Item := ⟨(y.x.fill st as).cut, co, ac⟩; let b := y.gs T co sb no; (∀ j < 7, sl st (60 * j) 60 = (H (b.sh i.st j 3)).take 60) → GM T i b := by
  intro i b d
  obtain ⟨⟨lc, t, nr⟩, ok, pl⟩ := coins_ok (i := i) g h
  obtain ⟨ky, ⟨r, cl, ms, ft⟩, lt, tie⟩ := o
  replace nx : i.st.nx.length = 32 := nx
  have em : ∀ j, b.m (j + 1) = (Mk.shown T i.st r).2 co (j + 1) := fun j => by rw [shown_fill]; exact ms _ j
  generalize ep : y.po = po at lt tie
  obtain ⟨t1, e1⟩ := frame_app 30 (2 ^ 32) (y.key ++ (i.st.nx ++ (le 1696 po ++ H b.rt)))
  obtain ⟨t2, e2⟩ := frame_app 31 (5 * 2 ^ 40) (le 112 (po / 2 ^ 13568) ++ (List.range 64).flatMap (tn 29 (H ∘ b.cs) 10))
  replace e1 : b.c i.st 0 = _ := (by rw [← ep]; rfl : _ = _).trans e1
  replace e2 : b.rt = _ := (by rw [← ep]; rfl : _ = _).trans e2
  have len : 1760 ≤ (b.c i.st 0).length := by rw [e1]; simp only [List.length_append, nx, le_len, ky]; omega
  have P : poOf (b.c i.st 0) b.rt = po := by
    have x : ∀ n, 256 ^ n = 2 ^ (8 * n) := fun n => by rw [pow_mul]; rfl
    rw [poOf, sl, sl, e1, ← List.append_assoc, List.append_assoc, List.drop_left' (by simp [nx, ky]), List.append_assoc, List.take_left' (le_len _ _), e2, List.drop_zero, List.append_assoc,
      List.take_left' (le_len _ _), ← x 1696, ← le_add, val_le, x, Nat.mod_eq_of_lt lt.1]
  have w := fun o n u v => P ▸ po_word b.rt len (o := o) (n := n) u v
  have md := Mk.madeM k N (i := i) ⟨by rw [List.length_take, lc, nco]; omega, t, nr⟩ ⟨ok, pl⟩ (ft k _) len (P.trans ep.symm) nx (m := b.ms i.st) fun j _ => em _ ▸ frame_app ..
  refine ⟨⟨ok, lc, pl⟩, ⟨⟨by simp [b, Gr.gs, ky], ls, ln⟩, fun p => ?_, fun j l => em _ ▸ Mk.shown_len _ l, fun p => ?_, ?_, d⟩, md.1, fun q l => ?_⟩
  · obtain ⟨s, u, e⟩ := cl p
    have := Mk.shown_col (x := y.x) (ft k []).1 p
    rw [show b.col p = _ from e, List.length_append, u, this.1]
    exact ⟨rfl, fun j l v => by rw [← sl_drop, List.drop_left' u]; exact this.2 j l v⟩
  · refine val_inj (by rw [sl_len (s := b.po) (le_of_le_of_eq (by omega) (le_len 1696 _).symm), zero_len]) ?_
    show val (sl (le (128 + (128 + 1440)) y.po) _ _) = _
    rw [ep, le_add, le_add, sl, List.drop_left' (le_len _ _), List.take_left' (le_len _ _), val_le, val_zero]
    exact lt.2 p
  · exact ⟨fun j l => (congrArg _ (w (64 * j) (512 * j) (by omega) (by omega))).mpr (tie.n0 j l), fun p j l => (congrArg _ ((congrArg (sl _ · 64) (by omega)).trans
      (w (128 + 64 * j) (1024 + 512 * j) (by omega) (by omega)))).mpr (tie.n1 p j l), (congrArg _ (w 256 2048 (by omega) rfl)).mpr tie.a, (congrArg _ (w 320 2560 (by omega) rfl)).mpr tie.a'⟩
  · obtain ⟨s, u, e⟩ := cl (i.pl T)[q]!
    obtain ⟨v, f⟩ := frame_app 28 0 (y.col (i.pl T)[q]!)
    rw [show b.cs _ = _ from f, e, ← shown_fill T y.x st as]
    exact md.2 q l s v u
end ByteValidator.SealProver
