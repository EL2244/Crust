import Validator.ValidatorProofs.LeafWords
/-! The weights of the equations in closed form. -/
open Finset Polynomial ClaimLayer
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
theorem sum_blk (a : ℕ) (f : ℕ → F) : ∀ b, ∑ i ∈ range (a * b), f i = ∑ j ∈ range b, ∑ u ∈ range a, f (a * j + u)
  | 0 => rfl
  | b + 1 => by rw [Nat.mul_succ, sum_range_add, sum_blk a f b, sum_range_succ]
theorem lsum_sum {α : Type} (l : List α) (f : α → F) : lsum l f = (l.map f).sum := by rw [lsum, List.sum_eq_foldl, List.foldl_map]
/-- A list of coefficients, as a form. -/
def evL (l : List (ℕ × F)) (x : ℕ → F) : F := (l.map fun t => t.2 * x t.1).sum
theorem scat_dot {n} {l : List (ℕ × F)} (h : ∀ t ∈ l, t.1 < n) (x : ℕ → F) : ∑ i ∈ range n, (scat n l)[i]! * x i = evL l x := by
  have : ∀ a : V, a.size = n → ∑ i ∈ range n, (l.foldl (fun a z => a.modify z.1 (· + z.2)) a)[i]! * x i = ∑ i ∈ range n, a[i]! * x i + evL l x := by
    induction l with
    | nil => simp [evL]
    | cons t l ih =>
      intro a e
      rw [List.foldl_cons, ih (fun u m => h u (.tail _ m)) _ (by simpa), evL, evL, List.map_cons, List.sum_cons, ← add_assoc,
        sum_congr rfl (g := fun i => a[i]! * x i + if t.1 = i then t.2 * x i else 0) fun i m => by
          have : i < a.size := e ▸ mem_range.mp m
          subst e
          split <;> simp [*, Array.getElem_modify, add_mul], sum_add_distrib, sum_ite_eq, if_pos (mem_range.mpr (h t (.head _)))]
  rw [scat, this _ (by simp), sum_eq_zero fun i m => by simp [mem_range.mp m], zero_add]
theorem evL_app (a b x) : evL (a ++ b) x = evL a x + evL b x := by simp [evL]
theorem evL_map {α : Type} (l : List α) (f : α → ℕ) (g : α → F) (x) : evL (l.map fun z => (f z, g z)) x = (l.map fun z => g z * x (f z)).sum := by simp [evL, Function.comp_def]
theorem evL_flat {α : Type} (l : List α) (f x) : evL (l.flatMap f) x = (l.map fun z => evL (f z) x).sum := by
  induction l <;> simp_all [evL]
theorem sum_rng (n) (f : ℕ → F) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := rfl
theorem evL_over (n f x) : evL («over» n f) x = ∑ i ∈ range n, evL (f i) x := evL_flat _ _ _
theorem evL_scale (c l x) : evL (scale c l) x = c * evL l x := by simp [evL, scale, Function.comp_def, mul_assoc, List.sum_map_mul_left]
theorem mem_over {α : Type} {n} {f : ℕ → List α} {p : α → Prop} (h : ∀ i < n, ∀ t ∈ f i, p t) : ∀ t ∈ «over» n f, p t :=
  List.forall_mem_flatMap.mpr fun i m => h i (List.mem_range.mp m)
theorem terms_eq (W : V) (p : Piece) (x) : evL (p.terms W) x = ∑ b ∈ range W.size, W[b]! * ((p.src b).map x).sum := by
  have s : ∀ g : ℕ → List ℕ, ∑ b ∈ range W.size, W[b]! * ((if p.d ≤ b ∧ b < p.d + p.n then g (b - p.d) else []).map x).sum =
      ∑ j ∈ range p.n, W[p.d + j]! * ((g j).map x).sum := fun g => by
    rw [sum_subset (range_mono (Nat.le_add_left W.size (p.d + p.n))) fun b _ m => by rw [get_ge (by simpa using m), zero_mul], sum_range_add,
      sum_range_add, sum_eq_zero fun b m => by rw [if_neg (by have := mem_range.mp m; omega)]; simp,
      sum_eq_zero (s := range W.size) fun b m => by rw [if_neg (by omega)]; simp, zero_add, add_zero]
    exact sum_congr rfl fun j m => by rw [if_pos (by have := mem_range.mp m; omega), Nat.add_sub_cancel_left]
  unfold Piece.terms Piece.src
  split_ifs with a b b c c d d <;> try omega
  · rw [s fun j => [p.s + j], evL_map, sum_rng]; simp
  · rw [s fun _ => [p.s]]; simp [evL, sum_eq, sum_mul]
  · rw [s fun j => (List.range j).map (p.s + ·), evL_map, sum_rng]
    simp only [sum_eq, sum_mul, List.map_map, sum_rng, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j m => ?_
    rw [← sum_subset (range_mono (mem_range.mp m).le) fun i _ k => by rw [if_neg (mt mem_range.mpr k), zero_mul]]
    exact sum_congr rfl fun i k => by rw [if_pos (mem_range.mp k)]; rfl
  · simp only [evL, bitsum, sum_eq, sum_mul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact sum_congr rfl fun b _ => by split <;> simp
theorem terms_flat (W : V) (l : List Piece) (x) : evL (l.flatMap (Piece.terms W)) x = ∑ b ∈ range W.size, W[b]! * ((srcs l b).map x).sum := by
  induction l with
  | nil => simp [evL, srcs]
  | cons p l ih => rw [List.flatMap_cons, evL_app, ih, terms_eq]; simp [srcs, mul_add, sum_add_distrib]
theorem terms_lt (W : V) {l : List Piece} (h : ∀ p ∈ l, p.s + p.n ≤ 1664 ∧ 0 < p.n) (c) : ∀ t ∈ scale c (l.flatMap (Piece.terms W)), t.1 < 1664 :=
  List.forall_mem_map.mpr (List.forall_mem_flatMap.mpr fun p m => by
    have := h p m
    unfold Piece.terms; split_ifs <;> simp <;> omega)
theorem bitsum_xor (W a b) : bitsum W (a ^^^ b) = bitsum W a + bitsum W b := span_xor W _ a b
theorem byteSum_eq (G : ℕ → F) : ∀ (s : Str) k r, k + s.length ≤ 64 → byteSum (tab 64 fun k => spans (fun b => G (8 * k + b)) 8) k s r =
    r + ∑ b ∈ range (8 * (64 - k)), if (val s).testBit b then G (8 * k + b) else 0
  | [], _, _, _ => by simp [byteSum, val]
  | b :: s, k, r, h => by
    rw [List.length_cons] at h
    rw [byteSum, byteSum_eq G s _ _ (by omega), tab_get _ (by omega), spans_get _ b.2, add_assoc, show 8 * (64 - k) = 8 + 8 * (64 - (k + 1)) by omega,
      sum_range_add, val, add_comm b.1]
    congr 2 <;> refine sum_congr rfl fun i m => ?_ <;> rw [Nat.testBit_two_pow_mul_add (i := 8) _ b.2]
    · rw [if_pos (mem_range.mp m)]
    · rw [if_neg (by omega : ¬ 8 + i < 8), Nat.add_sub_cancel_left, mul_add, add_assoc]
theorem img_eq (w) : img w = phi (.ofNat w) := by
  rw [img, phi, linMap, linN, sum_eq]; exact sum_congr rfl fun b m => by simp [F.bit_ofNat, mem_range.mp m, ze]
theorem img_word (s : Str) (i) : img (val s >>> (128 * i)) = ckw s i := by
  rw [img_eq, ckw, word_eq, val_drop, Nat.shiftRight_eq_div_pow, show 256 = 2 ^ 8 from rfl, ← pow_mul, ← mul_assoc, show 8 * 16 = 128 from rfl]
namespace Tables
attribute [local irreducible] tab
structure Is (T : Tables) (n : Cn) (u : Wt) : Prop where
  c : u.c = n.c
  La : u.La = lag n.r0 64
  Lb : u.Lb = lag n.r1 32
  Lc : u.Lc = lag n.r2 (4 * T.be + 1)
  lam : u.lam = tab T.ne fun e => n.c[128 + e % 64]! * n.c[480 + e / 64]!
  G8 : u.G8 = tab 512 fun b => n.c[64 + b / 16 % 4]! * ZE[8 * (b % 16) + b / 64]!
  A0 : u.A0 = tab 8 fun k => sum T.be fun h => n.c[192 + h]! * (T.cls (n.c[·]!))[8 * h + k]!
  A1 : u.A1 = tab 32 fun k => sum T.be fun h => n.c[192 + h]! * u.Lc[4 * h + k % 4]! * (T.cls ((tab 64 fun a => n.c[a]! * u.La[a]!)[·]!))[8 * h + k / 4]!
theorem wts_is (T : Tables) (n) : T.Is n (T.wts T.pre n) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
def el (T : Tables) (n : Cn) (j : Fin T.nv) : F := n.c[j.1]!
variable {T : Tables} (k : T.Ok) {n : Cn} {u : Wt} (Z : T.Is n u) (x : Stmt) (po : ℕ)
theorem cls_get (f) {h c} (a : h < T.be) (b : c < 8) : (T.cls f)[8 * h + c]! = ∑ a ∈ range 64, if T.c h a = c then f a else 0 := by
  rw [cls, tab_get _ (by omega), sum_eq, show (8 * h + c) / 8 = h by omega, show (8 * h + c) % 8 = c by omega]
include Z
theorem G8_sum (g : ℕ → F) : ∑ b ∈ range u.G8.size, u.G8[b]! * g b =
    ∑ v ∈ range 4, n.c[64 + v]! * ∑ j ∈ range 16, ∑ t ∈ range 8, ze (8 * j + t) * g (64 * t + 16 * v + j) := by
  rw [Z.G8, tab_size, show 512 = 16 * 4 * 8 from rfl, sum_blk]
  simp only [sum_blk, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v a => sum_comm.trans (sum_congr rfl fun j b => sum_congr rfl fun t c => ?_)
  rw [mem_range] at a b c
  rw [tab_get _ (by omega), mul_assoc, ze, add_assoc]
  congr 4 <;> omega
theorem G8_gd (w) : bitsum u.G8 w = ∑ v ∈ range 4, n.c[64 + v]! * gd v w := by
  simpa only [bitsum, sum_eq, mul_ite, mul_one, mul_zero, gd] using G8_sum Z fun b => if w.testBit b then 1 else 0
theorem L3_eq {h a i s} (l : h < T.be ∧ a < 64 ∧ i < 32 ∧ s < 4) : (grid x po k).L3 (a, i, 4 * h + s) (n.r0, n.r1, n.r2) = u.L3 h a i s := by
  rw [Wt.L3, Z.La, Z.Lb, Z.Lc, lag_get' _ l.2.1, lag_get' _ l.2.2.1, lag_get' _ (by omega)]; rfl
theorem sumI (f : ℕ → ℕ → ℕ → ℕ → F) (g : ℕ → F) (G : T.I → F) (hf : ∀ h a t p v, G (.inl (h, a, t, p, v)) = f h a (16 * t + p) v)
    (hg : ∀ e, G (.inr e) = g e) : ∑ ι, monv ((grid x po k).lam ι) (T.el n) * G ι = ∑ h ∈ range T.be, ∑ a ∈ range 64, ∑ r ∈ range 512,
      n.c[a]! * n.c[192 + h]! * u.dk (512 * T.c h a + r) * ∑ v ∈ range 4, n.c[64 + v]! * f h a r v + ∑ e ∈ range T.ne, u.lam[e]! * g e := by
  have m : ∀ i ≤ 480 + T.ne / 64, (Fin.ofNat (480 + T.ne / 64 + 1) i).1 = i := fun i l => Nat.mod_eq_of_lt (by omega)
  have b := k.n.2.1
  have mv : ∀ ι, monv ((grid x po k).lam ι) (T.el n) = ((T.vars ι).map fun i => n.c[(Fin.ofNat (480 + T.ne / 64 + 1) i).1]!).prod :=
    fun ι => monv_mono (480 + T.ne / 64) (T.vars ι) (T.el n)
  have s5 : ∀ f : ℕ → F, ∑ r ∈ range 512, f r = _ := (sum_blk 16 · 32)
  simp only [mv, Fintype.sum_sum_type, Fintype.sum_prod_type, hf, hg, s5, mul_sum]
  simp only [sum_range]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun h _ => sum_congr rfl fun a _ => sum_congr rfl fun t _ => sum_congr rfl fun p _ => sum_congr rfl fun v _ => ?_
    have := k.cl h a
    rw [Wt.dk, show (512 * T.c h a + (16 * t + p)) / 16 = 32 * T.c h a + t by omega,
      show (512 * T.c h a + (16 * t + p)) % 16 = p by omega]
    simp only [vars, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    rw [m _ (by omega), m _ (by omega), m _ (by omega), m _ (by omega), m _ (by omega), add_assoc, Z.c]; ring
  · refine sum_congr rfl fun e _ => ?_
    rw [Z.lam, tab_get _ e.2]
    simp only [vars, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    rw [m _ (by omega), m _ (by omega), mul_one]
include k
omit Z in
theorem byCls (f : ℕ → ℕ → ℕ → F) : ∑ h ∈ range T.be, ∑ a ∈ range 64, ∑ r ∈ range 512, f h a (512 * T.c h a + r) =
    ∑ q ∈ range 4096, ∑ h ∈ range T.be, ∑ a ∈ range 64, if T.c h a = q / 512 then f h a q else 0 := by
  rw [sum_comm (s := range 4096)]
  refine sum_congr rfl fun h _ => Eq.trans (sum_congr rfl fun a _ => ?_) sum_comm
  rw [show 4096 = 512 * 8 from rfl, sum_blk, sum_eq_single_of_mem _ (mem_range.mpr (k.cl h a)) fun c _ e => sum_eq_zero fun r m =>
    if_neg (by have := mem_range.mp m; omega)]
  exact sum_congr rfl fun r m => (if_pos (by have := mem_range.mp m; omega)).symm
theorem locSum {α : Type} (tm : ℕ → List α) (i s : α → ℕ) (φ : α → F) (hs : ∀ q, ∀ z ∈ tm q, s z < 4) :
    ∑ h ∈ range T.be, ∑ a ∈ range 64, ∑ r ∈ range 512, n.c[a]! * n.c[192 + h]! * u.dk (512 * T.c h a + r) *
      ((tm (512 * T.c h a + r)).map fun z => u.L3 h a (i z) (s z) * φ z).sum = ∑ q ∈ range 4096, ((tm q).map fun z => u.lw q (i z) (s z) * φ z).sum := by
  rw [byCls k fun h a q => n.c[a]! * n.c[192 + h]! * u.dk q * ((tm q).map fun z => u.L3 h a (i z) (s z) * φ z).sum]
  refine sum_congr rfl fun q m => ?_
  rw [mem_range] at m
  rw [List.map_congr_left (g := fun z => ∑ h ∈ range T.be, ∑ a ∈ range 64, (if T.c h a = q / 512 then n.c[a]! * n.c[192 + h]! * u.dk q else 0) *
    (u.L3 h a (i z) (s z) * φ z)) fun z e => ?_]
  · simp only [← Grid.sum_list, List.sum_map_mul_left]
    simp only [ite_mul, zero_mul]
  · have := hs q z e
    rw [Wt.lw, Z.A1, tab_get _ (by omega), sum_eq, sum_mul, sum_mul, sum_mul, show (4 * (q / 512) + s z) % 4 = s z by omega,
      show (4 * (q / 512) + s z) / 4 = q / 512 by omega]
    refine sum_congr rfl fun h a => ?_
    rw [cls_get _ (mem_range.mp a) (by omega), mul_sum, sum_mul, sum_mul, sum_mul]
    refine sum_congr rfl fun a b => ?_
    rw [tab_get _ (mem_range.mp b), Wt.L3]
    split
    · ring
    · simp
omit Z in
theorem loc_ok (q : ℕ) : (∀ z ∈ T.loc[q]!.T, z.i < 32 ∧ z.s < 4 ∧ z.y < 28 ∧ z.sh < 128) ∧ ∀ z ∈ T.loc[q]!.L, z.i < 32 ∧ z.s < 4 ∧ z.pat < T.lp.size := by
  simpa [lc] using And.intro (k.tt 0 0 q) (k.tl 0 0 q)
/-- The right side of the second check. -/
theorem sum_y (N : T.NPW = 113) : ∑ ι, monv ((grid x po k).lam ι) (T.el n) * T.y x po ι =
    T.y0 x u + ∑ j ∈ range 113, (T.la u)[j]! * img (po >>> (128 * j)) := by
  rw [sumI k Z x po (fun h a r v => gd v T.loc[512 * T.c h a + r]!.C) (fun e => (T.E[e]!.pub.map fun i => img (val x.pubs >>> (128 * i))).sum +
      ((T.E[e]!.port.map fun i => img (po >>> (128 * i))).sum + img T.E[e]!.k)) _ (fun _ _ _ _ _ => by rw [← add_assoc]; rfl) fun _ => rfl,
    la, scat_dot (mem_over fun e _ => List.forall_mem_map.mpr (N ▸ (k.te e).2.2)), evL_over, y0, sum_eq, sum_eq, add_assoc, ← sum_add_distrib,
    byCls k fun h a q => n.c[a]! * n.c[192 + h]! * u.dk q * ∑ v ∈ range 4, n.c[64 + v]! * gd v T.loc[q]!.C]
  refine congrArg₂ (· + ·) (sum_congr rfl fun q m => ?_) (sum_congr rfl fun q m => ?_)
  · rw [mem_range] at m
    rw [← G8_gd Z, ite_eq_right_iff.mpr fun e => by simp [e, bitsum, sum_eq], Z.A0, tab_get _ (by omega), sum_eq, sum_mul, sum_mul]
    refine sum_congr rfl fun h a => ?_
    rw [cls_get _ (mem_range.mp a) (by omega), mul_sum, sum_mul, sum_mul]
    exact sum_congr rfl fun a _ => by split <;> ring
  · dsimp only
    rw [evL_map, List.sum_map_mul_left, lsum_sum, app_PHI, ← img_eq, List.map_congr_left fun i e => (img_word _ i).trans (kws_get _ ((k.te q).2.1 i e)).symm]
    ring
theorem tops_eq (w : ℕ → F) : evL (T.tops T.pre x u) w = ∑ h ∈ range T.be, ∑ a ∈ range 64, ∑ r ∈ range 512,
    n.c[a]! * n.c[192 + h]! * u.dk (512 * T.c h a + r) * ((T.P[64 * h + a]!.filter fun z => z.to = r / 16 ∧ z.pl = r % 16).map fun z =>
      u.L3 h a z.i z.s * ∑ i ∈ range T.TN, bitsum u.G8 (T.tw x z.f i) * w (64 + i)).sum := by
  have b : ∀ s : Str, s.length ≤ 64 → byteSum (tab 64 fun k => spans (fun b => u.G8[8 * k + b]!) 8) 0 s (bitsum u.G8 T.e0) =
      bitsum u.G8 (T.e0 ^^^ val s) := fun s l => by
    rw [byteSum_eq (u.G8[·]!) s 0 _ (by omega), bitsum_xor, bitsum, bitsum, sum_eq, sum_eq, show u.G8.size = 512 by rw [Z.G8, tab_size]]; simp
  rw [tops, evL_over, sum_congr rfl (g := fun f => (T.uf u)[f]! * ∑ i ∈ range T.TN, bitsum u.G8 (T.tw x f i) * w (64 + i)) fun f _ => ?_,
    uf, scat_dot (mem_over fun e _ => List.forall_mem_map.mpr fun z m => (k.tp e z m).2.2.2.2), evL_over, sum_blk]
  · refine sum_congr rfl fun h _ => sum_congr rfl fun a m => ?_
    rw [mem_range] at m
    rw [evL_map, show (64 * h + a) % 64 = a by omega, show (64 * h + a) / 64 = h by omega]
    have := k.tp (64 * h + a)
    generalize T.P[64 * h + a]! = l at *
    induction l with
    | nil => simp
    | cons z l ih =>
      simp only [List.filter_cons, apply_ite (List.map _), apply_ite List.sum, List.map_cons, List.sum_cons, ih fun y m => this y (.tail _ m)]
      have := this z (.head _)
      refine (congrArg (· + _) (sum_ite_eq_of_mem (range 512) (16 * z.to + z.pl) (fun _ => _) (mem_range.mpr (by omega))).symm).trans
        (sum_add_distrib.symm.trans (sum_congr rfl fun r _ => ?_))
      by_cases e : 16 * z.to + z.pl = r
      · rw [if_pos e, if_pos (by simp; omega), ← e, ← add_assoc, c, Z.c]; ring
      · rw [if_neg e, if_neg (by simp; omega), zero_add]
  · rw [evL_map, sum_rng, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show T.pre.pad = padN 19 from rfl, b (padN 19) (H_len _).le, b (topAt _ _) (List.length_take_le _ _), tw, ← mul_assoc]
    split_ifs <;> first | rfl | simp [bitsum, sum_eq]
/-- The right side of the fourth check, less Ψ. -/
theorem sum_tm (w cz : ℕ → F) : ∑ ι, monv ((grid x po k).lam ι) (T.el n) * ((T.tm x ι).map fun t => (grid x po k).L3 t.1 (n.r0, n.r1, n.r2) * t.2 w cz).sum =
    ∑ i ∈ range 1664, (T.AL T.pre x u)[i]! * w i + ∑ y ∈ range 28, (T.WE u)[y]! * ∑ v ∈ range 4, n.c[64 + v]! * Sym kp ze w cz y v := by
  rw [sumI k Z x po (fun h a r v => (T.loc[512 * T.c h a + r]!.T.map fun z => u.L3 h a z.i z.s * (ze z.sh * Sym kp ze w cz z.y v)).sum +
      ((T.loc[512 * T.c h a + r]!.L.map fun z => u.L3 h a z.i z.s * patL T.lp[z.pat]! v w).sum +
      ((T.P[64 * h + a]!.filter fun z => z.to = r / 16 ∧ z.pl = r % 16).map fun z =>
        u.L3 h a z.i z.s * ∑ i ∈ range T.TN, gd v (T.tw x z.f i) * w (64 + i)).sum))
    (fun e => ((T.E[e]!.E.filter fun z => !z.byp || x.p = 1).map fun z => u.L3 z.h z.a z.i z.s * patX T.xp[z.pat]! w).sum) _ (fun h a t p v => ?_) fun e => ?_]
  · have o := loc_ok k
    have xt : ∀ i < T.xp.size, T.pre.xt[i]! = T.xp[i]!.flatMap (Piece.terms ZE) := fun i l => get_map _ l
    have v4 : ∀ {α : Type} (l : List α) (a : α → F) (b : α → ℕ → F), ∑ v ∈ range 4, n.c[64 + v]! * (l.map fun z => a z * b z v).sum =
        (l.map fun z => a z * ∑ v ∈ range 4, n.c[64 + v]! * b z v).sum := fun l a b => by
      simp only [← List.sum_map_mul_left, Grid.sum_list, mul_sum, mul_left_comm]
    rw [AL, scat_dot (by exact List.forall_mem_append.mpr ⟨mem_over fun i _ => terms_lt _ (k.lp i) _, List.forall_mem_append.mpr ⟨mem_over fun f _ =>
        List.forall_mem_map.mpr fun i m => by have := k.n.2.2.1; have := List.mem_range.mp m; omega,
        mem_over fun i l => xt i l ▸ terms_lt _ (k.xp i) _⟩⟩), evL_app, evL_app, tops_eq k Z, evL_over, evL_over,
      sum_congr rfl fun i _ => evL_scale _ _ _, sum_congr rfl (s₁ := range T.xp.size) fun i m => by rw [evL_scale, xt i (mem_range.mp m)],
      wl, scat_dot (mem_over fun q _ => List.forall_mem_map.mpr fun z m => ((o q).2 z m).2.2),
      wx, scat_dot (mem_over fun q _ => List.forall_mem_map.mpr fun z m => ((k.te q).1 z (List.mem_filter.mp m).1).2.2.2.2),
      WE, scat_dot (mem_over fun q _ => List.forall_mem_map.mpr fun z m => ((o q).1 z m).2.2.1), evL_over, evL_over, evL_over]
    simp only [mul_add, sum_add_distrib, v4, evL_map, terms_flat, G8_sum Z, G8_gd Z]
    rw [locSum k Z (T.loc[·]!.T) _ _ _ fun q z m => ((o q).1 z m).2.1, locSum k Z (T.loc[·]!.L) _ _ _ fun q z m => ((o q).2 z m).2.1,
      add_assoc, add_assoc, add_comm]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ ?_)) ?_
    · simp only [sum_mul, mul_sum _ _ n.c[_]!, mul_assoc n.c[64 + _]!, sum_comm (s := range 4) (t := range T.TN)]
    · simp only [← List.sum_map_mul_left, mul_assoc, patX, ze, show ZE.size = 128 by decide +kernel]
    · refine sum_congr rfl fun q _ => congrArg _ (List.map_congr_left fun z _ => ?_)
      rw [mul_assoc, mul_sum _ _ ZE[z.sh]!]
      exact congrArg _ (sum_congr rfl fun v _ => mul_left_comm _ _ _)
  · simp only [tm, tmL, List.map_append, List.sum_append, List.map_map, Function.comp_def, lc, add_assoc (512 * _),
      show (16 * t.1 + p.1) / 16 = t by omega, show (16 * t.1 + p.1) % 16 = p by omega]
    have o := loc_ok k (512 * T.c h a + (16 * t + p))
    refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_) <;> refine congrArg _ (List.map_congr_left fun z m => ?_) <;> rw [L3_eq k Z]
    · have := o.1 z m; omega
    · have := o.2 z m; omega
    · have := k.tp _ z (List.mem_filter.mp m).1; omega
  · simp only [tm, tmX, List.map_map, Function.comp_def]
    exact congrArg _ (List.map_congr_left fun z m => by rw [L3_eq k Z]; have := (k.te _).1 z (List.mem_filter.mp m).1; omega)
end Tables
end ByteValidator
