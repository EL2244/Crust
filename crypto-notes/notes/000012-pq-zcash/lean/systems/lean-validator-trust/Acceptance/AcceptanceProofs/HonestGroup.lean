import Acceptance.AcceptanceProofs.FramedStrings
import Acceptance.AcceptanceProofs.Made
/-! The strings of an honest group, laid on calls, make all its rows vanish. -/
open Finset Polynomial
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace ByteValidator.LaidStrings
open ReferenceRows
open GS (c1d)
attribute [local irreducible] str
theorem fr_off {s t i u d a} {c : Prop} [Decidable c] (h : At s 0 t (i + if c then u else 0) d a) (n : ¬ c) (l : d.length ≤ 8 * 16) : Lks a (fr s 16 t i) := by
  rw [if_neg n] at h; exact At.fr (i := i) h rfl l
variable (b : GS) (x : Stmt) (T : Tables) (pl : ℕ → ℕ) (hn : ℕ → F) (a : ℕ → St)
def Sh (i : ℕ) : Prop := ∀ h < 3, At (cl T i + h + 1) 0 31 (tSh i h + if h = 2 then b.no i else 0)
  (tw (if x.g.testBit h then b.sib i h else H (b.sh x i h)) (if x.g.testBit h then H (b.sh x i h) else b.sib i h)) a
structure Laid : Prop where
  tr : ∀ q < 40, Tree (cs T q) (nc T) 10 b.col (pl q) a
  hn : ∀ j < 25 * 4, lnOf a (il (h0 T) j) = hlane hn j
  rt : At (h0 T + 4) 30 31 tRt (b.pc ++ (List.range 64).flatMap (tn 29 (fun p => H (frame 28 0 (b.col p))) 10)) a
  c1 : At (h0 T + 35) 13 30 (2 ^ 32) (c1d b x) a
  sh : ∀ i < 7, Sh b x T a i
  ms : ∀ i < 6, At (ms T (i + 1)) (nm T i) 31 (tMs (i + 2)) (x.nx ++ b.m (i + 1)) a ∧ At (cl T (i + 1)) 0 30 ((i + 2) * 2 ^ 32) (tw (H (b.c x i)) (H (b.ms x (i + 1)))) a
  nm : ∀ t < 6, At (cl T 6 + 4 + t) 0 12 0 (tw (sl (c1d b x) (64 + 64 * t) 64) []) a
variable {b x T pl hn a} (o : b.Ok x T) (f : x.Fits)
include o f
theorem lens : (b.key.length = 32 ∧ b.po.length = 1696 ∧ b.pc.length = 112 ∧ x.nx.length = 32 ∧ (c1d b x).length = 1824) ∧
    (∀ i h, (if x.g.testBit h then b.sib i h else H (b.sh x i h)).length = 64 ∧ (if x.g.testBit h then H (b.sh x i h) else b.sib i h).length = 64) ∧
    (∀ i < 6, (x.nx ++ b.m (i + 1)).length = 8 * (4 + 2 * nw T i)) ∧ (∀ p, (b.col p).length = 8 * (4 + T.ns / 4)) ∧ ∀ t < 6, (sl (c1d b x) (64 + 64 * t) 64).length = 64 := by
  have u := o.len.1
  have v := f.2.1
  simp only [List.map_cons, List.cons.injEq] at u v
  have c : (c1d b x).length = 1824 := by simp only [c1d, List.length_append, H_len]; omega
  exact ⟨by omega, fun i h => by split <;> simp [o.len.2.1], fun i l => by rw [List.length_append, o.m i l, nw]; omega,
    fun p => by rw [(o.col p).1, Tables.ns]; omega, fun t l => by simp [sl, c]; omega⟩
theorem can_laid (pl hn) {S} (z : ∀ u ∈ b.strs x pl, Ins S u) (y : ∀ m < 4, S (.ofFn fun l => hlane hn (25 * m + l))) : Can S 0 T.ca (Laid b x T pl hn) := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := lens o f
  simp only [GS.strs, List.forall_mem_append, List.forall_mem_cons, mem_rng] at z
  obtain ⟨z1, z2, z3, z4⟩ := z
  have sh : ∀ i < 7, Can S (cl T i + 1) (cl T i + 4) (Sh b x T · i) := fun i l => Can.all (cl T i + · + 1) 3 fun h m =>
    can_at _ _ _ (tw_n (l2 i h).1 (l2 i h).2.le) (z3 i l (h + 1) (by omega)).1
  have p1 := Can.all (cs T) 40 fun q l => (can_tree (col := b.col) (p := pl q) (n := nc T) (cs T q) 10 (by rw [l4, nc]; omega) (z2 q l)).imp (h := cs T (q + 1))
    (by rw [cs, cs, Nat.mul_succ]; omega) fun _ => id
  have p2 := can_at (h0 T + 4) 31 tRt (n := 30) (d := b.pc ++ (List.range 64).flatMap (tn 29 (fun p => H (frame 28 0 (b.col p))) 10))
    (by rw [List.length_append, (lane_flat (tn_len _ _) 64).1]; omega) z1
  have p3 := Can.all (cl T · + 4) 6 fun i l => ((can_at (ms T (i + 1)) 31 (tMs (i + 2)) (n := nm T i) (by rw [l3 i l, show nm T i = (4 + 2 * nw T i) / 17 from rfl]; omega) (z4 i l).1).and
    (can_at (cl T (i + 1)) 30 ((i + 2) * 2 ^ 32) (tw_n (H_len (b.c x i)) (H_len (b.ms x (i + 1))).le) (z3 (i + 1) (by omega) 0 (by decide)).1) rfl).and (sh (i + 1) (by omega)) rfl
  have p4 := Can.all (cl T 6 + 4 + ·) 6 fun t l => can_at (cl T 6 + 4 + t) 12 0 (tw_n (B := []) (l5 t l) (Nat.zero_le _)) (z4 t l).2.1
  exact ((((((p1.and (can_raw (h0 T) 4 _ y) rfl).and p2 rfl).and (can_at (h0 T + 35) 30 (2 ^ 32) (n := 13) (d := c1d b x) (by omega) (z3 0 (by decide) 0 (by decide)).1) rfl).and
    (sh 0 (by decide)) rfl).and p3 rfl).and p4 rfl).imp rfl fun a ⟨⟨⟨⟨⟨⟨u1, u2⟩, u3⟩, u4⟩, u5⟩, u6⟩, u7⟩ =>
    ⟨u1, u2, u3, u4, fun i l => by cases i; exacts [u5, (u6 _ (by omega)).2], fun i l => (u6 i l).1, u7⟩
variable (L : Laid b x T pl hn a)
include L
omit o f in
theorem Laid.osh {i} (l : i < 7) : ∀ h ≤ 3, Out a (cl T i + h) (H (b.sh x i h))
  | 0, _ => by cases i; exacts [L.c1.out, (L.ms _ (by omega)).2.out]
  | h + 1, m => (L.sh i l h m).out
theorem Laid.links : Lks a (links T) := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := lens o f
  unfold LaidStrings.links
  refine Lks_app.2 ⟨Lks_rng.2 fun q l => (L.tr q l).lks rfl (l4 _).le, Lks_app.2 ⟨Lks_rng.2 fun j l => List.forall_mem_singleton.2 ?_, Lks_app.2 ⟨L.rt.fr rfl ?_,
    Lks_app.2 ⟨L.c1.fr rfl (by omega), Lks_app.2 ⟨L.c1.link L.rt.out (by decide) fun j _ => ?_, Lks_app.2 ⟨Lks_rng.2 fun i l => Lks_app.2 ⟨Lks_rng.2 fun h m => ?_,
    (L.sh i l 2 (by decide)).caps⟩, Lks_app.2 ⟨Lks_rng.2 fun i l => Lks_app.2 ⟨(L.ms i l).1.fr rfl (l3 i l).le, Lks_app.2 ⟨(L.ms i l).1.copy L.c1 (by decide) fun j m => ?_,
    Lks_app.2 ⟨(L.ms i l).2.fr rfl (tw_le (H_len _) (H_len _)), Lks_app.2 ⟨(L.ms i l).2.link (L.osh (i := i) (by omega) 0 (by decide)) (by decide) (tw_l (H_len _)),
    (L.ms i l).2.link (L.ms i l).1.out (by decide) fun j _ => tw_r (H_len _) j⟩⟩⟩⟩, Lks_rng.2 fun t l => Lks_app.2 ⟨(L.nm t l).fr rfl (by simp [tw, l5 t l]),
    Lks_rng.2 fun j m => List.forall_mem_singleton.2 ?_⟩⟩⟩⟩⟩⟩⟩⟩
  · rw [UInt64.shiftRight_zero, X_cons, X_nil, UInt64.xor_zero, L.hn _ (by omega), hlane, if_neg (by omega)]
  · rw [List.length_append, (lane_flat (tn_len _ _) 64).1]; omega
  · rw [c1d, ← List.append_assoc, ← List.append_assoc, lane_right _ (by simp; omega)]; rfl
  · exact fr_off (L.sh i l h (by omega)) (by omega) (tw_le (l2 i h).1 (l2 i h).2)
  · rw [c1d, lane_right _ (by omega), lane_left _ (by omega), lane_left _ (by omega)]
  · rw [UInt64.shiftRight_zero, X_app, (L.nm t l).bl (by omega), L.c1.bl (by omega), ← j.zero_add, tw_l (l5 t l) j m, show 64 + 64 * t = 8 * (8 + 8 * t) by omega,
      lane_sl (by omega), j.zero_add, UInt64.xor_self]
variable {w W : ℕ → F} (hW : ∀ k, W (4 * k) = w k)
include hW
theorem Laid.more (nx : ∀ k < 2, w (30 + k) = F.word x.nx k) (p : x.p = 1 → w 32 = 1) : ∀ e ∈ rows T, e.ev (xOf a) W = 0 := by
  obtain ⟨l1, -, -, l4, -⟩ := lens o f
  simp only [rows, List.forall_mem_append, mem_rng, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, ev_add, ev_mul, ev_w2, hW]
  have z := fun p j u v b => @bit_zero _ _ _ b ((o.col p).2 j u v)
  have n : T.ns = 56 + (T.g.size + 3) / 4 * 4 := rfl
  refine ⟨fun q l => ⟨(L.tr q l).1.cut (by rw [nc]; omega) fun c u v => z _ 55 (by omega) (by omega) _ (by omega) (by omega), ?_⟩, fun k l => ?_, fun k l => ?_⟩
  · split
    · nofun
    · exact List.forall_mem_singleton.2 ((L.tr q l).1.cut (by rw [nc]; omega) fun c u v => z _ (T.ns - 4 + c / 16) (by omega) (by omega) _ (by omega) (by omega))
  · rw [L.c1.wd _ (by omega), lin_XB, nx k l, F.word, F.word, c1d, Nat.mul_add, Nat.add_assoc, lane_right _ (by omega), lane_right _ (by omega), lane_left _ (by omega),
      lane_left _ (by omega), CharTwo.add_self_eq_zero]
  · by_cases e : x.p = 1
    · rw [p e, one_mul, CharTwo.add_self_eq_zero]
    · have y : ∀ j < 16, lane (c1d b x) (24 + j) = 0 := fun j m => by
        rw [c1d, ← List.append_assoc, show 24 + j = 8 + (16 + j) by omega, lane_right _ (by simp; omega), lane_left _ (by omega), ← lane_sl (k := 128) (by omega), o.y1 e, lane_zero]
      rw [L.c1.wd _ (by omega), lin_XB, F.word, Nat.mul_add, Nat.add_assoc, y _ (by omega), y _ (by omega)]
      exact (congrArg _ (mul_zero _)).trans (add_zero _)
omit o f hW in
theorem Laid.str {i} (l : i < 6) : ms' a T (i + 1) = b.ms x (i + 1) := (L.ms i l).1.str
omit o f
theorem Laid.col {q} (l : q < 40) {p : ℕ → F} (e : ∀ k, W (4 * k + 1) = p k) (h : hn q = phiInv (∑ j ∈ range T.ns, sym (b.cs (pl q)) (32 + 2 * j) * w (T.PC + 64 * T.NB * q + (8 + j)) +
    (∑ i ∈ range 7008, sym (b.ms x 6) (32 + 2 * i) * p i + ∑ i ∈ range 640, kw (b.ms x 1) i * p (7008 + i)))) : (col T q).ev (xOf a) W + (msg T).ev (xOf a) W = 0 := by
  simp only [ReferenceRows.col, msg, ev_add, ev_sum, ev_mul, ev_w2, ev_pub, hW, e, ev_view, add_assoc (G := F), CharTwo.add_eq_zero, X_cons, X_nil, UInt64.xor_zero]
  rw [L.hn _ (by omega), L.hn _ (by omega), hlane, hlane, if_pos (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega), show 2 * q / 2 = q by omega,
    show (2 * q + 1) / 2 = q by omega, ← phi, h, ← phiE_apply, ← phiE_symm, phiE.apply_symm_apply, ← L.str (i := 5) (by decide), ← L.str (i := 0) (by decide),
    show b.cs (pl q) = _ from (L.tr q l).1.str.symm]
  exact (congrArg₂ _ (sum_congr rfl fun j l => congrArg (· * _) (ev_sy4 _ (nc T) (by have := mem_range.1 l; unfold nc Tables.ns at *; omega))) (congrArg₂ _
    (sum_congr rfl fun j l => congrArg (· * _) (show _ = sym (ms' a T 6) _ from ev_sy4 _ (ReferenceRows.nm T (6 - 1)) (j := j) (by have := mem_range.1 l; rw [m6]; omega)))
    (sum_congr rfl fun j l => congrArg (· * _) (ev_kw 1 m1 (by have := mem_range.1 l; omega))))).symm
theorem Laid.checks (h : Alg T w (b.c x 0) b.rt (b.ms x)) (n3 : T.NP3 ≤ 1024) : ∀ e ∈ checks T, ∀ z ∈ e, z.ev (xOf a) W = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have s2 : b.ms x 2 = ms' a T 2 := (L.str (by decide)).symm
  have s3 : b.ms x 3 = ms' a T 3 := (L.str (by decide)).symm
  have s4 : b.ms x 4 = ms' a T 4 := (L.str (by decide)).symm
  have s5 : b.ms x 5 = ms' a T 5 := (L.str (by decide)).symm
  have s6 : b.ms x 6 = ms' a T 6 := (L.str (by decide)).symm
  rw [show b.c x 0 = _ from L.c1.str.symm, show b.rt = _ from L.rt.str.symm] at h1
  simp only [s2, s3, s4, s5, s6] at h1 h2 h3 h4 h5
  simp only [ReferenceRows.checks, List.forall_mem_cons, Option.mem_def, Option.some.injEq, forall_eq', ev_add, ev_sum, ev_mul, ev_w2, ev_cst, hW, ev_ent]
  rw [ev_kw 2 m2 (by omega), ev_kw 3 m3 (by omega), ev_dt hW 2 _ m2 (by omega), ev_dt hW 3 _ m3 (by omega), ev_gates hW, ev_dt hW 4 _ n4 (by omega),
    ev_dt hW 5 _ n5 (by omega), ev_dt hW 5 _ n5 (by omega)]
  simp only [Nat.zero_add]
  refine ⟨?_, h2, ?_, h4, ?_, nofun⟩
  · rw [← h1, add_right_inj]
    refine sum_congr rfl fun j l => ?_
    have := mem_range.1 l
    rw [pw, phi]; split; exacts [by rw [ev_wd _ _ 13 (by omega)], by rw [ev_wd _ _ 30 (by omega)]]
  · rw [← h3, add_left_inj]
    refine sum_congr rfl fun j l => ?_
    have := mem_range.1 l
    rw [ev_kw 4 n4 (by omega), sum_eq]
    exact congrArg (· * _) (sum_congr rfl fun n m => by rw [tab_get _ (mem_range.1 m), Xt_get _ _ (this.trans_le n3), one_mul])
  · refine Eq.trans ?_ h5
    rw [add_left_inj]
    refine sum_congr rfl fun i l => ?_
    have := mem_range.1 l
    rw [ev_view, lin_bitm _ (by decide), ← lane_str a _ (n := ReferenceRows.nm T (6 - 1)) (by rw [m6]; omega), F.bit, if_pos (show 48 < 64 by decide),
      ubit_lane _ _ (by decide), Nat.mul_add, ← ms']
    split; exacts [by rw [ev_kw 5 n5 (by omega)], rfl]
include o f
theorem Laid.rest (low : Low w x pl) (p0 : x.p ≠ 1 → w 32 = 0) (lo : ∀ q < 40, (hn q).toNat % 2 ^ 16 = 0) (h : Alg T w (b.c x 0) b.rt (b.ms x)) (n3 : T.NP3 ≤ 1024) :
    ∀ e ∈ rest T, ∀ z ∈ e, z.ev (xOf a) W = 0 := by
  obtain ⟨l1, l2, -, -, -⟩ := lens o f
  have sk : ∀ n, ∀ e ∈ skip n, ∀ z ∈ e, z.ev (xOf a) W = 0 := fun n e m => List.eq_of_mem_replicate m ▸ nofun
  have ww : ∀ k, (w2 k).ev (xOf a) W = w k := hW
  simp only [ReferenceRows.rest, ReferenceRows.round, names, prow, List.forall_mem_append, mem_rng, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  simp only [Option.mem_def, Option.some.injEq, forall_eq']
  refine ⟨fun q l => ?_, fun q l => ⟨fun j m => (L.tr q l).prow m ((ww _).trans ((low.pl q l).2.1 j m)), sk _⟩, fun q l k m => (L.tr q l).top L.rt l1.2.2.1
    (by have := (low.pl q l).1; omega) (fun j u => (ww _).trans ((low.pl q l).2.2 j u)) m, fun i l => ⟨⟨fun j m => prow1 (L.osh l j m.le) (L.sh i l j m) (l2 i j).1
    (by split <;> rfl) ((ww _).trans (low.g j m)), ?_, fun k m => ?_⟩, sk _⟩, fun t l => ?_, L.checks hW h n3⟩
  · have z : ∀ q < 40, ∀ i < 16, ubit (hn q).lo i = false := fun q l i m => by
      have := congrArg (·.testBit i) (lo q l)
      simpa [Nat.testBit_mod_two_pow, F.bit_toNat, F.bit, m, show i < 64 by omega, -Nat.reducePow] using this
    rw [ev_view]
    refine lin_zero fun c m y => (tab_get _ m).trans (if_neg fun u => ?_)
    simp only [X_cons, X_nil, UInt64.xor_zero, decide_eq_true_eq] at y u
    rw [L.hn _ (by omega), L.hn _ (by omega), hlane, hlane, if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), F.bit] at y
    split at y <;> rw [z _ (by omega) _ (by omega)] at y <;> cases y
  · rw [ev_add, ev_view, ev_cst, show X a [il (cl T i + 3) 16] = _ from (L.sh i l 2 (by decide)).pad, if_pos rfl, X_nil, pad_back l (o.len.2.2 i), CharTwo.add_self_eq_zero]
  · rw [ev_add, (L.osh l 3 le_rfl).ev _ m, ww, low.d i l k m, o.d i l, dig_back _ m, CharTwo.add_self_eq_zero]
  · refine and_assoc.1 ⟨?_, sk _⟩
    simp only [ev_mul, ev_add, ww, ev_cst]
    by_cases g : t / 2 = 1 ∧ x.p ≠ 1
    · rw [if_pos g.1, ww, p0 g.2, zero_mul, zero_mul]; exact ⟨rfl, rfl⟩
    have y : ∀ k < 2, w (nameW t + k) = F.word (name (sl (b.c x 0) (64 + 64 * t) 64)) k := fun k m => by
      have ti := o.tie
      unfold nameW
      split_ifs with u v
      · rw [low.nf t u k m]
        by_cases v : t < 2
        · rw [show t / 2 = 0 by omega, Nat.mod_eq_of_lt v, (ti.n0 t v).2]; rfl
        · rw [show t / 2 = 1 by omega, (ti.n1 (by omega) (t % 2) (by omega)).2, show 64 + 64 * t = 192 + 64 * (t % 2) by omega]; rfl
      · rw [(low.a k m).1, ti.a.2, v]; rfl
      · rw [(low.a k m).2, ti.a'.2, show t = 5 by omega]; rfl
    have u : Out a (cl T 6 + 4 + t) _ := (L.nm t l).out
    rw [show b.c x 0 = frame _ _ (c1d b x) from rfl, sl_frame (by omega)] at y
    rw [u.ev _ (by decide), u.ev _ (by decide), u.ev _ (by decide), (name_back _).1, lin_XB, (name_back _).2, y 1 one_lt_two, ← (nameW t).add_zero, y 0 two_pos]
    exact ⟨(congrArg _ (CharTwo.add_self_eq_zero _)).trans (mul_zero _), (congrArg _ (CharTwo.add_self_eq_zero _)).trans (mul_zero _)⟩
end ByteValidator.LaidStrings
