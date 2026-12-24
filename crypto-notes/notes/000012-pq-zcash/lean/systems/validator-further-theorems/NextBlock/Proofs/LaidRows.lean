import NextBlock.Code.GroupPaths
import Acceptance.AcceptanceProofs.Prog
/-! Strings with paths, laid on calls, make all rows vanish. -/
open Finset Polynomial
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace ByteValidator.LaidStringsModel
open ReferenceRows LaidStrings
attribute [local irreducible] str
/-- The calls L, at the sites lo .. hi - 1, give P. -/
def Lays (lo hi : ℕ) (L : List St) (P : (ℕ → St) → Prop) : Prop := lo + L.length = hi ∧ ∀ a, (∀ m < L.length, a (lo + m) = L[m]!) → P a
section
variable {l m m' h : ℕ} {L M : List St} {P Q : (ℕ → St) → Prop}
theorem Lays.and (p : Lays l m L P) (q : Lays m' h M Q) (e : m = m') : Lays l h (L ++ M) fun a => P a ∧ Q a := by
  have := p.1; have := q.1
  refine ⟨by rw [List.length_append]; omega, fun a t => ⟨p.2 a fun i u => ?_, q.2 a fun i u => ?_⟩⟩ <;> rw [List.length_append] at t
  · rw [t i (by omega), getElem!_def, getElem!_def, List.getElem?_append_left u]
  · rw [show m' + i = l + (L.length + i) by omega, t _ (by omega), getElem!_def, getElem!_def, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
theorem Lays.imp (p : Lays l m L P) (e : m = h) (t : ∀ a, P a → Q a) : Lays l h L Q := ⟨p.1.trans e, fun a x => t a (p.2 a x)⟩
theorem Lays.all (f : ℕ → ℕ) {L : ℕ → List St} {P : ℕ → (ℕ → St) → Prop} : ∀ n, (∀ i < n, Lays (f i) (f (i + 1)) (L i) (P i)) → Lays (f 0) (f n) (rng n L) fun a => ∀ i < n, P i a
  | 0, _ => ⟨rfl, fun _ _ => nofun⟩
  | n + 1, x => by
    rw [rng, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact ((all f n fun i l => x i (by omega)).and (x n (by omega)) rfl).imp rfl fun _ y i l => (Nat.lt_succ_iff_lt_or_eq.1 l).elim (y.1 i) (· ▸ y.2)
theorem lay_at (s t i) {n} {d : Str} (h : (d.length + 7) / 136 = n) : Lays s (s + n + 1) (spg (frame t i d)) (At s n t i d) := by
  rw [spg, frame_of t i d (sts (LaidStrings.blk n t i d)) h fun k _ l v => by cases k <;> rw [sts, St_get v]; exacts [UInt64.zero_xor.symm, rfl]]
  refine ⟨by simp [Nat.add_assoc], fun a e => ⟨h, fun k u l v => ?_⟩⟩
  have e : ∀ m ≤ n, a (s + m) = sts (LaidStrings.blk n t i d) m := fun m x => (e m (by simp; omega)).trans (by simp [Nat.lt_succ_of_le x])
  have := X_io a s k v
  rw [e _ u, e _ (by omega)] at this
  cases k <;> rw [sts, St_get v] at this
  exacts [by simpa using this.symm, ((UInt64.xor_right_inj _).1 this).symm]
theorem lay_one (s z) : Lays s (s + 1) [z] (· s = z) := ⟨rfl, fun _ e => e 0 one_pos⟩
theorem lay_raw (s n) (f : ℕ → UInt64) : Lays s (s + n) (rng n fun m => [.ofFn fun l => f (25 * m + l)]) fun a => ∀ j < 25 * n, lnOf a (il s j) = f j :=
  (Lays.all (s + ·) (P := fun m a => a (s + m) = .ofFn fun l => f (25 * m + l)) n fun _ _ => lay_one _ _).imp rfl fun a e j l => by
    rw [lnOf, il, if_neg (by omega), show (50 * s + 2 * j) / 50 = s + j / 25 by omega, e _ (by omega), St_get (by omega)]; congr 1; dsimp only; omega
end
section
variable {a : ℕ → St} {s n D p q t i : ℕ} {o : Opn} {W : ℕ → F}
def PT (s n D : ℕ) (o : Opn) (q p : ℕ) (a : ℕ → St) : Prop := At s n 28 0 (o.col q) a ∧ ∀ l < D,
  let z := pairOf (p.testBit l, o.path q l) (upTo (o.col q) (o.path q) p l); At (s + n + l + 1) 0 29 (l + 1) (tw z.1 z.2) a
/-- Widths; the path ends in its top. -/
def LaidOpenings.At (o : Opn) (D q p : ℕ) : Prop := (∀ l < D, (o.path q l).length = 64) ∧ o.top (p / 2 ^ D) = upTo (o.col q) (o.path q) p D
theorem pair_len (k : LaidOpenings.At o D q p) {l} (m : l < D) : let z := pairOf (p.testBit l, o.path q l) (upTo (o.col q) (o.path q) p l); z.1.length = 64 ∧ z.2.length = 64 := by
  have : (upTo (o.col q) (o.path q) p l).length = 64 := by cases l <;> exact H_len _
  unfold pairOf; split; exacts [⟨k.1 l m, this⟩, ⟨this, k.1 l m⟩]
theorem lay_pt (s) (k : LaidOpenings.At o D q p) (h : ((o.col q).length + 7) / 136 = n) : Lays s (s + n + D + 1) (o.lay D q p) (PT s n D o q p) :=
  (lay_at s 28 0 h).and (Lays.all (s + n + · + 1) D fun _ m => lay_at _ _ _ (tw_n (pair_len k m).1 (pair_len k m).2.le)) rfl
theorem flat64 {f : ℕ → Str} (h : ∀ t < 64, (f t).length = 64) : ((List.range 64).flatMap f).length = 4096 ∧ ∀ p < 64, ∀ l < 8, lane ((List.range 64).flatMap f) (8 * p + l) = lane (f p) l := by
  have := lane_flat (f := fun t => if t < 64 then f t else zero 64) (fun t => by split; exacts [h t ‹_›, zero_len _]) 64
  rw [List.flatMap_congr fun t m => if_pos (List.mem_range.1 m)] at this
  exact ⟨this.1, fun p u l v => (this.2 p u l v).trans (by rw [if_pos u])⟩
namespace PT
variable (h : PT s n D o q p a) (k : LaidOpenings.At o D q p)
include h
theorem out : ∀ l ≤ D, LaidStrings.Out a (s + n + l) (upTo (o.col q) (o.path q) p l)
  | 0, _ => h.1.out
  | l + 1, m => (h.2 l m).out
include k
theorem lks {j} (e : n = j / 17) (l : (o.col q).length ≤ 8 * j) : Lks a (fr s j 28 0 ++ rng D fun l => fr (s + n + l + 1) 16 29 (l + 1)) :=
  Lks_app.2 ⟨h.1.fr e l, Lks_rng.2 fun l m => (h.2 l m).fr rfl (tw_le (pair_len k m).1 (pair_len k m).2)⟩
theorem prow {l} (m : l < D) {e : Ex} (v : e.ev (xOf a) W = .ofBool (p.testBit l)) : ∀ k < 4, (pr1 (s + n + l) e k).ev (xOf a) W = 0 :=
  prow1 (h.out l m.le) (h.2 l m) (pair_len k m).1 (by unfold pairOf; cases p.testBit l <;> rfl) v
theorem top {r N j} {pc : Str} {e : ℕ → Ex} (g : At r 30 t i (pc ++ (List.range 64).flatMap o.top) a) (x : pc.length = 112) (y : ∀ t < 64, (o.top t).length = 64)
    (u : q ≤ p / 2 ^ D ∧ p / 2 ^ D < q + N ∧ q + N ≤ 64) (v : ∀ j < N, (e j).ev (xOf a) W = if q + j = p / 2 ^ D then 1 else 0) (l : j < 4) :
    (ReferenceRows.out XB (s + n + D) j + .sum N fun m => e m * ReferenceRows.wd XB r (7 + 4 * (q + m) + j)).ev (xOf a) W = 0 := by
  have o := k.2 ▸ h.out D le_rfl
  generalize p / 2 ^ D = P at *
  have f := (flat64 y).2 P (by omega)
  rw [ev_add, o.ev _ l, ev_sum, sum_eq_single_of_mem (P - q) (mem_range.2 (by omega)) fun j u ne => by rw [ev_mul, v j (mem_range.1 u), if_neg (by omega), zero_mul],
    ev_mul, v _ (by omega), if_pos (by omega), one_mul, g.wd _ (by omega), F.word, F.word, ← f _ (by omega), ← f _ (by omega), ← lane_right (k := 14) _ x,
    ← lane_right (k := 14) _ x (_ + (_ + 1)), CharTwo.add_eq_zero]
  congr 3 <;> omega
end PT
end
structure GOk (b : GP) (x : Stmt) (T : Tables) (pl : ℕ → ℕ) : Prop where
  len : (b.key.length = 32 ∧ b.po.length = 1696 ∧ b.pc.length = 112) ∧ (∀ i < 7, ∀ h < 3, (b.sib i h).length = 64) ∧ ∀ i < 7, b.no i < 2 ^ 32
  col : ∀ q < 40, (b.o.col q).length = 32 + 2 * T.ns ∧ ∀ j < T.ns, j = 55 ∨ 56 + T.g.size ≤ j → sl (b.o.col q) (32 + 2 * j) 2 = zero 2
  m : ∀ i < 6, (b.m (i + 1)).length = 16 * nw T i
  tie : b.tie x
  d : ∀ i < 7, sl x.stub (60 * i) 60 = (H (b.sh x i 3)).take 60
  top : ∀ t < 64, (b.o.top t).length = 64
  pt : ∀ q < 40, LaidOpenings.At b.o 10 q (pl q)
structure AOk (e : AP) (pc : Str) (x : Stmt) (pl : ℕ → ℕ) : Prop where
  len : (e.key.length = 32 ∧ (e.m 1).length = 6016 ∧ (e.m 2).length = 1616) ∧ (∀ q < 37, (e.o.col q).length = 386) ∧ sl (e.m 1) 3588 12 = zero 12
  d : ∀ i < 3, sl x.as (60 * i) 60 = (H (e.c pc x.m x.g i)).take 60
  top : ∀ t < 64, (e.o.top t).length = 64
  pt : ∀ q < 37, LaidOpenings.At e.o 4 q (pl q)
section
open GP (c1d)
variable (b : GP) (x : Stmt) (T : Tables) (pl : ℕ → ℕ) (hn : ℕ → F) (a : ℕ → St)
def Sh (i : ℕ) : Prop := ∀ h < 3, At (cl T i + h + 1) 0 31 (tSh i h + if h = 2 then b.no i else 0)
  (tw (if x.g.testBit h then b.sib i h else H (b.sh x i h)) (if x.g.testBit h then H (b.sh x i h) else b.sib i h)) a
structure Laid : Prop where
  tr : ∀ q < 40, PT (cs T q) (nc T) 10 b.o q (pl q) a
  hn : ∀ j < 25 * 4, lnOf a (il (h0 T) j) = hlane hn j
  rt : At (h0 T + 4) 30 31 tRt (b.pc ++ (List.range 64).flatMap b.o.top) a
  c1 : At (h0 T + 35) 13 30 (2 ^ 32) (c1d b x) a
  sh : ∀ i < 7, Sh b x T a i
  ms : ∀ i < 6, At (ms T (i + 1)) (nm T i) 31 (tMs (i + 2)) (x.nx ++ b.m (i + 1)) a ∧ At (cl T (i + 1)) 0 30 ((i + 2) * 2 ^ 32) (tw (H (b.c x i)) (H (b.ms x (i + 1)))) a
  nm : ∀ t < 6, At (cl T 6 + 4 + t) 0 12 0 (tw (sl (c1d b x) (64 + 64 * t) 64) []) a
variable {b x T pl hn a} (o : GOk b x T pl) (f : x.Fits)
include o f
theorem lens : (b.key.length = 32 ∧ b.po.length = 1696 ∧ b.pc.length = 112 ∧ x.nx.length = 32 ∧ (c1d b x).length = 1824) ∧
    (∀ i < 7, ∀ h < 3, (if x.g.testBit h then b.sib i h else H (b.sh x i h)).length = 64 ∧ (if x.g.testBit h then H (b.sh x i h) else b.sib i h).length = 64) ∧
    (∀ i < 6, (x.nx ++ b.m (i + 1)).length = 8 * (4 + 2 * nw T i)) ∧ (∀ p < 40, (b.o.col p).length = 8 * (4 + T.ns / 4)) ∧ ∀ t < 6, (sl (c1d b x) (64 + 64 * t) 64).length = 64 := by
  have u := o.len.1
  have v := f.2.1
  simp only [List.map_cons, List.cons.injEq] at v
  have c : (c1d b x).length = 1824 := by simp only [c1d, List.length_append, H_len]; omega
  exact ⟨by omega, fun i l h m => by split <;> simp [o.len.2.1 i l h m], fun i l => by rw [List.length_append, o.m i l]; omega,
    fun p l => by rw [(o.col p l).1, Tables.ns]; omega, fun t l => by simp [sl, c]; omega⟩
theorem lay_laid (hn) : Lays 0 T.ca (b.lay x hn pl) (Laid b x T pl hn) := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := lens o f
  have sh : ∀ i < 7, Lays (cl T i + 1) (cl T i + 4) (rng 3 fun h => spg (b.sh x i (h + 1))) (Sh b x T · i) := fun i l => Lays.all (cl T i + · + 1) 3 fun h m =>
    lay_at _ _ _ (tw_n (l2 i l h m).1 (l2 i l h m).2.le)
  have p1 := Lays.all (cs T) 40 fun q l => (lay_pt (n := nc T) (cs T q) (o.pt q l) (by rw [l4 q l, nc]; omega)).imp (h := cs T (q + 1))
    (by rw [cs, cs, Nat.mul_succ]; omega) fun _ => id
  have p2 := lay_at (h0 T + 4) 31 tRt (n := 30) (d := b.pc ++ (List.range 64).flatMap b.o.top)
    (by rw [List.length_append, (flat64 o.top).1]; omega)
  have p3 := Lays.all (cl T · + 4) 6 fun i l => ((lay_at (ms T (i + 1)) 31 (tMs (i + 2)) (n := nm T i) (by rw [l3 i l, show nm T i = (4 + 2 * nw T i) / 17 from rfl]; omega)).and
    (lay_at (cl T (i + 1)) 30 ((i + 2) * 2 ^ 32) (tw_n (H_len (b.c x i)) (H_len (b.ms x (i + 1))).le)) rfl).and (sh (i + 1) (by omega)) rfl
  have p4 := Lays.all (cl T 6 + 4 + ·) 6 fun t l => lay_at (cl T 6 + 4 + t) 12 0 (tw_n (B := []) (l5 t l) (Nat.zero_le _))
  exact ((((((p1.and (lay_raw (h0 T) 4 _) rfl).and p2 rfl).and (lay_at (h0 T + 35) 30 (2 ^ 32) (n := 13) (d := c1d b x) (by omega)) rfl).and
    (sh 0 (by decide)) rfl).and p3 rfl).and p4 rfl).imp rfl fun a ⟨⟨⟨⟨⟨⟨u1, u2⟩, u3⟩, u4⟩, u5⟩, u6⟩, u7⟩ =>
    ⟨u1, u2, u3, u4, fun i l => by cases i; exacts [u5, (u6 _ (by omega)).2], fun i l => (u6 i l).1, u7⟩
variable (L : Laid b x T pl hn a)
include L
omit o f in
theorem Laid.osh {i} (l : i < 7) : ∀ h ≤ 3, LaidStrings.Out a (cl T i + h) (H (b.sh x i h))
  | 0, _ => by cases i; exacts [L.c1.out, (L.ms _ (by omega)).2.out]
  | h + 1, m => (L.sh i l h m).out
theorem Laid.links : Lks a (LaidStrings.links T) := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := lens o f
  unfold LaidStrings.links
  refine Lks_app.2 ⟨Lks_rng.2 fun q l => (L.tr q l).lks (o.pt q l) rfl (l4 q l).le, Lks_app.2 ⟨Lks_rng.2 fun j l => List.forall_mem_singleton.2 ?_, Lks_app.2 ⟨L.rt.fr rfl ?_,
    Lks_app.2 ⟨L.c1.fr rfl (by omega), Lks_app.2 ⟨L.c1.link L.rt.out (by decide) fun j _ => ?_, Lks_app.2 ⟨Lks_rng.2 fun i l => Lks_app.2 ⟨Lks_rng.2 fun h m => ?_,
    (L.sh i l 2 (by decide)).caps⟩, Lks_app.2 ⟨Lks_rng.2 fun i l => Lks_app.2 ⟨(L.ms i l).1.fr rfl (l3 i l).le, Lks_app.2 ⟨(L.ms i l).1.copy L.c1 (by decide) fun j m => ?_,
    Lks_app.2 ⟨(L.ms i l).2.fr rfl (tw_le (H_len _) (H_len _)), Lks_app.2 ⟨(L.ms i l).2.link (L.osh (i := i) (by omega) 0 (by decide)) (by decide) (tw_l (H_len _)),
    (L.ms i l).2.link (L.ms i l).1.out (by decide) fun j _ => tw_r (H_len _) j⟩⟩⟩⟩, Lks_rng.2 fun t l => Lks_app.2 ⟨(L.nm t l).fr rfl (by simp [tw, l5 t l]),
    Lks_rng.2 fun j m => List.forall_mem_singleton.2 ?_⟩⟩⟩⟩⟩⟩⟩⟩
  · rw [UInt64.shiftRight_zero, X_cons, X_nil, UInt64.xor_zero, L.hn _ (by omega), hlane, if_neg (by omega)]
  · rw [List.length_append, (flat64 o.top).1]; omega
  · rw [c1d, ← List.append_assoc, ← List.append_assoc, lane_right _ (by simp; omega)]; rfl
  · exact fr_off (L.sh i l h (by omega)) (by omega) (tw_le (l2 i l h (by omega)).1 (l2 i l h (by omega)).2)
  · rw [c1d, lane_right _ (by omega), lane_left _ (by omega), lane_left _ (by omega)]
  · rw [UInt64.shiftRight_zero, X_app, (L.nm t l).bl (by omega), L.c1.bl (by omega), ← j.zero_add, tw_l (l5 t l) j m, show 64 + 64 * t = 8 * (8 + 8 * t) by omega,
      lane_sl (by omega), j.zero_add, UInt64.xor_self]
variable {w W : ℕ → F} (hW : ∀ k, W (4 * k) = w k)
include hW
theorem Laid.more (nx : ∀ k < 2, w (30 + k) = F.word x.nx k) (p : x.p = 1 → w 32 = 1) : ∀ e ∈ LaidStrings.rows T, e.ev (xOf a) W = 0 := by
  obtain ⟨l1, -, -, l4, -⟩ := lens o f
  simp only [LaidStrings.rows, List.forall_mem_append, mem_rng, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, ev_add, ev_mul, ev_w2, hW]
  have z := fun p l j u v b => @bit_zero _ _ _ b ((o.col p l).2 j u v)
  have n : T.ns = 56 + (T.g.size + 3) / 4 * 4 := rfl
  refine ⟨fun q l => ⟨(L.tr q l).1.cut (by rw [nc]; omega) fun c u v => z _ l 55 (by omega) (by omega) _ (by omega) (by omega), ?_⟩, fun k l => ?_, fun k l => ?_⟩
  · split
    · nofun
    · exact List.forall_mem_singleton.2 ((L.tr q l).1.cut (by rw [nc]; omega) fun c u v => z _ l (T.ns - 4 + c / 16) (by omega) (by omega) _ (by omega) (by omega))
  · rw [L.c1.wd _ (by omega), lin_XB, nx k l, F.word, F.word, c1d, Nat.mul_add, Nat.add_assoc, lane_right _ (by omega), lane_right _ (by omega), lane_left _ (by omega),
      lane_left _ (by omega), CharTwo.add_self_eq_zero]
  · by_cases e : x.p = 1
    · rw [p e, one_mul, CharTwo.add_self_eq_zero]
    · have y : ∀ j < 16, lane (c1d b x) (24 + j) = 0 := fun j m => by
        rw [c1d, ← List.append_assoc, show 24 + j = 8 + (16 + j) by omega, lane_right _ (by simp; omega), lane_left _ (by omega), ← lane_sl (k := 128) (by omega), show sl b.po 128 128 = _ from (if_neg e).mp (of_decide_eq_true o.tie).2, lane_zero]
      rw [L.c1.wd _ (by omega), lin_XB, F.word, Nat.mul_add, Nat.add_assoc, y _ (by omega), y _ (by omega)]
      exact (congrArg _ (mul_zero _)).trans (add_zero _)
omit o f hW in
theorem Laid.str {i} (l : i < 6) : ms' a T (i + 1) = b.ms x (i + 1) := (L.ms i l).1.str
omit o f
theorem Laid.col {q} (l : q < 40) {p : ℕ → F} (e : ∀ k, W (4 * k + 1) = p k) (h : hn q = phiInv (∑ j ∈ range T.ns, sym (frame 28 0 (b.o.col q)) (32 + 2 * j) * w (T.PC + 64 * T.NB * q + (8 + j)) +
    (∑ i ∈ range 7008, sym (b.ms x 6) (32 + 2 * i) * p i + ∑ i ∈ range 640, kw (b.ms x 1) i * p (7008 + i)))) : (col T q).ev (xOf a) W + (msg T).ev (xOf a) W = 0 := by
  simp only [ReferenceRows.col, msg, ev_add, ev_sum, ev_mul, ev_w2, ev_pub, hW, e, ev_view, add_assoc (G := F), CharTwo.add_eq_zero, X_cons, X_nil, UInt64.xor_zero]
  rw [L.hn _ (by omega), L.hn _ (by omega), hlane, hlane, if_pos (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega), show 2 * q / 2 = q by omega,
    show (2 * q + 1) / 2 = q by omega, ← phi, h, ← phiE_apply, ← phiE_symm, phiE.apply_symm_apply, ← L.str (i := 5) (by decide), ← L.str (i := 0) (by decide),
    show frame 28 0 (b.o.col q) = _ from (L.tr q l).1.str.symm]
  exact (congrArg₂ _ (sum_congr rfl fun j l => congrArg (· * _) (ev_sy4 _ (nc T) (by have := mem_range.1 l; unfold nc Tables.ns at *; omega))) (congrArg₂ _
    (sum_congr rfl fun j l => congrArg (· * _) (show _ = sym (ms' a T 6) _ from ev_sy4 _ (ReferenceRows.nm T (6 - 1)) (j := j) (by have := mem_range.1 l; rw [m6]; omega)))
    (sum_congr rfl fun j l => congrArg (· * _) (ev_kw 1 m1 (by have := mem_range.1 l; omega))))).symm
theorem Laid.checks (h : Alg T w (b.c x 0) (b.o.rt b.pc) (b.ms x)) (n3 : T.NP3 ≤ 1024) : ∀ e ∈ checks T, ∀ z ∈ e, z.ev (xOf a) W = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have s2 : b.ms x 2 = ms' a T 2 := (L.str (by decide)).symm
  have s3 : b.ms x 3 = ms' a T 3 := (L.str (by decide)).symm
  have s4 : b.ms x 4 = ms' a T 4 := (L.str (by decide)).symm
  have s5 : b.ms x 5 = ms' a T 5 := (L.str (by decide)).symm
  have s6 : b.ms x 6 = ms' a T 6 := (L.str (by decide)).symm
  rw [show b.c x 0 = _ from L.c1.str.symm, show b.o.rt b.pc = _ from L.rt.str.symm] at h1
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
theorem Laid.rest (low : Low w x pl) (p0 : x.p ≠ 1 → w 32 = 0) (lo : ∀ q < 40, (hn q).toNat % 2 ^ 16 = 0) (h : Alg T w (b.c x 0) (b.o.rt b.pc) (b.ms x)) (n3 : T.NP3 ≤ 1024) :
    ∀ e ∈ rest T, ∀ z ∈ e, z.ev (xOf a) W = 0 := by
  obtain ⟨l1, l2, -, -, -⟩ := lens o f
  have sk : ∀ n, ∀ e ∈ skip n, ∀ z ∈ e, z.ev (xOf a) W = 0 := fun n e m => List.eq_of_mem_replicate m ▸ nofun
  have ww : ∀ k, (w2 k).ev (xOf a) W = w k := hW
  simp only [ReferenceRows.rest, ReferenceRows.round, names, prow, List.forall_mem_append, mem_rng, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  simp only [Option.mem_def, Option.some.injEq, forall_eq']
  refine ⟨fun q l => ?_, fun q l => ⟨fun j m => (L.tr q l).prow (o.pt q l) m ((ww _).trans ((low.pl q l).2.1 j m)), sk _⟩, fun q l k m => (L.tr q l).top (o.pt q l) L.rt l1.2.2.1 o.top
    (by have := (low.pl q l).1; omega) (fun j u => (ww _).trans ((low.pl q l).2.2 j u)) m, fun i l => ⟨⟨fun j m => prow1 (L.osh l j m.le) (L.sh i l j m) (l2 i l j m).1
    (by split <;> rfl) ((ww _).trans (low.g j m)), ?_, fun k m => ?_⟩, sk _⟩, fun t l => ?_, L.checks hW h n3⟩
  · have z : ∀ q < 40, ∀ i < 16, ubit (hn q).lo i = false := fun q l i m => by
      have := congrArg (·.testBit i) (lo q l)
      simpa [Nat.testBit_mod_two_pow, F.bit_toNat, F.bit, m, show i < 64 by omega, -Nat.reducePow] using this
    rw [ev_view]
    refine lin_zero fun c m y => (tab_get _ m).trans (if_neg fun u => ?_)
    simp only [X_cons, X_nil, UInt64.xor_zero, decide_eq_true_eq] at y u
    rw [L.hn _ (by omega), L.hn _ (by omega), hlane, hlane, if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), F.bit] at y
    split at y <;> rw [z _ (by omega) _ (by omega)] at y <;> cases y
  · rw [ev_add, ev_view, ev_cst, show X a [il (cl T i + 3) 16] = _ from (L.sh i l 2 (by decide)).pad, if_pos rfl, X_nil, pad_back l (o.len.2.2 i l), CharTwo.add_self_eq_zero]
  · rw [ev_add, (L.osh l 3 le_rfl).ev _ m, ww, low.d i l k m, o.d i l, dig_back _ m, CharTwo.add_self_eq_zero]
  · refine and_assoc.1 ⟨?_, sk _⟩
    simp only [ev_mul, ev_add, ww, ev_cst]
    by_cases g : t / 2 = 1 ∧ x.p ≠ 1
    · rw [if_pos g.1, ww, p0 g.2, zero_mul, zero_mul]; exact ⟨rfl, rfl⟩
    have y : ∀ k < 2, w (nameW t + k) = F.word (name (sl b.po (64 * t) 64)) k := fun k m => by
      obtain ⟨⟨t0, t1, t4, t5⟩, ti⟩ := of_decide_eq_true o.tie
      have p : t / 2 = 1 → _ := fun e => (if_pos (by omega)).mp ti
      have n := fun u => low.nf t u k m
      interval_cases t
      all_goals have c := fun {u v : Str} (e : u = v) => congrArg (F.word · k) e
      exacts [(n (by decide)).trans (c t0), (n (by decide)).trans (c t1), (n (by decide)).trans (c (p rfl).1), (n (by decide)).trans (c (p rfl).2),
        (low.a k m).1.trans (c t4), (low.a k m).2.trans (c t5)]
    have u : LaidStrings.Out a (cl T 6 + 4 + t) _ := (L.nm t l).out
    rw [show sl b.po (64 * t) 64 = sl (c1d b x) (64 + 64 * t) 64 by
      rw [c1d, ← List.append_assoc, sl, sl, ← List.drop_drop, List.drop_left' (by simp; omega), List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]] at y
    rw [u.ev _ (by decide), u.ev _ (by decide), u.ev _ (by decide), (name_back _).1, lin_XB, (name_back _).2, y 1 one_lt_two, ← (nameW t).add_zero, y 0 two_pos]
    exact ⟨(congrArg _ (CharTwo.add_self_eq_zero _)).trans (mul_zero _), (congrArg _ (CharTwo.add_self_eq_zero _)).trans (mul_zero _)⟩
end
open ApprovalRefRows
variable (e : AP) (pc : Str) (x : Stmt) (c : ℕ) (pl : ℕ → ℕ) (a : ℕ → St)
structure LaidA : Prop where
  tr : ∀ q < 37, PT (c + 7 * q) 2 4 e.o q (pl q) a
  rt : At (c + 259) 30 31 tRt (pc ++ (List.range 64).flatMap e.o.top) a
  c1 : At (c + 290) 0 30 (x.g * 2 ^ 36 + 2 ^ 32) (tw (e.key ++ x.m) (H (e.o.rt pc))) a
  m1 : At (c + 291) 44 31 (tMs 2) (x.m ++ e.m 1) a
  c2 : At (c + 336) 0 30 (2 * 2 ^ 32) (tw (H (e.c pc x.m x.g 0)) (H (msS 1 x.m (e.m 1)))) a
  m2 : At (c + 337) 12 31 (tMs 3) (x.m ++ e.m 2) a
  c3 : At (c + 350) 0 30 (3 * 2 ^ 32) (tw (H (e.c pc x.m x.g 1)) (H (msS 2 x.m (e.m 2)))) a
variable {e pc x c pl a} (o : AOk e pc x pl) (f : x.Fits) (lp : pc.length = 112)
include o f
theorem lensA : e.key.length = 32 ∧ (e.m 1).length = 6016 ∧ (e.m 2).length = 1616 ∧ x.m.length = 32 ∧ (e.key ++ x.m).length = 64 := by
  have u := o.len.1
  have v := f.2.1
  simp only [List.map_cons, List.cons.injEq, List.length_append] at v ⊢
  omega
include lp
theorem lay_laidA (c) : Lays c (c + 351) (e.lay pc x.m x.g pl) (LaidA e pc x c pl) := by
  have l := lensA o f
  have h := fun u v => tw_n (H_len u) (H_len v).le
  exact (((((((Lays.all (c + 7 * ·) 37 fun q m => lay_pt (n := 2) (c + 7 * q) (o.pt q m) (by rw [o.len.2.1 q m])).and
    (lay_at _ _ _ (by rw [List.length_append, (flat64 o.top).1]; omega)) rfl).and
    (lay_at _ _ _ (tw_n l.2.2.2.2 (H_len _).le)) rfl).and (lay_at _ _ _ (by rw [List.length_append]; omega)) rfl).and (lay_at _ _ _ (h _ _)) rfl).and
    (lay_at _ _ _ (by rw [List.length_append]; omega)) rfl).and (lay_at _ _ _ (h _ _)) rfl).imp rfl fun a ⟨⟨⟨⟨⟨⟨u1, u2⟩, u3⟩, u4⟩, u5⟩, u6⟩, u7⟩ => ⟨u1, u2, u3, u4, u5, u6, u7⟩
variable (L : LaidA e pc x c pl a)
include L
theorem LaidA.links {g r} (R : At g 30 31 tRt (pc ++ r) a) : Lks a (linksA c g) := by
  have l := lensA o f
  have h := fun u v => tw_le (H_len u) (H_len v)
  have cp : ∀ y, ∀ j < 4, lane (x.m ++ y) j = lane (tw (e.key ++ x.m) (H (e.o.rt pc))) (4 + j) := fun y j m => by
    rw [← (4 + j).zero_add, tw_l l.2.2.2.2 _ (by omega), lane_right _ l.1, lane_left _ (by omega)]
  refine Lks_app.2 ⟨Lks_rng.2 fun q m => (L.tr q m).lks (o.pt q m) rfl (by rw [o.len.2.1 q m]; decide), Lks_app.2 ⟨L.rt.fr rfl (by rw [List.length_append, (flat64 o.top).1]; omega),
    Lks_app.2 ⟨L.c1.caps, Lks_app.2 ⟨L.c1.link L.rt.out (by decide) fun j _ => tw_r l.2.2.2.2 j, Lks_app.2 ⟨R.copy L.rt (by decide) fun j m => by
      rw [j.zero_add, lane_left _ (by omega), lane_left _ (by omega)], Lks_rng.2 fun i m => ?_⟩⟩⟩⟩⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact Lks_app.2 ⟨L.m1.fr (k := 756) rfl (by rw [List.length_append]; omega), Lks_app.2 ⟨L.m1.copy L.c1 (by decide) (cp _), Lks_app.2 ⟨L.c2.fr rfl (h _ _),
      Lks_app.2 ⟨L.c2.link L.c1.out (by decide) (tw_l (H_len _)), L.c2.link L.m1.out (by decide) fun j _ => tw_r (H_len _) j⟩⟩⟩⟩
  · exact Lks_app.2 ⟨L.m2.fr (k := 206) rfl (by rw [List.length_append]; omega), Lks_app.2 ⟨L.m2.copy L.c1 (by decide) (cp _), Lks_app.2 ⟨L.c3.fr rfl (h _ _),
      Lks_app.2 ⟨L.c3.link L.c2.out (by decide) (tw_l (H_len _)), L.c3.link L.m2.out (by decide) fun j _ => tw_r (H_len _) j⟩⟩⟩⟩
variable {u W : ℕ → F} {p : ℕ → ℕ → F} (hW : ∀ k, W (4 * k + 2) = u k) (h : ApAlg u p (e.o.rt pc) (msS 1 x.m (e.m 1)) (msS 2 x.m (e.m 2)) fun q => frame 28 0 (e.o.col q))
include hW h
omit o f lp in
theorem LaidA.col {j} (l : j < 185) (w : ∀ k, W (4 * k + 3) = p j k) : (ApprovalRefRows.col c j).ev (xOf a) W + (ApprovalRefRows.msg c).ev (xOf a) W = 0 := by
  have s : ∀ q < 37, frame 28 0 (e.o.col q) = _ := fun q l => (L.tr q l).1.str.symm
  refine Eq.trans (congrArg₂ _ ?_ ?_).symm (h.c (j / 5) (by omega) (j % 5) (by omega))
  · rw [ApprovalRefRows.col, apOwn, s _ (by omega)]
    split
    · exact (ev_pack _ _ (by omega) (by omega)).symm
    · rw [ev_add, ev_mul, ev_a2, hW, ev_pack _ 2 (o := 318) rfl (by omega), ev_pack _ 2 (o := 302) rfl (by omega)]
  · simp only [ApprovalRefRows.msg, ev_add, ev_sum, ev_mul, ev_a5, w, Nat.div_add_mod]
    refine congrArg₂ _ (sum_congr rfl fun q y => sum_congr rfl fun r z => congrArg (· * _) (s q (mem_range.1 y) ▸ (ev_sy4 _ 2 (by have := mem_range.1 z; omega)).symm))
      (sum_congr rfl fun p _ => sum_congr rfl fun r y => congrArg (· * _) ?_)
    have := mem_range.1 y
    rw [apMsg, show msS 1 x.m (e.m 1) = _ from L.m1.str.symm, show msS 2 x.m (e.m 2) = _ from L.m2.str.symm]
    split_ifs at this ⊢
    exacts [(ev_pack _ _ (by omega) (by omega)).symm, (ev_wd _ _ 12 (by omega)).symm]
omit o f lp in
theorem LaidA.checks : ∀ z ∈ ApprovalRefRows.checks c, z.ev (xOf a) W = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  rw [show msS 1 x.m (e.m 1) = _ from L.m1.str.symm] at h1 h2 h3 h4 h5
  rw [show msS 2 x.m (e.m 2) = _ from L.m2.str.symm] at h5
  rw [show e.o.rt pc = _ from L.rt.str.symm] at h3
  have sf : ∀ {o n t}, o + n ≤ 376 → t * n ≤ 16 → 0 < t → (Ex.sum n fun j => ApprovalRefRows.fr c (o + j) (t * j)).ev (xOf a) W =
      ∑ j ∈ range n, kw (str a (c + 291) 44) (o + j) ^ 2 ^ (t * j) := fun x y z => (ev_sum _ _).trans (sum_congr rfl fun j l =>
    ev_fr (by have := mem_range.1 l; omega) ((Nat.mul_lt_mul_of_pos_left (mem_range.1 l) z).trans_le y))
  have s1 := fun o x => @sf o 16 1 x le_rfl one_pos
  simp only [Nat.one_mul] at s1
  simp only [ApprovalRefRows.checks, List.forall_mem_append, List.forall_mem_cons, mem_rng]
  refine ⟨fun s l => ⟨?_, ?_, ?_, nofun⟩, ?_, fun z l => ⟨?_, nofun⟩⟩
  · rw [ev_add, ev_m2 (by omega), sf (by omega) le_rfl (by decide)]; exact h1 s l
  · rw [ev_add, ev_m2 (by omega), s1 _ (by omega)]; exact h2 s l
  · rw [ev_add, ev_add, ev_m2 (by omega), s1 _ (by omega), ev_sum, sum_congr (f := fun i => Ex.ev _ _ _) rfl fun i m => by
      rw [ev_mul, ev_a2, hW, ev_wd _ _ 30 (by have := mem_range.1 m; omega)]]
    exact h3 s l
  · rw [ev_add, ev_add, ev_wd _ _ 12 (by omega), ev_a2, hW, ev_sum, sum_congr rfl fun i m => by rw [ev_mul, ev_a2, hW, ev_m2 (by have := mem_range.1 m; omega)]]
    exact h5
  · rw [ev_add, ev_mul, ev_m2 (by omega), ev_sum, ev_sum, sum_congr rfl fun i m => by rw [ev_mul, ev_cst, ev_m2 (by have := mem_range.1 m; omega)],
      sum_congr (f := fun i => Ex.ev _ _ _) rfl fun i m => by rw [ev_mul, ev_cst, ev_m2 (by have := mem_range.1 m; omega)]]
    exact h4 z l
theorem LaidA.rest (low : ApLow u x.as x.m x.g pl) : ∀ z ∈ ApprovalRefRows.rest c, z.ev (xOf a) W = 0 := by
  have l := lensA o f
  have ww : ∀ k, (a2 k).ev (xOf a) W = u k := hW
  simp only [ApprovalRefRows.rest, ApprovalRefRows.prow, List.forall_mem_append, mem_rng, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨fun q m => ⟨(L.tr q m).1.cut (by decide) fun b y _ => Nat.testBit_lt_two_pow ((val_lt _).trans_le ?_), fun j y => (L.tr q m).prow (o.pt q m) y ((ww _).trans ((low.pl q m).2.1 j y))⟩,
    fun q m k y => (L.tr q m).top (o.pt q m) L.rt lp o.top (by have := (low.pl q m).1; omega) (fun j v => (ww _).trans ((low.pl q m).2.2 j v)) y, ?_, fun k m => ?_, fun i m k y => ?_, ?_, L.checks hW h⟩
  · rw [o.len.2.1 q m, show 256 = 2 ^ 8 from rfl, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)
  · rw [ev_add, ev_add, ev_view, ev_cst, ww, low.g, add_assoc, pad_g _ (by have := f.1; omega), show X a [il (c + 290) 16] = _ from L.c1.pad, lin_XB, X_nil,
      CharTwo.add_self_eq_zero]
  · rw [ev_add, L.c1.wd _ (by omega), ww, low.m k m, lin_XB, F.word, F.word, ← (2 * (2 + k)).zero_add, Nat.add_assoc, tw_l l.2.2.2.2 _ (by omega), tw_l l.2.2.2.2 _ (by omega),
      Nat.mul_add, Nat.add_assoc, lane_right _ l.1, lane_right _ l.1, CharTwo.add_self_eq_zero]
  · have t : LaidStrings.Out a (ApprovalRefRows.cl c i) (H (e.c pc x.m x.g i)) := by
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      exacts [L.c1.out, L.c2.out, L.c3.out]
    rw [ev_add, t.ev _ y, ww, low.d i m k y, o.d i m, dig_back _ y, CharTwo.add_self_eq_zero]
  · rw [L.m1.wd _ (by decide)]
    refine lin_zero fun b m y => (tab_get _ m).trans (if_neg fun v => ?_)
    rw [bit_word _ _ m, bit_zero (o := 32 + 3588) (k := 12) (by rw [← o.len.2.2, sl, ← List.drop_drop, List.drop_left' l.2.2.2.1, sl]) (by omega) (by omega)] at y
    cases y
end LaidStringsModel
open SealFront LaidStringsModel ReferenceRows
attribute [local irreducible] GW.w5 in
theorem GP.hints_get (b : GP) (x : Stmt) (T : Tables) (G : GW) {q} (l : q < 40) : (b.hints x T G)[q]! = phiInv (∑ j ∈ range T.ns, sym (frame 28 0 (b.o.col q)) (32 + 2 * j) * G.w[T.PC + 64 * T.NB * q + (8 + j)]! +
    (∑ k ∈ range 7008, sym (b.ms x 6) (32 + 2 * k) * G.p q k + ∑ k ∈ range 640, kw (b.ms x 1) k * G.p q (7008 + k))) := by
  have p : ∀ k : ℕ, (G.w5 (tab 40 fun j => if j = q then 1 else 0))[k]! = G.p q k := fun k => by
    rw [GW.w5_get, sum_eq_single_of_mem q (mem_range.2 l) fun j m n => by rw [tab_get _ (mem_range.1 m), if_neg n, zero_mul], tab_get _ l, if_pos rfl, one_mul]
  simp only [hints, tab_get _ l, sum_eq, p]
  exact congrArg (phiInv <| _ + ·) (congrArg₂ _ (sum_congr rfl fun k m => by rw [tab_get _ (mem_range.1 m)]) (sum_congr rfl fun k m => by rw [tab_get _ (mem_range.1 m)]))
/-- The strings b, e of item i meet V's words. -/
def LaidWords (fl : Files Lib) (i : Item) (b : GP) (e : AP) : Prop := let T := fl.tb; let G := T.gw T.pre i; let x := i.st
  (x.Fits ∧ T.okW i) ∧ GOk b x T ((i.pl T)[·]!) ∧ Alg T (G.w[·]!) (b.c x 0) (b.o.rt b.pc) (b.ms x) ∧
    (∀ q < 40, ColOk T (fun j => G.w[T.PC + 64 * T.NB * q + j]!) (G.p q) (b.ms x 1) (b.ms x 6) (frame 28 0 (b.o.col q))) ∧
    (i.pair → (x.as.length = 180 ∧ i.ac.length = 1454) ∧ AOk e b.pc x ((apPlaces (i.ac.drop 1232))[·]!) ∧ let W := fl.x.ap.words x.as x.m x.g i.ac
      ApAlg (W.a2[·]!) W.p5 (e.o.rt b.pc) (msS 1 x.m (e.m 1)) (msS 2 x.m (e.m 2)) fun q => frame 28 0 (e.o.col q))
attribute [local irreducible] Tables.gw ApTab.words GW.w5 ApW.a5 Tables.pre Tables.ok Prog.wf GP.hints GP.lay AP.lay Tables.okW SealFront.covers PFile.covered ReferenceRows.rest ApprovalRefRows.rest LaidStrings.rows viewOf in
theorem lay_item {fl : Files Lib} (ok : fl.Full) {i b d} (h : LaidWords fl i b d) : let G := if i.pair then fl.x.pair else fl.x.full
    Lays 0 G.P.ncall (layOf fl.tb i b d) fun a => Item0 fl.W G i a 0 := by
  obtain ⟨⟨-, f3⟩, ⟨x1, x2, x3⟩, ⟨a1, a2, a3⟩, a4⟩ := ok
  obtain ⟨⟨f, ow⟩, o, al, co, ap⟩ := h
  simp only [Files.fixedCoins, Files.agree3, Bool.and_eq_true] at f3 a4
  have low := Tables.low ow
  have g : ∀ j < 1447, j ≠ 33 → (fl.tb.gw fl.tb.pre i).w[j]! = rawAt i.st (i.pl fl.tb) j := fun j l e =>
    (Tables.gw_low _ (l.trans_le fl.tb.PC_ge)).trans (if_pos ⟨l, e⟩)
  have n3 : fl.tb.NP3 ≤ 1024 := by simp only [PFile.fixedOk, Bool.and_eq_true, decide_eq_true_eq] at x1; exact x1.1.1.1.1.1.2
  have c := lay_laid o f ((b.hints i.st fl.tb (fl.tb.gw fl.tb.pre i))[·]!)
  have eh := fun q => b.hints_get i.st fl.tb (fl.tb.gw fl.tb.pre i) (q := q)
  have k := fun {P fw a} fx ag fd ad (L : Laid b i.st fl.tb _ ((b.hints i.st fl.tb (fl.tb.gw fl.tb.pre i))[·]!) a) => @rows_back P fw fl.fa fl.tb i.pair a (fl.W i) fx ag fd ad
    (fun j k v => by rw [Files.W, if_pos (by omega), if_neg (by omega)])
    (fun j k v => by rw [Files.W, if_neg (by omega), if_pos (by omega)]; split; exacts [if_neg (by have := v ‹_›; omega), rfl])
    (fun q l => L.col (fl.W0 i q) l (fun k => by rw [Files.W, if_pos (by omega), if_pos (by omega), Nat.sub_zero, show (4 * k + 1) / 4 = k by omega]) (eh q l))
    (fun j => L.rest o f (fl.W0 i j) low (fun e => by
      rw [g _ (by omega) (by omega), rawAt, show i.st.p = 0 by have := f.1; omega]; rfl) (fun q l => by rw [eh q l]; exact co q l) al n3)
    (fun j => L.more o f (fl.W0 i j) (fun k l => by
      rw [g _ (by omega) (by omega), rawAt]; simp (disch := omega) only [if_neg, if_pos, Nat.add_sub_cancel_left]) low.p) (L.links o f)
  have d1 := f3.1.2
  have d2 := f3.2
  simp only [PFile.fixedLaid, Bool.and_eq_true, beq_iff_eq, if_true, Bool.false_eq_true, if_false] at d1 d2
  simp only [Item0, Nat.zero_add, layOf]
  cases e : i.pair <;> simp only [e, if_true, Bool.false_eq_true, if_false, List.append_nil] at k ⊢
  · exact c.imp d2.2.1.1.symm fun a L => k x2 a2 f3.2 (fun x w => (a4 x w).2) L nofun
  · obtain ⟨⟨la, lc⟩, od, ad⟩ := ap e
    have lp := o.len.1.2.2
    have lw := ApprovalWords.low fl.x.ap i.st.g ⟨la, (lensA od f).2.2.2.1, lc⟩
    rw [show ((apPlaces (i.ac.drop 1232)).getD · 0) = ((apPlaces (i.ac.drop 1232))[·]!) from funext fun q => by simp] at lw
    exact (c.and (lay_laidA od f lp _) rfl).imp d1.2.1.1.1.symm fun a ⟨L, M⟩ => k x1 a1 f3.1.2 (fun x w => (a4 x w).1) L fun _ =>
      ⟨⟨x3, a3, M.links od f lp L.rt⟩, fun j l => M.col (W2' e _) ad l fun k => by
        rw [Files.W, if_neg (by omega), if_pos (by omega), if_pos e, if_pos (by omega), Nat.add_sub_cancel_left, show (4 * k + 3) / 4 = k by omega],
      fun j => M.rest od f lp (W2' e j) ad lw⟩
end ByteValidator
#print axioms ByteValidator.lay_item
