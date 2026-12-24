import HiddenChildCommitment.VerifierText
import LedgerRules.ChildRowsAccept
import HiddenChildCommitment.HiddenChildSlice
/-! Rows of the leaf => the child's verifier accepts. The verifier is the tree of the text: its schedule, then ONE test, that the arithmetic rows have a solution on the transcript. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.IndexedVerifierText
open TowerField TowerProofs Classical
open Leaf hiding Out
open TowerProofs.CellExtract
open CompiledCircuits.HiddenVerifierText hiding Qr Ix Sp Text tg colR node gpR nr walk check Tree route reads sqw go hf Sub zin pack gate call_ok node_ok col_ok climb Ok qr_ok reads_ex go_ex rows_ex Gp last ht idF blks shape hb bits
open Rows (In Out)
abbrev Tree := IOP (List K) Cell (List K) Bd
def hb : List (Option Bool) → ℕ
  | [] => 0 | some true :: s => hb s + 3 | some false :: s => hb s + 1 | none :: _ => 1
def idF : List Gp → Kv
  | [] => [] | .tri _ _ p q r :: s => (p, .twoPow 64 (ht s + 2)) :: (q, .twoPow 64 (ht s + 1)) :: (r, .twoPow 64 (ht s)) :: idF s | .one b :: s => lb (ht s) b ++ idF s | .cap c :: _ => [(c, 1)]
def bits (x : ℕ) : List Gp → Bd
  | [] => [] | .tri _ _ p q r :: s => let k := x / 2 ^ ht s % 8; (p, .ofNat 64 (k / 4)) :: (q, .ofNat 64 (k / 2 % 2)) :: (r, .ofNat 64 (k % 2)) :: bits x s
  | .one b :: s => (256 * b + 167, lf (x / 2 ^ ht s % 2)) :: bits x s | .cap c :: _ => [(c, .ofNat 64 (x % 2))]
def dg (k : ℕ) : ℕ := if k % 4 = 3 then 5 else k / 4
def route (l J x : ℕ) : List (Option Bool) → ℕ → List (K × Bool) → List (K × Bool)
  | [], _, r | none :: _, _, r => r
  | some true :: s, G, r => route l J x s (G + 1) ((tg 5 l (2 * G + 1) (J + x % 2 ^ hb s), false) :: (tg 5 l (2 * G) (J + (2 ^ hb s * dg (x / 2 ^ hb s % 8) + x % 2 ^ hb s)), false) :: r)
  | some false :: s, G, r => route l J x s (G + 1) ((tg 5 l (2 * G) (J + x % 2 ^ hb s), false) :: r)
def slF (x b : ℕ) : List (Option Bool) → ℕ → ℕ
  | [], _ => 0
  | c :: s, G => let y := x / 2 ^ hb s; if b = 2 * G then (if c = some true then lo (y % 8) else y % 2) else if b = 2 * G + 1 then min 2 (y % 8) else slF x b s (G + 1)
def ct (l i : ℕ) : ℕ → List (K × Bool)
  | 0 => [] | a + 1 => (tg 4 l a i, true) :: ct l i a
def lv (t : K) : ℕ := t.toNat / 68719476736 % 16
def bd (q : Qr × ℕ × ℕ) : Bd := bits q.2.1 q.1.gs ++ q.1.os.zipIdx.map fun o => (o.1, .ofNat 64 (q.2.2 / 2 ^ (o.2 * 1) % 2 ^ 1))
def pad (n : ℕ) (w : List K) : List K := (w ++ List.replicate n 0).take n
def reads (l d n : ℕ) : List (Qr × ℕ × ℕ) → Bd → (Bd → Tree) → Tree
  | [], a, k => k a
  | q :: r, a, k => .read l (q.2.1 + 2 ^ d * q.1.j) fun w => reads l d n r (a ++ q.1.cols.zip (pad n w) ++ bd q) k
/-- masked position and masked-off bits of each query -/
def pos (s : Sp) (d jm : ℕ) (μ : K) (W : List K) : List (Qr × ℕ × ℕ) := s.ix.zipIdx.flatMap fun x => let c := W.getD x.2 0; let n := x.1.qs.length; let y := c &&& kmul (μ ^^^ .ofNat 64 (2 ^ d - 2 ^ jm)) (rp n d)
  x.1.qs.zipIdx.map fun q => (q.1, y.toNat / 2 ^ (q.2 * d) % 2 ^ d, ((c &&& .ofNat 64 (2 ^ (n * d) - 1)) ^^^ y).toNat / 2 ^ (q.2 * d) % 2 ^ d)
def sqw (s : Sp) (c : Cell) : List K := s.sq.zipIdx.flatMap fun q => let y := c (.ofNat _ (q.2 + 1)); y.lo.l ++ y.hi.l
variable (t : Text) (A : (ℕ → K) → Prop)
noncomputable def go : List Sp → K → Bd → Tree
  | [], _, a => if ∃ σ, On σ a ∧ σ t.mc &&& .ofNat 64 (2 ^ 64 - 2 ^ t.jm) = 0#64 ∧ A σ then .ret a else .rej
  | s :: l, μ, a => .send 8 fun m => let m := pad 8 m; let d := t.dp s.l; let μ := if s.b = t.mb then m.getD t.mi 0 else μ
    let k := fun c : Cell => if (c 0).hi.d &&& .ofNat 64 (2 ^ s.g - 1) = 0#64 then reads s.l d (t.nw s.l) (pos s d t.jm μ (sqw s c))
      (a ++ (List.range' (256 * s.b + 168) 8).zip m ++ (if s.hi then (List.range' (256 * s.b + 180) 4).zip (c 0).hi.l else []) ++ (s.sq.flatMap outs).zip (sqw s c)) (go l μ) else .rej
    if s.cm = 0 then .coin 0 k else .commit 0 (.coin 0 k)
def sl (u c : K) : ℕ := if kd u = 1 then (if kd c = 1 then 0 else 1 + (if t.dp (lv c) % 3 = 0 then ix c / 2 ^ t.dp (lv c) else ix c) % 2) else if kd u = 4 then 0 else slF (ix c) (jx u) (shape (t.dp (lv u))) 0
@[reducible] def hf : HF := ⟨sl t, fun _ _ a b => (if_pos a).trans (if_pos b), dd (t.fd.getD · 0) 0, fun n => (t.sp.map (·.cm)).getD n 0, t.nw, fun l i => if t.dp l % 3 = 0 then i / 2 ^ t.dp l / 2 else i / 2 ^ t.dp l,
  fun l i => route l (2 ^ t.dp l * (i / 2 ^ t.dp l)) i (shape (t.dp l)) 0 (ct l i (t.nc l + 1))⟩
/-- what is asked of a log of calls: those on the slice are in B -/
def Sub (Lg : Calls) (B : In × Out → Prop) : Prop := ∀ u k p q lo hi, Lg u 0x1b00000040 k p q lo hi → u.toNat / 281474976710656 = rung(0x332, 0x334) → B (⟨cv k, cT u, cv p, cv q⟩, ⟨cv lo, cv hi⟩)
def zin (σ : ℕ → K) (b : ℕ) : In := ⟨dd σ (256 * b + 176), cT (σ (256 * b + 166)), dd σ (256 * b + 168), dd σ (256 * b + 172)⟩
variable {σ : ℕ → K} {t A}
theorem on_pad : ∀ (c : List ℕ) n, On σ (c.zip (pad n ((c.map σ).take n))) := fun c n e m => by
  obtain ⟨i, h, rfl⟩ := List.getElem_of_mem m; simp [pad] at h; simp [pad, List.getElem_append_left, h]
theorem eqL_ok {a b} : Holds σ (eqL a b) ↔ ev σ a = ev σ b := by simp [Holds, eqL, dot, xz, ev_app]
theorem pack {α} (d) (f : α → Kv) : ∀ (qs : List α) k, (k + qs.length) * d ≤ 64 → (∀ q ∈ qs, (ev σ (f q)).toNat < 2 ^ d) → ∃ N < 2 ^ (qs.length * d), (ev σ (pk d f qs k)).toNat = 2 ^ (k * d) * N ∧
    ∀ i q, qs[i]? = some q → N / 2 ^ (i * d) % 2 ^ d = (ev σ (f q)).toNat
  | [], _, _, _ => ⟨0, Nat.two_pow_pos _, rfl, nofun⟩
  | q :: l, k, h, b => by
    obtain ⟨N, v, e, u⟩ := pack d f l (k + 1) (by rwa [add_right_comm]) fun _ m => b _ (.tail _ m)
    have c := b q (.head _)
    refine ⟨(ev σ (f q)).toNat + 2 ^ d * N, by have := Nat.mul_le_mul_left (2 ^ d) (Nat.succ_le_of_lt v); rw [List.length_cons, add_mul, one_mul, pow_add, mul_comm (2 ^ _) (2 ^ d)]; rw [Nat.mul_succ] at this; omega, ?_, fun i y m => ?_⟩
    · rw [pk, List.zipIdx_cons, List.flatMap_cons, ev_app, ev_scl, kmul_comm, BitVec.toNat_xor, ← pk, e, shl _ d _ c (show k * d + d ≤ 64 by simp only [List.length_cons, add_mul, one_mul] at h; omega), Nat.xor_comm, xa (by rw [add_mul, one_mul, pow_add]; exact Nat.mul_lt_mul_of_pos_left c (Nat.two_pow_pos _))]; ring
    · cases i with
      | zero => cases m; simp [Nat.mod_eq_of_lt c]
      | succ i => rw [add_mul, one_mul, add_comm _ d, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos d), Nat.div_eq_of_lt c, zero_add]; exact u i y m
theorem b3_ok {p q r} (h : ∀ x ∈ b3 p q r, Holds σ x) : Bit (ev σ p) ∧ Bit (ev σ q) ∧ Bit (ev σ r) := by
  simp only [b3, List.forall_mem_cons, holds_prs, dot_fx, ev_add, BitVec.xor_zero, List.map_cons, List.map_nil, dotF, fadd, fmul, List.getD_nil, BitVec.ofNat_eq_ofNat] at h
  generalize ev σ p = p, ev σ q = q, ev σ r = r at *
  obtain ⟨a, b, c, -⟩ := h; rw [kmul_comm r q, BitVec.xor_self] at a b; rw [kmul_comm q p, BitVec.xor_self] at b; simp only [BitVec.xor_zero, BitVec.zero_xor] at a b
  rw [← b, kmul_comm r p, BitVec.xor_comm (kmul p _), BitVec.xor_assoc (kmul q _), BitVec.xor_self, BitVec.xor_zero] at c
  exact ⟨(kmul_idem _).1 a.symm, (kmul_idem _).1 ((BitVec.xor_left_inj _).1 c.symm), (kmul_idem _).1 b.symm⟩
theorem tx {k a b d j} {u y : K} (e : u ^^^ tg k a b 0 = y ^^^ .ofNat 64 (2 ^ d * j)) (h : k < 16 ∧ a < 16 ∧ b < 256) (l : y.toNat < 2 ^ d) (n : 2 ^ d * j + 2 ^ d ≤ 2 ^ 32) : u = tg k a b (2 ^ d * j + y.toNat) := by
  rw [show u = tg k a b 0 ^^^ (.ofNat 64 (2 ^ d * j) ^^^ y) by rw [BitVec.xor_comm _ y, ← e, BitVec.xor_comm u, ← BitVec.xor_assoc]; simp]
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_xor, BitVec.toNat_xor, BitVec.toNat_ofNat (2 ^ d * j), Nat.mod_eq_of_lt (by omega), xa l, show (tg k a b 0).toNat = _ from tg_nat (by omega), show (tg k a b _).toNat = _ from tg_nat (by omega), zero_add, add_comm _ (4294967296 * _)]
  exact xa (i := 32) (by omega)
theorem tgs {k a b i} (h : k < 16 ∧ a < 16 ∧ b < 256 ∧ i < 4294967296) : ix (tg k a b i) = i ∧ jx (tg k a b i) = b ∧ kd (tg k a b i) = k ∧ lv (tg k a b i) = a :=
  have := ix_tg h; ⟨this.1, this.2.1, this.2.2.1, by rw [lv, show (tg k a b i).toNat = _ from tg_nat h]; omega⟩
theorem dig {d h n j y} (a : h + n ≤ d) : (2 ^ d * j + y) / 2 ^ h % 2 ^ n = y / 2 ^ h % 2 ^ n := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le a; rw [pow_add, pow_add, mul_assoc, mul_assoc, Nat.mul_add_div (Nat.two_pow_pos _), Nat.mul_add_mod]
variable {Lg B} (hL : Sub Lg B) (one : σ 168 = 1#64)
theorem andF_ok {b x y z} (bk : BK Lg (RowChecker.blk σ b)) (h : ∀ q ∈ andF b x y z, Holds σ q) : ev σ z = σ x &&& ev σ y := by
  simp only [andF, List.forall_mem_cons, eqL_ok, ev_vr] at h; rw [h.2.2.1, ← h.1, ← h.2.1]; exact bk.2.2.2.2.2
include hL
theorem gate {b k a j i u} (bk : BK Lg (RowChecker.blk σ b)) (e : σ (256 * b + 166) = tg k a j i) (f : σ (256 * b + 167) = u) (g : u.getLsbD 56 = true ∧ u &&& 0xff000000ff = 0x1b00000040) (bd : k < 16 ∧ a < 16 ∧ j < 256 ∧ i < 4294967296) :
    Is (zin σ b) (tg k a j i) ∧ ∃ y, B (zin σ b, ⟨dd σ (256 * b + 184), y⟩) ∧ (u.getLsbD 63 = true → y = dd σ (256 * b + 180)) := by
  subst f; obtain ⟨y, m, n⟩ := bk.1 g.1
  have i : Is (zin σ b) (tg k a j i) := ⟨congrArg cT e, (ix_tg bd).2.2.2⟩
  rw [show RowChecker.blk σ b 167 &&& _ = _ from g.2] at m
  exact ⟨i, cv y, hL _ _ _ _ _ y m i.sl.2, fun x => congrArg cv (n x).symm⟩
theorem node_ok {l u i b v s w c r} (bk : BK Lg (RowChecker.blk σ b)) (e : σ (256 * b + 166) = tg 5 l u i) (h : ∀ i < 4, σ (256 * b + 180 + i) = σ (256 * v + 184 + i)) (f : σ (256 * b + 167) = lf s) (n : s < 3) (bd : l < 16 ∧ u < 256 ∧ i < 4294967296)
    (o : kd c.1 = 4 ∨ jx c.1 < u) (z : slF (ix c.1) u (shape (t.dp l)) 0 = s) (p : (hf t).Pa B (c :: r) w (dd σ (256 * v + 184))) : (hf t).Pa B ((tg 5 l u i, false) :: c :: r) w (dd σ (256 * b + 184)) := by
  obtain ⟨j, y, m, -⟩ := gate hL bk e f (by clear z; interval_cases s <;> decide) ⟨by omega, bd⟩
  have q := tgs (k := 5) ⟨by omega, bd⟩
  refine HF.Pa.next (t := (_, false)) (y := ⟨_, y⟩) j (by rw [q.2.2.1]; omega) (fun x => by rw [x, q.2.1, q.2.2.1] at o; omega) m ?_
  have g : ∀ j < 4, σ (256 * b + 180 + j) = σ (256 * b + Block.inW (4 * s) + j) := fun j c => by
    clear z; have := bk.2.1 (4 * s + j) (by omega) (by rw [RowChecker.blk, f]; interval_cases s <;> interval_cases j <;> decide)
    interval_cases s <;> interval_cases j <;> exact this
  simp only [sl, q, z, Nat.reduceEqDiff, if_false]
  rw [← dd_eq h, dd_eq g] at p; clear z; interval_cases s <;> exact p
include one
theorem call_ok {b k a j i hi} (bk : BK Lg (RowChecker.blk σ b)) (h : ∀ q ∈ call b (tg k a j i) hi, Holds σ q) (bd : k < 16 ∧ a < 16 ∧ j < 256 ∧ i < 4294967296) :
    Is (zin σ b) (tg k a j i) ∧ ∃ y, B (zin σ b, ⟨dd σ (256 * b + 184), y⟩) ∧ (hi = true → y = dd σ (256 * b + 180)) := by
  simp only [call, List.forall_mem_cons, cst_ok one] at h
  exact (gate hL bk h.1 h.2.1 (by cases hi <;> decide) bd).imp_right (·.imp fun _ x => ⟨x.1, fun e => x.2 (by subst e; decide)⟩)
omit hL in
theorem ev_tf (b k) : ev σ (tf b k) = σ (256 * b + 166) ^^^ k := by simp [tf, ev_cons, one]
section
variable {l j : ℕ} (bl : l < 16) (bj : 2 ^ t.dp l * j + 2 ^ t.dp l ≤ 2 ^ 32)
include bl bj
theorem col_ok {p} {x : K} (e : ev σ p = x ^^^ .ofNat 64 (2 ^ t.dp l * j)) (lx : x.toNat < 2 ^ t.dp l) : ∀ cs a v w, (hf t).Pa B (ct l (2 ^ t.dp l * j + x.toNat) (a + 1)) w (dd σ (256 * v + 184)) → (∀ q ∈ colR l p cs a v, Holds σ q) → (∀ b ∈ cs, BK Lg (RowChecker.blk σ b)) → a + cs.length < 256 →
    (hf t).Pa B (ct l (2 ^ t.dp l * j + x.toNat) (a + cs.length + 1)) (w ++ (cs.flatMap fun b => List.range' (256 * b + 168) 8).map σ) (dd σ (256 * cs.getLastD v + 184))
  | [], _, _, _, c, _, _, _ => by simpa using c
  | b :: r, a, v, w, c, h, k, n => by
    simp only [colR, List.forall_mem_append, List.forall_mem_cons, eqs_ok, List.length_cons, eqL_ok, cst_ok one, ev_tf one, e] at h n
    obtain ⟨i, y, m, -⟩ := gate hL (k b (.head _)) (tx h.2.1 (by omega) lx bj) h.2.2.1 (by decide) (by omega)
    have q := fun a h => tgs (k := 4) (a := l) (b := a) (i := 2 ^ t.dp l * j + x.toNat) ⟨by omega, bl, h, by omega⟩
    have := col_ok e lx r (a + 1) b _ (HF.Pa.next (t := (_, true)) (y := ⟨_, y⟩) i (by rw [(q _ (by omega)).2.2.1]; omega) (fun x => by have := congrArg jx x; rw [(q _ (by omega)).2.1, (q _ (by omega)).2.1] at this; omega) m
      (by simp only [sl, q (a + 1) (by omega), Nat.reduceEqDiff, if_false, if_true]; exact dd_eq h.1 ▸ c)) h.2.2.2 (fun _ m => k _ (.tail _ m)) (by omega)
    rw [List.getLastD_cons, List.length_cons, ← add_assoc, add_right_comm a, List.flatMap_cons, List.map_append, ← List.append_assoc]; exact this
theorem climb {w z} (ez : ev σ z = .ofNat 64 (2 ^ t.dp l * j)) : ∀ gs G v tp, (∀ q ∈ gpR l z gs G v tp, Holds σ q) → (∀ b ∈ blks gs, BK Lg (RowChecker.blk σ b)) → G + ht gs ≤ 64 ∧ ht gs ≤ t.dp l →
    (∀ y b, 2 * G ≤ b → slF y b (shape (t.dp l)) 0 = slF y b (gs.map Gp.t) G) → hb (gs.map Gp.t) = ht gs ∧ (ev σ (idF gs)).toNat < 2 ^ ht gs ∧ ev σ tp = ev σ (idF gs) ^^^ .ofNat 64 (2 ^ t.dp l * j) ∧
    ∀ x, x % 2 ^ ht gs = (ev σ (idF gs)).toNat → On σ (bits x gs) ∧ ∀ (c : K × Bool) r, ix c.1 = 2 ^ t.dp l * j + x % 2 ^ ht gs ∧ (kd c.1 = 4 ∨ jx c.1 < 2 * G) ∧ kd c.1 ≠ 1 ∧ lv c.1 = l → (hf t).Pa B (c :: r) w (dd σ (256 * v + 184)) →
      let ρ := route l (2 ^ t.dp l * j) x (gs.map Gp.t) G (c :: r); (hf t).Pa B ρ w (dd σ (256 * last gs v + 184)) ∧ ∃ c ∈ ρ.head?, (capb gs).elim (ix c.1 = 2 ^ t.dp l * j) (fun b => Bit (σ b) ∧ ix c.1 = 2 ^ t.dp l * j + (σ b).toNat) ∧ kd c.1 ≠ 1 ∧ lv c.1 = l
  | [], _, _, _, h, _, _, _ => ⟨rfl, one_pos, by simpa [idF, ← ez] using eqL_ok.1 (h _ (.head _)), fun _ _ => ⟨nofun, fun c _ a p => ⟨p, c, rfl, by simpa [ht, capb, Nat.mod_one] using a.1, a.2.2⟩⟩⟩
  | .cap c :: _, _, _, _, h, _, _, _ => by
    simp only [gpR, List.forall_mem_cons, eqL_ok, holds_mul, ev_vr, kmul_idem, ev_cons, ez, BitVec.ofNat_eq_ofNat, one_kmul] at h
    simp only [idF, ev_cons, ev_nil, BitVec.ofNat_eq_ofNat, one_kmul, BitVec.xor_zero, ht, pow_one]
    exact ⟨rfl, by rcases h.2.1 with e | e <;> rw [e] <;> decide, h.1, fun x e => ⟨by simp [On, bits, e], fun a _ o p => ⟨p, a, rfl, ⟨h.2.1, e ▸ o.1⟩, o.2.2⟩⟩⟩
  | .tri u y p q r :: s, G, v, tp, h, k, n, F => by
    simp only [gpR, List.forall_mem_append, List.forall_mem_cons, blks, ht, holds_mul, ev_cons, ev_nil, ev_vr, one_kmul, BitVec.xor_zero, one, kmul_one, BitVec.ofNat_eq_ofNat, eqL_ok, eqs_ok, ev_app, lb, ev_scl] at h k n
    obtain ⟨⟨⟨⟨⟨s1, s2, s3, s4, -⟩, b⟩, n1⟩, n2⟩, h⟩ := h
    have b := b3_ok b; simp only [ev_vr] at b; obtain ⟨bp, bq, br⟩ := b
    obtain ⟨e0, e1, e3, e2⟩ := climb ez s (G + 1) y _ h k.2.2 (by omega) fun y b c => (F y b (by omega)).trans ((if_neg (by omega)).trans (if_neg (by omega)))
    obtain ⟨f, g⟩ := sel bp bq br s1 (s1 ▸ s2)
    have lt : ∀ {z : K}, Bit z → z.toNat ≤ 1 := by rintro _ (rfl | rfl) <;> decide
    have t1 := top (by omega) br e1; have := Nat.mul_le_mul_left (2 ^ ht s) (lt br); have := Nat.mul_le_mul_left (2 ^ (ht s + 1)) (lt bq)
    have t2 := top (h := ht s + 1) (by omega) bq (t1.trans_lt (by omega)); have t3 := top (h := ht s + 2) (by omega) bp (t2.trans_lt (by rw [t1, pow_add _ _ 2]; omega))
    have ee : (ev σ (idF (.tri u y p q r :: s))).toNat = (ev σ (idF s)).toNat + 2 ^ ht s * (4 * (σ p).toNat + 2 * (σ q).toNat + (σ r).toNat) := t3.trans (by rw [t2, t1]; ring)
    rw [ee]; clear t1 t2 t3 ee; generalize 4 * (σ p).toNat + 2 * (σ q).toNat + (σ r).toNat = κ at f g
    refine ⟨congrArg (· + 3) e0, by have := Nat.mul_le_mul_left (2 ^ ht s) (Nat.le_of_lt_succ g.2.2.2); rw [ht, pow_add]; omega, by simp only [s4, e3, idF, ev_cons, BitVec.xor_assoc], fun x e => ?_⟩
    have e' := e; rw [ht, pow_add, Nat.mod_mul] at e
    obtain ⟨e, c⟩ := Coin.ix (Nat.mod_lt _ (Nat.two_pow_pos _)) e1 e
    have e : x / 2 ^ ht s % 8 = κ := e
    refine ⟨by simpa only [On, bits, List.forall_mem_cons, e] using ⟨g.1, g.2.1, g.2.2.1, (e2 x c).1⟩, fun a ρ o z => ?_⟩
    simp only [List.map_cons, Gp.t, route, e0, e, c, last, capb]
    have dk : ∀ κ < 8, (kmul (lf (up κ) ^^^ v0) i1).toNat = dg κ ∧ dg κ < 8 ∧ min 2 (dg κ % 8) = up κ := by decide +kernel
    have dk := dk κ g.2.2.2; have pw := Nat.pow_le_pow_right two_pos n.2; have := Nat.mul_le_mul_left (2 ^ ht s) (Nat.le_of_lt_succ dk.2.1); rw [pow_add] at pw
    have ul : (kmul (kmul (σ (256 * y + 167) ^^^ v0) i1) (.twoPow 64 (ht s)) ^^^ ev σ (idF s)).toNat = 2 ^ ht s * dg κ + (ev σ (idF s)).toNat := by rw [BitVec.toNat_xor, kmul_comm, f.2.1, shl _ 3 _ (dk.1 ▸ dk.2.1) (by omega), dk.1, xa e1]
    rw [e3, ev_tf one, ← BitVec.xor_assoc] at s3; rw [ev_tf one] at e3
    have q1 := tgs (k := 5) (a := l) (b := 2 * G) (i := 2 ^ t.dp l * j + (2 ^ ht s * dg κ + (ev σ (idF s)).toNat)) (by omega)
    have q2 := tgs (k := 5) (a := l) (b := 2 * G + 1) (i := 2 ^ t.dp l * j + (ev σ (idF s)).toNat) (by omega)
    refine (e2 x c).2 _ _ (by simp only [q2, c, true_and, and_true]; omega) (node_ok hL k.2.1 (tx e3 (by omega) (by omega) bj) n2 f.2.1 f.2.2.2 (by omega) (by simp only [q1]; omega) ?_ (node_ok hL k.1 (ul ▸ tx s3 (by omega) (by omega) bj) n1 f.1 f.2.2.1 (by omega) o.2.1 ?_ z))
    · rw [F _ _ (by omega), q1.1]; simp only [List.map_cons, slF, e0, Nat.add_eq_left, one_ne_zero, if_false, if_true]
      rw [show _ % 8 = _ % 8 from dig (n := 3) n.2, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt e1]; exact dk.2.2
    · rw [F _ _ le_rfl, o.1, e']; simp only [List.map_cons, slF, e0, if_true, Gp.t]
      rw [show _ % 8 = _ % 8 from dig (n := 3) n.2, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt e1, zero_add, Nat.mod_eq_of_lt g.2.2.2]
  | .one b :: s, G, v, tp, h, k, n, F => by
    simp only [gpR, List.forall_mem_append, List.forall_mem_cons, blks, ht, holds_mul, ev_cons, ev_nil, one_kmul, BitVec.xor_zero, one, kmul_one, BitVec.ofNat_eq_ofNat, kmul_eq_zero, BitVec.xor_eq_zero_iff, eqL_ok, eqs_ok, ev_app] at h k n
    obtain ⟨e0, e1, e3, e2⟩ := climb ez s (G + 1) b _ h.2 k.2 (by omega) fun y b c => (F y b (by omega)).trans ((if_neg (by omega)).trans (if_neg (by omega)))
    obtain ⟨κ, f, g, c⟩ : ∃ κ < 2, σ (256 * b + 167) = lf κ ∧ kmul (σ (256 * b + 167) ^^^ v0) i1 = .ofNat 64 κ := by rcases h.1.1.1 with e | e <;> rw [e] <;> decide +kernel
    have ee : (ev σ (idF (.one b :: s))).toNat = (ev σ (idF s)).toNat + 2 ^ ht s * κ := by
      simp only [idF, lb, ev_app, ev_scl, ev_cons, ev_nil, one, BitVec.ofNat_eq_ofNat, one_kmul, kmul_one, BitVec.xor_zero, c]
      rw [kmul_comm, top (by omega) (by interval_cases κ <;> simp [Bit]) e1, add_comm]; interval_cases κ <;> rfl
    rw [ee]
    refine ⟨congrArg (· + 1) e0, by have := Nat.mul_le_mul_left (2 ^ ht s) (Nat.le_of_lt_succ f); rw [ht]; omega, by rw [h.1.1.2.1, e3, idF, ev_app, BitVec.xor_assoc], fun x e => ?_⟩
    have e' := e; rw [ht, pow_add, Nat.mod_mul] at e
    clear c; obtain ⟨e, c⟩ := Coin.ix (Nat.mod_lt _ (Nat.two_pow_pos _)) e1 e
    have e : x / 2 ^ ht s % 2 = κ := e
    refine ⟨List.forall_mem_cons.2 ⟨e ▸ g, (e2 x c).1⟩, fun a ρ o z => ?_⟩
    simp only [List.map_cons, Gp.t, route, e0, c, last, capb]
    have pw := Nat.pow_le_pow_right two_pos n.2; rw [ev_tf one] at e3
    have q2 := tgs (k := 5) (a := l) (b := 2 * G) (i := 2 ^ t.dp l * j + (ev σ (idF s)).toNat) (by omega)
    refine (e2 x c).2 _ _ (by simp only [q2, c, true_and, and_true]; omega) (node_ok hL k.1 (tx e3 (by omega) (by omega) bj) h.1.2 g (by omega) (by omega) o.2.1 ?_ z)
    rw [F _ _ le_rfl, o.1, e']; simp only [List.map_cons, slF, e0, if_true, Gp.t, Option.some.injEq, Bool.false_eq_true, if_false]
    rw [show _ % 2 = _ % 2 from dig (n := 1) n.2, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt e1, zero_add, Nat.mod_eq_of_lt f]
end
def Ok (B : In × Out → Prop) (σ : ℕ → K) (l : ℕ) (r : List ℕ) (q : Qr × ℕ × ℕ) : Prop := On σ (bd q) ∧ (hf t).Opn B l (r.map (zin σ)) (q.2.1 + 2 ^ t.dp l * q.1.j) ((q.1.cols.map σ).take (t.nw l))
theorem qr_ok {l r} {q : Qr} (h : ∀ x ∈ q.R l (t.dp l) r, Holds σ x) (k : ∀ b ∈ q.c0 :: q.cs ++ blks q.gs, BK Lg (RowChecker.blk σ b)) (n : l < 16 ∧ t.nc l < 256 ∧ t.dp l ≤ 64)
    (c : q.cs.length = t.nc l ∧ (q.gs.map Gp.t = shape (t.dp l) ∧ ht q.gs = t.dp l ∧ (capb q.gs = none ↔ t.dp l % 3 = 0)) ∧ (if t.dp l % 3 = 0 then q.j / 2 else q.j) < r.length ∧ q.os.length ≤ t.dp l ∧ 2 ^ t.dp l * q.j + 2 ^ t.dp l ≤ 2 ^ 32) (s : ∀ b ∈ r, kd (zin σ b).ct.c = 1) :
    let x := ev σ (tf q.c0 (tg 4 l 0 0 ^^^ .ofNat 64 (2 ^ t.dp l * q.j))); x.toNat < 2 ^ t.dp l ∧ (ev σ (vr q.idx)).toNat < 2 ^ t.dp l ∧ Ok (t := t) B σ l r (q, x.toNat, (ev σ (vr q.idx)).toNat) := by
  simp only [Qr.R, List.forall_mem_append, List.forall_mem_cons, eqs_ok, eqL_ok, cst_ok one, List.forall_mem_flatMap, List.forall_mem_map, List.mem_range] at h k
  obtain ⟨⟨⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h; obtain ⟨c1, ⟨c2, e, c6⟩, c3, c4, c5⟩ := c
  obtain ⟨-, e1, e3, e2⟩ := climb (w := q.cols.map σ) hL one n.1 c5 (by
    revert h5; cases q.ck <;> intro h5; exact ev_ck one _
    simp [ev_cons, one, h5 _ (.head _), ← BitVec.xor_assoc]) _ _ _ _ h4 k.2 (by omega) fun _ _ _ => by rw [c2]
  rw [e] at e1 e2
  obtain ⟨N, p0, p1, p2⟩ := pack (σ := σ) 1 vr q.os 0 (by omega) fun o m => by
    obtain ⟨i, u, rfl⟩ := List.getElem_of_mem m; have := b3_ok (h6 i u)
    have : Bit (ev σ ((q.os[i / 3 * 3 + i % 3]?.map vr).getD [])) := by have := Nat.mod_lt i three_pos; interval_cases i % 3 <;> simp only [*, add_zero]
    rw [Nat.div_add_mod', List.getElem?_eq_getElem u] at this; rcases this with z | z <;> exact (congrArg BitVec.toNat z).trans_lt (by decide)
  rw [← h2, zero_mul, pow_zero, one_mul] at p1
  rw [show ev σ (tf _ _) = ev σ (idF q.gs) by rw [ev_tf one, ← BitVec.xor_assoc, ← ev_tf one, e3, BitVec.xor_assoc]; simp]
  have u0 := tx (ev_tf one _ _ ▸ e3) (by omega) e1 c5
  obtain ⟨i, y, m, -⟩ := gate hL k.1.1 u0 h1 (by decide) (by omega)
  have g := fun a h => tgs (k := 4) (a := l) (b := a) (i := 2 ^ t.dp l * q.j + (ev σ (idF q.gs)).toNat) ⟨by omega, n.1, h, by omega⟩
  have u := col_ok hL one n.1 c5 e3 e1 _ 0 _ _ (HF.Pa.first (t := (_, true)) (y := ⟨_, y⟩) i (by rw [(g 0 (by omega)).2.2.1]; omega) m) h3 k.1.2 (by omega)
  rw [zero_add, c1] at u
  obtain ⟨v, z, z1, z2⟩ := (e2 _ (dm e1 q.j).1).2 _ _ (by simp [g _ n.2.1, Nat.mod_eq_of_lt e1]) u
  have sz := s _ (List.getElem_mem c3)
  rw [c2, add_comm (2 ^ _ * _)] at v; rw [c2, add_comm (2 ^ _ * _)] at z1
  refine ⟨e1, p1 ▸ p0.trans_le (Nat.pow_le_pow_right two_pos (by omega)), List.forall_mem_append.2 ⟨(e2 _ (Nat.mod_eq_of_lt e1)).1, List.forall_mem_map.2 fun o m => by rw [p1, p2 _ _ (List.mem_zipIdx_iff_getElem?.1 m)]; simp⟩,
    zin σ (r[_]'c3), by simp [(dm e1 _).2, c3], z, by simpa only [(dm e1 _).2, ct] using z1, fun x => z2.2.1 (x ▸ sz), _, ?_, rfl⟩
  simp only [sl, sz, z2.2, if_true, if_false, (dm e1 _).2, ct]; convert v using 1
  have z3 := z2.1; revert z3 h7 c6; cases capb q.gs <;> intro h7 c6 z3 <;> simp only [true_iff, reduceCtorEq, false_iff, Option.elim, eqs_ok] at c6 h7 z3 <;> simp only [c6, if_true, if_false, z3] at c3 ⊢ <;> rw [List.getD_eq_getElem _ _ c3] at h7
  · rw [dd_eq h7, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]; rcases Nat.mod_two_eq_zero_or_one q.j with z | z <;> rw [z] <;> rfl
  · simp only [List.forall_mem_map, List.mem_range, holds_mul, ev_vr, ev_cons, ev_nil, BitVec.ofNat_eq_ofNat, one_kmul, BitVec.xor_zero] at h7
    have := dig (h := 0) (n := 1) (d := t.dp l) (j := q.j) (y := (σ ‹ℕ›).toNat) (by omega); rw [pow_zero, Nat.div_one, Nat.div_one, pow_one] at this; rw [this]
    rcases z3.1 with z | z <;> simp only [z, zero_kmul, one_kmul, xz, BitVec.xor_comm (σ (256 * r[q.j] + 168 + _)), BitVec.xor_left_inj] at h7 ⊢
    exacts [(dd_eq h7).symm, dd_eq h7]
omit one hL in
theorem reads_ex {l s H R r o} {k : Bd → Tree} (m : R[l]? = some (r.map (zin σ))) : ∀ qs a, (∀ q ∈ qs, Ok (t := t) B σ l r q) →
    Ex B (hf t) (k (a ++ qs.flatMap fun q => q.1.cols.zip (pad (t.nw l) ((q.1.cols.map σ).take (t.nw l))) ++ bd q)) s H R o → Ex B (hf t) (reads l (t.dp l) (t.nw l) qs a k) s H R o
  | [], _, _, e => by simpa [reads] using e
  | q :: qs, a, h, e => .read m (h q (.head _)).2 (reads_ex m qs _ (fun _ m => h _ (.tail _ m)) (by simpa using e))
theorem go_ex (rw : A σ) : ∀ l H R a μ, (t.mb ∈ H → μ = σ (256 * t.mb + 168 + t.mi)) → (∀ q ∈ (walk t l H R).1, Holds σ q) → (∀ b ∈ (walk t l H R).2.1, BK Lg (RowChecker.blk σ b)) → (walk t l H R).2.2 = true → On σ a →
    (∀ b ∈ H, kd (zin σ b).ct.c = 1) → (∀ r ∈ R, r ⊆ H) → ∃ o, (On σ o ∧ σ t.mc &&& .ofNat 64 (2 ^ 64 - 2 ^ t.jm) = 0#64 ∧ A σ) ∧ Ex B (hf t) (go t A l μ a) (H.head?.elim ((hf t).fd) fun v => dd σ (256 * v + 184)) (H.map (zin σ)) (R.map (·.map (zin σ))) o
  | [], _, _, a, _, _, h, k, _, o, _, _ => have x := And.intro o (And.intro ((congrArg _ (ev_ck one _)).symm.trans (andF_ok (k _ (.head _)) h).symm) rw); ⟨a, x, by rw [go, if_pos ⟨σ, x⟩]; exact .ret⟩
  | s :: l, H, R, a, μ, hμ, h, k, c, o, u, v => by
    simp only [walk, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap, eqs_ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h k c
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h; obtain ⟨⟨⟨k1, k2, k3⟩, k4⟩, k5⟩ := k; obtain ⟨⟨⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩, c2⟩, c3⟩ := c
    obtain ⟨i, y, m, e⟩ := call_ok hL one k1 h2 (by omega)
    replace i : HF.St _ _ := ⟨i, by omega⟩
    generalize hm : (if s.b = t.mb then (w8 (zin σ s.b)).getD t.mi 0 else μ) = ν
    have hν : t.mb ∈ s.b :: H → ν = σ (256 * t.mb + 168 + t.mi) := fun x => by
      subst hm; split; next y => rw [y]; generalize t.mi = z at n7; interval_cases z <;> rfl
      next y => exact hμ ((List.mem_cons.1 x).resolve_left (Ne.symm y))
    have u' : ∀ b ∈ s.b :: H, kd (zin σ b).ct.c = 1 := List.forall_mem_cons.2 ⟨i.eq.2, u⟩
    have v' : ∀ r ∈ R ++ nr s H, r ⊆ s.b :: H := List.forall_mem_append.2 ⟨fun r m _ x => .tail _ (v r m x), fun r m _ x => by
      unfold nr at m; split at m; cases m; cases List.mem_singleton.1 m; exact List.mem_of_mem_take (List.mem_reverse.1 x)⟩
    generalize hr : (R ++ nr s H).getD s.l [] = r at h5 c2
    have sr : ∀ b ∈ r, kd (zin σ b).ct.c = 1 := fun b x => by rw [← hr, List.getD_eq_getElem?_getD] at x; cases g : (R ++ nr s H)[s.l]? <;> rw [g] at x; cases x; exact u' _ (v' _ (List.mem_of_getElem? g) x)
    let W := (s.sq.flatMap outs).map σ
    have ok : ∀ q ∈ pos s (t.dp s.l) t.jm ν W, Ok (t := t) B σ s.l r q ∧ 0 < r.length := by
      simp only [pos, List.forall_mem_flatMap, List.forall_mem_map]; intro x mx q mq
      have mx' := List.fst_mem_of_mem_zipIdx mx; have g := h5 x mx; have c := c2 _ mx'; have lq := List.snd_lt_add_of_mem_zipIdx mq; have lx := List.snd_lt_add_of_mem_zipIdx mx
      simp only [Ix.R, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons, eqL_ok, ev_vr] at g
      have ld := Nat.mul_le_mul_right (t.dp s.l) (Nat.succ_le_of_lt lq); rw [Nat.succ_mul, zero_add] at ld
      have qq := fun q m => qr_ok hL one (g.2 q m) (by simpa only [List.forall_mem_append, List.forall_mem_cons] using (k4 _ mx').2 q m) ⟨n6, n8, by omega⟩ (c.2 q m) sr
      obtain ⟨N, -, p1, p2⟩ := pack (σ := σ) _ _ x.1.qs 0 (by simpa using c.1.1) fun q m => (qq q m).1
      obtain ⟨M, -, p3, p4⟩ := pack (σ := σ) _ _ x.1.qs 0 (by simpa using c.1.1) fun q m => (qq q m).2.1
      have mq' := List.fst_mem_of_mem_zipIdx mq; have mi := List.mem_zipIdx_iff_getElem?.1 mq
      refine ⟨?_, by have := (c.2 _ mq').2; omega⟩
      have lw : x.2 < (s.sq.flatMap outs).length := by simp [List.length_flatMap, outs]; omega
      have y := andF_ok (k4 _ mx').1.1 g.1.2
      simp only [ev_scl, ev_cons, ev_nil, one, BitVec.ofNat_eq_ofNat, one_kmul, kmul_one, BitVec.xor_zero, g.1.1.1, ← hν c.1.2.2] at y
      rw [zero_mul, pow_zero, one_mul] at p1 p3
      rw [show W.getD x.2 0 = σ ((s.sq.flatMap outs).getD x.2 0) by simp [W, List.getElem?_eq_getElem lw], ← y, p1, p2 _ _ mi]
      convert (qq _ mq').2.2; rw [← p4 _ _ mi, ← p3]; congr 3
      have g1 := g.1.1.2; have k := (k4 _ mx').1.2; have c := c.1.2.1; revert g1 k c; cases x.1.alu <;> intro g1 k c
      · rw [c rfl, ← ev_vr (w := σ), ← eqL_ok.1 (g1 _ (.head _)), show BitVec.ofNat 64 _ = .allOnes 64 from rfl, BitVec.and_allOnes, ev_app, BitVec.xor_assoc]; simp
      · rw [← and_ok one (k _ (.head _)) g1, ev_app, BitVec.xor_assoc]; simp
    obtain ⟨z, z1, z2⟩ := go_ex rw l (s.b :: H) _ (a ++ (List.range' (256 * s.b + 168) 8).zip (w8 (zin σ s.b)) ++ (if s.hi then (List.range' (256 * s.b + 180) 4).zip y.l else []) ++ (s.sq.flatMap outs).zip W ++ List.flatMap (fun q : Qr × ℕ × ℕ => q.1.cols.zip (pad (t.nw s.l) ((q.1.cols.map σ).take (t.nw s.l))) ++ bd q) _) ν hν h6 k5 c3
      (by simp only [On, List.forall_mem_append]
          refine ⟨⟨⟨⟨o, on_zip _ List.prefix_rfl⟩, by split; exacts [e ‹_› ▸ on_zip _ List.prefix_rfl, nofun]⟩, on_zip _ List.prefix_rfl⟩, List.forall_mem_flatMap.2 fun q m => List.forall_mem_append.2 ⟨on_pad _ _, (ok q m).1.1⟩⟩) u' v'
    refine ⟨z, z1, ?_⟩
    rw [show H.head?.elim _ _ = (zin σ s.b).cv by
      cases H; swap; exact (dd_eq (eqs_ok.1 h1)).symm
      simp only [List.forall_mem_map, cst_ok one, List.mem_range] at h1; simp only [zin, dd, h1 1, h1 2, h1 3, show σ (256 * s.b + 176) = _ from h1 0 (by omega), Nat.reduceLT]; rfl, go]
    refine .step (y := ⟨_, y⟩) (by simpa using i) m (by simp only [List.length_map, n9]; rfl) fun c g => ?_
    have sw : sqw s c = W := by
      rw [sqw, show W = (s.sq.zipIdx.flatMap fun q => (outs q.1).map σ) by simp only [W, List.map_flatMap]; rw [← List.flatMap_map Prod.fst fun b => (outs b).map σ, List.zipIdx_map_fst]]
      refine List.flatMap_congr fun q mq => ?_
      have lq := List.snd_lt_add_of_mem_zipIdx mq; have p := (h3 q mq).1
      obtain ⟨j, y', m', e'⟩ := call_ok hL one (k3 _ (List.fst_mem_of_mem_zipIdx mq)) (h3 q mq).2 (by omega)
      have := g.2 ⟨q.2, by omega⟩ _ (by
        rw [i.eq.1]; convert m'; simp only [st, zin, show σ (256 * q.1 + 166) = _ from j.c]
        rw [dd_eq (a := 256 * q.1 + 176) (b := 256 * s.b + 176) fun i c => by simpa only [← add_assoc] using p (8 + i) (by omega), dd_eq fun i c => p i (by omega), dd_eq (a := 256 * q.1 + 172) (b := 256 * s.b + 172) fun i c => by simpa only [← add_assoc] using p (4 + i) (by omega)])
      rw [show Fin.ofNat 257 (q.2 + 1) = Fin.succ ⟨q.2, by omega⟩ from Fin.ext (Nat.mod_eq_of_lt (by omega)), this, e' rfl]; rfl
    have rs : R.map (·.map (zin σ)) ++ (hf t).rs (H.map (zin σ)) (zin σ s.b) = (R ++ nr s H).map (·.map (zin σ)) := by simp only [HF.rs, nr, List.length_map, n9]; split <;> simp
    simp only [g.1, sw, rs, show pad 8 (w8 (zin σ s.b)) = w8 (zin σ s.b) from rfl, hm]
    rw [if_pos (by
      by_cases z : s.g = 0; simp [z]
      rw [if_neg z] at h4; rw [e (n4.resolve_left z)]; exact (and_ok one k2 h4).symm)]
    generalize pos _ _ _ _ _ = qs at ok z2
    cases qs; simpa [reads] using z2
    exact reads_ex (r := r) (by have := (ok _ (.head _)).2; rw [← hr, List.getD_eq_getElem?_getD] at this ⊢; rw [List.getElem?_map]; cases g : (R ++ nr s H)[s.l]? <;> simp_all) _ _ (fun q m => (ok q m).1) z2
omit one
/-- ROWS => ACCEPTS. w = the leaf's witness; its blocks are calls of Lg, the rows of the table hold. -/
theorem rows_ex {T cap find} {m : Map} (h : check t T cap find m = true) {w : ℕ → K} (one : w 168 = 1#64) (bk : ∀ b < cap, BK Lg (RowChecker.blk w b)) (rows : ∀ r ∈ T, r.Holds w) (hA : (∀ r ∈ t.rows, r.Holds (w ∘ m.c)) → A (w ∘ m.c)) :
    ∃ o, (On (w ∘ m.c) o ∧ (w ∘ m.c) t.mc &&& .ofNat 64 (2 ^ 64 - 2 ^ t.jm) = 0#64 ∧ A (w ∘ m.c)) ∧ Ex B (hf t) (go t A t.sp 0 []) ((hf t).fd) [] [] o := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.forall_mem_append, List.forall_mem_map] at h
  have l : ∀ x, lcv w (m.l x) = lcv (w ∘ m.c) x := fun x => by induction x with | nil => rfl | cons _ _ ih => exact congrArg (fadd _) ih
  have r : ∀ r, (∀ x ∈ parts (m.r r), T[find x]? = some x) → r.Holds (w ∘ m.c) := fun r a => by
    have := (parts_iff w _).1 fun x u => rows x (Array.mem_of_getElem? (a x u))
    rwa [RowChecker.Row.Holds, Map.r, l, show ∀ p : List (Lc × Lc), dotv w (p.map fun p => (m.l p.1, m.l p.2)) = dotv (w ∘ m.c) p from fun p => by induction p <;> simp [dotv, *]] at this
  refine go_ex (σ := w ∘ m.c) hL one (hA fun x u => r x (h.2.2 x u)) _ [] [] _ _ nofun (fun q u => (holds_toRow q).1 ((RowChecker.holds_norm _ _).2 (r _ (h.2.1 q u)))) (fun b u => ?_) h.1.1 nofun nofun nofun
  have e : ∀ j < 193, RowChecker.blk (w ∘ m.c) b j = RowChecker.blk w (m.b b) j := fun j c => by
    have := (h.1.2 b u).1; simp only [RowChecker.blk, Function.comp, Map.c]; rw [if_neg (by omega), if_pos (by omega)]; congr <;> omega
  obtain ⟨a1, a2, a3⟩ := bk _ (h.1.2 b u).2
  exact ⟨by simpa only [Gate, d4, e, Nat.reduceLT, Nat.reduceAdd] using a1, fun u c => by rw [e _ (by omega), e _ (by omega), e _ (by unfold Block.inW; split <;> omega)]; exact a2 u c,
    by unfold Block.AluRel Block.cin; rw [e 188 (by omega), e 189 (by omega), e 190 (by omega), e 191 (by omega), e 192 (by omega)]; exact a3⟩
#print axioms rows_ex
end CompiledCircuits.IndexedVerifierText
