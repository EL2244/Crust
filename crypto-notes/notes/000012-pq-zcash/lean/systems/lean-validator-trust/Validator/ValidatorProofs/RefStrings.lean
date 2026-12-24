import Validator.ValidatorProofs.EqIface
import Validator.ValidatorProofs.RefCallBits
/-! Reference rows that vanish on calls give the strings of a group. -/
open Finset Polynomial
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
set_option maxRecDepth 4000
namespace ByteValidator.ReferenceRows
attribute [local irreducible] str
variable {a : ℕ → St} {Kn : St → Prop} {w : ℕ → F} {N : ℕ} {u t s d : Str} {c : ℕ} {os : List ℕ}
variable (a Kn) in
/-- u is spelled, and its digest is Out of call c. -/
def Node (u : Str) (c : ℕ) : Prop := Spelled 3 Kn u ∧ ∀ i < 8, lane (H u) i = (perm (a c))[i]!
local notation "Pa" => Path (fun d s => Spelled 3 Kn s ∧ 60 ≤ List.length d ∧ d <+: H s) 64
theorem node (kn : ∀ m < N, Kn (mid (a m) 3)) {s n} (h : Lks a (seg s n)) (l : s + n < N) : Node a Kn (str a s n) (s + n) := by
  refine ⟨fun z m => ?_, fun i l => by rw [lane_H _ l, sponge_str h]⟩
  rw [sponge_str h] at m
  obtain ⟨k, x, rfl⟩ := List.mem_map.1 m
  exact kn _ (by have := List.mem_range.1 x; omega)
theorem Node.here (h : Node a Kn u c) : Pa [] (H u) u := ⟨h.1, by simp, List.prefix_rfl⟩
theorem Node.step {c' k o} (h : Node a Kn t c') (g : Node a Kn u c) (e : o = 8 * k) (l : o + 64 ≤ t.length) (x : ∀ i < 8, lane t (k + i) = (perm (a c))[i]!)
    (p : Pa os (H u) s) : Pa (o :: os) (H t) s := by
  have n : ((t.drop o).take 64).length = 64 := by simp; omega
  refine ⟨t, h.here, (lane_ext (n.trans (H_len u).symm) fun i m => ?_).symm ▸ p⟩
  rw [lane_take _ (by omega), e, lane_drop, x i (by omega), g.2 i (by omega)]
theorem pre (h : d <+: u) (l : 60 ≤ d.length) : Pa os u s → Pa os d s := by
  cases os
  exacts [fun x => ⟨x.1, l, h.trans x.2.2⟩, fun ⟨y, x, z⟩ => ⟨y, ⟨x.1, l, h.trans x.2.2⟩, z⟩]
theorem climb (kn : ∀ m < N, Kn (mid (a m) 3)) (g : Node a Kn u c) (p : ℕ) : ∀ n, c + n < N → (∀ l < n, Lks a (seg (c + l + 1) 0) ∧
    ∀ i < 8, (a (c + l + 1))[8 * (p / 2 ^ l % 2) + i]! = (perm (a (c + l)))[i]!) →
    ∃ t, Node a Kn t (c + n) ∧ ∀ {os s}, Pa os (H u) s → Pa ((down n p).map (64 * ·) ++ os) (H t) s
  | 0, _, _ => ⟨u, g, id⟩
  | n + 1, l, h => by
    obtain ⟨t, x, y⟩ := climb kn g p n (by omega) fun l m => h l (by omega)
    have z := node kn (h n (by omega)).1 l
    refine ⟨_, z, fun q => ?_⟩
    rw [show down (n + 1) p = p / 2 ^ n % 2 :: down n p by simp [down, List.range_succ]]
    exact z.step x (k := 8 * (p / 2 ^ n % 2)) (o := 64 * (p / 2 ^ n % 2)) (by omega) (by rw [str_len]; omega) (fun i m => (lane_one _ _ (by omega)).trans ((h n (by omega)).2 i m)) (y q)
theorem link_ok {s n j} (h : Lks a (link s j c)) (l : j + 8 ≤ 17 * n + 16) (i) (m : i < 8) : lane (str a s n) (j + i) = (perm (a c))[i]! := by
  have := mem_rng.1 h i m _ (.head _)
  rw [UInt64.shiftRight_zero, X_app, X_cons, X_nil, UInt64.xor_zero, ln_ol _ _ (by omega), UInt64.xor_eq_zero_iff] at this
  rw [lane_str _ _ (by omega), this]
variable (a w) in
def Z (e : Option Ex) : Prop := ∀ z ∈ e, ∃ W : ℕ → F, (∀ k, W (4 * k) = w k) ∧ z.ev (xOf a) W = 0
section
variable {x : ℕ → ℕ → F} {W : ℕ → F}
theorem ev_add (e f : Ex) : (e + f).ev x W = e.ev x W + f.ev x W := rfl
theorem ev_mul (e f : Ex) : (e * f).ev x W = e.ev x W * f.ev x W := rfl
theorem ev_w2 (k) : (w2 k).ev x W = W (4 * k) := rfl
theorem ev_pub (k) : (Ex.pub k).ev x W = W k := rfl
theorem ev_cst (k) : (Ex.cst k).ev x W = k := rfl
theorem ev_sum (n f) : (Ex.sum n f).ev x W = ∑ i ∈ range n, (f i).ev x W := sum_eq _ _
theorem ev_view (im lo hi) : (Ex.view im lo hi).ev (xOf a) W = linMap im ⟨X a lo, X a hi⟩ := view_eq ..
theorem ev_wd (im s) (n) {i} (h : 2 * i + 1 < 17 * n + 16) : (wd im s i).ev (xOf a) W = linMap im (F.word (str a s n) i) := by
  rw [wd, ev_view, F.word, lane_str _ _ h, lane_str _ _ (by omega)]
theorem ev_out (g : Node a Kn u c) (im) {i} (h : i < 4) : (out im c i).ev (xOf a) W = linMap im (F.word (H u) i) := by
  simp only [out, ev_view, F.word, X_cons, X_nil, UInt64.xor_zero]
  rw [ln_ol _ _ (by omega), ln_ol _ _ (by omega), g.2 _ (by omega), g.2 _ (by omega)]
theorem ev_sy4 (s n) {j} (h : 4 + j / 4 < 17 * n + 16) : (sy4 s j).ev (xOf a) W = sym (str a s n) (32 + 2 * j) := by
  rw [sy4, ev_view, ← lin_sym, lane_str _ _ h]; rfl
theorem ev_dot (hW : ∀ k, W (4 * k) = w k) (s n) {o m} (k) (h : 4 + 2 * (o + m) ≤ 17 * n + 16) :
    (dot s o m k).ev (xOf a) W = ∑ j ∈ range m, kw (str a s n) (o + j) * w (k + j) := by
  rw [dot, ev_sum]
  exact sum_congr rfl fun j l => by rw [ev_mul, ev_w2, hW, ev_wd _ _ n (by have := mem_range.1 l; omega)]; rfl
end
theorem prow_ok {k} {b : Bool} (h : ∀ e ∈ prow c k, Z a w e) (e : w k = .ofBool b) (i) (l : i < 8) :
    (a (c + 1))[8 * b.toNat + i]! = (perm (a c))[i]! := by
  obtain ⟨W, hW, z⟩ := mem_rng.1 h (i / 2) (by omega) _ (.head _) _ rfl
  simp only [ev_add, ev_mul, ev_w2, hW, e, ev_view, lin_XB, X_cons, X_nil, UInt64.xor_zero, CharTwo.add_eq_zero, mul_comm (F.ofBool b), mul_ofBool] at z
  have k : lnOf a (ol c i) ^^^ lnOf a (il (c + 1) i) = if b then lnOf a (il (c + 1) i) ^^^ lnOf a (il (c + 1) (8 + i)) else 0 := by
    rcases Nat.mod_two_eq_zero_or_one i with x | x
    · rw [show 2 * (i / 2) = i by omega] at z; cases b <;> exact congrArg F.lo z
    · rw [show 2 * (i / 2) + 1 = i by omega] at z; cases b <;> exact congrArg F.hi z
  rw [ln_ol _ _ (by omega), ln_il _ _ (by omega), ln_il _ _ (by omega)] at k
  cases b
  · exact (Nat.zero_add i).symm ▸ (UInt64.xor_eq_zero_iff.1 k).symm
  · exact ((UInt64.xor_right_inj _).1 ((UInt64.xor_comm _ _).trans k)).symm
theorem words_lane {s t : Str} {j} (h : ∀ k < 4, F.word s (j + k) = F.word t k) (i) (l : i < 8) : lane s (2 * j + i) = lane t i := by
  have z := h (i / 2) (by omega)
  rcases Nat.mod_two_eq_zero_or_one i with x | x
  · have := congrArg F.lo z; rwa [F.word, F.word, show 2 * (j + i / 2) = 2 * j + i by omega, show 2 * (i / 2) = i by omega] at this
  · have := congrArg F.hi z; rwa [F.word, F.word, show 2 * (j + i / 2) + 1 = 2 * j + i by omega, show 2 * (i / 2) + 1 = i by omega] at this
variable {T : Tables}
theorem cl_mono : Monotone (cl T) := monotone_nat_of_le_succ fun i => by rw [cl]; omega
theorem cs_lt {q} (h : q < 40) : cs T q + nc T + 11 ≤ h0 T := by
  have := Nat.mul_le_mul_left (nc T + 11) h
  rw [h0, cs, cs]; rw [Nat.mul_succ] at this; omega
variable (a T) in
def ms' (i : ℕ) : Str := str a (ms T i) (nm T (i - 1))
section
variable {W : ℕ → F}
theorem ev_kw (i) {j n} (e : nm T (i - 1) = n) (h : 2 * (2 + j) + 1 < 17 * n + 16) : (wd ZE (ms T i) (2 + j)).ev (xOf a) W = kw (ms' a T i) j :=
  ev_wd _ _ _ (e ▸ h)
theorem ev_dt (hW : ∀ k, W (4 * k) = w k) (i) {o m n} (k) (e : nm T (i - 1) = n) (h : 4 + 2 * (o + m) ≤ 17 * n + 16) :
    (dot (ms T i) o m k).ev (xOf a) W = ∑ j ∈ range m, kw (ms' a T i) (o + j) * w (k + j) := ev_dot hW _ _ _ (e ▸ h)
theorem m1 : nm T (1 - 1) = (4 + 2 * 640) / 17 := rfl
theorem m2 : nm T (2 - 1) = (4 + 2 * 316) / 17 := rfl
theorem m3 : nm T (3 - 1) = (4 + 2 * 156) / 17 := rfl
theorem m6 : nm T (6 - 1) = (4 + 2 * 876) / 17 := rfl
theorem n4 : nm T (4 - 1) = (4 + 2 * T.NP3) / 17 := rfl
theorem n5 : nm T (5 - 1) = (4 + 2 * (1624 + T.DL)) / 17 := rfl
theorem ev_ent (n) : (entE T n).ev (xOf a) W = ent (ms' a T 5) n := by
  rw [entE, ent]
  cases e : entIx n with
  | none => rfl
  | some i => exact ev_kw 5 n5 (by unfold entIx at e; split_ifs at e <;> have := Option.some.inj e <;> omega)
theorem ev_gates (hW : ∀ k, W (4 * k) = w k) : (Ex.gates (entE T) (fun n => w2 (T.PRC + n)) fun i => w2 (T.PW + i)).ev (xOf a) W =
    ∑ i ∈ range 112, w (T.PW + i) * Sym kp (ZE[·]!) (ent (ms' a T 5)) (fun n => w (T.PRC + n)) (i / 4) (i % 4) := by
  rw [Ex.ev, gatesV_eq]
  refine sum_congr rfl fun i l => ?_
  rw [tab_get _ (mem_range.1 l), ev_w2, hW, sym_rc (v := fun n => w (T.PRC + n)) _ _ fun n m => by rw [tab_get _ m, ev_w2, hW],
    show (fun n : ℕ => (tab 1664 fun i => (entE T i).ev (xOf a) W)[n]!) = ent (ms' a T 5) from funext fun n => by
      rw [tab_get', ev_ent]; split; rfl; rw [ent, entIx, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl]
end
theorem alg (h : ∀ e ∈ checks T, Z a w e) (n3 : T.NP3 ≤ 1024) : Alg T w (str a (h0 T + 35) 13) (str a (h0 T + 4) 30) (ms' a T) := by
  simp only [checks, List.forall_mem_cons, Z, Option.mem_def, Option.some.injEq, forall_eq'] at h
  obtain ⟨⟨W1, e1, h1⟩, ⟨W2, e2, h2⟩, ⟨W3, e3, h3⟩, ⟨W4, e4, h4⟩, ⟨W5, e5, h5⟩, -⟩ := h
  simp only [ev_add, ev_sum, ev_mul, ev_w2, ev_cst, e1, e2, e3, e4, e5, ev_ent] at h1 h2 h3 h4 h5
  rw [ev_kw 2 m2 (by omega)] at h1
  rw [ev_kw 3 m3 (by omega), ev_dt e2 2 _ m2 (by omega)] at h2
  rw [ev_dt e3 3 _ m3 (by omega)] at h3
  rw [ev_gates e4, ev_dt e4 4 _ n4 (by omega), ev_dt e4 5 _ n5 (by omega)] at h4
  rw [ev_dt e5 5 _ n5 (by omega)] at h5
  simp only [Nat.zero_add] at h2 h3 h4
  refine ⟨?_, h2, ?_, h4, ?_⟩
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
    rw [ev_view, lin_bitm _ (by decide), ← lane_str a _ (n := nm T (6 - 1)) (by rw [m6]; omega), F.bit, if_pos (show 48 < 64 by decide),
      ubit_lane _ _ (by decide), Nat.mul_add, ← ms']
    split; exacts [by rw [ev_kw 5 n5 (by omega)], rfl]
theorem tie (kn : ∀ m < N, Kn (mid (a m) 3)) {t} (l : t < 6) (b : cl T 6 + 10 ≤ N) (h : Lks a (rng 25 fun l => [(il (cl T 6 + 4 + t) l ::
    if l < 8 then bl (h0 T + 35) (8 + 8 * t + l) else [], 0, if l = 16 then 0x9f60000000000000 else 0)])) (z : ∀ e ∈ names T t, Z a w e)
    (p : t / 2 = 1 → w 32 = 1) {n : Str} (ln : n.length = 32) (e : ∀ k < 2, w (nameW t + k) = F.word n k) :
    Names (Spelled 3 Kn) n (sl (str a (h0 T + 35) 13) (64 + 64 * t) 64) := by
  have ly : (sl (str a (h0 T + 35) 13) (64 + 64 * t) 64).length = 64 := by simp [sl, str_len]; omega
  have sp : sponge (two 12 0 (sl (str a (h0 T + 35) 13) (64 + 64 * t) 64) []) = _ := frame_one 12 0 (by simp [ly]) (a (cl T 6 + 4 + t)) fun i m => by
    have := mem_rng.1 h i m _ (.head _)
    rw [UInt64.shiftRight_zero, X_cons, ln_il _ _ m] at this
    rw [List.append_nil, lane_fill]
    by_cases x : i < 8
    · rw [if_pos x, if_neg (by omega), UInt64.xor_eq_zero_iff] at this
      rw [if_pos (by omega), sl, lane_take _ (by omega), show 64 + 64 * t = 8 * (8 + 8 * t) by omega, lane_drop, lane_str _ _ (by omega), this]
    · rw [if_neg x, X_nil, UInt64.xor_zero] at this
      rw [this, lane_ge (by omega)]
      by_cases y : i = 16
      · subst y; exact (by decide +kernel : (0x9f60000000000000 : UInt64) = PAD 12 0)
      · simp [y]
  have g : Node a Kn _ (cl T 6 + 4 + t) := ⟨fun z m => by rw [sp] at m; exact List.mem_singleton.1 m ▸ kn _ (by omega), fun i l => by rw [lane_H _ l, sp]⟩
  obtain ⟨W, e1, h1⟩ := z _ (.head _) _ rfl
  obtain ⟨W', e2, h2⟩ := z _ (.tail _ (.head _)) _ rfl
  have o : ∀ {W : ℕ → F}, (∀ k, W (4 * k) = w k) → (if t / 2 = 1 then w2 32 else .cst 1).ev (xOf a) W = 1 := fun e => by
    split; exacts [(e _).trans (p ‹_›), rfl]
  rw [ev_mul, o e1, one_mul, ev_add, ev_add, ev_add, ev_out g _ (by decide), ev_out g _ (by decide), ev_w2, e1, CharTwo.add_eq_zero] at h1
  rw [ev_mul, o e2, one_mul, ev_add, ev_out g _ (by decide), ev_w2, e2, CharTwo.add_eq_zero, lin_XB] at h2
  exact ⟨g.1, name_of ln (h1.trans (e 0 two_pos)) (h2.trans (e 1 one_lt_two))⟩
theorem col_ok {W : ℕ → F} (hW : ∀ k, W (4 * k) = w k) {q} (h : (col T q).ev (xOf a) W + (msg T).ev (xOf a) W = 0)
    (z : Z a w (some (.view (msk (· % 64 < 16)) [il (h0 T) (4 * (q / 2))] [il (h0 T) (4 * (q / 2) + 2)]))) :
    ColOk T (fun j => w (T.PC + 64 * T.NB * q + j)) (fun k => W (4 * k + 1)) (ms' a T 1) (ms' a T 6) (str a (cs T q) (nc T)) := by
  obtain ⟨_, -, z⟩ := z _ rfl
  simp only [col, msg, ev_add, ev_sum, ev_mul, ev_w2, ev_pub, hW, ev_view, add_assoc (G := F), CharTwo.add_eq_zero] at h z
  rw [ColOk, ← h.trans (congrArg₂ _ (sum_congr rfl fun j l => congrArg (· * _) (ev_sy4 _ (nc T) (by
      have := mem_range.1 l; unfold nc Tables.ns at *; omega))) (congrArg₂ _
    (sum_congr rfl fun j l => congrArg (· * _) (show _ = sym (ms' a T 6) _ from ev_sy4 _ (nm T (6 - 1)) (j := j) (by have := mem_range.1 l; rw [m6]; omega)))
    (sum_congr rfl fun j l => congrArg (· * _) (ev_kw 1 m1 (by have := mem_range.1 l; omega))))), ← phi, ← phiE_apply, ← phiE_symm,
    phiE.symm_apply_apply]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_mod_two_pow, Nat.zero_testBit, F.bit_toNat, Bool.and_eq_false_imp, decide_eq_true_eq]
  intro l
  have := congrArg (·.bit (64 * (q % 2) + i)) z
  simp only [msk_bit _ _ (show 64 * (q % 2) + i < 128 by omega), F.bit_zero, show (64 * (q % 2) + i) % 64 < 16 by omega, decide_true, Bool.true_and] at this
  rw [← this, F.bit, F.bit, if_pos (by omega)]
  rcases Nat.mod_two_eq_zero_or_one q with x | x <;> rw [x]
  · rw [if_pos (by omega), show 4 * (q / 2) = 2 * q by omega, Nat.mul_zero, Nat.zero_add]
  · rw [if_neg (by omega), show 4 * (q / 2) + 2 = 2 * q by omega, Nat.add_sub_cancel_left]
theorem Lks_app {L M} : Lks a (L ++ M) ↔ Lks a L ∧ Lks a M := List.forall_mem_append
theorem Lks_rng {n f} : Lks a (rng n f) ↔ ∀ i < n, Lks a (f i) := mem_rng
end ReferenceRows
attribute [local irreducible] ReferenceRows.str
open ReferenceRows in
theorem eqB : EqB := fun P fw fa T a Kn W w x o fx ag kn rw0 w0 w1 w3 fit low len dg => by
  simp only [PFile.fixedOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at fx
  obtain ⟨⟨⟨⟨⟨⟨n1, n3⟩, nN⟩, lk⟩, -⟩, -⟩, fx⟩ := fx
  have ag : ∀ j, j < fa ∨ P.az.size ≤ j → P.agree fw T (xOf a) (W j) = true := fun j l => by
    have := ag (xOf a) (W j)
    rwa [show cut3 (W j) = W j from funext fun k => by
      unfold cut3; split; exacts [by rw [show k = 4 * (k / 4) + 3 by omega, w3 j _ l], rfl]] at this
  simp only [PFile.agree, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ag
  have m0 : ∀ j, 40 ≤ j → (msg T).ev (xOf a) (W j) = 0 := fun j l => by
    simp only [msg, ev_add, ev_sum, ev_mul, ev_pub, w1 j _ l, mul_zero, sum_const_zero, add_zero]
  have rz : ∀ e j, (some e, j) ∈ rows T → e.ev (xOf a) (W j) + (msg T).ev (xOf a) (W j) = 0 := fun e j m => by
    obtain ⟨⟨⟨l1, l2⟩, l3⟩, -⟩ := fx _ m
    have := rw0 j (Nat.lt_add_right _ l2)
    rwa [PFile.row, if_pos l2, if_neg (by simp [l3]), (ag j (.inl l1)).2, beq_iff_eq.1 ((ag j (.inl l1)).1 _ m)] at this
  have cm : ∀ q < 40, (some (col T q), q) ∈ rows T := fun q l => List.mem_append_left _ (List.mem_map.2 ⟨q, List.mem_range.2 l, rfl⟩)
  have R : ∀ e ∈ rest T, Z a w e := by
    rintro _ m e rfl
    obtain ⟨i, l, y⟩ := List.getElem_of_mem m
    have := rz e (40 + i) (List.mem_append_right _ (List.mk_add_mem_zipIdx_iff_getElem?.2 (by rw [← y, List.getElem?_eq_getElem])))
    exact ⟨_, w0 _, by rwa [m0 _ (by omega), add_zero] at this⟩
  have L := linked_ok a P lk fun j l => by
    have := rw0 (P.az.size + j) (Nat.add_lt_add_left l _)
    have u : 39 < P.az.size := (fx _ (cm 39 (by decide))).1.1.2
    rwa [PFile.row, if_neg (by omega), (ag _ (.inr (by omega))).2, m0 _ (by omega), add_zero, Nat.add_sub_cancel_left] at this
  simp only [links, Lks_app] at L
  simp only [rest, List.forall_mem_append] at R
  obtain ⟨L1, L2, L3, L4, L5, L6, L7⟩ := L
  obtain ⟨R1, R2, R3, R4, R5, R6⟩ := R
  simp only [Lks_rng, Lks_app] at L1 L5 L6
  simp only [mem_rng, List.forall_mem_append, ReferenceRows.round, List.forall_mem_cons] at R1 R2 R3 R4 R5
  have c6 : ∀ i ≤ 6, cl T i + 10 ≤ P.ncall := fun i l => by have := cl_mono (T := T) l; omega
  have c0 : h0 T + 48 + 10 ≤ P.ncall := c6 0 (by omega)
  have nc1 := node kn L3 (by omega)
  have nrt := node kn L2 (by omega)
  have lens := fit.2.1
  simp only [List.map_cons, List.cons.injEq] at lens
  have top : ∀ i < 7, ∀ {u os s}, Node a Kn u (cl T i) → Path _ 64 os (H u) s → o.Under (Spelled 3 Kn) i (x.g % 8) os s := fun i l u os s g p => by
    obtain ⟨⟨r1, r2, r3⟩, -⟩ := R4 i l
    refine (climb kn g (x.g % 8) 3 (by have := c6 i (by omega); omega) fun h m => ⟨?_, ?_⟩).elim fun t ⟨y, z⟩ => ?_
    rotate_right
    · have ld : (sl x.stub (60 * i) 60).length = 60 := by simp [sl]; omega
      rw [Octet.Under, dg i l]
      refine pre (digest_of (H_len _) ld fun k m => ?_) ld.ge (z p)
      obtain ⟨_, e, v⟩ := (r3 k m).1 _ rfl
      rwa [ev_add, ev_out y _ m, ev_w2, e, CharTwo.add_eq_zero, low.d i l k m] at v
    · by_cases b : h < 2
      · exact (L5 i l).1 h b
      · obtain rfl : h = 2 := by omega
        obtain ⟨_, -, v⟩ := r2 _ rfl
        rw [ev_add, ev_view, ev_cst, CharTwo.add_eq_zero] at v
        exact List.forall_mem_cons.2 ⟨top_of l v, (L5 i l).2⟩
    · rw [← Nat.toNat_testBit, show 8 = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow, decide_eq_true m, Bool.true_and]
      exact prow_ok (r1 h m) (low.g h m)
  have urt : ∀ {os s}, Path _ 64 os (H (str a (h0 T + 4) 30)) s → o.Under (Spelled 3 Kn) 0 (x.g % 8) (1760 :: os) s := fun p =>
    top 0 (by decide) nc1 (nc1.step nrt (k := 220) rfl (by rw [str_len]; decide) (link_ok L4 (by decide)) p)
  have ix : ∀ p ∈ o.places, o.places.idxOf p < 40 ∧ o.places.getD (o.places.idxOf p) 0 = p := fun p m => by
    have := List.idxOf_lt_length_of_mem m
    exact ⟨len ▸ this, by rw [List.getD_eq_getElem _ _ this, List.getElem_idxOf]⟩
  have tt := fun t l => @tie _ _ _ _ T kn t l nN (Lks_rng.1 L7 t l) (R5 t l)
  have ln : ∀ d j, (x.nf d j).length = 32 := fun d j => by unfold Stmt.nf; split_ifs <;> omega
  refine ⟨n1, ⟨str a (h0 T + 35) 13, str a (h0 T + 4) 30, ms' a T, fun p => str a (cs T (o.places.idxOf p)) (nc T)⟩, ⟨top 0 (by decide) nc1 nc1.here, urt nrt.here, fun i l => ?_, fun p m => ?_⟩,
    alg R6 n3, str_len a _ 13, ⟨fun j l => tt j (by omega) (by omega) (ln 0 j) fun k m => ?_, fun p j l => ?_,
      tt 4 (by decide) nofun (by omega) fun k m => (low.a k m).1, tt 5 (by decide) nofun (by omega) fun k m => (low.a k m).2⟩,
    fun p m => ⟨_, (ix p m).1, (ix p m).2, col_ok (w0 _) (rz _ _ (cm _ (ix p m).1)) (R1 _ (by have := (ix p m).1; omega)).1⟩⟩
  · obtain ⟨l1, l2, l3⟩ := L6 i l
    have b := c6 (i + 1) l
    have e : cl T (i + 1) = ms T (i + 1) + nm T i + 1 := rfl
    have g := node kn l1 (by omega)
    have g' := node kn l2 (by omega)
    exact top (i + 1) (by omega) g' (g'.step g (k := 8) rfl (by rw [str_len]; decide) (link_ok l3 (by decide)) g.here)
  · obtain ⟨l, e⟩ := ix p m
    dsimp only
    generalize o.places.idxOf p = q at l e ⊢
    obtain ⟨⟨s1, s2⟩, s3, s4⟩ := low.pl q l
    simp only [e] at s1 s2 s3 s4
    have b := cs_lt (T := T) l
    have g := node kn (L1 q l).1 (by omega)
    obtain ⟨t, y, z⟩ := climb kn g p 10 (by omega) fun h m => ⟨(L1 q l).2 h m, Nat.toNat_testBit p h ▸ prow_ok ((R2 q l).1 h m) (s3 h m)⟩
    refine urt (nrt.step y (k := 2 * (7 + 4 * (p / 1024))) (by omega) (by rw [str_len]; omega) (fun i m => (words_lane (fun k n => ?_) i m).trans (y.2 i m))
      (by simpa only [List.append_nil] using z g.here))
    obtain ⟨_, e, v⟩ := (R3 q l k n).1 _ rfl
    rw [ev_add, ev_out y _ n, CharTwo.add_eq_zero, lin_XB, ev_sum, sum_eq_single_of_mem (p / 1024 - q) (mem_range.2 (by omega)) fun j u ne => by
      rw [ev_mul, ev_w2, e, s4 j (mem_range.1 u), if_neg (by omega), zero_mul]] at v
    rw [v, ev_mul, ev_w2, e, s4 _ (by omega), if_pos (by omega), one_mul, ev_wd _ _ 30 (by omega), lin_XB, Nat.add_sub_cancel' s1]
  · rw [nameW, if_pos (by omega), low.nf j (by omega) k m, show j / 2 = 0 by omega, Nat.mod_eq_of_lt l]
  · have := tt (2 + j) (by omega) (fun _ => low.p p) (ln 1 j) fun k m => by
      rw [nameW, if_pos (by omega), low.nf _ (by omega) k m, show (2 + j) / 2 = 1 by omega, show (2 + j) % 2 = j by omega]
    rwa [show 64 + 64 * (2 + j) = 192 + 64 * j by omega] at this
end ByteValidator
#print axioms ByteValidator.eqB
