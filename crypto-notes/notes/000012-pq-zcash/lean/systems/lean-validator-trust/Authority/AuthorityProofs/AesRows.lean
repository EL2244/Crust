import Authority.AuthorityProofs.AesTranscription
import Authority.ApprovalTables.Census
import Validator.ValidatorProofs.Rows
/-! The AES rows compute AES-256; the port is lk. -/
open Finset Polynomial
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace ByteValidator
open Fast
variable {ν : Row → ℕ → F2}
theorem pairs_ev : ∀ l, pairs l = true → ev ν l = 0
  | [], _ => rfl
  | [_], h => nomatch h
  | a :: b :: r, h => by
    simp only [pairs, Bool.and_eq_true, decide_eq_true_eq] at h
    have := pairs_ev r h.2
    rw [ev] at this
    rw [ev, h.1, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, this, add_zero, CharTwo.add_self_eq_zero]
/-- The byte with the bits y; the value of a symbolic byte. -/
def bytOf (y : ℕ → F2) : Byte := ⟨fld y 0 8, fld_lt ..⟩
theorem tb_byt (y) {u} (h : u < 8) : tb (bytOf y).1 u = y u := (tb_fld h).trans (by rw [zero_add])
def bv (ν : Row → ℕ → F2) (b : SB) : Byte := bytOf fun u => ev ν (b u)
theorem tb_bv (b) {u} (h : u < 8) : tb (bv ν b).1 u = ev ν (b u) := tb_byt _ h
def Zb (ν : Row → ℕ → F2) (f : SB) : Prop := ∀ u < 8, ev ν (f u) = 0
theorem Zb.eq {a b : SB} (h : Zb ν (a.add b)) : bv ν a = bv ν b := byte_ext fun u l => by
  rw [tb_bv _ l, tb_bv _ l]; exact c2 ((ev_app ..).symm.trans (h u l))
theorem bv_add (a b : SB) : bv ν (a.add b) = bv ν a ^^^ bv ν b := byte_ext fun u l => by rw [tb_bxor _ _ l, tb_bv _ l, tb_bv _ l, tb_bv _ l]; exact ev_app ..
theorem bv_x2 (a : SB) : bv ν a.x2 = xt (bv ν a) := byte_ext fun u l => by
  rw [tb_xt _ _ l, tb_bv _ l, tb_bv _ (by omega), tb_bv _ (by omega), SB.x2, ev_app, apply_ite (ev ν), apply_ite (ev ν)]; rfl
theorem bv_seq (n s k) {i} (h : i < k) : bv ν (seqB n (s + 8 * i)) = (bs (ν (ar n)) s k)[i]! := byte_ext fun u l => by
  rw [tb_get _ _ l, val_bs, tb_fld (by omega), tb_bv _ l, ← add_assoc]; simp [seqB, ev]
theorem bv_kcol {r t w} {a : Str} (h : ∀ i < 16, bv ν (rkB r i) = a[i]!) (hw : w < 4) : ∀ c < 4, bv ν (kcolB r t w c) = kcol a (bv ν t) w c
  | 0, _ => by rw [kcolB, kcol, bv_add, h _ (by omega)]
  | c + 1, l => by rw [kcolB, kcol, bv_add, h _ (by omega), bv_kcol h hw c (by omega)]
theorem phi_B1 (a : F) : phi a = B1 (tb a.toNat) := by
  rw [phi, linMap, linN_eq, B1_apply]; exact sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_comm, tb, F.bit_toNat]; rfl
theorem link_bit (hm Y : Str) (j) {b} (l : b < 128) : b2 ((phiInv (ByteValidator.sum 3 fun i => phi (F.word hm (i + j)) * phi (F.word Y i))).bit b) =
    ∑ n ∈ range 384, if (hmM hm j)[n]!.bit b then tb (val Y) n else 0 := by
  let L : F →ₗ[F2] F2 := LinearMap.proj ⟨b, l⟩ ∘ₗ bitsL.toLinearMap ∘ₗ phiE.symm.toLinearMap
  have e : ∀ a, b2 ((phiInv a).bit b) = L a := fun a => by rw [← phiE_symm]; exact (bitsL_apply _ ⟨b, l⟩).symm
  have k : ∀ i < 3, L (phi (F.word hm (i + j)) * phi (F.word Y i)) = ∑ n ∈ range 128, if (hmM hm j)[128 * i + n]!.bit b then tb (val Y) (128 * i + n) else 0 := by
    intro i hi
    rw [phi_B1 (F.word Y i), B1_apply, mul_sum, map_sum]
    refine sum_congr rfl fun n m => ?_
    have m := mem_range.1 m
    rw [← mul_assoc, mul_comm, ← Algebra.smul_def, map_smul, ← e, hmM, tab_get _ (by omega), show (128 * i + n) / 128 = i by omega,
      show (128 * i + n) % 128 = n by omega, tab_get _ hi, tb, F.bit_toNat, bit_word _ _ m, ← tb, ze, b2]
    split <;> simp
  rw [e, sum_eq, map_sum, sum_congr rfl fun i m => k i (mem_range.1 m), sum_range_add _ 256 128, sum_range_add _ 128 128]
  simp only [sum_range_succ _ 2, sum_range_succ _ 1, sum_range_one, mul_zero, zero_add]
theorem bs_words (y s) : ∀ n, bs y s (16 * n) = (List.range n).flatMap fun j => bs y (s + 128 * j) 16
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, ← bs_words y s n, List.flatMap_singleton]
    exact (eq_bs (by simp; omega) ((val_cat (m := 128 * n) (n := 128) (by simp; omega) ((val_bs ..).trans (by congr 1; omega)) (val_bs ..)).trans
      (by congr 1; omega))).symm
variable (h1 : ν .one 0 = 1) (G : ∀ n < 30, ∀ z < 64, bv ν (lnB n (512 + z)) = inv8 (bv ν (lnB n z)))
include h1
theorem bv_cst (c : Byte) : bv ν (.cst c) = c := byte_ext fun _ l => (tb_bv _ l).trans (ev_kat h1 ..)
theorem bv_aff (a : SB) : bv ν a.aff = aff8 (bv ν a) := byte_ext fun u l => by
  have e : ∀ d, (u + d) % 8 < 8 := fun d => by omega
  simp only [tb_aff _ _ l, tb_bv _ l, tb_bv _ (e _), SB.aff, ev_app, ev_kat h1]
include G
theorem bv_sb {n z} (hn : n < 30) (hz : z < 64) : bv ν (sbO n z) = sbox (bv ν (lnB n z)) := by rw [sbO, bv_aff h1, G n hn z hz, sbox_eq]
variable (FK : ∀ i < 16, ∀ r < 13, ∀ f ∈ keyF r i, Zb ν f)
include FK
theorem rk_ok : ∀ r < 15, ∀ i < 16, bv ν (rkB r i) = rkey (bs (ν (ar 59)) 0 32) r i
  | 0, _, i, l => by rw [rkey_zero _ l, ← bv_seq 59 0 32 (by omega)]; rfl
  | 1, _, i, l => by rw [rkey_one, ← bv_seq 59 0 32 (by omega), rkB, if_pos (by omega)]; congr 2; omega
  | r + 2, h, i, l => by
    have f := FK i l r (by omega)
    rw [(f _ (.tail _ (.head _))).eq, bv_kcol (rk_ok r (by omega)) (by omega) _ (by omega), bv_add, bv_cst h1, bv_sb h1 G (by omega) (by omega),
      (f _ (.head _)).eq, rk_ok (r + 1) (by omega) _ (by omega), rkey_step _ _ l]
variable {j : ℕ} (hj : j < 7) (F0 : ∀ i < 16, Zb ν (fstF j i) ∧ ∀ r < 14, Zb ν (rndF r j i))
include hj F0
theorem st_ok : ∀ r < 15, ∀ i < 16, bv ν (stB r j i) = (ast (bs (ν (ar 59)) 0 32) (blk j) r)[i]!
  | 0, _, i, l => by rw [(F0 i l).1.eq, bv_add, bv_cst h1, rk_ok h1 G FK 0 (by omega) i l, ast_zero _ _ l]
  | r + 1, h, i, l => by
    have s : ∀ i, bv ν (subB8 r j i) = sbox (ast (bs (ν (ar 59)) 0 32) (blk j) r)[(i + 4 * (i % 4)) % 16]! := fun i => by
      rw [subB8, bv_sb h1 G (by omega) (by unfold zOf; omega), ← st_ok r (by omega) _ (by omega), stB, if_neg (by omega)]
    rw [((F0 i l).2 r (by omega)).eq, bv_add, rk_ok h1 G FK _ h i l, ast_step _ _ _ l, apply_ite (bv ν)]
    simp only [bv_add, bv_x2, s]
theorem word_ok {hm} (P : ∀ b < 128, ev ν (pcF (hmM hm j) j b) = 0) : bs (ν .port) (13568 + 128 * j) 16 = (F.word (aes (bs (ν (ar 59)) 0 32) (blk j)) 0 +
    phiInv (ByteValidator.sum 3 fun i => phi (F.word hm (i + j)) * phi (F.word (bs (ν (bx 0 3)) 512 48) i))).bytes := by
  refine (eq_bs (bytes_len _) ((val_bytes _).trans ((Nat.mod_eq_of_lt (F.toNat_lt _)).symm.trans (fld_k fun b l => ?_).symm))).symm
  have p := P b l
  have a := congrArg (fun x : Byte => tb x.1 (b % 8)) (st_ok h1 G FK hj F0 14 (by omega) (b / 8) (by omega))
  simp only [tb_get _ _ (by omega : b % 8 < 8), tb_bv _ (by omega : b % 8 < 8), Nat.div_add_mod, stB, if_true, seqB, ev, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, add_assoc] at a
  simp only [pcF, ev, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, filter_sum, add_assoc] at p
  rw [tb, F.bit_toNat, F.bit_add, b2_xor, link_bit _ _ _ l, bit_word _ _ l, mul_zero, zero_add, ← tb, aes_eq_fast, Fast.aes, ← a, show 13568 + 128 * j = 128 * (106 + j) by omega,
    sum_congr rfl fun n m => by rw [val_bs, tb_fld (mem_range.1 m)]]
  exact c2 ((add_left_comm ..).trans p)
omit h1 G FK hj F0
theorem gate_of {y c : ℕ → F2} {p} (hp : p < 2) (h : ∀ v < 4, Sym kp ze (fun n => algebraMap F2 F (y n)) (fun n => algebraMap F2 F (c n)) (26 + p) v = 0) {z} (l : z < 64) :
    sy8 (fun u => y (64 * (8 * p + u) + z)) + sy8 (fun u => y (64 * (8 * p + u) + z)) ^ 2 * sy8 (fun u => y (64 * (8 - 8 * p + u) + z)) = 0 := by
  have := sep8 (S := fun j => sy8 (fun u => y (64 * (8 * p + u) + (16 * (z / 16) + j))) + sy8 (fun u => y (64 * (8 * p + u) + (16 * (z / 16) + j))) ^ 2 *
    sy8 fun u => y (64 * (8 - 8 * p + u) + (16 * (z / 16) + j))) (fun j => add_mem (sy8_mem _) (mul_mem (pow_mem (sy8_mem _) 2) (sy8_mem _)))
    ((sum_congr rfl fun j _ => by rw [symz, if_neg (by omega), Nat.add_sub_cancel_left, ← sy8_sq]; rfl).trans (h (z / 16) (by omega))) (j := z % 16) (by omega)
  rwa [Nat.div_add_mod] at this
theorem s8_byt (y) : s8 (bytOf y) = sy8 y := (s8_eq _).trans (sum_congr rfl fun u m => by rw [tb_byt _ (mem_range.1 m)])
namespace Tables
variable {T : Tables} {x : Stmt} {po : ℕ} {w : Fin T.nw → Fin 64 → F2[X]} {k : T.Ok} (W : (inner x po k).Wit w)
include W
theorem yhas_ok {m l} (e : T.yhas m l = true) : ev (T.nu x po w 0 0) l = 0 := by
  simp only [yhas, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨z, -, -, ⟨a, b⟩, c⟩ := e
  have := pairs_ev (ν := T.nu x po w 0 0) _ c
  rwa [ev, ((List.mergeSort_perm ..).map _).sum_eq, ← ev, ev_app, cross W 0 0 a b, zero_add] at this
theorem bhas_ok {m f} (e : T.bhas m f = true) : Zb (T.nu x po w 0 0) f := fun u l => yhas_ok W (nat_all.mp e u l)
theorem inv_gate_zero (C : T.Cen) {p n} (hp : p < 2) (hn : n < 30) (e : T.gate8 p = true) (v) (l : v < 4) :
    Sym kp ze (fun i => algebraMap F2 F (T.bit w (n, 0, 4 * 0 + 1) i)) (fun i => algebraMap F2 F (rcw 1 i)) (26 + p) v = 0 := by
  simp only [gate8, Bool.and_eq_true, decide_eq_true_eq] at e
  have c := C.cl n (by omega)
  rw [if_pos hn] at c
  have : (List.map (fun t : Tm => t.2 ((grid x po k).ent · ((grid x po k).row w t.1)) (rcw t.1.2.2)) (T.tmL x 0 n 0 (2 + p) v)).sum = gd v (T.lc (T.c 0 n) 0 (2 + p)).C :=
    W (.inl (⟨0, k.n.1⟩, ⟨n, by omega⟩, 0, ⟨2 + p, by omega⟩, ⟨v, l⟩))
  rw [tmL, c.1, e.1.1, e.1.2, e.2, show 64 * 0 + n = n by omega, c.2] at this
  simp only [List.map_cons, List.map_nil, List.filter_nil, List.append_nil, List.sum_cons, List.sum_nil, add_zero, ent_row, rcw_eq,
    show ze 0 = 1 from ze_zero, one_mul] at this
  exact this.trans (by simp [gd])
theorem gates_ok (C : T.Cen) (e : T.gate8 0 = true) (e' : T.gate8 1 = true) (n) (hn : n < 30) (z) (l : z < 64) :
    bv (T.nu x po w 0 0) (lnB n (512 + z)) = inv8 (bv (T.nu x po w 0 0) (lnB n z)) := by
  have a := gate_of (by omega) (inv_gate_zero W C (by omega) hn e) l
  have b := gate_of (by omega) (inv_gate_zero W C (by omega) hn e') l
  have q : ∀ s, s8 (bv (T.nu x po w 0 0) (lnB n (64 * s + z))) = sy8 fun u => T.bit w (n, 0, 4 * 0 + 1) (64 * (s + u) + z) := fun s => by
    rw [bv, s8_byt]; simp only [lnB, ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ar, nu_cell, nu_loc]
    exact congrArg _ (_root_.funext fun u => congrArg _ (by omega))
  rw [← q, ← q] at a b
  simp only [mul_zero, zero_add, Nat.sub_zero, mul_one, Nat.sub_self] at a b
  exact inv8_of a b
end Tables
end ByteValidator
