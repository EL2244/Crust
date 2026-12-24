import FlatLedger.CallBitStrings
import FlatLedger.CallRanges
import Forms.TurboShake
/-! Par, Fmt and Fm at real widths, for any function H on bit strings (kec is one), any hash functions for SLH-DSA at the sizes of the 128f sets,
any delivery and any transparent side. -/
namespace FlatLedger.Gate.OneCallLayout
theorem a2 {V : Type} [AddCommGroup V] [Module F V] (a b : V) : a + b + b = a := by rw [add_assoc, two_zero, add_zero]
section
variable [CmWidth]
open CmWidth (w)
/-- The commitment, 16 bits of number, zeros, and a 1 at bit 504. -/
def lf (c : Bv w) (β : ℕ) : Bv 512 := res 512 (cat w (ex c) (cat 16 (bits β) (bits (2 ^ (488 - w)))))
theorem lf_inj (c c' : Bv w) (β β' : ℕ) (h : β < 2 ^ 12) (h' : β' < 2 ^ 12) (e : lf c β = lf c' β') : c = c' ∧ β = β' := by
  have := CmWidth.hi
  constructor
  · funext i
    have := congrFun e ⟨i, by omega⟩
    simpa [lf, res, cat, ex] using this
  · rw [← val_bits_lt (n := 16) (m := β) (by omega), ← val_bits_lt (n := 16) (m := β') (by omega)]
    refine val_congr fun i hi => ?_
    have := congrFun e ⟨w + i, by omega⟩
    simpa [lf, res, cat, hi] using this
theorem lf_ne (c : Bv w) (β : ℕ) : lf c β ≠ 0 := fun e => by
  have hi := CmWidth.hi
  have := congrFun e ⟨504, by omega⟩
  simp only [lf, res] at this
  rw [cat, if_neg (by omega), cat, if_neg (by omega), show 504 - w - 16 = 488 - w by omega] at this
  simp [bits] at this
end
def words (σ : Fin 1068 → Bv 128) (j : ℕ) : Bv 128 := if h : j < 1068 then σ ⟨j, h⟩ else 0
def msb (n o : ℕ) (l : Lane) : Bv n := fun i => l (o + swap i)
def msg (pid : Bv 248) (m : Bv 256) : List F :=
  nb 8 0 ++ nb 8 31 ++ List.ofFn (msb 248 0 (ex pid)) ++ List.ofFn (msb 256 0 (ex m))
theorem msg_inj (pid) {m m' : Bv 256} (e : msg pid m = msg pid m') : m = m' := by
  have e := List.ofFn_injective (List.append_cancel_left e)
  funext i
  have k : swap (swap i) = i := by unfold swap; omega
  have := congrFun e ⟨swap i, by have := i.2; unfold swap; omega⟩
  simpa [msb, k, ex] using this
section
open Standards Standards.Rfc9861 Agree.Keccak Words.Field
/-- TurboSHAKE256 of the 135 bytes of a call with tag 22. A signature takes 126 squeezes of 136 bytes. -/
def stream (k : Bv 256) : Lane := fun n =>
  bits (TurboSHAKE256 (bytesOfBitsLsb (n := 135) (.ofFn fun i => blk (ex k) 0 0 22 i = 1)) 0x1F (n / 8 + 1))[n / 8].toNat (n % 8)
/-- The stream in calls of the permutation. -/
theorem stream_eq (k n) : stream k n =
    store (sponge (perm 3) (fun j => if j = 0 then load (blk (ex k) 0 0 22) else 0) (n / 1088)) (n % 1088) := by
  have add (a b : KS) (i : ℕ) (h : i < 1600) : (string (cube (a + b)))[i] = ((string (cube b))[i] ^^ (string (cube a))[i]) := by
    simp only [getElem_string, cube, Pi.add_apply, bit_add, Bool.xor_comm]
  have zero (i : ℕ) (h : i < 1600) : (string (cube 0))[i] = false := by rw [getElem_string]; rfl
  have last (i) (h : 1080 ≤ i) : blk (ex k) 0 0 22 i = bits 0x9F (i - 1080) := by
    simp only [blk, cat]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      show i - 512 - 512 - 51 - 5 = i - 1080 by omega]
  rw [stream, bits, ← BitVec.getLsbD, TurboSHAKE256]
  generalize blk (ex k) 0 0 22 = l at last
  generalize hb : (fun j : ℕ => if j = 0 then load l else (0 : KS)) = b
  have sp (j) : sponge (perm 3) b j = Nat.repeat (perm 3) j (perm 3 (b 0 + 0)) := by
    induction j with
    | zero => rw [add_zero, sponge, Nat.repeat]
    | succ j ih => rw [sponge, ih, show b (j + 1) = 0 by rw [← hb]; rfl, zero_add, Nat.repeat]
  let M := (bytesOfBitsLsb (n := 135) (.ofFn fun i => l i = 1)).toList
  have len : M.length = 135 := Vector.length_toList ..
  have := Agree.TurboShake.turbo_eq (r := 136) (by omega) (fun s => string (cube s)) (fun _ => True) (f := perm 3)
    (add := fun s j => b j + s) (zero := 0) M 0x1F ⟨trivial, Vector.ext fun i h => by simp [zero]⟩
    (fun s _ => ⟨trivial, string_perm (by omega) s⟩) (fun s _ j => ⟨trivial, fun i h => by
      rw [add, pad_eq, len, show ending 0x1F _ = [0x9F] by decide, ← hb]
      refine congrArg _ ?_
      rcases j with _ | j
      · simp only [if_true, getElem_load, mul_zero, zero_add]
        by_cases c : i < 1080
        · rw [List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem _ _ (by omega), Vector.getElem_toList,
            Agree.TurboShake.getElem_bytes _ _ _ (by omega) (by omega), decide_eq_true (by omega)]
          simp [Nat.div_add_mod, Words.Field.bit]
        · rw [last _ (by omega), List.getD_append_right _ _ _ _ (by omega), len, bits, bit_ite]
          by_cases d : i < 1088
          · rw [show i / 8 - 135 = 0 by omega, decide_eq_true (by omega), show i - 1080 = i % 8 by omega]; rfl
          · rw [decide_eq_false (by omega), Nat.testBit_lt_two_pow
              (lt_of_lt_of_le (by norm_num : 0x9F < 2 ^ 8) (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
      · simp only [Nat.succ_ne_zero, if_false, zero]
        rw [List.getD_eq_default _ _ (by simp [len]; omega)]; simp⟩)
    (L := n / 8 + 1) (i := n / 8) (j := n % 8) (by omega) (by omega)
  simp only [len, getElem_string, List.range_succ, List.range_zero, Nat.reduceDiv, Nat.reduceAdd, List.nil_append, List.foldl, ← sp,
    show n / 8 / 136 = n / 1088 by omega, show 8 * (n / 8 % 136) + n % 8 = n % 1088 by omega] at this
  rw [this, store]
  exact (by decide : ∀ a, (if bit a then 1 else 0 : F) = a) _
end
/-- 32 bytes as an integer, bit 255 cleared, bit 0 set. -/
irreducible_def nmf (k : Bv 256) : ℕ := 1 + 2 * val 254 fun i => ex k (i + 1)
theorem nmf_iff (k k' : Bv 256) : nmf k = nmf k' ↔ ∀ i < 254, ex k (i + 1) = ex k' (i + 1) := by
  rw [nmf_def, nmf_def, Nat.add_right_inj, Nat.mul_right_inj (by norm_num)]
  exact ⟨val_inj, val_congr⟩
/-- The first 7 bytes as an integer. -/
irreducible_def c7f (x : Bv 512) : ℕ := val 56 (ex x)
theorem ex_res {n l i} (h : i < n) : ex (res n l) i = l i := dif_pos h
variable [CmWidth]
/-- What stays free. -/
structure Side where
  pid : Bv 248
  H : List F → Bv 512
  S : Slh (Bv 128) (List F)
  (DK EK Text Coin : Type)
  Enc : EK → ℕ × Bv 256 × Text → Coin → List F
  Dec : DK → List F → Option (ℕ × Bv 256 × Text)
  dem : List F → List F
  (J eL : ℕ)
  eL_lt : eL < 2 ^ 40
  tins : List F → List (Bv 512)
  tins_ne : ∀ r, 0 ∉ tins r
  cap : List F → ℕ → ℕ → Option ℕ
  ok : ℕ → Sd → Bool
variable (Z : Side)
open Classical in
noncomputable abbrev par : Par (Bv 512) where
  K := Bv 256
  Cm := Bv CmWidth.w
  VK := Bv 256
  Sig := Fin 1068 → Bv 128
  Id := Bv 512
  Rest := List F
  Ent := List F
  Dem := List F
  DK := Z.DK
  EK := Z.EK
  Text := Z.Text
  Coin := Z.Coin
  dCm := Classical.decEq _
  dId := Classical.decEq _
  h c := Z.H (enc Z.pid c)
  cut x := res CmWidth.w (ex x)
  c32 x := res 256 (ex x)
  c7 := c7f
  fmt := nmf
  top := 2 ^ 256 - 1
  fmt_pos _ := by rw [nmf_def]; omega
  fmt_lt k := by have := val_lt 254 fun i => ex k (i + 1); rw [nmf_def]; omega
  xor a b := a + b
  xor_cancel := a2
  sxor a b := a + b
  sxor_cancel := a2
  st k j := msb 128 (128 * j) (stream k)
  Ver vk m σ := Z.S.Verify (msb 128 0 (ex vk)) (msb 128 128 (ex vk)) (msg Z.pid m) (words σ)
  Enc := Z.Enc
  Dec := Z.Dec
  dem := Z.dem
  J := Z.J
  E := 2 ^ 15
  γ := 512
  Λ := 4096
  dE := 10
  dN := 29
  dF := 28
  room := 2 ^ 14
  E_pos := by norm_num
  lag := by norm_num
  fitN := by norm_num
  fitF := by norm_num
  zero := 0
  leaf := lf
  X := 2 ^ 12
  X_ge := by norm_num
  leaf_inj := lf_inj
  leaf_ne := lf_ne
  tins := Z.tins
  cap := Z.cap
  ok t s := decide (TxF Z.eL s) && Z.ok t s
noncomputable def fmt : Fmt (par Z) where
  I := Lane
  V := Bv 128
  M := List F
  xor _ _ := rfl
  zero := rfl
  X := rfl
  top := by change 2 ^ 256 - 1 < 2 ^ 256; omega
  hh l := Z.H (str 1088 l)
  base k f := blk (cat 256 (ex k) (ex Z.pid)) 0 f 11
  cw := cwI
  td := td
  dbase x i := blk (ex x) 0 i 14
  nf _ _ _ := congrArg (fun l => Z.H (str 1088 l)) (blk_nf _ _ _)
  dm _ _ := rfl
  D0 _ _ := rfl
  D1 _ _ _ := congrArg (fun l => Z.H (str 1088 l)) (blk_cw _ _ _ _)
  slh := Z.S
  seed vk := msb 128 0 (ex vk)
  root vk := msb 128 128 (ex vk)
  msg := msg Z.pid
  words := words
  ver _ _ _ := Iff.rfl
  sx a b c := ⟨fun e j hj => by rw [e]; simp only [words, dif_pos hj]; rfl, fun e => funext fun j => by
    have := e j j.2; simp only [words, dif_pos j.2] at this; exact this.symm⟩
noncomputable def fm : Par.Fm (par Z) where
  id x := x ≠ 0
  tx := TxF Z.eL
  en d := d.length < 2 ^ 51
  tx_n _ h := h.n.trans (by norm_num)
  tx_id s _ i h e := Z.tins_ne s.rest (e ▸ List.mem_of_mem_head? h)
  top := by change 2 ^ 256 - 1 < 2 ^ 256; omega
  dE := by norm_num
  dN := by norm_num
  dF := by norm_num
theorem bits_iff (x y : Bv 512) : (par Z).bits x = (par Z).bits y ↔ ∀ i < 254, ex x (i + 1) = ex y (i + 1) :=
  (nmf_iff (res 256 (ex x)) (res 256 (ex y))).trans
    (forall₂_congr fun i hi => by rw [ex_res (by omega), ex_res (by omega)])
theorem fm_in (c : Cl) (h : (fm Z).In c) : InL Z.eL c := by
  cases c
  case fe1 => exact fun e => h _ e rfl
  all_goals exact h
theorem fm_inj (a b : Cl) (ha : (fm Z).In a) (hb : (fm Z).In b) (e : enc Z.pid a = enc Z.pid b) : a = b :=
  enc_inj Z.eL_lt _ _ _ (fm_in Z a ha) (fm_in Z b hb) e
/-- The validator tests the format. -/
theorem form_fmt {x : (par Z).Mined} (h : x.Ok) : (fm Z).tx x.f.sd := by
  have := h.ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1
omit [CmWidth] in
theorem sd_rng {W} {P : Par W} {r : P.Req} (A) (h : r.Ok) (c : ∀ x, P.c7 x < 2 ^ 56) (t : P.top < 2 ^ 256) {s} (e : s = r.sd A) :
    s.n = r.n ∧ s.rest = r.rest ∧ s.vbal.natAbs < 2 ^ 51 ∧ s.a < 2 ^ 256 ∧ s.chg < 2 ^ 56 ∧ s.outs.length + 1 = s.n ∧
    s.ents.length + 1 = s.n ∧ ∀ x ∈ s.ents, ∃ j, 1 ≤ j ∧ j < r.n ∧ (r.outs j).ent = x := by
  have two := h.two
  subst e
  refine ⟨rfl, rfl, h.vbal, (Par.name_lt _).trans t, Nat.xor_lt_two_pow (h.wlt.trans (by norm_num)) (c _),
    by simp [Par.Req.sd]; omega, by simp [Par.Req.sd]; omega, fun x hx => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  have := List.mem_range'_1.mp hj
  exact ⟨j, this.1, by omega, rfl⟩
/-- Approve's tests on class and lengths give the format. -/
theorem req_fmt {r : (par Z).Req} (A) (h : r.Ok) (n : r.n ≤ 16) (e : ∀ j, 1 ≤ j → j < r.n → (r.outs j).ent.length = Z.eL)
    (l : r.rest.length < 2 ^ 50) : TxF Z.eL (r.sd A) := by
  generalize hs : r.sd A = s
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := sd_rng A h (fun x => (c7f_def x).trans_lt (val_lt 56 (ex x))) (fm Z).top hs.symm
  exact ⟨a1 ▸ n, a3, a4, a5, a6, a7, fun x hx => by obtain ⟨j, a, b, rfl⟩ := a8 x hx; exact e j a b, a2 ▸ l⟩
end FlatLedger.Gate.OneCallLayout
