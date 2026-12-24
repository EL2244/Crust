import Mathlib.Data.List.Forall2
import BlakeMatrices.Field
import SlhCircuit.Numerals
import SlhCircuit.GlueText
namespace SlhRows
open Fast
open TowerField
theorem toN_acc (l : B) : ∀ a, l.foldl (fun a b => 2 * a + b.toNat) a = a * 2 ^ l.length + toN l := by
  induction l with
  | nil => simp [toN]
  | cons b l ih => intro a; rw [toN, List.foldl_cons, List.foldl_cons, ih, ih, List.length_cons]; ring
theorem toN_app (a b : B) : toN (a ++ b) = toN a * 2 ^ b.length + toN b := by rw [toN, List.foldl_append, toN_acc]; rfl
theorem toN_cons (b l) : toN (b :: l) = 2 ^ l.length * b.toNat + toN l := by rw [show b :: l = [b] ++ l from rfl, toN_app]; simp [toN, Nat.mul_comm]
theorem toN_lt (l : B) : toN l < 2 ^ l.length := by
  induction l with
  | nil => simp [toN]
  | cons b l ih => rw [toN_cons, List.length_cons, Nat.pow_succ]; cases b <;> simp <;> omega
theorem toN_zs (n) : toN (zs n) = 0 := by induction n <;> simp_all [zs, List.replicate_succ, toN_cons]; rfl
@[simp] theorem nb_len (n v) : (nb n v).length = n := by simp [nb]
@[simp] theorem zs_len (n) : (zs n).length = n := by simp [zs]
@[simp] theorem b64_len (x) : (b64 x).length = 64 := nb_len _ _
theorem nb_succ (n v) : nb (n + 1) v = v.testBit n :: nb n v := by
  simp only [nb, List.range_succ_eq_map, List.map_cons, List.map_map]; congr 1; apply List.map_congr_left; intro j _; simp only [Function.comp]; congr 1; omega
theorem nb_congr {n v u} (h : ∀ i < n, v.testBit i = u.testBit i) : nb n v = nb n u := List.map_congr_left fun j m => h _ (by have := List.mem_range.1 m; omega)
theorem nb_toN (l : B) : nb l.length (toN l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons, nb_succ, toN_cons]; congr 1
    · rw [Nat.testBit_two_pow_mul_add _ (toN_lt l)]; cases b <;> simp
    · refine (nb_congr fun i h => ?_).trans ih; rw [Nat.testBit_two_pow_mul_add _ (toN_lt l), if_pos h]
theorem toN_nb (n v) : toN (nb n v) = v % 2 ^ n := by
  induction n with
  | zero => simp [nb, toN, Nat.mod_one]
  | succ n ih => rw [nb_succ, toN_cons, ih, nb_len, Nat.toNat_testBit, Nat.mod_pow_succ, Nat.add_comm]
theorem nb_split (a b v) : nb (a + b) v = nb a (v / 2 ^ b) ++ nb b v := by
  induction a with
  | zero => simp [nb]
  | succ a ih => rw [show a + 1 + b = a + b + 1 by omega, nb_succ, nb_succ, ih, Nat.testBit_div_two_pow]; rfl
theorem nb_pd {n} {l : B} (h : l.length ≤ n) : zs (n - l.length) ++ l = nb n (toN l) := by
  have := nb_toN (zs (n - l.length) ++ l); rw [toN_app, toN_zs] at this; simpa [Nat.sub_add_cancel h] using this.symm
theorem b64_toN {l : B} (h : l.length = 64) : b64 (BitVec.ofNat 64 (toN l)) = l := by
  have := toN_lt l; rw [b64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h ▸ this), ← h, nb_toN]
theorem getD_nb {n j} (v) (h : j < n) : (nb n v).getD j false = v.testBit (n - 1 - j) := by simp [nb, List.getD_eq_getElem?_getD, h]
theorem toN_bit (l : B) (i) (h : i < l.length) : (toN l).testBit i = l.getD (l.length - 1 - i) false := by
  have := getD_nb (n := l.length) (j := l.length - 1 - i) (toN l) (by omega); rw [nb_toN] at this; rw [this]; congr 1; omega
theorem w32_bit (f o i) (h : i < 32) : (w32 f o).getLsbD i = f (o + (31 - i)) := by
  rw [w32, BitVec.getLsbD_ofNat, toN_bit _ _ (by simpa using h)]; simp [h, List.getD_eq_getElem?_getD, show 31 - i < 32 by omega]
def gb (V : List K) (n : Nat) : Bool := (V.getD (n / 64) 0).getLsbD (63 - n % 64)
theorem gdl {α} (a b : List α) (d n) (h : n < a.length) : (a ++ b).getD n d = a.getD n d := by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem gdr {α} (a b : List α) (d n) : (a ++ b).getD (a.length + n) d = b.getD n d := by simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
theorem bitsL_cons (x V) : bitsL (x :: V) = b64 x ++ bitsL V := rfl
theorem bitsL_app (U V) : bitsL (U ++ V) = bitsL U ++ bitsL V := List.flatMap_append
theorem bitsL_len (V) : (bitsL V).length = 64 * V.length := by induction V <;> simp_all [bitsL_cons, Nat.mul_add, Nat.add_comm]; rfl
theorem bitsL_getD (V) : ∀ n, (bitsL V).getD n false = gb V n := by
  induction V with
  | nil => intro n; simp [bitsL, gb]
  | cons x V ih =>
    intro n; rw [bitsL_cons]; by_cases h : n < 64
    · rw [gdl _ _ _ _ (by simpa), b64, getD_nb _ h, gb, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; rfl
    · obtain ⟨k, rfl⟩ : ∃ k, n = (b64 x).length + k := ⟨n - 64, by simp; omega⟩
      rw [gdr, ih, gb, gb, b64_len, show (64 + k) / 64 = k / 64 + 1 by omega, show (64 + k) % 64 = k % 64 by omega]; rfl
theorem msgW_bit (V : List K) (i b) (h : b < 32) : (msgW (V.getD · 0) i).getLsbD b = gb V (16 + (32 * i + (31 - b))) := by
  unfold msgW gb; split
  · rw [hf_bit _ _ _ h]; congr 2 <;> omega
  · rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hf_bit _ _ _ h, hf_bit _ _ _ (by omega)]
    by_cases c : b < 16
    · simp only [c, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_xor]; congr 2 <;> omega
    · rw [BitVec.getLsbD_of_ge _ (48 + b) (by omega)]; simp only [c, h, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.xor_false]; congr 2 <;> omega
theorem comp_congr (h) {m n : Nat → W} (e : ∀ i < 16, m i = n i) : comp h m = comp h n := by
  have a : (List.range 16).map m = (List.range 16).map n := List.map_congr_left fun i c => e i (List.mem_range.1 c)
  have b : ∀ m : Nat → W, (List.range 16).foldl (fun s t => rnd s (Kc t) (m t)) h = ((List.range 16).map fun t => (t, m t)).foldl (fun s p => rnd s (Kc p.1) p.2) h := fun m => by rw [List.foldl_map]
  rw [comp, comp, a, b, b n, List.map_congr_left (f := fun t => (t, m t)) (g := fun t => (t, n t)) fun i c => by rw [e i (List.mem_range.1 c)]]
attribute [local irreducible] comp
def hw : Nat → St W → List K → St W | 0, s, _ => s | n+1, s, V => hw n (comp s (msgW (V.getD · 0))) (V.drop 8)
theorem hw_succ (n s V) : hw (n + 1) s V = hw n (comp s (msgW (V.getD · 0))) (V.drop 8) := (rfl)
theorem bl_succ (f n o s) : blocks f (n + 1) s o = blocks f n (comp s fun i => w32 f (o + 32 * i)) (o + 512) := (rfl)
theorem hw_blocks (f n) : ∀ o s V, (∀ j < 512 * n, f (o + j) = gb V (16 + j)) → blocks f n s o = hw n s V := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro o s V h; rw [bl_succ, hw_succ, ih _ _ (V.drop 8), comp_congr (n := msgW (V.getD · 0))]
    · intro i hi; apply BitVec.eq_of_getLsbD_eq; intro b hb; rw [w32_bit _ _ _ hb, msgW_bit _ _ _ hb, Nat.add_assoc, h _ (by omega)]
    · intro j hj; rw [Nat.add_assoc, h _ (by omega), gb, gb, show (16 + (512 + j)) / 64 = 8 + (16 + j) / 64 by omega, show (16 + (512 + j)) % 64 = (16 + j) % 64 by omega]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
theorem blocks_add (f k n) : ∀ o s, blocks f (k + n) s o = blocks f n (blocks f k s o) (o + 512 * k) := by
  induction k with
  | zero => intros; rw [Nat.zero_add]; rfl
  | succ k ih => intro o s; rw [show k + 1 + n = k + n + 1 by omega, bl_succ, ih, bl_succ, show o + 512 + 512 * k = o + 512 * (k + 1) by omega]
def Str (V : List K) (m : B) : Prop := ∃ b, bitsL V = zs 16 ++ (m ++ b)
theorem Str.get {V m} (h : Str V m) (j) (c : j < m.length) : m.getD j false = gb V (16 + j) := by
  obtain ⟨b, e⟩ := h; rw [← bitsL_getD, e]; have := gdr (zs 16) (m ++ b) false j; rw [zs_len] at this; rw [this, gdl _ _ _ _ c]
theorem sha_split {U V pre rest k n} (hu : Str U pre ∨ k = 0) (lp : pre.length = 512 * k) (hv : Str V (rest ++ pad (pre ++ rest).length)) (lr : (rest ++ pad (pre ++ rest).length).length = 512 * n) :
    sha256 (pre ++ rest) = outB (hw n (hw k IV U) V) := by
  rw [sha256]; generalize pad _ = p at *
  have g : ∀ j, (pre ++ rest ++ p).toArray.getD j false = (pre ++ (rest ++ p)).getD j false := by intro j; simp [List.getD_eq_getElem?_getD]
  rw [show (pre ++ rest ++ p).toArray.size / 512 = k + n by rw [List.size_toArray, List.append_assoc, List.length_append, lp, lr]; omega, blocks_add, hw_blocks _ k 0 _ U, hw_blocks _ n _ _ V]
  · intro j c; rw [g, Nat.zero_add, ← lp, gdr, hv.get _ (lr ▸ c)]
  · intro j c; rcases hu with hu | rfl
    · rw [g, Nat.zero_add, gdl _ _ _ _ (lp ▸ c), hu.get _ (lp ▸ c)]
    · omega
theorem nb_hf (x : K) : nb 32 (hf x 32).toNat ++ nb 32 (hf x 0).toNat = b64 x := by
  rw [b64, show nb 64 x.toNat = _ from nb_split 32 32 _]; congr 1 <;> refine nb_congr fun i h => ?_
  · rw [Nat.testBit_div_two_pow, BitVec.testBit_toNat, hf_bit _ _ _ h, Nat.add_comm]; rfl
  · rw [BitVec.testBit_toNat, hf_bit _ _ _ h, Nat.zero_add]; rfl
theorem outB_st (p) : outB (stW p) = b64 (p 0) ++ b64 (p 1) ++ (b64 (p 2) ++ b64 (p 3)) := by simp only [outB, stW, nb_hf]
theorem b64_cat (a b : W) : b64 (a ++ b) = nb 32 a.toNat ++ nb 32 b.toNat := by
  rw [← nb_hf]; congr 3 <;> apply BitVec.eq_of_getLsbD_eq <;> intro i h <;> rw [hf_bit _ _ _ h, BitVec.getLsbD_append] <;> simp [h]
/-- H is the state after PK.seed and 48 zero bytes -/
def Mid (seed : B) (H : St W) : Prop := seed.length = 128 ∧ ∃ U, Str U (seed ++ zs 384) ∧ H = hw 1 IV U
theorem th_eq {seed H a x V n} (m : Mid seed H) (hv : Str V (a ++ x ++ pad (512 + (a ++ x).length))) (lr : (a ++ x).length + (pad (512 + (a ++ x).length)).length = 512 * n) : th seed a x = (outB (hw n H V)).take 128 := by
  obtain ⟨l, U, u, rfl⟩ := m
  have e : (seed ++ zs 384 ++ (a ++ x)).length = 512 + (a ++ x).length := by rw [List.length_append, List.length_append, l, zs_len]
  rw [th, sha_split (k := 1) (.inl u) (by simp [l]) (e ▸ hv) (by rw [e, List.length_append]; exact lr)]
@[simp] theorem adr_len (a b c d e f) : (adr a b c d e f).length = 176 := by simp [adr]
end SlhRows
