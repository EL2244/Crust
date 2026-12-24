import Vrf.Transparency.Main.AesNet
/-! # AES is one to one on blocks, for each key length -/
namespace VrfRefine.AsconRing
open Faest Function Vrf.Transparency.Nets
theorem byteBits_inj : Injective byteBits := fun a b h => by
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
  refine congrArg _ (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
  have := congrFun h ⟨i, hi⟩
  simp only [byteBits] at this
  revert this; cases a.getLsbD i <;> cases b.getLsbD i <;> decide
theorem sbox_inj : Injective sbox := fun a b h => byteBits_inj (funext fun j => by
  have s := unbox_layered.solves (byteBits (sbox a))
  rw [← unbox_maps a s, ← unbox_maps b (h ▸ s), h])
/-- Two lists with the same 16 bytes. -/
def Alike (a b : List B8) : Prop := ∀ i : Fin 16, a.getD i 0 = b.getD i 0
theorem Alike.unmix {a b} (h : Alike (mixColumns 4 a) (mixColumns 4 b)) : Alike a b := fun i => by
  have u (s : List B8) : let M (j : Fin 16) := (mixColumns 4 s).getD j 0; let p j := M j + byte 2 * byte 2 * (M j + M (below j 2))
      s.getD i 0 = byte 2 * (p i + p (below i 1)) + p (below i 1) + (p (below i 2) + p (below i 3)) := by
    have three : byte 3 = byte 2 + 1 := by decide
    have g (i : Fin 16) (f : ℕ → B8) : (tab (4 * 4) f).getD i 0 = f i := Enc.tab_getD _ _ i.2
    simp only [mixColumns, g, three]
    generalize byte 2 = w
    fin_cases i <;> simp only [below, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul] <;> grind
  rw [u a, u b]
  simp only [h _]
theorem Alike.unadd {a b k} (ha : a.length = 16) (hb : b.length = 16) (hk : k.length = 16) (h : Alike (addBytes a k) (addBytes b k)) :
    Alike a b := fun i => by
  have := h i
  rw [getD_addBytes ha hk, getD_addBytes hb hk] at this
  grind
theorem Alike.unshift {a b} (ha : a.length = 16) (hb : b.length = 16) (h : Alike (subShift 4 a) (subShift 4 b)) : Alike a b :=
  fun i => sbox_inj (by rw [← getD_subShift ha, ← getD_subShift hb, h])
theorem encrypt_inj {R : ℕ} {K a b : List B8} (hK : K.length = 16 * (R + 1)) (ha : a.length = 16) (hb : b.length = 16)
    (h : Alike (encrypt 4 R K a) (encrypt 4 R K b)) : Alike a b := by
  have key {r} (hr : r ≤ R) : (Faest.roundKey 4 K r).length = 16 := by simp only [Faest.roundKey, List.length_take, List.length_drop]; omega
  have sub (s) : (subShift 4 s).length = 16 := Enc.tab_length _ _
  have mix (s) : (mixColumns 4 s).length = 16 := Enc.tab_length _ _
  have len {m : List B8} (hm : m.length = 16) {r} (hr : r ≤ R) : (roundState 4 K m r).length = 16 := by
    cases r <;> simp [roundState, addBytes, mix, key hr, hm]
  have back (r) (hr : r ≤ R) (h : Alike (roundState 4 K a r) (roundState 4 K b r)) : Alike a b := by
    induction r with
    | zero => exact h.unadd ha hb (key hr)
    | succ r ih => exact ih (by omega) ((h.unadd (mix _) (mix _) (key hr)).unmix.unshift (len ha (by omega)) (len hb (by omega)))
  exact back _ (by omega) ((h.unadd (sub _) (sub _) (key le_rfl)).unshift (len ha (by omega)) (len hb (by omega)))
theorem length_long (k : BitVec 256) : (keyExpansion 8 4 14 (bytesOf k)).length = 16 * (14 + 1) := by
  unfold keyExpansion
  rw [Faest.OwPrp.foldl_ks_length 8 _ _ _ 8 le_rfl (bytesOf k) (Enc.tab_length _ _)]
  intro k i hi hk
  have h1 : (word k (i - 1)).length = 4 := by simp [word, hk]; omega
  have h2 : (word k (i - 8)).length = 4 := by simp [word, hk]; omega
  simp only [List.length_append, hk, addBytes, List.length_zipWith, h2]
  split <;> split <;> simp [rotWord, h1] <;> omega
attribute [local irreducible] encrypt keyExpansion
theorem aes256_injective (k) : Injective (aes 256 k) := fun a b h => blockBits_bijective.1 (funext fun p => by
  have e (x) : aes 256 k x = ofBytes 128 (encrypt 4 14 (keyExpansion 8 4 14 (bytesOf k)) (bytesOf x)) := aes_eq_encrypt (by decide) k x
  rw [e, e] at h
  have := encrypt_inj (a := bytesOf a) (b := bytesOf b) (length_long k) (Enc.tab_length _ _) (Enc.tab_length _ _) fun i =>
    byteBits_inj (funext fun j => by rw [← blockBits_ofBytes _ (i, j), h, blockBits_ofBytes])
  rw [blockBits_bytes, blockBits_bytes, this])
end VrfRefine.AsconRing
