import VrfRefine.AsconRing.Proof.Numbers
import VrfRefine.AsconRing.Statement.Games
import Vrf.Math.Leftover.Proof.Rescale
/-! # Uniform bytes give uniform keys and coins -/
set_option exponentiation.threshold 500
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Rust Classical Function Vrf.Ring Vrf.Ring.Code Vrf.Math Common

/-- A reading of L bytes that keeps every bit, into a type of the right size. -/
theorem read_bij {L : ℕ} {β : Type} [Finite β] (f : ℕ → β) (c : Nat.card β = 2 ^ (8 * L))
    (h : ∀ a b, f a = f b → ∀ i < 8 * L, bit a i = bit b i) : Bijective fun k : Fin L → Fin 256 => f (Code.number (.ofFn k)) := by
  refine (Nat.bijective_iff_injective_and_card _).2 ⟨fun k k' e => ?_, by rw [c, Nat.card_fun, pow_mul]; simp⟩
  have n (k : Fin L → Fin 256) : Code.number (.ofFn k) = bnum (unbytes (.ofFn k)) := by rw [bnum, bytes_unbytes]
  have z (k : Fin L → Fin 256) (i) (hi : 8 * L ≤ i) : (Code.number (.ofFn k)).testBit i = false :=
    Nat.testBit_lt_two_pow ((n k ▸ bnum_lt _).trans_le (Nat.pow_le_pow_right two_pos (by simpa using hi)))
  have : Code.number (.ofFn k) = Code.number (.ofFn k') := Nat.eq_of_testBit_eq fun i => by
    by_cases hi : i < 8 * L
    · exact bit_inj.1 (h _ _ e i hi)
    · rw [z k i (by omega), z k' i (by omega)]
  rw [n, n] at this
  exact List.ofFn_injective (by rw [← bytes_unbytes (.ofFn k), bnum_inj (by simp) this, bytes_unbytes])
theorem at_cast {a b s i : ℕ} (h : i < 64) (e : bit a (s + ((i : ℕ) : ZMod 64).val) = bit b (s + ((i : ℕ) : ZMod 64).val)) :
    bit a (s + i) = bit b (s + i) := by rwa [ZMod.val_natCast, Nat.mod_eq_of_lt h] at e
theorem pk_bij : Bijective strings.pk := read_bij (L := 40) (block · 0) (by simp [Block, Vrf.Ascon.State, Vrf.Ascon.Lane]) fun a b e i hi => by
  have := at_cast (Nat.mod_lt i (by omega)) (congrFun (congrFun e ⟨i / 64, by omega⟩) ((i % 64 : ℕ) : ZMod 64))
  rwa [Nat.zero_add, Nat.div_add_mod] at this
theorem sk_bij : Bijective strings.sk := read_bij (L := 20) (keyAt · 0) (by simp [KeyBits, Vrf.Ascon.Lane]) fun a b e i hi => by
  by_cases c : i < 64
  · simpa using at_cast c (congrFun (congrArg (·.1) e) (i : ZMod 64))
  by_cases d : i < 128
  · have := at_cast (i := i - 64) (by omega) (congrFun (congrArg (·.2.1) e) ((i - 64 : ℕ) : ZMod 64))
    rwa [show 0 + 64 + (i - 64) = i by omega] at this
  · have : bit a (0 + 128 + (i - 128)) = bit b (0 + 128 + (i - 128)) := congrFun (congrArg (·.2.2) e) ⟨i - 128, by omega⟩
    rwa [show 0 + 128 + (i - 128) = i by omega] at this
abbrev Spare := W.S.Mask → Vrf.Vole.Bits W.S.Spare
/-- The salt, the two seeds and the spare bits of the masks. -/
def coins (n : ℕ) : BitVec 128 × (BitVec 128 × BitVec 128) × Spare :=
  (word n 0 128, (word n 128 128, word n 256 128), fun m s => bit n (384 + 8 * mask m + s))
theorem word_bit {a b s l i : ℕ} (e : word a s l = word b s l) (h : s ≤ i) (h' : i < s + l) : bit a i = bit b i := by
  have := congrArg (·.getLsbD (i - s)) e
  simpa only [word, bit_inj, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, show i - s < l by omega, show s + (i - s) = i by omega,
    decide_true, Bool.true_and] using this
theorem card_word (n : ℕ) : Nat.card (BitVec n) = 2 ^ n := (Nat.card_congr (BitVec.equivFin (m := n)).toEquiv).trans (Nat.card_fin _)
theorem coins_bij : Bijective fun k : Fin 60 → Fin 256 => let n := Code.number (.ofFn k)
    (coins n, fun i : Fin 12 => bit n (384 + 8 * i + 7)) :=
  read_bij (L := 60) (fun n => (coins n, fun i : Fin 12 => bit n (384 + 8 * i + 7))) (by
    have : Nat.card Spare = 2 ^ 84 := by
      show Nat.card ((Fin 8 ⊕ Fin 4) ⊕ Empty → Fin 7 → ZMod 2) = _
      simp
    simp only [Nat.card_prod, card_word, this, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_add]) fun a b e i hi => by
  obtain ⟨e, u⟩ := Prod.mk.inj e
  obtain ⟨e0, e⟩ := Prod.mk.inj e
  obtain ⟨e1, s⟩ := Prod.mk.inj e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e1
  by_cases c0 : i < 128; · exact word_bit e0 (by omega) (by omega)
  by_cases c1 : i < 256; · exact word_bit e1 (by omega) (by omega)
  by_cases c2 : i < 384; · exact word_bit e2 (by omega) (by omega)
  obtain ⟨q, t, ht, rfl⟩ : ∃ q t, t < 8 ∧ i = 384 + 8 * q + t := ⟨(i - 384) / 8, (i - 384) % 8, by omega, by omega⟩
  by_cases c : t = 7
  · exact c ▸ congrFun u ⟨q, by omega⟩
  have ht : t < 128 - 121 := by omega
  by_cases d : q < 8
  · exact congrFun (congrFun s (.inl (.inl ⟨q, d⟩))) ⟨t, ht⟩
  · have : bit a (384 + 8 * (8 + (q - 8)) + t) = bit b (384 + 8 * (8 + (q - 8)) + t) :=
      congrFun (congrFun s (.inl (.inr ⟨q - 8, show q - 8 < 4 by omega⟩))) ⟨t, ht⟩
    rwa [show 8 + (q - 8) = q by omega] at this
theorem unif_coins [Fintype Spare] : (unif (Fin 60 → Fin 256)).map (fun k => coins (Code.number (.ofFn k))) = unif _ :=
  Vrf.Leftover.Proof.unif_map_of_equiv (.ofBijective _ coins_bij) _ fun _ => rfl
theorem unif_sk [Fintype KeyBits] : (unif (Fin 20 → Fin 256)).map strings.sk = unif KeyBits := unif_map_equiv (α := Fin 20 → Fin 256) (.ofBijective _ sk_bij)
end VrfRefine.AsconRing
