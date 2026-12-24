import Vrf.Transparency.Statement.Bytes.Scheme
import Vrf.Transparency.Proof.AsconKeys
/-! The constraints on bytes are those of `asconKeys` in another numbering, so they are exact. -/
noncomputable section
namespace Vrf.Transparency
open Vrf.Vole Transparency.Lists Vrf.Ascon Vrf.Math

theorem LineDeg.comp {K ι κ : Type} [Field K] {d : ℕ} {φ : (ι → K) → K} (h : LineDeg d φ) (e : ι → κ) :
    LineDeg d fun x : κ → K => φ (x ∘ e) := fun w v => h (w ∘ e) (v ∘ e)
/-- Exactness passes to a renumbering. -/
theorem Keys.Exact.renumber {K Key Pub U Y : Type} [Field K] [Algebra F2 K] {C D : Keys K Key Pub U Y} {d : ℕ} (h : C.Exact d)
    (e : C.X → D.X) (m : C.M → D.M) (j : D.J → C.J) (nk : D.NK → C.NK) (nc : D.NC → C.NC)
    (sk : nk.Surjective) (sc : nc.Surjective) (opens : D.opens = C.opens) (label : D.label = C.label)
    (keyCheck : ∀ p n x, D.keyCheck p n x = C.keyCheck p (nk n) (x ∘ e)) (keyBit : ∀ i x, D.keyBit i x = C.keyBit (j i) (x ∘ e))
    (check : ∀ p a n x y, D.check p a n x y = C.check p a (nc n) (x ∘ e) (y ∘ m)) (bits : ∀ k i, D.bits k i = C.bits k (j i))
    (key : ∀ x, D.key x = C.key (x ∘ e)) (fill : ∀ p k, D.fill p k ∘ e = C.fill p k)
    (mid : ∀ p k a, D.mid p k a ∘ m = C.mid p k a) : D.Exact d := by
  have all : ∀ p x, (∀ n, D.keyCheck p n (inK K x) = 0) → ∀ n, C.keyCheck p n (inK K (x ∘ e)) = 0 := fun p x g n => by
    obtain ⟨n, rfl⟩ := sk n; exact (keyCheck ..).symm.trans (g n)
  refine ⟨fun p k o => ⟨fun n => ?_, ?_⟩, fun p x g => ⟨?_, fun i => ?_⟩, fun p k a o l n => ?_, fun p x a y g f => ?_,
    fun p n => ?_, fun i => ?_, fun p a n => ?_⟩
  · have := (h.fill p k (opens ▸ o)).1 (nk n); rw [← fill] at this; exact (keyCheck ..).trans this
  · rw [key, fill, (h.fill p k (opens ▸ o)).2]
  · rw [opens, key]; exact (h.opens p _ (all p x g)).1
  · rw [keyBit, key]; exact ((h.opens p _ (all p x g)).2 (j i)).trans (congrArg _ (bits ..).symm)
  · have := h.mid p k a (opens ▸ o) (label ▸ l) (nc n); rw [← fill, ← mid] at this; exact (check ..).trans this
  · rw [label, key]
    refine h.label p _ a (y ∘ m) (all p x g) fun n => ?_
    obtain ⟨n, rfl⟩ := sc n; exact (check ..).symm.trans (f n)
  · rw [funext (keyCheck p n)]; exact LineDeg.comp (h.degKey p _) e
  · rw [funext (keyBit i)]; exact LineDeg.comp (h.degBit _) e
  · simp only [check]; exact LineDeg.comp (h.degCheck p a (nc n)) (Sum.map e m)

namespace Bytes
open Nets (KeyBit Bit)
variable {A : Type} [Field A] [Algebra F2 A] {long : Bool}
theorem keyed_entry (c : State F2) (k : ℕ → Lane A) (z) :
    keyed Ascon.sbox (inLanes long) c (fun w => k w) z = entry long (map (algebraMap F2 A) c) k z := by
  funext i j
  have g : ∀ (s : State F2) (t : Fin 5 → A), (∀ i, algebraMap F2 A (s i j) = t i) →
      algebraMap F2 A (layer Ascon.sbox (c + s) i j) = Ascon.sbox (column (map (algebraMap F2 A) c) j + t) i := fun s t e => by
    refine (map_sbox _ _ _).trans ?_; congr 1; funext i; simp [column, Ascon.map, e]
  simp only [keyed, entry]
  cases long <;> congr <;> refine g _ _ fun i => ?_ <;> fin_cases i <;> simp [inLanes]
theorem keyed_last (c : State F2) (k : ℕ → Lane A) (z) :
    keyed unbox ![3, 4, 0] c ![k 0, k 1, 0] z = Ascon.keyed unbox 3 (map (algebraMap F2 A) c) (k 0, k 1) z := by
  funext i j
  have g : ∀ (s : State F2) (t : State A), (∀ i, algebraMap F2 A (s i j) = t i j) →
      algebraMap F2 A (layer unbox (c + s) i j) = layer unbox (map (algebraMap F2 A) c + t) i j := fun s t e => by
    refine (map_unbox _ _ _).trans ?_; unfold Ascon.layer; congr 1; funext i; simp [column, Ascon.map, e]
  simp only [keyed, Ascon.keyed, Matrix.cons_val, Pi.zero_apply, mul_zero, add_zero]
  congr <;> refine g _ _ fun i => ?_ <;> fin_cases i <;> simp [put]
theorem calls_eq (h y : State F2) (k : ℕ → Lane A) (z m b) : calls long h y (fun w => k w) z m b =
    asconCheck long (map (algebraMap F2 A) h) (map (algebraMap F2 A) y) k z m b := by
  cases b
  · simp only [calls, asconCheck, keyed_entry, Ascon.map_add, Ascon.map_const]
  · have := keyed_last (unlin y) k z
    rw [map_unlin] at this
    simp only [calls, asconCheck, Ascon.last, ← this, Fin.val_zero, Fin.val_one]

theorem read_lt {β : Type} [Zero β] {n : ℕ} (x : Fin n → β) {i : ℕ} (h : i < n) : read x i = x ⟨i, h⟩ := dif_pos h
/-- The number of a bit of a state. -/
def bitNo (b : Bit) : Fin 320 := ⟨64 * b.1 + b.2.val, by have := ZMod.val_lt b.2; omega⟩
/-- The place of each part of a key's string. -/
def place (long : Bool) : KeyBit long ⊕ ZMod 64 ⊕ Bit → Lifted long
  | .inl j => ⟨if j.val < 128 then j else j + 64, by have := j.2; unfold keyBits; split <;> omega⟩
  | .inr (.inl j) => ⟨128 + j.val, by have := ZMod.val_lt j; unfold keyBits; omega⟩
  | .inr (.inr b) => ⟨keyBits long + 64 + bitNo b, by have := (bitNo b).2; omega⟩
/-- The entry that `flat` reads. -/
def entryOf (n : ℕ) : Bool × Bit := (decide (320 ≤ n), .ofNat 5 (n % 320 / 64), n)
theorem entryOf_no (c : Bool) (b : Bit) : entryOf (320 * c.toNat + bitNo b) = (c, b) := by
  revert c b; decide +kernel
theorem keyWords_eq {β : Type} [Zero β] (x : Lifted long → β) :
    keyWords x = fun w : Fin 3 => Nets.word ((x ∘ place long) ∘ .inl) w := by
  funext w j
  have := ZMod.val_lt j
  fin_cases w
  · exact (read_lt x (by unfold keyBits; omega)).trans ((dif_pos (by simp; omega)).trans
      (congrArg x (Fin.ext (by simp [place]; omega)))).symm
  · exact (read_lt x (by unfold keyBits; omega)).trans ((dif_pos (by simp; omega)).trans
      (congrArg x (Fin.ext (by simp [place]; omega)))).symm
  · show (if j.val < 8 * long.toNat then read x (192 + j.val) else 0) = _
    split
    · exact (read_lt x (by unfold keyBits; omega)).trans ((dif_pos (by simp; omega)).trans
        (congrArg x (Fin.ext (by simp [place]; omega)))).symm
    · exact Eq.symm (show Nets.word _ 2 j = 0 from dif_neg (by omega))
theorem read_key {β : Type} [Zero β] (x : Lifted long → β) (j : KeyBit long) :
    read x (if j.val < 128 then j else j + 64) = x (place long (.inl j)) := read_lt x (place long (.inl j)).2
theorem read_product {β : Type} [Zero β] (x : Lifted long → β) (j : ZMod 64) :
    read x (128 + j.val) = x (place long (.inr (.inl j))) := read_lt x (place long (.inr (.inl j))).2
theorem state_key {β : Type} [Zero β] (x : Lifted long → β) :
    stateAt x (keyBits long + 64) = fun i j => x (place long (.inr (.inr (i, j)))) := by
  funext i j
  exact (congrArg _ (add_assoc ..)).trans (read_lt x (place long (.inr (.inr (i, j)))).2)
theorem state_mid {β : Type} [Zero β] (x : Fin 320 → β) : stateAt x 0 = fun i j => x (bitNo (i, j)) := by
  funext i j
  exact (congrArg (read x) (by simp [bitNo])).trans (read_lt x (bitNo (i, j)).2)
theorem flat_no {β : Type} (s : State β) (b : Bit) : flat (fun _ => s) (bitNo b) = s b.1 b.2 := by
  have := entryOf_no false b
  simp only [Bool.toNat_false, mul_zero, zero_add] at this
  exact congrArg (fun e : Bool × Bit => s e.2.1 e.2.2) this
theorem read_word {β : Type} [Zero β] (k : KeyBit long → β) (w : ℕ) (j : ZMod 64) : read k (64 * w + j.val) = Nets.word k w j := rfl
theorem flat_calls (h y : F320) (x : Lifted long → K) (m : State K) (n : ℕ) :
    flat (calls long (F320.lanes h) (F320.lanes y) (keyWords x) (fun j => read x (128 + j.val)) m) n =
    asconCheck long (map (algebraMap F2 K) (F320.lanes h)) (map (algebraMap F2 K) (F320.lanes y)) (Nets.word ((x ∘ place long) ∘ .inl))
      (fun j => x (place long (.inr (.inl j)))) m (entryOf n).1 (entryOf n).2.1 (entryOf n).2.2 := by
  rw [keyWords_eq, funext (read_product x), ← calls_eq]; rfl
/-- The constraint of a key with the number n. -/
def keyEntry (n : Fin 704) : ZMod 64 ⊕ Bool × Bit := if n.val < 64 then .inl (n.val : ZMod 64) else .inr (entryOf (n - 64))
theorem keyCheck_eq (p : Pub) (n : Fin 704) (x : Lifted long → K) :
    (keys long).keyCheck p n x = (asconKeys K (Word 127) long).keyCheck p (keyEntry n) (x ∘ place long) := by
  unfold keyEntry
  split
  · next h =>
    have e : ((n.val : ZMod 64)).val = n := ZMod.val_natCast_of_lt h
    have a := congrFun (congrFun (keyWords_eq x) 0) n.val
    have b := congrFun (congrFun (keyWords_eq x) 1) n.val
    have c := read_product x n.val
    simp only [keyWords, Matrix.cons_val, e] at a b c
    exact (if_pos h).trans (congrArg₂ _ (congrArg₂ _ a b) c)
  · next h => exact (if_neg h).trans ((flat_calls ..).trans (by rw [state_key]; simp only [asconKeys, Function.comp_apply]))
theorem fill_place (p : Pub) (k : Key long) : (keys long).fill p k ∘ place long = (asconKeys K (Word 127) long).fill p k := by
  funext i
  simp only [keys, asconKeys, Function.comp]
  rcases i with j | j | b
  · have := j.2
    by_cases h : j.val < 128
    · rw [if_pos (by simp [place, h])]; simp only [place, h, if_true]; exact read_lt k j.2
    · rw [if_neg (by simp [place, h]; omega), if_neg (by simp [place, h]; omega), if_pos (by simp [place, h, keyBits])]
      simp only [place, h, if_false, Nat.add_sub_cancel]; exact read_lt k j.2
  · have := ZMod.val_lt j
    rw [if_neg (by simp [place]), if_pos (by simp [place]; omega), Sum.elim_inr, Sum.elim_inl, Pi.mul_apply, ← read_word, ← read_word]
    simp only [place]
    rw [show 128 + j.val - 128 = 64 * 0 + j.val by omega, show 128 + j.val - 64 = 64 * 1 + j.val by omega]
  · rw [if_neg (by simp [place, keyBits]; omega), if_neg (by simp [place, keyBits]; omega), if_neg (by simp [place])]
    simp only [place, Nat.add_sub_cancel_left, flat_no, middle, Sum.elim_inr, Function.uncurry]
theorem keysExact : KeysExact := fun long => by
  refine (asconExact K (Word 127) long).1.renumber (place long) bitNo id keyEntry (fun n : Fin 640 => entryOf n)
    ?_ ?_ rfl rfl keyCheck_eq (fun i x => read_key x i) (fun p a n x y => (flat_calls ..).trans ?_) (fun _ _ => rfl)
    (fun x => funext (read_key x)) fill_place fun p k a => funext fun b => flat_no (middle k (asconCall p a).1) b
  · rintro (j | ⟨c, b⟩)
    · exact ⟨⟨j.val, (ZMod.val_lt j).trans (by omega)⟩, (if_pos (ZMod.val_lt j)).trans (congrArg _ (ZMod.natCast_zmod_val j))⟩
    · exact ⟨⟨320 * c.toNat + bitNo b + 64, by have := (bitNo b).2; have := c.toNat_le; omega⟩,
        (if_neg (by simp)).trans (congrArg _ (entryOf_no c b))⟩
  · rintro ⟨c, b⟩
    exact ⟨⟨320 * c.toNat + bitNo b, by have := (bitNo b).2; have := c.toNat_le; omega⟩, entryOf_no c b⟩
  · rw [state_mid (β := K) y]; rfl
end Bytes
end Vrf.Transparency
