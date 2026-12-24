import Vrf.Symmetric.Ascon.Proof.Degree
/-! # On bits, the constraints hold for the witness alone -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Vole Vrf.Ascon Matrix
open Keys (Key lift place half)
variable {In : Type} (w : Bits Wit)

theorem wire_big {n} (h : 840 ≤ n) : wire w n = 0 := by unfold wire; rw [dif_neg (by omega), dif_neg (by omega)]
/-- The third lane is the product of the first two. -/
def Products : Prop := ∀ j < 64, wire w (128 + j) = wire w j * wire w (64 + j)
theorem bit_add {a b : F2} : a + b = 0 ↔ b = a := by revert a b; decide
theorem quad_iff : (∀ n, quad w n = 0) ↔ Products w := by
  constructor
  · intro h j hj
    have := h ⟨840 + j, by omega⟩
    simp only [quad, show ¬ (840 + j < 840) by omega, if_false] at this
    rw [show 840 + j - 840 = j by omega, show 840 + j - 776 = 64 + j by omega, show 840 + j - 712 = 128 + j by omega] at this
    exact bit_add.1 this
  · intro h n
    unfold quad
    split_ifs with hn
    · generalize wire w n = a; revert a; decide
    · have := h (n - 840) (by omega)
      rw [show 128 + (n.val - 840) = n - 712 by omega, show 64 + (n.val - 840) = n - 776 by omega] at this
      exact bit_add.2 this
theorem val_cast {n : ℕ} (h : n < 64) : (n : ZMod 64).val = n := ZMod.val_cast_of_lt h
theorem lifted_eq (h : Products w) (c : Fin 200) : lifted w c = lift (keyOf w) c := by
  have := c.2
  simp only [lifted, lift, keyOf, ZMod.val_natCast]
  split_ifs with h1 h2 h3 h4 <;> try omega
  · exact congrArg (wire w) (by omega)
  · exact congrArg (wire w) (by omega)
  · rw [← h _ (by omega)]; exact congrArg (wire w) (by omega)
  · exact congrArg (wire w) (by omega)
theorem place_two (j : ZMod 64) : place (keyOf w) 2 j = place (0, 0, 1) 2 j * lifted w (192 + j.val) := by
  simp only [place, lifted, keyOf, cons_val, show ¬ (192 + j.val < 192) by omega, if_false]
  split_ifs with h
  · simp; exact congrArg (wire w) (by omega)
  · simp
/-- A function of a column's three key bits that is affine in them and the product of the first two. -/
def Affine (g : F2 → F2 → F2 → F2) : Prop := ∀ a b e t, g a b (e * t) = g 0 0 0 + (g 1 0 0 + g 0 0 0) * a + (g 0 1 0 + g 0 0 0) * b +
  (g 1 1 0 + g 0 0 0 + (g 1 0 0 + g 0 0 0) + (g 0 1 0 + g 0 0 0)) * (a * b) + (g 0 0 e + g 0 0 0) * t
theorem affine_eq (h : Products w) (f : Key → Block) (g : Fin 5 → ZMod 64 → F2 → F2 → F2 → F2)
    (hf : ∀ k i j, f k i j = g i j (k.1 j) (k.2.1 j) (place k 2 j)) (hg : ∀ i j, Affine (g i j)) : affine w f = f (keyOf w) := by
  ext i j
  have hj := ZMod.val_lt j
  have z : ∀ a b, place (a, b, 0) 2 j = 0 := fun a b => by simp [place]
  simp only [affine, up, Ascon.map, Algebra.algebraMap_self, RingHom.id_apply, Pi.add_apply, hf, z, place_two, Pi.zero_apply, Pi.one_apply]
  rw [hg i j]
  simp only [lifted, keyOf, show j.val < 192 by omega, show 64 + j.val < 192 by omega, show 128 + j.val < 192 by omega, if_true,
    h _ hj]
theorem affine_sbox : ∀ (c : Fin 5 → F2) i, Affine fun a b t => sbox (c + ![a, 0, t, 0, b]) i := by
  unfold Affine; decide +kernel
theorem affine_unbox : ∀ (c : Fin 5 → F2) i x, Affine fun a b _ => unbox (c + ![0, 0, 0, a, b]) i + x := by
  unfold Affine; decide +kernel
theorem start_eq (h : Products w) (c : Block) : lin (start w c) = fwd 0 1 (c + place (keyOf w)) := by
  rw [start, affine_eq w h _ (fun i j a b t => sbox (column (c + const 0) j + ![a, 0, t, 0, b]) i) _ fun _ _ => affine_sbox _ _]
  · rfl
  · intro k i j
    simp only [layer]; congr 1; ext r
    fin_cases r <;> simp [column, place, add_right_comm] <;> rfl
theorem finish_eq (h : Products w) (y : Block) : finish w y = back 11 1 (y + mask (keyOf w)) := by
  rw [finish, affine_eq w h _ (fun i j a b _ => unbox (column (unlin y) j + ![0, 0, 0, a, b]) i + const 11 i j) _
    fun _ _ => affine_unbox _ _ _]
  · simp only [back, unround, add_zero, unlin_add, unlin_lin, mask]
  · intro k i j
    simp only [layer, Pi.add_apply]; congr 2; ext r
    fin_cases r <;> simp [column, put]

theorem flat_eq {K : Type} (z : State K) (i : Fin 5) (j : ZMod 64) : flat z (64 * i.val + j.val) = z i j := by
  have hj := ZMod.val_lt j
  unfold flat; congr 1
  · ext; simp; omega
  · rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, show ((64 : ℕ) : ZMod 64) = 0 by decide]; simp
theorem state_ext {K : Type} {z z' : State K} (h : ∀ n < 320, flat z n = flat z' n) : z = z' := by
  ext i j; rw [← flat_eq z, ← flat_eq z']; exact h _ (by have := ZMod.val_lt j; omega)
@[simp] theorem flat_zero (n) : flat (0 : Block) n = 0 := rfl
theorem ofNat_eq {n m : ℕ} [NeZero n] (r : Fin n) (h : m = r.val) : Fin.ofNat n m = r := by subst h; exact Fin.ofNat_val_eq_self r
theorem flat_index (n : ℕ) (h : n < 320) : 64 * (Fin.ofNat 5 (n / 64)).val + (n : ZMod 64).val = n := by
  simp only [Fin.val_ofNat, ZMod.val_natCast]; omega
theorem half_eq (b : Fin 2) (z : Block) (r : Fin 160) : half b z r = flat z (160 * b.val + r.val) := by
  unfold half flat; congr 1; ext; simp; omega
theorem unmask_iff (h : Products w) (s : St In) (z : Block) : z = unmask w s ↔
    half 0 z + s.d.2.1 *ᵥ lift (keyOf w) = s.pk.2.1 ∧ half 1 z + s.d.2.2 *ᵥ lift (keyOf w) = s.pk.2.2 := by
  have e : ∀ n < 320, flat (unmask w s) n = if n < 160 then (s.pk.2.1 + s.d.2.1 *ᵥ lift (keyOf w)) (Fin.ofNat _ n)
      else (s.pk.2.2 + s.d.2.2 *ᵥ lift (keyOf w)) (Fin.ofNat _ (n - 160)) := fun n hn => by
    simp only [flat, unmask, flat_index n hn, lifted_eq w h]; rfl
  have mv : ∀ a b c : F2, a + b = c ↔ a = c + b := by decide
  simp only [funext_iff (α := Fin 160), Pi.add_apply, mv, half_eq]
  constructor
  · rintro rfl
    refine ⟨fun r => ?_, fun r => ?_⟩
    · rw [e _ (by omega), if_pos (by simp), ofNat_eq r (by simp)]; rfl
    · rw [e _ (by omega), if_neg (by simp), ofNat_eq r (by simp)]; rfl
  · rintro ⟨h1, h2⟩
    refine state_ext fun n hn => ?_
    rw [e n hn]
    split_ifs with h'
    · rw [ofNat_eq ⟨n, h'⟩ rfl]; simpa using h1 ⟨n, h'⟩
    · have := h2 ⟨n - 160, by omega⟩
      simp only [Fin.val_one, show 160 * 1 + (n - 160) = n by omega] at this
      rw [ofNat_eq ⟨n - 160, by omega⟩ rfl]; exact this
theorem gap_iff (x a m z : Block) (ha : lin a = fwd 0 1 x) : (∀ b, gap a m z b = 0) ↔ m = fwd 0 6 x ∧ z = fwd 0 11 x := by
  simp only [Bool.forall_bool, gap, add_eq_zero_iff, eq_back_iff, chiFwd_bits, chiBack_bits, ha, if_true, Bool.false_eq_true, if_false]
  have e1 : fwd 4 2 (fwd 1 3 (fwd 0 1 x)) = fwd 0 6 x := rfl
  have e2 : fwd 9 2 (fwd 6 3 (fwd 0 6 x)) = fwd 0 11 x := rfl
  rw [e1, ← e2]
  constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
theorem high_iff (s : St In) : (∀ n, high w s n = 0) ↔ (∀ b, gap (start w s.h) (state w 192) (finish w s.y) b = 0) ∧
    ∀ b, gap (start w s.d.1) (state w 512) (unmask w s) b = 0 := by
  constructor
  · intro h
    refine ⟨fun b => state_ext fun n hn => ?_, fun b => state_ext fun n hn => ?_⟩
    · have := h ⟨320 * b.toNat + n, by cases b <;> simp <;> omega⟩
      cases b
      · simpa [high, show n < 640 by omega, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (show n < 640 by omega), hn.not_ge] using this
      · simpa [high, show 320 + n < 640 by omega, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (show 320 + n < 640 by omega)] using this
    · have := h ⟨640 + 320 * b.toNat + n, by cases b <;> simp <;> omega⟩
      cases b
      · simpa [high, show (640 + n) % 320 = n by omega, Nat.mod_eq_of_lt (show n < 640 by omega), hn.not_ge] using this
      · simpa [high, show ¬ 960 + n < 640 by omega, show (960 + n) % 320 = n by omega, show (960 + n) % 640 = 320 + n by omega] using this
  · rintro ⟨h1, h2⟩ n
    unfold high
    split_ifs
    · rw [h1]; rfl
    · rw [h2]; rfl
theorem wire_witness (s : St In) (k : Key) (n) (h : n < 840) : wire (witness s k) n =
    if h : n < 192 then lift k ⟨n, by omega⟩ else if n < 512 then flat (fwd 0 6 (s.h + place k)) (n - 192)
    else if n < 832 then flat (fwd 0 6 (s.d.1 + place k)) (n - 512) else k.2.2 (Fin.ofNat 8 (n - 832)) := by
  obtain ⟨i, rfl⟩ : ∃ i : Wit, i.num = n :=
    if h' : n < 128 then ⟨.inl ⟨n, h'⟩, rfl⟩ else ⟨.inr ⟨n - 128, by omega⟩, by simp [Wit.num]; omega⟩
  exact wire_num _ i
theorem keyOf_witness (s : St In) (k : Key) : keyOf (witness s k) = k := by
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_)) <;> simp only [keyOf]
  · have := ZMod.val_lt j
    rw [wire_witness _ _ _ (by omega), dif_pos (by omega)]; simp [lift, this]
  · have := ZMod.val_lt j
    rw [wire_witness _ _ _ (by omega), dif_pos (by omega)]
    simp only [lift, show ¬ (64 + j.val < 64) by omega, show 64 + j.val < 128 by omega, if_true, if_false]
    rw [Nat.cast_add, ZMod.natCast_zmod_val, show ((64 : ℕ) : ZMod 64) = 0 by decide, zero_add]
  · have := j.2
    rw [wire_witness _ _ _ (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega), ofNat_eq j (by omega)]
theorem eq_witness (s : St In) : w = witness s (keyOf w) ↔
    Products w ∧ state w 192 = fwd 0 6 (s.h + place (keyOf w)) ∧ state w 512 = fwd 0 6 (s.d.1 + place (keyOf w)) := by
  have st : ∀ a n, n < 320 → flat (state w a) n = wire w (a + n) := fun a n hn => by
    simp only [flat, state, add_assoc, flat_index n hn]
  constructor
  · intro e
    have hw := fun n hn => (congrArg (wire · n) e).trans (wire_witness s (keyOf w) n hn)
    refine ⟨fun j hj => ?_, state_ext fun n hn => ?_, state_ext fun n hn => ?_⟩
    · rw [hw _ (by omega), dif_pos (by omega)]
      simp only [lift, keyOf, show ¬ (128 + j < 64) by omega, show ¬ 128 + j < 128 by omega, show 128 + j < 192 by omega, if_false,
        dif_pos, ZMod.val_natCast, show (128 + j) % 64 = j by omega]
    · rw [st _ _ hn, hw _ (by omega), dif_neg (by omega), if_pos (by omega)]; simp
    · rw [st _ _ hn, hw _ (by omega), dif_neg (by omega), if_neg (by omega), if_pos (by omega)]; simp
  · rintro ⟨h, h1, h2⟩
    ext i
    have := i.num_lt
    rw [← wire_num w i]
    simp only [witness]
    split_ifs with a b c
    · rw [← lifted_eq w h, lifted, if_pos a]
    · rw [← h1, st _ _ (by omega)]; exact congrArg (wire w) (by omega)
    · rw [← h2, st _ _ (by omega)]; exact congrArg (wire w) (by omega)
    · simp only [keyOf, Fin.val_ofNat]; exact congrArg (wire w) (by omega)
theorem exact_bits (s : St In) : ((∀ n, quad w n = 0) ∧ ∀ n, high w s n = 0) ↔ Valid s (keyOf w) ∧ w = witness s (keyOf w) := by
  rw [quad_iff, high_iff, eq_witness]
  have key : Products w → ((finish w s.y = fwd 0 11 (s.h + place (keyOf w)) ↔ s.y = fn (keyOf w) s.h) ∧
      (unmask w s = fwd 0 11 (s.d.1 + place (keyOf w)) ↔ T.Opens s.d s.pk (keyOf w))) := fun h => by
    refine ⟨?_, eq_comm.trans (unmask_iff w h s _)⟩
    rw [finish_eq w h, eq_comm, eq_back_iff, fn, fwd_perm]
    constructor
    · intro e; rw [e, add_assoc, add_self, add_zero]
    · intro e; rw [e, add_assoc, add_self, add_zero]
  constructor
  · rintro ⟨h, h1, h2⟩
    rw [gap_iff _ _ _ _ (start_eq w h _)] at h1 h2
    exact ⟨⟨(key h).2.1 h2.2, (key h).1.1 h1.2⟩, h, h1.1, h2.1⟩
  · rintro ⟨⟨v1, v2⟩, h, h1, h2⟩
    rw [gap_iff _ _ _ _ (start_eq w h _), gap_iff _ _ _ _ (start_eq w h _)]
    exact ⟨h, ⟨h1, (key h).1.2 v2⟩, h2, (key h).2.2 v1⟩
end Vrf.Symmetric.AsconVrf
