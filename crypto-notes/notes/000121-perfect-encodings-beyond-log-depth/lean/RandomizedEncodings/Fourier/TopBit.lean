import RandomizedEncodings.Fourier.Arithmetic

/-!
# Sending only the top bit

Suppose that the matrix `G` is `2 ^ p` times a matrix `F` of bits, plus junk `Z S`. We work modulo `2 ^ (p + 1)`. The
encoder sends the coefficients `S z` of the junk in full, under masks `r`. Then `G z + Z r` is `2 ^ p F z` plus a number
that the decoder knows, so its top bit is enough.
-/

noncomputable section

namespace RandomizedEncodings.Fourier

open Complexity Finset Matrix

/-- The numbers of `p + 1` bits. -/
abbrev Number (p : ℕ) : Type := ZMod (2 ^ (p + 1))

variable {p : ℕ} {X ι κ M : Type}

/-- The most significant bit. -/
def msb (g : Number p) : F2 := (g.val / 2 ^ p : ℕ)

theorem msb_natCast (n : ℕ) : msb (n : Number p) = (n / 2 ^ p : ℕ) := by
  rw [msb, ZMod.val_natCast, Nat.pow_succ, Nat.mod_mul_right_div_self, ZMod.natCast_mod]

theorem msb_add (n : ℕ) (g : Number p) : msb (2 ^ p * (n : Number p) + g : Number p) = n + msb g := by
  have : 2 ^ p * n + g = (2 ^ p * n + g.val : ℕ) := by simp
  rw [this, msb_natCast, Nat.mul_add_div (Nat.two_pow_pos p), Nat.cast_add, msb]

/-- Some way to write numbers as strings. -/
def digits (p : ℕ) : Number p ≃ (Fin (p + 1) → F2) := Fintype.equivOfCardEq (by simp)

/-- A list of strings, read as numbers. -/
def numbers (w : κ × Fin (p + 1) → F2) : κ → Number p := fun c => (digits p).symm fun b => w (c, b)

/-- A list of bits, read as the numbers `0` and `1`. -/
def lift (z : M → F2) : M → Number p := fun m => (z m).val

variable [Fintype κ] [Fintype M] (G : Matrix ι M (Number p)) (Z : Matrix ι κ (Number p)) (S : Matrix κ M (Number p))

/-- The top bits of `G z + Z r`, and all bits of `S z + r`. -/
def send (z : M → F2) (r : κ × Fin (p + 1) → F2) : ι ⊕ κ × Fin (p + 1) → F2
  | .inl i => msb ((G *ᵥ lift z) i + (Z *ᵥ numbers r) i)
  | .inr (c, b) => digits p ((S *ᵥ lift z) c + numbers r c) b

/-- The decoder removes the top bit of the junk. -/
def receive (w : ι ⊕ κ × Fin (p + 1) → F2) : ι → F2 :=
  fun i => w (.inl i) + msb ((Z *ᵥ numbers fun j => w (.inr j)) i)

theorem numbers_send (z : M → F2) (r : κ × Fin (p + 1) → F2) :
    (numbers fun j => send G Z S z r (.inr j)) = S *ᵥ lift z + numbers r :=
  funext fun _ => (digits p).symm_apply_apply _

theorem receive_send {F : Matrix ι M F2} (hG : G = F.map (fun b => 2 ^ p * (b.val : Number p)) + Z * S) (z : M → F2)
    (r : κ × Fin (p + 1) → F2) : receive Z (send G Z S z r) = F *ᵥ z := by
  funext i
  have top : (G *ᵥ lift z) i + (Z *ᵥ numbers r) i =
      2 ^ p * (∑ m, (F i m).val * (z m).val : ℕ) + (Z *ᵥ (S *ᵥ lift z + numbers r)) i := by
    rw [hG, add_mulVec, mulVec_add, mulVec_mulVec, Pi.add_apply, Pi.add_apply, add_assoc, Nat.cast_sum, Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun m _ => by rw [Nat.cast_mul, ← mul_assoc]; rfl
  rw [receive, numbers_send, send, top, msb_add, add_add_cancel_right, Nat.cast_sum]
  exact sum_congr rfl fun m _ => by rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem send_injective (z : M → F2) : Function.Injective (send G Z S z) := fun r r' e => by
  have same : numbers r = numbers r' :=
    add_left_cancel (a := S *ᵥ lift z) (by rw [← numbers_send G Z, ← numbers_send G Z, e])
  exact funext fun j => congrFun ((digits p).symm.injective (congrFun same j.1)) j.2

variable {m d : ℕ}

theorem hasDepth_send (hκ : Fintype.card κ ≤ 2 ^ m) (hM : Fintype.card M ≤ 2 ^ m) {V : Set (X → F2)} {z : X → M → F2}
    {r : X → κ × Fin (p + 1) → F2} (hz : ∀ i, HasDepth V d fun x => z x i) (hr : ∀ j, HasDepth V d fun x => r x j)
    (j : ι ⊕ κ × Fin (p + 1)) : HasDepth V (d + (m + 3) * (p + 2)) fun x => send G Z S (z x) (r x) j := by
  have hR : Fintype.card (Number p) ≤ 2 ^ (p + 1) := (ZMod.card _).le
  have bits (i : M) : ValueDepth V (d + 2 * (p + 1)) fun x => lift (p := p) (z x) i :=
    (ValueDepth.of_bit (hz i) fun b => (b.val : Number p)).mono (by omega)
  have masks (c : κ) : ValueDepth V (d + 2 * (p + 1)) fun x => numbers (r x) c :=
    ValueDepth.of_bits (fun b => hr (c, b)) (digits p).symm
  rcases j with i | ⟨c, b⟩
  · exact ((ValueDepth.mulVec hR hM bits G i).add hR (ValueDepth.mulVec hR hκ masks Z i) msb).mono (by linarith)
  · exact ((ValueDepth.mulVec hR hM bits S c).add hR ((masks c).mono (Nat.le_add_right _ _)) (digits p · b)).mono
      (by linarith)

theorem hasMapDepth_receive (hκ : Fintype.card κ ≤ 2 ^ m) : HasMapDepth (receive Z) ((m + 3) * (p + 2)) := fun i =>
  ((HasDepth.coord (Sum.inl i)).add (ValueDepth.mulVec (ZMod.card _).le hκ
    (fun c => ValueDepth.of_bits (d := 0) (fun b => .coord (Sum.inr (c, b) : ι ⊕ κ × Fin (p + 1))) (digits p).symm)
    Z i msb)).mono (by linarith)

end RandomizedEncodings.Fourier
