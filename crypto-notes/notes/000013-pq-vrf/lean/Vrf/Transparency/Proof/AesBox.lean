import Vrf.Transparency.Statement.AesNet
import Vrf.Transparency.Proof.Net
import Faest.Proof.CSEnc
import Vrf.Math.GF
/-! The inverse S-box, checked by the kernel on all 256 bytes at once: bit `a` of a word is the value of a wire on byte `a`. -/
namespace Vrf.Transparency.Nets
open Wire Faest Vrf.Math
variable {I T : Type}

def sliced (x : I → ℕ) (v : T → ℕ) : Wire I T → ℕ
  | .input i => x i | .zero => 0 | .one => (1 <<< 256) - 1 | .and τ => v τ | .add a b => sliced x v a ^^^ sliced x v b
theorem bit_sliced (x : I → ℕ) (v : T → ℕ) {a : ℕ} (h : a < 256) (w : Wire I T) :
    Math.bit (sliced x v w) a = w.eval (fun i => Math.bit (x i) a) fun τ => Math.bit (v τ) a := by
  induction w with
  | zero => simp [sliced, Math.bit, eval]
  | one => rw [sliced, Nat.one_shiftLeft, Math.bit, Nat.testBit_two_pow_sub_one]; simp [h, eval]
  | add a b ha hb => rw [sliced, bit_xor, ha, hb]; rfl
  | _ => rfl
theorem bit_and (a b i : ℕ) : Math.bit (a &&& b) i = Math.bit a i * Math.bit b i := by
  unfold Math.bit; rw [Nat.testBit_and]; cases a.testBit i <;> cases b.testBit i <;> rfl
/-- Bit `j` of the S-box's values, and of its arguments. -/
def values : Fin 8 → ℕ := ![0x4f1ead396f247a0410bdb210c006eab568ab4bfa8acb7a13b14ede67096c6eed,
  0xc870974094ead8a96a450b2ef33486b4e61a4c5e97816f7a7bae007d4c53fc7d,
  0xac39b6c0d6ce2efc577d64e03b0c3ffb23a869a2a428c424a16387fb3b48b4c6,
  0x4e9ddb76c892fb1be9da849cf6ac6c1b2568ea2effa8527d109020a2193d586a,
  0xf210a3aece472e532624b286bc48ecb4f7f17a494ce30f58c2b0f97752b8b11e,
  0x54b248130b4f256f7d8dcc4706319e086bc2aa4e0d787aa4f8045f7b6d98dd7f,
  0x21e0b833255917823f6bcb91b30db559e4851b3bf3ab2560980a3cc2c2fdb4ff,
  0x52379de7b844e3e14cb3770196ca0329e7bac28f866aac825caa2ec7bf977090]
def args : Fin 8 → ℕ := ![0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
  0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
  0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
  0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
  0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
  0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
  0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
  0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]
theorem tables : ∀ a < 256, ∀ j, Math.bit (values j) a = byteBits (sboxAffine (Enc.inv8 (byte a))) j ∧
    Math.bit (args j) a = byteBits (byte a) j := by decide +kernel
def step (v : BoxTag → ℕ) (τ : BoxTag) : ℕ := sliced values v (unbox.ops τ).1 &&& sliced values v (unbox.ops τ).2
def gatesOut : BoxTag → ℕ := step (step (step (step 0)))
theorem check : (∀ τ, gatesOut τ = step gatesOut τ) ∧ ∀ j, sliced values gatesOut (unbox.out j) = args j := by decide +kernel
theorem unbox_layered : unbox.Layered 0 boxLevel := by unfold Net.Layered; decide +kernel
/-- On the bits of `sbox b`, the net gives the bits of `b`. -/
theorem unbox_maps (b : B8) {v} (s : unbox.Solves (byteBits (sbox b)) v) (j) :
    (unbox.out j).eval (byteBits (sbox b)) v = byteBits b j := by
  obtain ⟨a, ha, rfl⟩ := Enc.byte_surj b
  have e : byteBits (sbox (byte a)) = fun j => Math.bit (values j) a := funext fun j => by
    rw [sbox_affine, Enc.pow254, (tables a ha j).1]
  rw [e] at s ⊢
  have s' : unbox.Solves (fun j => Math.bit (values j) a) fun τ => Math.bit (gatesOut τ) a := fun τ => by
    rw [← bit_sliced _ _ ha, ← bit_sliced _ _ ha, ← bit_and]; exact congrArg (Math.bit · a) (check.1 τ)
  rw [unbox_layered.unique s s', ← bit_sliced _ _ ha, check.2, (tables a ha j).2]

end Vrf.Transparency.Nets
