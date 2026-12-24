import Shared.Cryptography.Efficient
import Shared.Cryptography.Noise.Circuits
import Shared.Cryptography.Noise.Sampling

/-! # Arithmetic modulo `q` has circuits of size polynomial in `log q` -/

noncomputable section
namespace Cryptography
open Complexity Shared

private theorem bits_zmod {q : ℕ} [NeZero q] (x : ZMod q) : bits x = bin (Nat.clog 2 q) x.val := funext fun i => by
  change ((x.val / 2 ^ (i : Fin _).val : ℕ) : F2) = _
  rw [← ZMod.natCast_mod, bin, binDigit, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x.val / 2 ^ (i : Fin _).val) with h | h <;> simp [h]

/-- An operation on residues that an algorithm computes from the digits of the modulus and of the arguments. -/
private theorem hasCirc_of_efficient {g : ℕ → ℕ → ℕ → ℕ}
    (h : Efficient fun b (p : Str (b + 1) × Str b × Str b) => bin b (g (num p.1) (num p.2.1) (num p.2.2))) :
    ∃ s, PolyBounded s ∧ ∀ (q : ℕ) [NeZero q] (op : ZMod q → ZMod q → ZMod q), (∀ x y, (op x y).val = g q x.val y.val) →
      HasCirc (fun p : ZMod q × ZMod q => op p.1 p.2) (s (Nat.clog 2 q)) := by
  obtain ⟨s, hs, circ⟩ := h.polySize
  refine ⟨s, hs, fun q _ op eq => hasCirc_bits.1 ?_⟩
  have fits : q ≤ 2 ^ Nat.clog 2 q := Nat.le_pow_clog one_lt_two q
  have read : IsProj fun x : ZMod q => bin (Nat.clog 2 q) x.val := by simpa only [bits_zmod] using (IsProj.id (α := ZMod q)).bits
  refine ((circ (Nat.clog 2 q)).comp_proj ((IsProj.const (bin _ q)).prodMk
    ((read.comp IsProj.id.fst).prodMk (read.comp IsProj.id.snd)))).congr fun p => ?_
  simp only [bits_zmod, eq, num_bin ((ZMod.val_lt _).trans_le fits),
    num_bin (fits.trans_lt (Nat.pow_lt_pow_succ one_lt_two))]

theorem ringCirc_zmod : ∃ s, PolyBounded s ∧ ∀ (q : ℕ) [NeZero q], RingCirc (ZMod q) (s (Nat.clog 2 q)) := by
  let code := ext (enc : ℕ → _) fun b => Str (b + 1) × Str b × Str b
  have q : BTime code fun p => num p.2.1 := Noise.btime_num (by unfold code; ptime) (by unfold code; ptime)
  have x : BTime code fun p => num p.2.2.1 := Noise.btime_num (by unfold code; ptime) (by unfold code; ptime)
  have y : BTime code fun p => num p.2.2.2 := Noise.btime_num (by unfold code; ptime) (by unfold code; ptime)
  have digits {v} (h : BTime code v) : PTime code fun p => bin p.1 (v p) :=
    .lam (by unfold code; ptime) (.ite (.eq (BTime.testBit (PTime.weaken h) (by ptime)) (.const true)) (.const 1) (.const 0))
  obtain ⟨a, ha, add⟩ := hasCirc_of_efficient (g := fun q x y => (x + y) % q) (efficient_iff.2 (digits ((x.addNat y).modNat q)))
  obtain ⟨b, hb, sub⟩ := hasCirc_of_efficient (g := fun q x y => (x + (q - y)) % q)
    (efficient_iff.2 (digits ((x.addNat (q.subNat y)).modNat q)))
  obtain ⟨c, hc, mul⟩ := hasCirc_of_efficient (g := fun q x y => x * y % q) (efficient_iff.2 (digits ((x.mulNat y).modNat q)))
  refine ⟨_, (ha.add hb).add hc, fun q _ => ⟨(add q _ ZMod.val_add).mono (by omega), (sub q _ fun x y => ?_).mono (by omega),
    (mul q _ ZMod.val_mul).mono (by omega)⟩⟩
  rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_sub y.val_lt.le]
  simp [sub_eq_add_neg]

end Cryptography
