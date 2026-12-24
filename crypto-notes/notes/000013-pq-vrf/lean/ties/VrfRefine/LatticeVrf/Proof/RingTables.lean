import VrfRefine.LatticeVrf.Proof.RingField
import VrfRefine.LatticeVrf.Proof.RingMath
/-! # The tables of the transform -/
noncomputable section
namespace VrfRefine.LatticeVrf.Ntt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust lattice_vrf Vrf.Lattice ring.field ring.ntt
open Fips204.Ntt (brv)

theorem mulmod_spec {β : Type} (a b : I128) (ha : 0 ≤ a.val ∧ a.val < (281474305622017 : ℤ)) (hb : 0 ≤ b.val ∧ b.val < (281474305622017 : ℤ)) (k : I128 → Result β) (post : β → Prop)
    (h : ∀ r : I128, 0 ≤ r.val → r.val < (281474305622017 : ℤ) → (r.val : Zq) = a.val * b.val → k r ⦃ post ⦄) :
    (do let i1 ← a * b; let i2 ← lift (IScalar.cast .I128 params.PRIME); let r ← i1 % i2; k r) ⦃ post ⦄ := by
  have hp := prime_val
  have b0 : 0 ≤ a.val * b.val := mul_nonneg ha.1 hb.1
  have b1 : a.val * b.val ≤ (281474305622017 : ℤ) * (281474305622017 : ℤ) := mul_le_mul ha.2.le hb.2.le hb.1 (by decide)
  step as ⟨i, ei⟩
  step with IScalar.cast_inBounds_spec as ⟨p, ep⟩
  step as ⟨r, er⟩
  rw [ep, hp, Int.tmod_eq_emod_of_nonneg (by omega)] at er
  refine h r (by omega) (by omega) ?_
  rw [← Int.cast_mul, ← ei]
  exact cast_of (k := -(i.val / (281474305622017 : ℤ))) (by omega)

theorem power_spec (b e0 : I64) (hb : 0 ≤ b.val ∧ b.val < (281474305622017 : ℤ)) (he : 0 ≤ e0.val) :
    power b e0 ⦃ r => 0 ≤ r.val ∧ r.val < (281474305622017 : ℤ) ∧ (r.val : Zq) = (b.val : Zq) ^ e0.val.toNat ⦄ := by
  unfold power
  step with IScalar.cast_inBounds_spec as ⟨s, es⟩
  have : power_loop e0 1#i128 s ⦃ r => 0 ≤ r.val ∧ r.val < (281474305622017 : ℤ) ∧ (r.val : Zq) = (b.val : Zq) ^ e0.val.toNat ⦄ := by
    unfold power_loop
    apply loop.spec_decr_nat (fun x => x.1.val.toNat) (fun x => 0 ≤ x.1.val ∧ (0 ≤ x.2.1.val ∧ x.2.1.val < (281474305622017 : ℤ)) ∧
      (0 ≤ x.2.2.val ∧ x.2.2.val < (281474305622017 : ℤ)) ∧ (x.2.1.val : Zq) * (x.2.2.val : Zq) ^ x.1.val.toNat = (b.val : Zq) ^ e0.val.toNat)
    · rintro ⟨e, r, s⟩ ⟨h0, h1, h2, h3⟩
      simp only at h0 h1 h2 h3 ⊢
      unfold power_loop.body
      split_ifs with c
      · have c' : 0 < e.val := by scalar_tac
        step as ⟨i, ei⟩
        rw [Int.tmod_eq_emod_of_nonneg h0] at ei
        have rest (r' : I128) (a0 : 0 ≤ r'.val) (a1 : r'.val < (281474305622017 : ℤ)) (a2 : (r'.val : Zq) = r.val * (s.val : Zq) ^ (e.val.toNat % 2)) :
            (do let i1 ← s * s; let i2 ← lift (IScalar.cast .I128 params.PRIME); let s1 ← i1 % i2; let e1 ← e / 2#i64
                ok (ControlFlow.cont (e1, r', s1) : ControlFlow (I64 × I128 × I128) I128)) ⦃ x => ∃ e1 s1, x = .cont (e1, r', s1) ∧
              0 ≤ e1.val ∧ 0 ≤ r'.val ∧ r'.val < (281474305622017 : ℤ) ∧ 0 ≤ s1.val ∧ s1.val < (281474305622017 : ℤ) ∧
                (r'.val : Zq) * (s1.val : Zq) ^ e1.val.toNat = (b.val : Zq) ^ e0.val.toNat ∧ e1.val.toNat < e.val.toNat ⦄ := by
          refine mulmod_spec s s h2 h2 _ _ fun s1 b0 b1 b2 => ?_
          step as ⟨e1, ee⟩
          rw [Int.tdiv_eq_ediv_of_nonneg h0] at ee
          refine ⟨_, _, rfl, by omega, a0, a1, b0, b1, ?_, by omega⟩
          rw [← h3, a2, b2, ← sq, ← pow_mul, mul_assoc, ← pow_add]
          congr 2; omega
        split_ifs with d
        · have : i.val = 1 := by scalar_tac
          simp only [bind_assoc]
          refine mulmod_spec r s h1 h2 _ _ fun r' a0 a1 a2 => spec_mono (rest r' a0 a1 ?_) ?_
          · rw [a2, show e.val.toNat % 2 = 1 by omega, pow_one]
          · rintro _ ⟨e1, s1, rfl, h⟩; exact h
        · have : i.val ≠ 1 := fun h => d (by scalar_tac)
          rw [bind_tc_ok]
          refine spec_mono (rest r h1.1 h1.2 ?_) ?_
          · rw [show e.val.toNat % 2 = 0 by omega, pow_zero, mul_one]
          · rintro _ ⟨e1, s1, rfl, h⟩; exact h
      · have : e.val = 0 := by scalar_tac
        simp only [spec_ok]
        exact ⟨h1.1, h1.2, by simpa [this] using h3⟩
    · exact ⟨he, by simp, by simp only; omega, by simp [es]⟩
  step with this as ⟨r, r0, r1, r2⟩
  have : (IScalar.cast .I64 r).val = r.val := by
    rw [IScalar.cast_val_eq]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
  rw [this]; exact ⟨r0, r1, r2⟩

theorem reverse_eq : ∀ n < 256, (BitVec.ofNat 8 n).reverse.toNat = brv n := by decide +kernel
abbrev Row := Array Constant 128#usize
/-- The constants of stage s. -/
def IsRow (t : Row) (ψ : Zq) (s : ℕ) : Prop := ∀ i < 128, IsConst t.val[i]! (tw ψ s i)

theorem twiddles_spec (r : I64) (hr : 0 ≤ r.val ∧ r.val < (281474305622017 : ℤ)) : twiddles r ⦃ t => ∀ s < 8, IsRow t.val[s]! r.val s ⦄ := by
  unfold twiddles
  step with const_spec as ⟨c, _⟩
  unfold twiddles_loop
  apply loop.spec_decr_nat (fun x => 1024 - x.2.val) (fun x => x.2.val ≤ 1024 ∧
    ∀ s < 8, ∀ i < 128, s * 128 + i < x.2.val → IsConst x.1.val[s]!.val[i]! (tw (r.val : Zq) s i))
  · rintro ⟨t, k⟩ ⟨h0, h1⟩
    simp only at h0 h1 ⊢
    unfold twiddles_loop.body STAGES HALF
    step as ⟨n, en⟩
    split_ifs with c
    · have c' : k.val < 1024 := by scalar_tac
      step as ⟨s, es⟩
      step as ⟨i, ei⟩
      have hs : s.val < 8 := by scalar_tac
      have hi : i.val < 128 := by scalar_tac
      have p0 : 0 < 2 ^ s.val := by positivity
      have p1 : 2 ^ s.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      have hb : s.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
      have sz : 2 ^ s.val < Usize.size := by have := Usize.bounds_eq; scalar_tac
      step as ⟨i2, e2, _⟩
      step as ⟨i3, e3, _⟩
      rw [Nat.one_shiftLeft, Nat.mod_eq_of_lt sz] at e2 e3
      step as ⟨i4, e4⟩
      have := Nat.mod_lt i.val p0
      rw [e3] at e4
      step as ⟨f, ef⟩
      step with UScalar.cast_inBounds_spec as ⟨i5, e5⟩
      have v6 : (⟨i5.bv.reverse⟩ : U8).val = brv (2 ^ s.val + i.val % 2 ^ s.val) := by
        rw [← reverse_eq _ (by omega), ← e4, ← e2, ← ef, ← e5]
        exact (show ∀ v : BitVec 8, v.reverse.toNat = (BitVec.ofNat 8 v.toNat).reverse.toNat by simp) i5.bv
      unfold core.num.U8.reverse_bits
      rw [bind_tc_ok]
      generalize (⟨i5.bv.reverse⟩ : U8) = i6 at v6 ⊢
      step with UScalar.hcast_inBounds_spec as ⟨i7, e7⟩
      step with power_spec as ⟨i8, p0, p1, p2⟩
      step with const_spec as ⟨c, hc⟩
      rw [p2, e7, Int.toNat_natCast, v6] at hc
      step as ⟨a, back, ea, eb⟩
      step as ⟨a1, ea1⟩
      step as ⟨k1, ek⟩
      refine ⟨by omega, fun s' hs' i' hi' h => ?_, by omega⟩
      rw [eb, aset _ _ _ _ hs]
      split_ifs with d
      · rw [ea1, aset _ _ _ _ hi]
        split_ifs with d'
        · rw [d, d']; exact hc
        · rw [ea, ← getElem!_pos, ← d]; exact h1 s' hs' i' hi' (by scalar_tac)
      · exact h1 s' hs' i' hi' (by scalar_tac)
    · simp only [spec_ok]
      exact fun s hs i hi => h1 s hs i hi (by scalar_tac)
  · exact ⟨by simp, by simp⟩

def ψ : Zq := 111395257068977
def ψ' : Zq := 58431343920990
theorem ψ_pow : ψ ^ 256 = -1 := by decide +kernel
theorem ψ_inv : ψ * ψ' = 1 := by decide +kernel
theorem forward_table : FORWARD ⦃ t => ∀ s < 8, IsRow t.val[s]! ψ s ⦄ := by
  unfold FORWARD ROOT; exact twiddles_spec _ (by simp)
theorem inverse_table : INVERSE ⦃ t => ∀ s < 8, IsRow t.val[s]! ψ' s ⦄ := by
  unfold INVERSE INVERSE_ROOT; exact twiddles_spec _ (by simp)
end VrfRefine.LatticeVrf.Ntt
