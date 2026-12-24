import TowerProofs.Blake2bInstance
/-! The pin binds the image: two files with one FD are equal, or G's low halves collide on two inputs at the same place of their trees. -/
namespace TowerProofs.GSeal.ImagePinning
open Rows
variable (G : In → Out)
/-- the input at node (h, i) -/
def inp (n : ℕ) (b : ByteArray) : ℕ → ℕ → In
  | 0, i => nd (tg 7 0 0 0 0 i) (d32 b (96 * i)) (d32 b (96 * i + 32)) (d32 b (96 * i + 64))
  | h + 1, i => nd (tg 7 0 (h + 1) 0 0 i) z4 (img G n b h (2 * i)) (if (2 * i + 1) * 2 ^ h < n then img G n b h (2 * i + 1) else z4)
def rt (b : ByteArray) : In := let n := (b.size + 95) / 96; nd 8 (img G n b (if n ≤ 1 then 0 else (n - 1).log2 + 1) 0) ⟨.ofNat 64 b.size, 0, 0, 0⟩ z4
def Cl (x y : In) : Prop := x ≠ y ∧ (G x).lo = (G y).lo
variable {G} {b c : ByteArray}
theorem le_nat (b) : ∀ n ≤ 8, ∀ o, (le b o n).toNat < 256 ^ n ∧ ∀ k < n, (le b o n).toNat / 256 ^ k % 256 = (b.get! (o + k)).toNat
  | 0, _, _ => ⟨Nat.one_pos, nofun⟩
  | n + 1, h, o => by
    have ⟨a, r⟩ := le_nat b n (by omega) (o + 1); have := (b.get! o).toNat_lt; have := Nat.pow_le_pow_right (show 0 < 256 by omega) (show n ≤ 7 by omega)
    have e : (le b o (n + 1)).toNat = (le b (o + 1) n).toNat * 256 + (b.get! o).toNat := by
      rw [le, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt ‹_›, Nat.shiftLeft_eq]
    refine ⟨by omega, fun | 0, _ => by simp only [pow_zero, add_zero]; omega | k + 1, l => ?_⟩
    rw [pow_succ', ← Nat.div_div_eq_div_mul, show (le b o (n + 1)).toNat / 256 = (le b (o + 1) n).toNat by omega, r k (by omega), add_right_comm, add_assoc]
theorem d32_inj {o} (h : d32 b o = d32 c o) (k) (u : o ≤ k) (v : k < o + 32) : b.get! k = c.get! k := by
  simp only [d32, D.mk.injEq, UInt64.toBitVec_inj] at h
  have q : ∀ p, le b p 8 = le c p 8 → p ≤ k → k < p + 8 → b.get! k = c.get! k := fun p e _ _ => UInt8.toNat_inj.1 (by
    rw [← Nat.add_sub_cancel' ‹p ≤ k›, ← (le_nat b 8 le_rfl p).2 _ (by omega), ← (le_nat c 8 le_rfl p).2 _ (by omega), e])
  by_contra n; simp only [n, imp_false] at q
  have := q _ h.1; have := q _ h.2.1; have := q _ h.2.2.1; have := q _ h.2.2.2; omega
theorem img_inj {n} (k : ∀ h i, ¬ Cl G (inp G n b h i) (inp G n c h i)) : ∀ h i, img G n b h i = img G n c h i → ∀ j, i * 2 ^ h ≤ j / 96 → j / 96 < (i + 1) * 2 ^ h → j / 96 < n → b.get! j = c.get! j
  | 0, i, e, j, u, v, _ => by
    have := not_not.1 (not_and'.1 (k 0 i) e); simp only [inp, nd, In.mk.injEq] at this
    have a := And.intro (d32_inj this.1 j) (And.intro (d32_inj this.2.2.1 j) (d32_inj this.2.2.2 j))
    by_contra n; simp only [n, imp_false] at a; omega
  | h + 1, i, e, j, u, v, w => by
    have := not_not.1 (not_and'.1 (k (h + 1) i) e); simp only [inp, nd, In.mk.injEq] at this
    by_cases l : j / 96 < (2 * i + 1) * 2 ^ h
    · exact img_inj k h _ this.2.2.1 j (by rwa [pow_succ', ← mul_assoc, mul_comm i] at u) l w
    · rw [if_pos (by omega), if_pos (by omega)] at this
      exact img_inj k h _ this.2.2.2 j (by omega) (by rwa [pow_succ', ← mul_assoc, mul_comm _ 2] at v) w
theorem pin_inj (e : fdOf G b = fdOf G c) (s : b.size < 2 ^ 64) (t : c.size < 2 ^ 64) : b = c ∨ Cl G (rt G b) (rt G c) ∨ ∃ n h i, Cl G (inp G n b h i) (inp G n c h i) := by
  by_contra x; simp only [not_or, not_exists] at x
  have := not_not.1 (not_and'.1 x.2.1 e); simp only [rt, nd, In.mk.injEq, D.mk.injEq] at this
  have z : b.size = c.size := by have := congrArg BitVec.toNat this.2.2.1.1; simp only [BitVec.toNat_ofNat] at this; omega
  rw [← z] at this
  refine x.1 (ByteArray.ext (Array.ext z fun j u v => ?_))
  have w : j / 96 < (b.size + 95) / 96 := by have : j < b.size := u; omega
  have := img_inj (x.2.2 _) _ _ this.1 j (by omega) (by split; omega; have := @Nat.lt_log2_self ((b.size + 95) / 96 - 1); omega) w
  cases b; cases c; simpa [ByteArray.get!, u, v] using this
#print axioms pin_inj
end TowerProofs.GSeal.ImagePinning
