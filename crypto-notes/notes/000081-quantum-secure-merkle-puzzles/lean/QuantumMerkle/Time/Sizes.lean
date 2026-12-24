import QuantumMerkle.Budget
import QuantumMerkle.Time.Sieve

/-! # The parameters in memory

A party first computes the sizes of the protocol from its budget, and finds the field. -/

noncomputable section
namespace QuantumMerkle.Time
open Complexity.WordRAM
variable {Γ Γ' : Type} [Stored Γ] [Stored Γ'] {β : Γ → Type} [∀ a, Stored (β a)] {ℓ n t : Γ → ℕ}

theorem depth_le_self (ℓ : ℕ) : depth ℓ ≤ ℓ := by
  have := one_add_mul_le_pow (a := (1 / 2 : ℝ)) (by norm_num) ℓ
  rw [depth_le_iff_real, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
  linarith

/-- The depth is found by comparing powers of `2` and `3`. -/
theorem few_depth (hm : Quick fun a => 2 ^ ℓ a) : Few fun a => depth (ℓ a) := by
  have hℓ := Few.of_two_pow hm
  have index : Few fun z : Σ a, Fin (ℓ a) => z.2.val := hℓ.weaken.of_le Fast.var.finVal fun z => z.2.2.le
  have three : Quick fun z : Σ a, Fin (ℓ a) => 3 ^ z.2.val := by
    refine (index.iterate (fun _ x => 3 * x) (.const 1) (by fast) (hm.mulNat hm).weaken fun z i le => ?_).congr
      fun _ => (mul_left_iterate_apply_one 3).symm
    rw [mul_left_iterate_apply_one, ← mul_pow]
    exact (Nat.pow_le_pow_left (by norm_num) i).trans (Nat.pow_le_pow_right (by norm_num) (le.trans z.2.2.le))
  refine hℓ.of_le ((hℓ.findGreatest (p := fun a j => ¬depth (ℓ a) ≤ j - 1) ?_).congr fun a => ?_) fun _ => depth_le_self _
  · exact ((FastDec.leNat (hℓ.quick.weaken.mulNat (quick_two_pow index.quick hm.weaken fun z => z.2.2.le))
      ((Fast.const 2).mulNat three)).congr fun _ => depth_le_iff).not
  · exact (Nat.findGreatest_eq_iff.2 ⟨depth_le_self _, by omega, by omega⟩).symm

theorem quick_two_pow_log2 (hn : Quick n) : Quick fun a => 2 ^ (n a).log2 :=
  hn.log2.two_pow (hn.addNat (.const 1)) fun a => by
    rcases eq_or_ne (n a) 0 with zero | pos
    · simp [zero]
    · exact (Nat.log2_self_le pos).trans (Nat.le_succ _)

/-- The length of the lists is found from the budget by trying every `ℓ`. -/
theorem quick_two_pow_labelBits (hn : Quick n) (ht : Quick t) : Quick fun a => 2 ^ labelBits (n a) (t a) := by
  have hm : Quick fun z : Σ a, Fin (n a).log2 => 2 ^ (z.2.val + 1) :=
    quick_two_pow (by fast) (quick_two_pow_log2 hn).weaken fun z => z.2.2
  have hk := quick_two_pow (few_depth hm).quick hm fun _ => depth_le_self _
  exact quick_two_pow ((Few.log2 hn).findGreatest
    (.leNat ((((Fast.const 3).mulNat ht.weaken).mulNat (hk.powConst 2)).mulNat hm) hn.weaken))
    (quick_two_pow_log2 hn) fun _ => labelBits_le_log2

/-- The size of a protocol: the length of a label, and the number of copies. -/
structure Size where
  (ℓ t : ℕ)
  large : 12 ≤ ℓ
  pos : 1 ≤ t

/-- The number `t m`. Up to logarithmic factors, this is the time that a party may take. -/
abbrev Size.total (p : Size) : ℕ := p.t * 2 ^ p.ℓ

/-- A party keeps `m`, `t` and the irreducible polynomial in memory. -/
instance : Stored Size := .comap fun p => (2 ^ p.ℓ, p.t, modulus p.ℓ)

/-- The parameters are in memory. -/
structure Known (p : Γ → Size) : Prop where
  quick : Quick p

namespace Known
variable {p : Γ → Size} (hp : Known p)

theorem self : Known fun p => p := ⟨Fast.self⟩

include hp

theorem comp {φ : Γ' → Γ} (hφ : Quick φ) : Known fun a => p (φ a) := ⟨quick_comp hp.quick hφ⟩

theorem weaken : Known fun z : Σ a, β a => p z.1 := ⟨hp.quick.weaken⟩

private theorem parts : Quick fun a => (2 ^ (p a).ℓ, (p a).t, modulus (p a).ℓ) := hp.quick.same

protected theorem m : Quick fun a => 2 ^ (p a).ℓ := hp.parts.fst

protected theorem t : Quick fun a => (p a).t := hp.parts.snd.fst

protected theorem modulus : Quick fun a => modulus (p a).ℓ := hp.parts.snd.snd

protected theorem ℓ : Few fun a => (p a).ℓ := .of_two_pow hp.m

protected theorem d : Few fun a => depth (p a).ℓ := few_depth hp.m

protected theorem k : Few fun a => leaves (p a).ℓ :=
  (hp.ℓ.pow 2).of_le (quick_two_pow hp.d.quick hp.m fun _ => depth_le_self _) fun a => by
    have := two_mul_leaves_le (p a).large
    omega

protected theorem entryBits : Few fun a => entryBits (p a).ℓ :=
  ((hp.k.add hp.d).of_le ((hp.k.add hp.d).quick.subNat (.const 1)) fun _ => Nat.sub_le ..).mul hp.ℓ

end Known

/-- The parameters are put in memory in time about `m`. -/
theorem fast_size {p : Γ → Size} (hm : Quick fun a => 2 ^ (p a).ℓ) (ht : Quick fun a => (p a).t) :
    Fast (fun a => (p a).total) p :=
  ((fast_of_quick hm).pair ((fast_of_quick ht).pair
    ((fast_modulus hm).mono fun a => Nat.le_mul_of_pos_left _ (p a).pos))).same

end QuantumMerkle.Time
