import Vrf.Hash.Clock.Statement.Scheme
import Vrf.Math.Ahead.Tables
/-! The shape of the chains, and the digits of a uniform digest, which are uniform. -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Function Vrf.Ahead
open scoped ENNReal
namespace Chains
variable (c : Chains)

theorem v_ge : 8 ≤ c.v := by have := c.hv; nlinarith
theorem β_ge : 8 ≤ c.β := by have := c.hv; nlinarith
instance : NeZero c.v := ⟨by have := c.v_ge; omega⟩
theorem L_le : c.L ≤ 2 ^ 16 := Nat.pow_le_pow_right two_pos c.hv.2.1
theorem L_ge : 2 ^ 8 ≤ c.L := Nat.pow_le_pow_right two_pos c.β_ge
theorem top_succ : c.top + 1 = c.L := Nat.sub_add_cancel (Nat.two_pow_pos _)
theorem top_lt : c.top < c.L := c.top_succ ▸ Nat.lt_succ_self _
theorem top_val : (Fin.ofNat c.L c.top : ℕ) = c.top := Nat.mod_eq_of_lt c.top_lt
theorem le_top (d : Fin c.L) : d ≤ c.top := Nat.le_sub_one_of_lt d.2
theorem all_ge : 2040 ≤ c.v * c.top := Nat.mul_le_mul c.v_ge (show 255 ≤ c.top by have := c.L_ge; have := c.top_succ; omega)
theorem sum_lt : c.sum < c.v * c.top := by have := c.all_ge; unfold sum; omega
theorem steps_ge : 1020 ≤ c.v * c.top - c.sum := by have := c.all_ge; unfold sum; omega
theorem bits_le : c.v * c.β ≤ 256 := Nat.mul_le_mul c.hv.1 c.hv.2.1
theorem bits : 256 ^ 32 = c.L ^ c.v * 2 ^ (256 - c.v * c.β) := by
  rw [← pow_mul, ← pow_add, mul_comm c.β, Nat.add_sub_cancel' c.bits_le]; norm_num
/-- A string of n digits in the base k as v digits in the base L and a rest below M. -/
def rebase {n k v L M : ℕ} (h : k ^ n = L ^ v * M) : (Fin n → Fin k) ≃ (Fin v → Fin L) × Fin M :=
  (Equiv.arrowCongr Fin.revPerm (.refl _)).trans <| finFunctionFinEquiv.trans <| (finCongr h).trans <| finProdFinEquiv.symm.trans <|
    .prodCongr (finFunctionFinEquiv.symm.trans (Equiv.arrowCongr Fin.revPerm (.refl _))) (.refl _)
theorem sum_rev {n k : ℕ} (x : Fin n → Fin k) :
    (∑ j : Fin n, (x j.rev : ℕ) * k ^ (j : ℕ)) = ∑ j : Fin n, k ^ (n - 1 - j : ℕ) * (x j : ℕ) :=
  Fintype.sum_equiv Fin.revPerm _ _ fun j => by
    have := j.2
    rw [Fin.revPerm_apply, Fin.val_rev, mul_comm]; congr 2; omega
theorem rebase_val {n k v L M : ℕ} (h : k ^ n = L ^ v * M) (x i) :
    ((rebase h x).1 i : ℕ) = (∑ j : Fin n, k ^ (n - 1 - j : ℕ) * (x j : ℕ)) / M / L ^ (v - (i + 1)) % L := by
  rw [← sum_rev]; rfl
/-- A digest as its digits and its other bits. -/
@[irreducible] def split : Node ≃ c.Digits × Fin (2 ^ (256 - c.v * c.β)) := rebase c.bits
theorem split_fst (x : Node) : (c.split x).1 = c.read x := by
  funext i
  refine Fin.ext ?_
  rw [split, rebase_val, read, Fin.val_ofNat]
  rw [Nat.div_div_eq_div_mul, ← pow_mul, ← pow_add]
  congr 3
  have := c.bits_le
  have : c.β * (c.v - (i + 1)) + c.β * (i + 1) = c.v * c.β := by rw [← mul_add, Nat.sub_add_cancel i.2, mul_comm]
  omega
theorem mean_read (f : c.Digits → ℝ≥0∞) : (mean (U Node) fun x => f (c.read x)) = mean (U c.Digits) f := by
  simp only [← split_fst]
  rw [U_equiv c.split fun p => f p.1, U_prod]; simp only [mean_const]
theorem read_mean (d : c.Digits) : (mean (U Node) fun x => ind (c.read x = d)) = (2 ^ (c.v * c.β) : ℝ≥0∞)⁻¹ := by
  rw [c.mean_read fun x => ind (x = d), mean_ind_eq, U_apply, show Nat.card c.Digits = 2 ^ (c.v * c.β) by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_fin, ← pow_mul, mul_comm]]
  push_cast; rfl
end Chains
theorem read_ne {c : Chains} (d : c.Digits) : ∃ x : Node, c.read x ≠ d := by
  refine ⟨c.split.symm (fun _ => if (d 0 : ℕ) = 0 then ⟨1, lt_of_lt_of_le (by decide) c.L_ge⟩ else 0, 0), fun e => ?_⟩
  rw [← c.split_fst, Equiv.apply_symm_apply] at e
  have := congrArg Fin.val (congrFun e 0)
  split_ifs at this with h
  · rw [h] at this; exact one_ne_zero this
  · exact h this.symm
end Vrf.Hash.Clock
