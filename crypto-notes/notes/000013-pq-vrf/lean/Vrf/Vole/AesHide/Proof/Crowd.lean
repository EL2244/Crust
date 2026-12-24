import Vrf.Vole.AesHide.Proof.Fill
/-! # More than ν equal keys -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype Finset Function
open scoped ENNReal
variable {P : Params} {ν r : ℕ} {l : List (Made P)}

/-- The chance that r more proofs bring a key with c users past ν. -/
def ahead (P : Params) (ν r c : ℕ) : ℝ≥0∞ := (r.choose (ν + 1 - c) : ℝ≥0∞) * ((keys P : ℝ≥0∞) / 2 ^ 128) ^ (ν + 1 - c)
theorem crowdAhead_eq : crowdAhead ν r l = ∑ k, ahead P ν r (users l k) := rfl
theorem le_sum_keys {ι : Type} [Fintype ι] (f : ι → ℝ≥0∞) (k : ι) : f k ≤ ∑ j, f j := single_le_sum (fun _ _ => zero_le) (mem_univ k)
theorem one_le_crowdAhead (h : Crowded ν l) : 1 ≤ crowdAhead ν r l := by
  obtain ⟨k, hk⟩ := h
  refine le_trans ?_ (le_sum_keys (fun k => ahead P ν r (users l k)) k)
  simp [ahead, Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt hk)]
theorem crowdAhead_mono {r' : ℕ} (h : r ≤ r') : crowdAhead ν r l ≤ crowdAhead ν r' l :=
  sum_le_sum fun _ _ => mul_le_mul_left (Nat.cast_le.2 (Nat.choose_le_choose _ h)) _
theorem crowdAhead_nil (n : ℕ) : crowdAhead ν n ([] : List (Made P)) ≤ .ofReal (crowd P ν n) := by
  have x : (2 ^ 128 : ℝ≥0∞) ≠ 0 := by positivity
  have y : (2 ^ 128 : ℝ≥0∞) ≠ ⊤ := by finiteness
  have e : (2 ^ 128 : ℝ≥0∞) = .ofReal (2 ^ 128) := by rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  simp only [crowdAhead, users, List.countP_nil, Nat.sub_zero, sum_const, card_univ, card_Blk, nsmul_eq_mul, crowd]
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ENNReal.ofReal_pow (by positivity) ν, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ← e, Nat.cast_pow, Nat.cast_ofNat]
  generalize (2 ^ 128 : ℝ≥0∞) = X at x y
  refine le_of_eq ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow, pow_succ X⁻¹]
  calc _ = (n.choose (ν + 1) * (keys P : ℝ≥0∞) ^ (ν + 1) * X⁻¹ ^ ν) * (X * X⁻¹) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel x y, mul_one]
/-- The same bound after one more proof, whose keys are κ. -/
def crowdPlus (ν r : ℕ) (l : List (Made P)) (κ : Slot P → Blk) : ℝ≥0∞ :=
  ∑ k, ahead P ν r (users l k + if ∃ j, κ j = k then 1 else 0)
theorem crowdAhead_cons (m : Made P) : crowdAhead ν r (m :: l) = crowdPlus ν r l m.key :=
  sum_congr rfl fun k _ => congrArg (ahead P ν r) (by simp [users, List.countP_cons])
theorem ahead_step {c : ℕ} (h : c ≤ ν) : ahead P ν r c + keys P / 2 ^ 128 * ahead P ν r (c + 1) = ahead P ν (r + 1) c := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [ahead, show c + j + 1 - c = j + 1 by omega, show c + j + 1 - (c + 1) = j by omega, Nat.choose_succ_succ, Nat.cast_add]
  ring
theorem upon_crowdPlus {Z Ω : Type} {V : Z → Type} {μ : PMF Ω} {g : Ω → (z : Z) → V z} {D : Log V} (h : ¬ Crowded ν l)
    (κ : Ω → Slot P → Blk) (hκ : ∀ k, upon μ g D (fun ω => ind (∃ j, κ ω j = k)) ≤ keys P / 2 ^ 128 * upon μ g D fun _ => 1) :
    upon μ g D (fun ω => crowdPlus ν r l (κ ω)) ≤ crowdAhead ν (r + 1) l * upon μ g D fun _ => 1 := by
  simp only [crowdPlus]
  rw [upon_sum, crowdAhead_eq, sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [← ahead_step (not_lt.1 fun c => h ⟨k, c⟩), add_mul, ← upon_const]
  calc _ ≤ upon μ g D fun ω => ahead P ν r (users l k) + ahead P ν r (users l k + 1) * ind (∃ j, κ ω j = k) :=
        upon_mono fun ω _ => by
          split
          · next e => rw [ind_pos e, mul_one]; exact le_add_self
          · exact le_self_add
    _ ≤ _ := by
      rw [upon_add, upon_mul, mul_comm (_ / _), mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_right (hκ k) _)
end Vrf.Vole.Cipher
