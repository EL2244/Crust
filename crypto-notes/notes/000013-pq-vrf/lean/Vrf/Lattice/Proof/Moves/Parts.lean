import Vrf.Lattice.Proof.Moves.Stretch
/-! # Parts and strides: the algebra of Lemma 4 -/
namespace Vrf.Lattice.Moves
open Finset
variable {τ r : ℕ}

theorem cases_of_dvd {a : ℕ} (h : a ∣ 256) :
    a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 8 ∨ a = 16 ∨ a = 32 ∨ a = 64 ∨ a = 128 ∨ a = 256 := by
  have : a ∈ Nat.divisors 256 := Nat.mem_divisors.2 ⟨h, by norm_num⟩
  rw [show Nat.divisors 256 = {1, 2, 4, 8, 16, 32, 64, 128, 256} by decide +kernel] at this
  simpa using this
/-- Linear arithmetic for each stride and radix whose product divides 256. -/
macro "strides " h:ident : tactic => `(tactic| (
  rcases cases_of_dvd (Dvd.intro _ rfl |>.trans $h) with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
  rcases cases_of_dvd (Dvd.intro_left _ rfl |>.trans $h) with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
  subst h1 h2 <;> omega))

/-- The pattern of zeros of a part. -/
def Pattern (τ r : ℕ) (f : R) : Prop := ∀ u : Fin 256, u.val / τ % r ≠ 0 → f u = 0
theorem pattern_part (a : ℕ) (f : R) : Pattern τ r (part τ r a f) := fun _ h => if_neg h
theorem part_sum {ι : Type} (s : Finset ι) (a : ℕ) (f : ι → R) : part τ r a (∑ i ∈ s, f i) = ∑ i ∈ s, part τ r a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext u; simp [part, at']
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, part_add, ih]

variable (h : r * τ ∣ 256)
include h
theorem shift_apply {f : R} (hf : Pattern τ r f) {a : ℕ} (ha : a < r) (k : Fin 256) :
    (X ^ (a * τ) * f : R) k = if k.val / τ % r = a then at' f (k - a * τ) else 0 := by
  have hk := k.2
  have h1 : a * τ < 256 := by strides h
  have h2 := Digest.Poly.sub_val k ⟨a * τ, h1⟩
  rw [mul_comm, X_eq, show a * τ = (⟨a * τ, h1⟩ : Fin 256).val from rfl, Math.Ring.mul_X_pow_apply, Digest.Poly.sign]
  simp only [Fin.le_def] at *
  split_ifs at * with h3 h4 h4
  · rw [one_mul, ← h2, at'_val]
  · rw [hf _ (by rw [h2]; clear hf h2; strides h), mul_zero]
  · exfalso; clear hf h2; strides h
  · rw [hf _ (by rw [h2]; clear hf h2; strides h), mul_zero]
theorem part_shift {f : R} (hf : Pattern τ r f) {a d : ℕ} (ha : a < r) (hd : d < r) :
    part τ r d (X ^ (a * τ) * f) = if d = a then f else 0 := by
  ext u
  have hu := u.2
  by_cases h0 : u.val / τ % r = 0
  · have h1 : u.val + d * τ < 256 := by clear hf; strides h
    have h2 : (u.val + d * τ) / τ % r = d := by clear hf; strides h
    simp only [part, Digest.Poly.of_apply, if_pos h0, at'_of_lt _ h1, shift_apply h hf ha, h2]
    split_ifs with e
    · rw [e, Nat.add_sub_cancel, at'_val]
    · rfl
  · rw [pattern_part _ _ _ h0]; split_ifs
    · exact (hf _ h0).symm
    · rfl
theorem sum_part (f : R) : ∑ a : Fin r, X ^ (a.val * τ) * part τ r a f = f := by
  ext k
  have hk := k.2
  have hr : k.val / τ % r < r := by clear f; strides h
  have h1 : k.val - k.val / τ % r * τ < 256 := by omega
  have h2 : (k.val - k.val / τ % r * τ) / τ % r = 0 := by clear f; strides h
  have h3 : k.val - k.val / τ % r * τ + k.val / τ % r * τ = k := by clear f; strides h
  rw [Digest.Poly.sum_apply, Fintype.sum_eq_single ⟨_, hr⟩ fun b hb => by
    rw [shift_apply h (pattern_part _ _) b.2, if_neg fun e => hb (Fin.ext e.symm)],
    shift_apply h (pattern_part _ _) hr, if_pos rfl, at'_of_lt _ h1]
  exact (if_pos h2).trans (by rw [h3, at'_val])
/-- γ_d of the proof. -/
theorem part_strided (j : ℕ) {d : ℕ} (hd : d < r) (γ : R) : part τ r d (strided τ j γ) = strided (r * τ) (j + d * τ) γ := by
  ext u
  have hu := u.2
  have h1 : u.val % (r * τ) = 0 ↔ u.val / τ % r = 0 ∧ (u.val + d * τ) % τ = 0 := by clear γ; strides h
  by_cases h0 : u.val / τ % r = 0
  · have h2 : u.val + d * τ < 256 := by clear γ h1; strides h
    simp only [part, strided, Digest.Poly.of_apply, at'_of_lt _ h2, h1, h0, true_and, if_true]
    rw [show j + (u.val + d * τ) = j + d * τ + u by ring]
  · simp [part, strided, h1, h0]
theorem pattern_mul (j : ℕ) (γ : R) {f : R} (hf : Pattern τ r f) : Pattern τ r (strided (r * τ) j γ * f) := fun u hu => by
  rw [Digest.Poly.mul_apply]
  refine sum_eq_zero fun v _ => ?_
  by_cases h1 : v.val / τ % r = 0
  · have h2 := Digest.Poly.sub_val u v
    have := u.2; have := v.2
    rw [show strided (r * τ) j γ (u - v) = 0 from if_neg (by
      rw [h2]; clear hf h2; simp only [Fin.le_def]; split_ifs <;> strides h)]; simp
  · simp [hf v h1]
/-- P_d(η) = γ_d·P_a(s). -/
theorem part_gain (j : ℕ) {d : ℕ} (hd : d < r) (γ : R) {f : R} (hf : Pattern τ r f) :
    part τ r d (strided τ j γ * f) = strided (r * τ) (j + d * τ) γ * f := by
  rw [← sum_part h (strided τ j γ), sum_mul, part_sum, Fintype.sum_eq_single ⟨d, hd⟩ fun a ha => ?_] <;>
    rw [part_strided h _ (Fin.is_lt _), mul_assoc, part_shift h (pattern_mul h _ _ hf) (Fin.is_lt _) hd]
  · exact if_pos rfl
  · exact if_neg fun e => ha (Fin.ext e.symm)
omit h

/-- γ^(j) times a ternary element has size at most h(j, τ). -/
theorem abs_strided_mul {c γ f : R} (hγ : ∀ k, |γ k| ≤ 1 ∧ (γ k ≠ 0 → c k % 2 = 1)) (hf : ∀ k, |f k| ≤ 1) (j : ℕ) (k : Fin 256) :
    |(strided τ j γ * f : R) k| ≤ odds c j τ := by
  refine (Digest.Poly.abs_mul_le _ _ 1 hf k).trans ?_
  rw [mul_one, ← sum_filter_ne_zero]
  refine (sum_le_card_nsmul _ _ 1 fun v _ => ?_).trans ?_
  · simp only [strided, at', Digest.Poly.of_apply]; split_ifs <;> simp [hγ]
  · rw [nsmul_one, odds, Nat.cast_le]
    have H (v : Fin 256) (hv : |strided τ j γ v| ≠ 0) : v.val % τ = 0 ∧ ∃ e : j + v < 256, γ ⟨_, e⟩ ≠ 0 := by
      simp only [strided, at', Digest.Poly.of_apply] at hv
      split_ifs at hv with h1 h2
      exacts [⟨h1, h2, by simpa using hv⟩, by simp at hv, by simp at hv]
    refine card_le_card_of_injOn (fun v => Fin.ofNat 256 (j + v)) (fun v hv => ?_) fun v hv u hu e => ?_
    · obtain ⟨h1, h2, h3⟩ := H v (by simpa using hv)
      have e : Fin.ofNat 256 (j + v) = ⟨_, h2⟩ := Fin.ext (Nat.mod_eq_of_lt h2)
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, e]
      exact ⟨by rw [Nat.add_mod, h1, add_zero, Nat.mod_mod], (hγ _).2 h3⟩
    · have := congrArg Fin.val e
      simp only [Fin.val_ofNat] at this
      omega
end Vrf.Lattice.Moves
