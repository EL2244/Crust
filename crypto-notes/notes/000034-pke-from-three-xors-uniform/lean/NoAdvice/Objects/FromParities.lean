import NoAdvice.General.PublicKeys
import NoAdvice.Hint.FromParities
import NoAdvice.Inverter.Generator
import NoAdvice.Parities.TwoObjects

/-! # Noisy parities give the three objects

Parities that are hard to predict give a noisy generator, and the generator gives the pads and the weak pseudorandom
function at every large scale. The hint problem needs the parities once more, and the function at a smaller scale. -/

open scoped Classical

noncomputable section
namespace NoAdvice
open Pke Unif Filter

/-- **Noisy parities give the three objects** (Propositions 11.2 and 12.2). -/
theorem GivesParities.givesThreeObjects {Hard} (h : GivesParities Hard) {E : ℕ} (hE : 0 < E) :
    ∃ x, ∀ j₀, ∃ j ≥ j₀, ∃ g, 2 ≤ g ∧ g ^ g ≤ 2 ^ j ∧ GivesThreeObjects E x j g Hard := by
  obtain ⟨r, N, _, _, ν, d, pos, noise, parities⟩ := h
  obtain ⟨k, a₀, b, z₁, rate, generator⟩ := exists_generator r pos noise
  obtain ⟨H, u₀, Hpos, hint⟩ := exists_hint r pos noise
  obtain ⟨x, objects⟩ := generator_gives_objects k b (show 0 < 4 * d by omega) hE
  obtain ⟨j₁, wide⟩ := eventually_atTop.1 (by growth : ∀ᶠ j : ℕ in atTop, H * (3 * d) * (x * (j + 1) + 1) ≤ 2 ^ j)
  refine ⟨x, fun j₀ => ?_⟩
  obtain ⟨j, large, g, two, fits, D, deep, F, z₂, Fpos, objects⟩ := objects (j₀ + j₁)
  obtain ⟨z₃, linear⟩ := exists_linear_le_root F one_pos
  obtain ⟨K, hK⟩ : ∃ K, H * (3 * d) * (x * (j + 1) + 1) = K := ⟨_, rfl⟩
  have Kpos : 0 < K := hK ▸ by positivity
  refine ⟨j, by omega, g, two, fits, D, deep,
    fun Y Ypos => ⟨K * (2 * F), (z₁ + z₂ + z₃ + u₀ + 1) * K, by positivity, ?_⟩⟩
  intro T hT hard α _ e z hz long budget
  replace hz := LogSize.of_two_pow hz
  replace long (a) := (Nat.le_div_iff_mul_le Kpos).2 (long a)
  have within {v : α → ℕ} (le : ∀ a, z a / K / (2 * F) ≤ v a) : WithinBudget T v :=
    budget.mono hT fun a => (Nat.div_div_eq_div_mul ..).ge.trans (le a)
  -- At every scale s from z / K up, the generator has a small advantage, and so there are pads and a function.
  have weak {s : α → ℕ} (le : ∀ a, z a / K ≤ s a) :
      NoisyGenerator e (NoisyParity.xr k) a₀ b (4 * d) s fun a => 1 / (F * s a : ℕ) := fun hφ _ => by
    have big (a) := (long a).trans (le a)
    refine NoisyGenerator.mono (e := e) (z := s) (z' := s) (ε := fun a => 1 / 2 ^ s a)
      (ε' := fun a => 1 / (F * s a : ℕ))
      (fun hφ _ => generator hT (parities T hT hard) e (z := s) (fun a => by have := big a; omega)
        (within fun a => Nat.div_le_div (le a) (show 2 ≤ 2 * F by omega) two_ne_zero) hφ) (fun _ => le_rfl)
      (fun a => one_div_le_one_div_of_le (Nat.cast_pos.2 (Nat.mul_pos Fpos (by have := big a; omega))) ?_) hφ
    have := (Nat.mul_le_mul_left F (s a).le_succ).trans (linear (s a) (by have := big a; omega))
    rw [Nat.div_one] at this
    exact_mod_cast this
  have both {s : α → ℕ} (hs : LogSize e s) (le : ∀ a, z a / K ≤ s a) :=
    objects rate hs (fun a => by have := (long a).trans (le a); omega)
      ((within fun a => Nat.div_le_div (le a) (show F ≤ 2 * F by omega) Fpos.ne').negligible hT e) (@weak s le)
  obtain ⟨pads, function⟩ := both hz fun _ => Nat.div_le_self ..
  -- The hint problem at the scale Y z uses the parities at Y z / H and the function at Y z / K.
  have hy := hz.const_mul Y
  have smaller (a) : z a / K ≤ Y * z a / K := Nat.div_le_div_right (Nat.le_mul_of_pos_left _ Ypos)
  have between (a) : z a / K ≤ Y * z a / H := (smaller a).trans
    (Nat.div_le_div_left (by rw [← hK, mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)) Hpos)
  refine ⟨pads, function, hint hT (parities T hT hard) (hy.div_const H).two_pow hy.two_pow
    ((((hy.div_const K).const_mul _).const_mul 4).add (.const 3)).cube
    (within fun a => (Nat.div_le_self ..).trans (between a))
    (fun a => ⟨le_trans (by omega) ((long a).trans (between a)), Nat.mul_div_le .., ?_, ?_⟩)
    (both (hy.div_const K) smaller).2⟩
  · rw [← hK, ← Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul _ H]
    exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.mul_div_le ..)
  · have one : 1 ≤ Y * z a / K := le_trans (by omega) ((long a).trans (smaller a))
    have room : K ≤ 2 ^ (E * j) :=
      (hK ▸ wide j (by omega)).trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ hE))
    exact ((Nat.lt_mul_div_succ _ Kpos).le.trans (Nat.mul_le_mul room (show _ ≤ 4 * (Y * z a / K) by omega))).trans
      ((Nat.mul_left_comm ..).le.trans (Nat.le_add_right ..))

/-- Step 1 in the proof of Theorem 6.1. -/
theorem GivesParities.givesPublicKeys {Hard} (h : GivesParities Hard) : GivesPublicKeys Hard := by
  obtain ⟨E, pos, general⟩ := public_keys_of_three_objects
  obtain ⟨x, objects⟩ := h.givesThreeObjects pos
  obtain ⟨j₀, general⟩ := general x
  obtain ⟨j, large, g, two, fits, objects⟩ := objects j₀
  exact general j large g two fits Hard objects

end NoAdvice
