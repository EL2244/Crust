import CollisionMemory.Dial.Basic

/-!
# Characters

A position that joins several clusters takes the largest of their values, in some linear order `Γ`. (The paper takes
their sum in Section 6, and a default value in Section 10.) The functions that turn maxima into products are the
indicators of `g ≤ a`. They take the place of Fourier characters.
-/

noncomputable section
namespace CollisionMemory
open Finset ComplexConjugate
variable {X Γ : Type} [Fintype X] [DecidableEq X] [Fintype Γ] [LinearOrder Γ]

/-- The character with the thresholds `a`. -/
def character (a : X → Γ) : (X → Γ) → ℂ := fun g => if ∀ j, g j ≤ a j then 1 else 0

theorem linearIndependent_character : LinearIndependent ℂ (character (X := X) (Γ := Γ)) := by
  classical
  refine Fintype.linearIndependent_iff.2 fun c zero a => ?_
  by_contra ne
  -- Evaluate at a maximal threshold with a nonzero coefficient.
  obtain ⟨b, mem, maximal⟩ := (univ.filter fun a => c a ≠ 0).exists_maximal ⟨a, by simpa using ne⟩
  have value := congrFun zero b
  rw [Finset.sum_apply, sum_eq_single b] at value
  · exact (mem_filter.1 mem).2 (by simpa [character] using value)
  · intro a _ ne
    by_cases le : ∀ j, b j ≤ a j
    · by_contra h
      exact ne (le_antisymm (maximal (by simpa [character, le] using h) le) le)
    · simp only [Pi.smul_apply, character, ite_eq_right le, smul_zero]
  · simp

open Classical in
/-- The characters are a basis of the functions of the input. -/
def characters : Module.Basis (X → Γ) ℂ ((X → Γ) → ℂ) := basisOfPiSpaceOfLinearIndependent linearIndependent_character

/-- The coefficient of a character in the expansion of `v`. -/
def hat (v : (X → Γ) → ℂ) (a : X → Γ) : ℂ := characters.repr v a

/-- The positions at which the value `y` would turn the character `a` to zero. The paper's vector `w(y)` is minus the
indicator of this set. -/
def exposed (a : X → Γ) (y : Γ) : Finset X := univ.filter fun j => a j < y

/-- The input after position `j` has joined a cluster with the value `y`. -/
def raise (j : X) (y : Γ) (g : X → Γ) : X → Γ := Function.update g j (max (g j) y)

theorem characters_apply (a : X → Γ) : characters a = character a := by simp [characters]

theorem sum_hat_smul (v : (X → Γ) → ℂ) : ∑ a, hat v a • character a = v := by
  simpa only [characters_apply, hat] using characters.sum_repr v

theorem sum_hat_mul (v : (X → Γ) → ℂ) (g : X → Γ) : ∑ a, hat v a * character a g = v g := by
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun (sum_hat_smul v) g

theorem hat_eq {v : (X → Γ) → ℂ} {c : (X → Γ) → ℂ} (h : ∀ g, ∑ a, c a * character a g = v g) : hat v = c := by
  obtain rfl : ∑ a, c a • characters a = v := funext fun g => by
    simpa only [characters_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h g
  exact characters.repr_sum_self c

theorem conj_character (a g : X → Γ) : conj (character a g) = character a g := by
  unfold character
  split_ifs <;> simp

theorem hat_star (v : (X → Γ) → ℂ) (a : X → Γ) : hat (star v) a = conj (hat v a) := by
  refine congrFun (hat_eq (c := fun a => conj (hat v a)) fun g => ?_) a
  show _ = conj (v g)
  simp only [← sum_hat_mul v g, map_sum, map_mul, conj_character]

theorem character_mul (a b : X → Γ) : character a * character b = character (a ⊓ b) := by
  ext g
  simp only [Pi.mul_apply, character, Pi.inf_apply, le_inf_iff, forall_and]
  by_cases ha : ∀ j, g j ≤ a j <;> by_cases hb : ∀ j, g j ≤ b j <;> simp [ha, hb]

theorem exposed_inf (a b : X → Γ) (y : Γ) : exposed (a ⊓ b) y = exposed a y ∪ exposed b y := by
  ext j
  simp [exposed]

theorem hat_raise (v : (X → Γ) → ℂ) (j : X) (y : Γ) (a : X → Γ) :
    hat (fun g => v (raise j y g)) a = if j ∈ exposed a y then 0 else hat v a := by
  refine congrFun (hat_eq (c := fun a => if j ∈ exposed a y then 0 else hat v a) fun g => ?_) a
  rw [← sum_hat_mul v]
  refine sum_congr rfl fun a _ => ?_
  have below : (∀ i, raise j y g i ≤ a i) ↔ y ≤ a j ∧ ∀ i, g i ≤ a i := by
    simp only [raise, Function.update_apply]
    grind
  by_cases h : y ≤ a j
  · simp only [character, below, h, true_and, ite_eq_right (show j ∉ exposed a y by simpa [exposed] using h)]
  · simp only [character, below, h, false_and, ite_eq_left (show j ∈ exposed a y by simpa [exposed] using h), ite_false,
      zero_mul, mul_zero]

/-- The coefficients of a product. -/
theorem sum_hat_product (u v k : (X → Γ) → ℂ) :
    ∑ a, hat (u * v) a * k a = ∑ b, ∑ a, hat u b * hat v a * k (b ⊓ a) := by
  have : hat (u * v) = fun c => ∑ b, ∑ a, if b ⊓ a = c then hat u b * hat v a else 0 := hat_eq fun g => by
    rw [Pi.mul_apply, ← sum_hat_mul u g, ← sum_hat_mul v g, sum_mul_sum]
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_comm.trans (sum_congr rfl fun a _ => ?_)
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, ← character_mul, Pi.mul_apply]
    ring
  simp only [this, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_comm.trans (sum_congr rfl fun a _ => by simp)

variable [Nonempty Γ]

/-- The thresholds of the constant character. -/
def highest : X → Γ := fun _ => univ.max' univ_nonempty

omit [Fintype X] [DecidableEq X] in
theorem le_highest (y : Γ) (j : X) : y ≤ highest j := le_max' _ _ (mem_univ y)

omit [DecidableEq X] in
theorem exposed_highest (y : Γ) : exposed (highest : X → Γ) y = ∅ :=
  filter_false_of_mem fun j _ => not_lt.2 (le_highest y j)

theorem sum_hat_one (k : (X → Γ) → ℂ) : ∑ a, hat 1 a * k a = k highest := by
  have : hat (1 : (X → Γ) → ℂ) = fun a => if a = highest then 1 else 0 := hat_eq fun g => by
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    exact ite_eq_left fun j => le_highest _ j
  simp [this]

end CollisionMemory
