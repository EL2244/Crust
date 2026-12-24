import Mod2Mod3.Cubes.Basic
import Shared.Probability.Uniform

/-! # Sparse functions

Three facts make the chosen-input attack work. The mod-2/mod-3 function is a sum of few characters, one for each row of the
key. A sum of few characters that is not zero everywhere is nonzero at many points. And an alternating sum over a cube cancels
every character that is orthogonal to one of the directions. -/

namespace Mod2Mod3
open Complexity Cryptography Finset

variable {m n a r r' : ℕ} {f : Str n → F3} {S : Finset (Str n)} {α : Str n → F3}

/-! ## The mod-2/mod-3 function is sparse -/

theorem Sparse.mono (h : Sparse r f) (le : r ≤ r') : Sparse r' f :=
  let ⟨S, α, few, eq⟩ := h
  ⟨S, α, few.trans le, eq⟩

/-- The characters in a sum need not be distinct. -/
theorem sparse_of_eq_sum {J : Type} [Fintype J] (β : J → F3) (κ : J → Str n) (eq : ∀ x, f x = ∑ j, β j * character (κ j) x) :
    Sparse (Fintype.card J) f := by
  refine ⟨univ.image κ, fun κ' => ∑ j with κ j = κ', β j, card_image_le, fun x => (eq x).trans (sum_image' _ fun j _ => ?_).symm⟩
  rw [sum_mul]
  exact sum_congr rfl fun j' same => by rw [(mem_filter.1 same).2]

/-- A bit b is congruent to (-1)^b - 1 modulo 3. So the function is a constant plus one character for each row. -/
theorem sparse_darkMatter (k : Matrix (Fin m) (Fin n) F2) : Sparse (m + 1) (darkMatter m n k) := by
  have bit : ∀ b : F2, (if b ≠ 0 then 1 else 0 : F3) = (if b = 0 then 1 else -1) - 1 := by decide
  have rows (x) : darkMatter m n k x = ∑ i, (character (k i) x - 1) :=
    (natCast_card_filter ..).trans (sum_congr rfl fun i _ => bit (k i ⬝ᵥ x))
  refine (sparse_of_eq_sum (J := Option (Fin m)) (·.elim (-m) 1) (·.elim 0 fun i => k i) fun x => ?_).mono (by simp)
  simp [rows, character_apply 0, neg_add_eq_sub]

/-! ## The uncertainty principle -/

/-- The characters with a given bit at position i form a function that is nonzero at most twice as often as the whole sum,
because it is the sum or the difference of two translates of the whole. -/
theorem pr_half_ne_zero_le (S : Finset (Str n)) (α : Str n → F3) (i : Fin n) (c : F2) :
    ((unif (Str n)).pr fun x => ∑ κ ∈ S with κ i = c, α κ * character κ x ≠ 0) ≤
      2 * (unif (Str n)).pr fun x => ∑ κ ∈ S, α κ * character κ x ≠ 0 := by
  let G (x : Str n) := ∑ κ ∈ S, α κ * character κ x
  have half (x) :
      ∑ κ ∈ S with κ i = c, α κ * character κ x = 2 * (G x + (if c = 0 then 1 else -1) * G (x + Pi.single i 1)) := by
    simp only [sum_filter, G, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun κ _ => ?_
    rw [AddChar.map_add_eq_mul, character_apply κ (Pi.single i 1), dotProduct_single_one]
    generalize κ i = b, α κ = y, character κ x = sign
    decide +revert
  calc _ ≤ ((unif (Str n)).pr fun x => G x ≠ 0) + (unif (Str n)).pr fun x => G (x + Pi.single i 1) ≠ 0 :=
        Law.pr_le_add _ fun x nonzero => not_and_or.1 fun both => nonzero (by simp [half, both])
    _ = _ := by rw [pr_unif_comp (law_add_right _) (G · ≠ 0), two_mul]

/-- Lemma 8.1. A sum of r distinct characters with nonzero coefficients is nonzero on a fraction of at least 1/r of all
inputs. Split the characters by a bit in which two of them differ, and add the bounds for the two halves. -/
theorem one_le_card_mul_pr_ne_zero (nonempty : S.Nonempty) (nonzero : ∀ κ ∈ S, α κ ≠ 0) :
    1 ≤ #S * (unif (Str n)).pr fun x => ∑ κ ∈ S, α κ * character κ x ≠ 0 := by
  induction S using Finset.strongInduction with | H S ih => ?_
  obtain ⟨κ, rfl⟩ | ⟨κ, mem, κ', mem', ne⟩ := nonempty.exists_eq_singleton_or_nontrivial
  · simp [character_ne_zero, nonzero κ (mem_singleton_self κ)]
  obtain ⟨i, differ⟩ := Function.ne_iff.1 ne
  have half {κ₁ κ₂} (h₁ : κ₁ ∈ S) (h₂ : κ₂ ∈ S) (differ : κ₂ i ≠ κ₁ i) :=
    (ih {κ ∈ S | κ i = κ₁ i} (filter_ssubset.2 ⟨κ₂, h₂, differ⟩) ⟨κ₁, mem_filter.2 ⟨h₁, rfl⟩⟩
      fun κ h => nonzero κ (mem_filter.1 h).1).trans
        (mul_le_mul_of_nonneg_left (pr_half_ne_zero_le S α i (κ₁ i)) (Nat.cast_nonneg _))
  have other : ∀ b c c' : F2, c ≠ c' → (b = c' ↔ ¬b = c) := by decide
  have split : #{κ'' ∈ S | κ'' i = κ i} + #{κ'' ∈ S | κ'' i = κ' i} = #S := by
    simp only [other _ _ _ differ, card_filter_add_card_filter_not]
  rw [← split, Nat.cast_add]
  linarith [half mem mem' differ.symm, half mem' mem differ]

/-- Characters with the coefficient zero can be left out. -/
theorem Sparse.exists_support (h : Sparse r f) :
    ∃ (S : Finset (Str n)) (α : Str n → F3), #S ≤ r ∧ (∀ κ ∈ S, α κ ≠ 0) ∧ ∀ x, f x = ∑ κ ∈ S, α κ * character κ x :=
  let ⟨S, α, few, eq⟩ := h
  ⟨{κ ∈ S | α κ ≠ 0}, α, (card_filter_le ..).trans few, fun _ h => (mem_filter.1 h).2,
    fun x => (eq x).trans (sum_filter_of_ne fun _ _ => left_ne_zero_of_mul).symm⟩

/-- **The uncertainty principle.** A sparse function that is not zero is often nonzero. -/
theorem uncertainty_principle (h : Sparse r f) (nonzero : ∃ x, f x ≠ 0) :
    1 / (r : ℝ) ≤ (unif (Str n)).pr fun x => f x ≠ 0 := by
  obtain ⟨S, α, few, coefficients, eq⟩ := h.exists_support
  simp only [eq] at nonzero ⊢
  have nonempty : S.Nonempty := nonempty_of_sum_ne_zero nonzero.choose_spec
  rw [div_le_iff₀' (Nat.cast_pos.2 (nonempty.card_pos.trans_le few))]
  exact (one_le_card_mul_pr_ne_zero nonempty coefficients).trans (by gcongr)

/-! ## Rows cancel -/

/-- The row κ survives the directions z if it is orthogonal to none of them. -/
def Survives (κ : Str n) (z : Fin a → Str n) : Prop := ∀ i, κ ⬝ᵥ z i = 1

instance (κ : Str n) (z : Fin a → Str n) : Decidable (Survives κ z) := Fintype.decidableForallFintype

theorem dotProduct_corner (κ : Str n) (z : Fin a → Str n) (u : Str a) : κ ⬝ᵥ corner z u = u ⬝ᵥ fun i => κ ⬝ᵥ z i := by
  simp only [corner, dotProduct_sum, dotProduct_smul]
  rfl

theorem sum_character (κ : Str n) : ∑ x, character κ x = if κ = 0 then 2 ^ n else 0 := by
  split_ifs with zero
  · simp [zero, character_apply]
  · obtain ⟨i, nonzero : κ i ≠ 0⟩ := Function.ne_iff.1 zero
    exact AddChar.sum_eq_zero_of_ne_one (AddChar.ne_one_iff.2 ⟨Pi.single i 1, by simp +decide [character_apply, nonzero]⟩)

/-- With alternating signs, the values of a character on a cube are again a character. It is trivial only if the row survives. -/
theorem altSum_character (κ : Str n) (z : Fin a → Str n) :
    (altSum fun u => character κ (corner z u)) = if Survives κ z then 2 ^ a else 0 := by
  have product (u : Str a) :
      character (fun _ => 1) u * character κ (corner z u) = character ((fun i => κ ⬝ᵥ z i) - fun _ => 1) u := by
    simp only [character_apply, dotProduct_corner, sub_dotProduct, dotProduct_comm u]
    generalize (fun _ => 1) ⬝ᵥ u = b, (fun i => κ ⬝ᵥ z i) ⬝ᵥ u = b'
    decide +revert
  simp only [altSum, product, sum_character]
  exact if_congr (sub_eq_zero.trans funext_iff) rfl rfl

/-- **Rows cancel** (equation 8.1). In the alternating sum over a cube, only the rows that survive are left. -/
theorem rows_cancel (eq : ∀ x, f x = ∑ κ ∈ S, α κ * character κ x) (z : Fin a → Str n) (x : Str n) :
    cubeSum f z x = ∑ κ ∈ S with Survives κ z, 2 ^ a * α κ * character κ x :=
  calc _ = ∑ κ ∈ S, (altSum fun u => character κ (corner z u)) * α κ * character κ x := by
        simp only [cubeSum, altSum, eq, mul_sum, sum_mul, AddChar.map_add_eq_mul]
        exact sum_comm.trans (sum_congr rfl fun κ _ => sum_congr rfl fun u _ => by ring)
    _ = _ := by simp only [altSum_character, sum_filter, ite_mul, zero_mul]

theorem Sparse.cubeSum (h : Sparse r f) (z : Fin a → Str n) : Sparse r (cubeSum f z) :=
  let ⟨_, α, few, eq⟩ := h
  ⟨_, fun κ => 2 ^ a * α κ, (card_filter_le ..).trans few, rows_cancel eq z⟩

/-- The directions are zero-sum if and only if no row survives. -/
theorem zeroSum_iff (nonzero : ∀ κ ∈ S, α κ ≠ 0) (eq : ∀ x, f x = ∑ κ ∈ S, α κ * character κ x) (z : Fin a → Str n) :
    ZeroSum f z ↔ ∀ κ ∈ S, ¬Survives κ z := by
  simp only [ZeroSum, rows_cancel eq]
  refine ⟨fun zero κ mem survives => ?_, fun none x => by rw [filter_false_of_mem none, sum_empty]⟩
  have often := one_le_card_mul_pr_ne_zero (S := {κ ∈ S | Survives κ z}) (α := fun κ => 2 ^ a * α κ)
    ⟨κ, mem_filter.2 ⟨mem, survives⟩⟩ fun κ h => mul_ne_zero (pow_ne_zero a (by decide)) (nonzero κ (mem_filter.1 h).1)
  norm_num [zero] at often

end Mod2Mod3
