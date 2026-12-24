import CollisionNP.Proofs
import Shared.Complexity.Bits.Binary
import Shared.Probability.RandomLinear

/-!
# The lottery's tickets

Arthur's lottery gives each thing a ticket in `(0, 1]`, and a thing of weight `p` survives if its ticket is at most `p`. The
tickets are the values of a uniform affine map over `F₂`, so they are uniform and pairwise independent.
-/

noncomputable section

namespace CollisionNP

open Complexity

variable {Z : Type}

/-- A random assignment of tickets. A thing of weight `p` survives with probability `p`, rounded down by at most `δ`, and
two distinct members of `A` fare independently. -/
structure IsLottery (H : Law (Z → ℚ)) (A : Set Z) (δ : ℝ) : Prop where
  pr_le : ∀ z (p : ℝ), 0 ≤ p → (H.pr fun g => g z ≤ p) ≤ p
  le_pr : ∀ z (p : ℝ), p ≤ 1 → p - δ ≤ H.pr fun g => g z ≤ p
  indep : ∀ z ∈ A, ∀ z' ∈ A, z ≠ z' → ∀ p p' : ℝ,
    (H.pr fun g => g z ≤ p ∧ g z' ≤ p') = (H.pr fun g => g z ≤ p) * H.pr fun g => g z' ≤ p'

variable [Coded Z] {ℓ β : ℕ}

/-- The code of `z`, padded with zeros to `ℓ` bits. -/
def pad (ℓ : ℕ) (z : Z) : Str ℓ := fun i => if (encode z).getD i false then 1 else 0

theorem pad_injective {z z' : Z} (h : codeLength z ≤ ℓ) (h' : codeLength z' ≤ ℓ) (eq : pad ℓ z = pad ℓ z') : z = z' := by
  have padded {z : Z} (h : (encode z).length ≤ ℓ) :
      (List.ofFn fun i => decide (pad ℓ z i = 1)) = encode z ++ List.replicate (ℓ - (encode z).length) false := by
    refine List.ext_getElem (by simp [h]) fun i _ _ => ?_
    by_cases hi : i < (encode z).length
    · simp [pad, hi]
    · simp [pad, List.getElem_append_right (not_lt.1 hi), List.getElem?_eq_none (not_lt.1 hi)]
  have same := (padded h).symm.trans (eq ▸ padded h')
  exact enc_injective (Tree.word_append_inj same).1

theorem card_num_lt (β n : ℕ) : (Finset.univ.filter fun y : Str β => num y < n).card = min (2 ^ β) n := by
  rw [← Finset.card_image_of_injective _ num_injective, ← Finset.card_range (min (2 ^ β) n)]
  refine congrArg _ (Finset.ext fun k => ?_)
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, lt_min_iff]
  exact ⟨fun ⟨y, h, eq⟩ => eq ▸ ⟨num_lt y, h⟩, fun h => ⟨bin β k, (num_bin h.1).trans_lt h.2, num_bin h.1⟩⟩

@[ptime] theorem btime_num {α : Type} {e : α → Tree} {β : α → ℕ} {y : ∀ a, Str (β a)} (hβ : PTime e β) (hy : PTime e y) :
    BTime e fun a => num (y a) := by
  unfold num
  polytime

/-- An affine map from `ℓ` bits to `β` bits. -/
abbrev Key (ℓ β : ℕ) : Type := Matrix (Fin β) (Fin ℓ) F2 × Str β

/-- The value of the affine map at `z`, read as one of the numbers `1 / 2 ^ β, 2 / 2 ^ β, …, 1`. -/
def ticket (key : Key ℓ β) (z : Z) : ℚ := (num (key.1.mulVec (pad ℓ z) + key.2) + 1 : ℕ) / 2 ^ β

/-- Each value of a uniform affine map is uniform. -/
theorem law_affine (x : Str ℓ) : (law fun key : Key ℓ β => key.1.mulVec x + key.2) = unif (Str β) :=
  law_prod_const fun A => law_add_left (A.mulVec x)

/-- Two values are independent, because their difference is uniform and does not depend on the constant term. -/
theorem law_affine_pair {x y : Str ℓ} (ne : x ≠ y) :
    (law fun key : Key ℓ β => (key.1.mulVec x + key.2, key.1.mulVec y + key.2)) = unif (Str β × Str β) := by
  let shear : Str β × Str β ≃ Str β × Str β :=
    ⟨fun v => (v.1 + v.2, v.2), fun v => (v.1 - v.2, v.2), fun _ => by simp, fun _ => by simp⟩
  have apart := law_pair_unif (law_mulVec (m := Fin β) (sub_ne_zero.2 ne)) fun A => law_add_left (A.mulVec y)
  rw [← law_bijective shear.bijective, ← law_comp apart]
  exact law_congr fun key => by simp [shear, Matrix.mulVec_sub, ← add_assoc]

theorem pr_ticket_le (z : Z) (p : ℝ) :
    ((unif (Key ℓ β)).pr fun key => ticket key z ≤ p) = min (2 ^ β) (⌊p * 2 ^ β⌋₊ : ℝ) / 2 ^ β := calc
  _ = (unif (Key ℓ β)).pr fun key => num (key.1.mulVec (pad ℓ z) + key.2) < ⌊p * 2 ^ β⌋₊ := Law.pr_congr _ fun key => by
    rw [← Nat.add_one_le_iff, Nat.le_floor_iff' (Nat.add_one_ne_zero _), ← div_le_iff₀ (by positivity)]
    simp [ticket]
  _ = (unif (Str β)).pr (num · < ⌊p * 2 ^ β⌋₊) := pr_unif_comp (law_affine (pad ℓ z)) (num · < ⌊p * 2 ^ β⌋₊)
  _ = _ := by simp [pr_unif, card_num_lt]

theorem isLottery_ticket (Z : Type) [Coded Z] (ℓ β : ℕ) :
    IsLottery (law fun (key : Key ℓ β) (z : Z) => ticket key z) {z | codeLength z ≤ ℓ} (1 / 2 ^ β) where
  pr_le z p nonneg := by
    rw [pr_law, pr_ticket_le, div_le_iff₀ (by positivity)]
    exact (min_le_right ..).trans (Nat.floor_le (by positivity))
  le_pr z p le := by
    have pos : (0 : ℝ) < 2 ^ β := by positivity
    rw [pr_law, pr_ticket_le, le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
    exact le_min (by nlinarith) (by linarith [Nat.lt_floor_add_one (p * 2 ^ β)])
  indep z hz z' hz' ne p p' := by
    let survives (p : ℝ) (y : Str β) : Prop := ((num y + 1 : ℕ) / 2 ^ β : ℚ) ≤ p
    have both := pr_unif_comp (law_affine_pair (β := β) (mt (pad_injective hz hz') ne))
      fun v => survives p v.1 ∧ survives p' v.2
    rw [← unif_prod_unif (Ξ := Str β), Law.pr_prod_and, ← pr_unif_comp (law_affine (pad ℓ z)) (survives p),
      ← pr_unif_comp (law_affine (pad ℓ z')) (survives p')] at both
    exact both

@[ptime] theorem btime_ticket {α : Type} {e : α → Tree} {Z : α → Type} [∀ a, Coded (Z a)] {ℓ β : α → ℕ}
    {key : ∀ a, Key (ℓ a) (β a)} {z : ∀ a, Z a} (hℓ : PTime e ℓ) (hβ : PTime e β) (hkey : PTime e key) (hz : PTime e z) :
    BTime e fun a => ticket (key a) (z a) := by
  have padded : PTime e fun a => pad (ℓ a) (z a) := by unfold pad; ptime
  unfold ticket
  polytime

end CollisionNP
