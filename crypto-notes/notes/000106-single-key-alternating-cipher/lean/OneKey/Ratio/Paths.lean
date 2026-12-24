import OneKey.Game.PartialPerm

/-!
# Paths through layers

`A t` is a set of edges from layer `t` to layer `t + 1`, and every layer is a copy of `X`. When the `A t` are partial
permutations a path is determined by either of its ends, so we count paths by their first vertices.
-/

noncomputable section
namespace OneKey
open Finset

variable {X : Type}

/-- `p i, …, p j` is a path. -/
def IsPath (A : ℕ → Finset (X × X)) (i j : ℕ) (p : ℕ → X) : Prop := ∀ t, i ≤ t → t < j → (p t, p (t + 1)) ∈ A t

variable {A : ℕ → Finset (X × X)} {i j : ℕ} {p p' : ℕ → X}

theorem IsPath.mono {i' j' : ℕ} (h : IsPath A i j p) (hi : i ≤ i') (hj : j' ≤ j) : IsPath A i' j' p :=
  fun t a b => h t (hi.trans a) (b.trans_le hj)

/-- Two paths that meet somewhere start together, and conversely. -/
theorem IsPath.eq_iff (hA : ∀ t, i ≤ t → t < j → IsPartialPerm (A t)) (h : IsPath A i j p) (h' : IsPath A i j p')
    {t : ℕ} (hi : i ≤ t) (hj : t ≤ j) : p t = p' t ↔ p i = p' i := by
  induction t, hi using Nat.le_induction with
  | base => rfl
  | succ t hi ih => exact (hA t hi hj _ (h t hi hj) _ (h' t hi hj)).symm.trans (ih (by omega))

variable [Fintype X]

open Classical in
/-- The first vertices of the paths from layer `i` to layer `j`. -/
def starts (A : ℕ → Finset (X × X)) (i j : ℕ) : Finset X := {x | ∃ p, IsPath A i j p ∧ p i = x}

open Classical in
/-- The last vertices of the paths from layer `i` to layer `j`. -/
def ends (A : ℕ → Finset (X × X)) (i j : ℕ) : Finset X := {x | ∃ p, IsPath A i j p ∧ p j = x}

variable {x y : X}

theorem mem_starts : x ∈ starts A i j ↔ ∃ p, IsPath A i j p ∧ p i = x := by simp [starts]

theorem mem_ends : x ∈ ends A i j ↔ ∃ p, IsPath A i j p ∧ p j = x := by simp [ends]

theorem mem_ends_self : x ∈ ends A i i := mem_ends.2 ⟨fun _ => x, fun t a b => by omega, rfl⟩

omit [Fintype X] in
theorem IsPath.snoc (h : IsPath A i j p) (edge : (p j, y) ∈ A j) : IsPath A i (j + 1) fun t => if t ≤ j then p t else y := by
  intro t hi hj
  obtain lt | rfl := Nat.lt_succ_iff_lt_or_eq.1 hj
  · simpa only [ite_eq_left lt.le, ite_eq_left (Nat.succ_le_of_lt lt)] using h t hi lt
  · simpa using edge

theorem mem_ends_succ (h : x ∈ ends A i j) (edge : (x, y) ∈ A j) : y ∈ ends A i (j + 1) := by
  obtain ⟨p, hp, rfl⟩ := mem_ends.1 h
  exact mem_ends.2 ⟨_, hp.snoc edge, by simp⟩

/-- Paths can be counted at any layer. -/
theorem card_le_of_paths (hA : ∀ t, i ≤ t → t < j → IsPartialPerm (A t)) {S T : Finset X} {s t : ℕ}
    (hs : i ≤ s ∧ s ≤ j) (ht : i ≤ t ∧ t ≤ j) (h : ∀ x ∈ S, ∃ p, IsPath A i j p ∧ p s = x ∧ p t ∈ T) : #S ≤ #T := by
  choose! p path through into using h
  refine card_le_card_of_injOn (fun x => p x t) into fun x hx y hy eq => ?_
  rw [← through x hx, ← through y hy, (path x hx).eq_iff hA (path y hy) hs.1 hs.2]
  exact ((path x hx).eq_iff hA (path y hy) ht.1 ht.2).1 eq

theorem card_ends_le (hA : ∀ t, i ≤ t → t < j → IsPartialPerm (A t)) (le : i ≤ j) : #(ends A i j) ≤ #(starts A i j) :=
  card_le_of_paths hA ⟨le, le_rfl⟩ ⟨le_rfl, le⟩ fun _ hx =>
    (mem_ends.1 hx).imp fun p h => ⟨h.1, h.2, mem_starts.2 ⟨p, h.1, rfl⟩⟩

/-- The sum of `z i₀ i₁ * z i₁ i₂ * ⋯` over all sequences `a = i₀ < i₁ < ⋯ < iₛ = b`, computed by its last term. With
`z i j` twice the density of the paths from layer `i` to layer `j`, this is the paper's `Δ(a, b)`. -/
def bias (z : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  if b ≤ a then 1 else ∑ i ∈ (Ico a b).attach, bias z a i * z i b
termination_by b
decreasing_by exact (mem_Ico.1 i.2).2

variable {z z' : ℕ → ℕ → ℝ} {a b : ℕ}

@[simp] theorem bias_self : bias z a a = 1 := by rw [bias, ite_eq_left le_rfl]

theorem bias_of_lt (h : a < b) : bias z a b = ∑ i ∈ Ico a b, bias z a i * z i b := by
  rw [bias, ite_eq_right (by omega), sum_attach _ fun i => bias z a i * z i b]

theorem bias_nonneg (hz : ∀ i j, 0 ≤ z i j) (a b : ℕ) : 0 ≤ bias z a b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    rw [bias]
    split_ifs
    exacts [zero_le_one, sum_nonneg fun i _ => mul_nonneg (ih _ (mem_Ico.1 i.2).2) (hz _ _)]

/-- If each layer `t` thins the paths by a factor `ρ t`, then it thins the bias by the same factor. -/
theorem bias_le_prod {ξ : ℝ} {ρ : ℕ → ℝ} (hz : ∀ i j, 0 ≤ z i j) (lt : a < b)
    (thin : ∀ i j, a ≤ i → i < j → j ≤ b → z i j ≤ ξ * ∏ t ∈ Ico i j, ρ t) :
    bias z a b ≤ ξ * (1 + ξ) ^ (b - a - 1) * ∏ t ∈ Ico a b, ρ t := by
  let weight (i : ℕ) : ℝ := if i = a then 1 else ξ * (1 + ξ) ^ (i - a - 1)
  have total (b : ℕ) (lt : a < b) : ∑ i ∈ Ico a b, weight i = (1 + ξ) ^ (b - a - 1) := by
    induction b, lt using Nat.le_induction with
    | base => simp [weight]
    | succ b lt ih =>
      rw [sum_Ico_succ_top (by omega), ih, show b + 1 - a - 1 = b - a - 1 + 1 by omega]
      simp only [weight, ite_eq_right (show b ≠ a by omega)]
      ring
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    rw [bias_of_lt lt, ← total b lt, mul_sum, sum_mul]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨ai, ib⟩ := mem_Ico.1 hi
    have before : bias z a i ≤ weight i * ∏ t ∈ Ico a i, ρ t := by
      obtain rfl | ai := ai.eq_or_lt
      · simp [weight]
      · simpa only [weight, ite_eq_right ai.ne'] using ih i ib ai fun s t hs st ht => thin s t hs st (by omega)
    refine (mul_le_mul before (thin i b ai ib le_rfl) (hz i b) ((bias_nonneg hz a i).trans before)).trans_eq ?_
    rw [← prod_Ico_consecutive ρ ai ib.le]
    ring

end OneKey
