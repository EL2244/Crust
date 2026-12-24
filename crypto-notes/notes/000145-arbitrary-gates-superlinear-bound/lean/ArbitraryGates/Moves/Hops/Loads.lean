import ArbitraryGates.Moves.SmallBias

/-! # The loads of the seven hops (Lemma 10.7, Steps 3 to 5)

Every word has to go from its cell `u` to the cell `u + φ ξ`, for its direction `ξ`. The words with the same cell and
direction are spread evenly over all paths of seven edges that replace this edge. No cell sends or receives too many
words, but otherwise the traffic is arbitrary.

The first four hops do not depend on `ξ`, so they use all links evenly. The same holds for the last two, seen from the
end of the path. The fifth hop lies two random steps before the end, so by expansion nearly all of its links have about
the average load.

This file counts words and has no circuits. Hops are numbered from 0. -/

noncomputable section
namespace ArbitraryGates.Hops
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {Γ Ξ : Type} [AddCommGroup Γ] [AddCommGroup Ξ] {φ : Ξ → Γ} {f : Γ × Ξ → ℝ} {δ F : ℝ}

/-- A path is given by its first cell and the direction that it replaces, and by the directions of its first three
hops. -/
abbrev HopPath (Γ Ξ : Type) : Type := (Γ × Ξ) × Ξ × Ξ × Ξ

/-- The direction of the hop `s`. -/
def hop (s : ℕ) : HopPath Γ Ξ → Ξ
  | ((_, ξ), a, b, c) => [a, b, c, a + b + c, ξ + a + b, ξ + a + c, ξ + b + c].getD s 0

/-- The cell that is reached after `s` hops. -/
def cellAfter (φ : Ξ → Γ) : ℕ → HopPath Γ Ξ → Γ
  | 0, p => p.1.1
  | s + 1, p => cellAfter φ s p + φ (hop s p)

/-- The link of the hop `s`, named by the cell into which it leads and by its direction. -/
def link (φ : Ξ → Γ) (s : ℕ) (p : HopPath Γ Ξ) : Γ × Ξ := (cellAfter φ (s + 1) p, hop s p)

/-- The path that ends in the cell `v` and whose last two hops are `a` and `b`. -/
def fromEnd (φ : Ξ → Γ) : HopPath Γ Ξ → HopPath Γ Ξ
  | ((v, ξ), a, b, c) => ((v + φ ξ, ξ), ξ + a + c, ξ + b + c, c)

section
variable [Strings Γ] [Strings Ξ]

/-- The seven hops end where the edge that they replace ends. -/
theorem IsExpander.arrives (expander : IsExpander φ δ) : ∀ p, cellAfter φ 7 p = p.1.1 + φ p.1.2
  | ((u, ξ), a, b, c) => by simp [cellAfter, hop, ← expander.cube ξ a b c, add_assoc]

variable [LinearBits Γ] [LinearBits Ξ]

theorem fromEnd_involutive (φ : Ξ → Γ) : Involutive (fromEnd φ)
  | ((v, ξ), a, b, c) => by simp [fromEnd, add_comm, add_left_comm, LinearBits.add_self, LinearBits.add_add_cancel_left]

/-- The last three links of a path, seen from its end. -/
theorem IsExpander.last_links (expander : IsExpander φ δ) (p : HopPath Γ Ξ) :
    link φ 4 (fromEnd φ p) = p.1 + ((φ p.2.1, p.2.1) + (φ p.2.2.1, p.2.2.1)) ∧
    link φ 5 (fromEnd φ p) = (p.1.1 + φ p.2.2.1, p.2.1) ∧ link φ 6 (fromEnd φ p) = (p.1.1, p.2.2.1) := by
  obtain ⟨⟨v, ξ⟩, a, b, c⟩ := p
  have back (s p) : cellAfter φ s p = cellAfter φ (s + 1) p + φ (hop s p) := (LinearBits.add_add_cancel_right _ _).symm
  simp only [link, Nat.reduceAdd, back 5, back 6, expander.arrives]
  simp [fromEnd, hop, add_comm, add_left_comm, LinearBits.add_self, LinearBits.add_add_cancel_left]

end

/-! ## Counting the words on a link -/

section
variable {Γ Ξ Λ : Type} [Fintype Γ] [Fintype Ξ] {f : Γ × Ξ → ℝ} {P P' : HopPath Γ Ξ → Prop}

/-- The number of words on the paths `P`, if each path from the cell `u` that replaces the direction `ξ` has `f (u, ξ)`
of them. -/
def traffic (f : Γ × Ξ → ℝ) (P : HopPath Γ Ξ → Prop) : ℝ := ∑ p, 𝟙[P p] * f p.1

theorem traffic_mono (nonneg : ∀ k, 0 ≤ f k) (h : ∀ p, P p → P' p) : traffic f P ≤ traffic f P' :=
  sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (by by_cases hp : P p <;> simp [hp, h, ind_nonneg]) (nonneg _)

theorem traffic_eq_sum [Fintype Λ] (g : HopPath Γ Ξ → Λ) : traffic f P = ∑ k, traffic f fun p => g p = k ∧ P p := by
  simp only [traffic, ind_and, mul_assoc]
  rw [sum_comm]
  simp only [sum_ind_eq']

/-- Suppose that two more directions determine the first cell and the first three hops of a path that uses a certain
link. Then this link has at most the average load. -/
theorem traffic_le_average [Nonempty Γ] (nonneg : ∀ k, 0 ≤ f k) (cells : ∀ u, ∑ ξ, f (u, ξ) ≤ Fintype.card Ξ * F)
    (rest : Ξ × Ξ × Ξ → Ξ × Ξ) (determined : ∀ p p', P p → P p' → rest p.2 = rest p'.2 → p.2 = p'.2 ∧ p.1.1 = p'.1.1) :
    traffic f P ≤ Fintype.card Ξ ^ 3 * F := by
  have fiber (k : Ξ × Ξ) : (traffic f fun p => rest p.2 = k ∧ P p) ≤ Fintype.card Ξ * F := by
    obtain ⟨t, u, unique⟩ : ∃ t u, ∀ p, rest p.2 = k ∧ P p → p.2 = t ∧ p.1.1 = u := by
      by_cases some : ∃ p, rest p.2 = k ∧ P p
      · obtain ⟨p', rfl, hp'⟩ := some
        exact ⟨_, _, fun p hp => determined p p' hp.2 hp' hp.1⟩
      · exact ⟨(k.1, k), Classical.arbitrary Γ, fun p hp => (some ⟨p, hp⟩).elim⟩
    refine (traffic_mono nonneg unique).trans (le_of_eq_of_le ?_ (cells u))
    rw [traffic, Fintype.sum_prod_type]
    simp only [ind_and, mul_assoc, sum_ind_eq]
    simp only [Fintype.sum_prod_type, ← mul_sum, sum_ind_eq]
  rw [traffic_eq_sum fun p => rest p.2]
  refine (sum_le_sum fun k _ => fiber k).trans_eq ?_
  simp only [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
  ring

end

/-- Chebyshev's inequality for an expander: after averaging over shifts of small bias, little of `g` lies above twice
its mean. -/
theorem small_excess {α Seed : Type} [AddCommGroup α] [Strings α] [LinearBits α] [Fintype α] [Finite Seed]
    [Nonempty Seed] {generator : Seed → α} (bias : SmallBias generator δ) (nonneg : 0 ≤ δ) {g average : α → ℝ}
    (pos : 0 < F) (mean : (unif α).ex g ≤ F)
    (averaged : ∀ x, (unif Seed).ex (fun seed => g (x + generator seed)) = average x) :
    F * ∑ x, 𝟙[2 * F < average x] * average x ≤ 2 * (δ ^ 2 * ∑ x, g x ^ 2) := by
  have fools : Fools (law generator).mass δ := fun ξ => by
    rw [← Law.ex_eq_sum_mass]
    exact bias.close nonneg ξ
  have variance := mul_le_mul_of_nonneg_left (fools.smoothing g) (Nat.cast_nonneg (Fintype.card α))
  simp only [← Law.ex_eq_sum_mass, ex_law, averaged] at variance
  rw [mul_left_comm, ← sum_eq_card_mul_ex_unif, ← sum_eq_card_mul_ex_unif] at variance
  refine le_trans ?_ (mul_le_mul_of_nonneg_left variance zero_le_two)
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases high : 2 * F < average x
  · rw [ind_pos high]
    linarith [mul_le_mul (a := F) (b := average x - (unif α).ex g) (c := average x)
      (d := 2 * (average x - (unif α).ex g)) (by linarith) (by linarith) (by linarith) (by linarith)]
  · rw [ind_neg high, zero_mul, mul_zero]
    positivity

variable [Fintype Γ] [Fintype Ξ]

/-- Some link of the path `p` is wanted by more words than it can carry. -/
def Jammed (φ : Ξ → Γ) (f : Γ × Ξ → ℝ) (capacity : ℝ) (p : HopPath Γ Ξ) : Prop :=
  ∃ s < 7, capacity < traffic f fun p' => link φ s p' = link φ s p

/-- **Step 3.** If no cell sends too many words, no link of the first four hops has more than the average load. -/
theorem first_hops (nonneg : ∀ k, 0 ≤ f k) (leaving : ∀ u, ∑ ξ, f (u, ξ) ≤ Fintype.card Ξ * F) {s : ℕ}
    (early : s < 4) (ℓ : Γ × Ξ) : (traffic f fun p => link φ s p = ℓ) ≤ Fintype.card Ξ ^ 3 * F := by
  refine traffic_le_average nonneg leaving
    (fun t => if s = 0 then t.2 else if s = 1 then (t.1, t.2.2) else (t.1, t.2.1)) ?_
  rintro ⟨⟨u, ξ⟩, a, b, c⟩ ⟨⟨u', ξ'⟩, a', b', c'⟩ same rfl rest
  obtain ⟨cell, direction⟩ := Prod.mk.inj same
  have hops : (a, b, c) = (a', b', c') := by
    clear same cell
    interval_cases s <;> simp_all [hop]
  cases hops
  exact ⟨rfl, by interval_cases s <;> simpa [cellAfter, hop] using cell⟩

variable [Strings Γ] [Strings Ξ] [LinearBits Γ] [LinearBits Ξ]

theorem traffic_fromEnd (φ : Ξ → Γ) (f : Γ × Ξ → ℝ) (P : HopPath Γ Ξ → Prop) :
    traffic f P = traffic (fun k => f (k.1 + φ k.2, k.2)) fun p => P (fromEnd φ p) :=
  (Fintype.sum_bijective _ (fromEnd_involutive φ).bijective _ _ fun _ => rfl).symm

/-- **Step 4.** If no cell receives too many words, the same holds for the last two hops. -/
theorem IsExpander.last_hops (expander : IsExpander φ δ) (nonneg : ∀ k, 0 ≤ f k)
    (arriving : ∀ v, ∑ ξ, f (v + φ ξ, ξ) ≤ Fintype.card Ξ * F) {s : ℕ} (late : s = 5 ∨ s = 6) (ℓ : Γ × Ξ) :
    (traffic f fun p => link φ s p = ℓ) ≤ Fintype.card Ξ ^ 3 * F := by
  rw [traffic_fromEnd φ]
  refine traffic_le_average (fun _ => nonneg _) arriving (fun t => if s = 5 then t.2 else (t.1, t.2.2)) ?_
  rintro ⟨⟨v, ξ⟩, a, b, c⟩ ⟨⟨v', ξ'⟩, a', b', c'⟩ same rfl rest
  obtain rfl | rfl := late <;> simp_all [expander.last_links]

/-- **Step 5.** Few words ask for a link of the fifth hop that has more than twice the average load. -/
theorem IsExpander.fifth_hop (expander : IsExpander φ δ) (nonneg : ∀ k, 0 ≤ f k) (pos : 0 < F)
    (arriving : ∀ v, ∑ ξ, f (v + φ ξ, ξ) ≤ Fintype.card Ξ * F) :
    (traffic f fun p => Fintype.card Ξ ^ 3 * (2 * F) < traffic f fun p' => link φ 4 p' = link φ 4 p) ≤
      2 * Fintype.card Γ * Fintype.card Ξ ^ 5 * F * δ ^ 4 := by
  let g (k : Γ × Ξ) := f (k.1 + φ k.2, k.2)
  let twoSteps (t : Ξ × Ξ × Ξ) : Γ × Ξ := (φ t.1, t.1) + (φ t.2.1, t.2.1)
  let average (ℓ : Γ × Ξ) := (unif _).ex fun t => g (ℓ + twoSteps t)
  have paths : (0 : ℝ) < Fintype.card Ξ ^ 3 := pow_pos (Nat.cast_pos.2 Fintype.card_pos) 3
  have load (ℓ : Γ × Ξ) : (traffic f fun p => link φ 4 p = ℓ) = Fintype.card Ξ ^ 3 * average ℓ := by
    have move (k Δ : Γ × Ξ) : k + Δ = ℓ ↔ k = ℓ + Δ := by rw [← add_left_inj Δ, LinearBits.add_add_cancel_right]
    rw [traffic_fromEnd φ, traffic, Fintype.sum_prod_type, sum_comm]
    simp only [expander.last_links, move, sum_ind_eq]
    rw [sum_eq_card_mul_ex_unif, Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, ← pow_three]
  have bias : SmallBias twoSteps (δ ^ 2) := fun ξ nonzero => by
    simp only [twoSteps, character_add, ex_unif_pair, Law.ex_const, Law.ex_const_mul, Law.ex_mul_const]
    rw [← sq, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (expander.bias ξ nonzero) 2
  have mean : (unif _).ex g ≤ F := by
    rw [ex_unif_pair]
    exact Law.ex_le_const _ fun v => by rw [ex_unif, div_le_iff₀' (Nat.cast_pos.2 Fintype.card_pos)]; exact arriving v
  have squares : ∑ k, g k ^ 2 ≤ ∑ _v : Γ, (Fintype.card Ξ * F) ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact sum_le_sum fun v _ => (sum_sq_le_sq_sum_of_nonneg fun _ _ => nonneg _).trans
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => nonneg _) (arriving v) 2)
  have excess := small_excess bias (sq_nonneg δ) (average := average) pos mean fun _ => rfl
  rw [sum_const, card_univ, nsmul_eq_mul] at squares
  calc _ = Fintype.card Ξ ^ 3 * ∑ ℓ, 𝟙[2 * F < average ℓ] * average ℓ := by
        simp only [load, mul_lt_mul_iff_right₀ paths]
        simp only [mul_sum, mul_left_comm (_ ^ 3), ← load]
        simp only [traffic, mul_sum]
        rw [sum_comm]
        simp only [mul_left_comm 𝟙[_ < _], sum_ind_eq']
    _ ≤ Fintype.card Ξ ^ 3 * (2 * Fintype.card Γ * Fintype.card Ξ ^ 2 * F * δ ^ 4) :=
        mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left
          (by linarith [mul_le_mul_of_nonneg_left squares (sq_nonneg (δ ^ 2))]) pos) paths.le
    _ = _ := by ring

/-- If every link can carry twice the average load, few words are on a jammed path. -/
theorem IsExpander.few_jammed (expander : IsExpander φ δ) (nonneg : ∀ k, 0 ≤ f k) (pos : 0 < F)
    (leaving : ∀ u, ∑ ξ, f (u, ξ) ≤ Fintype.card Ξ * F) (arriving : ∀ v, ∑ ξ, f (v + φ ξ, ξ) ≤ Fintype.card Ξ * F) :
    traffic f (Jammed φ f (Fintype.card Ξ ^ 3 * (2 * F))) ≤ 2 * Fintype.card Γ * Fintype.card Ξ ^ 5 * F * δ ^ 4 := by
  refine (traffic_mono nonneg ?_).trans (expander.fifth_hop nonneg pos arriving)
  rintro p ⟨s, bound, crowded⟩
  have slack : 0 ≤ (Fintype.card Ξ : ℝ) ^ 3 * F := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) pos.le
  obtain early | rfl | late : s < 4 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by omega
  · linarith [first_hops (φ := φ) nonneg leaving early (link φ s p)]
  · exact crowded
  · linarith [expander.last_hops nonneg arriving late (link φ s p)]

end ArbitraryGates.Hops
