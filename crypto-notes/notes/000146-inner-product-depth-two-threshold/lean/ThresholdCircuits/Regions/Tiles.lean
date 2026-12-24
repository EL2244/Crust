import ThresholdCircuits.Regions.Statement
import ThresholdCircuits.Expansions.Refines

/-!
# Tiles

A *tile* is a label together with a string on each edge at a vertex, in each direction. A term of a network puts a tile
at every vertex so that the strings match. Here we rename the vertices of such a network, merge its labels, and bound
the total size of its entries.
-/

noncomputable section

namespace ThresholdCircuits

open Finset

variable {V V' G A Label Label' : Type} {B n n' : ℕ}

/-- A label, and the strings on the edges. -/
abbrev Tile (Label G A : Type) (B : ℕ) : Type := Label × (G × Bool → Str A B)

open Classical in
/-- The product of the entries of tiles that fit together. -/
def tileValue [Fintype V] (act : G → V → V) (entry : V → Label → (G × Bool → List A) → ℤ) {B : ℕ}
    (x : V → Tile Label G A B) : ℤ :=
  if Matched act fun v k => ((x v).2 k).1 then ∏ v, entry v (x v).1 fun k => ((x v).2 k).1 else 0

variable [Fintype V] {act : G → V → V} {entry : V → Label → (G × Bool → List A) → ℤ}

theorem entry_ne_zero {x : V → Tile Label G A B} (h : tileValue act entry x ≠ 0) (v : V) :
    entry v (x v).1 (fun k => ((x v).2 k).1) ≠ 0 := by
  unfold tileValue at h
  split_ifs at h
  exacts [prod_ne_zero_iff.1 h v (mem_univ v), absurd rfl h]

theorem matched_of_tileValue {x : V → Tile Label G A B} (h : tileValue act entry x ≠ 0) :
    Matched act fun v k => ((x v).2 k).1 :=
  by_contra fun unmatched => h (ite_eq_right unmatched)

/-- Rename the vertices and the labels. -/
theorem tileValue_equiv [Fintype V'] {act' : G → V' → V'} {entry' : V' → Label' → (G × Bool → List A) → ℤ} (e : V' ≃ V)
    {x : V → Tile Label G A B} {x' : V' → Tile Label' G A B} (he : ∀ g v, act g (e v) = e (act' g v))
    (hx : ∀ v, (x' v).2 = (x (e v)).2) (h : ∀ v s, entry' v (x' v).1 s = entry (e v) (x (e v)).1 s) :
    tileValue act entry x = tileValue act' entry' x' := by
  classical
  refine if_congr ?_ (by rw [← e.prod_comp]; simp only [hx, h]) rfl
  simp only [Matched, hx, ← he]
  exact e.surjective.forall

/-! ## Merging labels -/

variable [DecidableEq V] [Fintype Label] [DecidableEq Label'] (name : Label → Label')

/-- Add up the entries of the labels that have the same name. -/
def collapse {β : Type} (entry : Label → β → ℤ) (d' : Label') (s : β) : ℤ := ∑ d, if name d = d' then entry d s else 0

theorem tileValue_collapse (x : V → Tile Label' G A B) :
    tileValue act (fun v => collapse name (entry v)) x =
      ∑ d : V → Label, if ∀ v, name (d v) = (x v).1 then tileValue act entry fun v => (d v, (x v).2) else 0 := by
  by_cases h : Matched act fun v k => ((x v).2 k).1 <;>
    simp only [tileValue, collapse, h, ite_true, ite_false, Fintype.prod_sum, Fintype.prod_ite_zero, ite_self,
      sum_const_zero]

/-- Merging labels does not change a weighted sum of the terms, if the weights depend only on the names. -/
theorem sum_collapse [Fintype Label'] [Fintype G] [DecidableEq G] [Fintype A] (φ : (V → Label') → ℝ) :
    ∑ x : V → Tile Label' G A B, φ (fun v => (x v).1) * tileValue act (fun v => collapse name (entry v)) x =
      ∑ x : V → Tile Label G A B, φ (fun v => name (x v).1) * tileValue act entry x := by
  have split {L : Type} [Fintype L] (f : (V → Tile L G A B) → ℝ) :
      ∑ x, f x = ∑ s : V → G × Bool → Str A B, ∑ d : V → L, f fun v => (d v, s v) :=
    ((Equiv.arrowProdEquivProdArrow ..).symm.sum_comp f).symm.trans (Fintype.sum_prod_type_right _)
  rw [split, split]
  refine sum_congr rfl fun s _ => ?_
  simp only [tileValue_collapse, Int.cast_sum, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun d _ => ?_)
  rw [Fintype.sum_eq_single fun v => name (d v), ite_eq_left <| by exact fun _ => rfl]
  intro d' ne
  rw [ite_eq_right <| by exact fun h => ne (funext h).symm, Int.cast_zero, mul_zero]

/-! ## The mass of the entries -/

/-- Let the entries have `H` binary digits, and the strings one letter, for each unit of work. If we discount the
entries by a few more digits for each unit, then their sum is tiny. -/
theorem sum_tiles_le [Fintype G] [DecidableEq G] [Fintype A] {entry : Label → (G × Bool → List A) → ℤ}
    {work : Label → ℕ} {N H H' : ℕ} (hA : Fintype.card A < 2 ^ N) (few : Fintype.card Label ≤ 2 ^ N)
    (pos : ∀ d, 1 ≤ work d) (short : ∀ d s, entry d s ≠ 0 → ∀ k, (s k).length ≤ work d)
    (small : ∀ d s, |entry d s| ≤ 2 ^ (H * work d)) (hH : H + (Fintype.card (G × Bool) + 2) * N ≤ H') :
    ∑ t : Tile Label G A B, |(entry t.1 (fun k => (t.2 k).1) : ℝ)| * (2 ^ (H' * work t.1))⁻¹ ≤ (2 ^ N)⁻¹ := by
  have each (d : Label) : (∑ s : G × Bool → Str A B, |(entry d (fun k => (s k).1) : ℝ)|) * (2 ^ (H' * work d))⁻¹ ≤
      (2 ^ N * 2 ^ N : ℝ)⁻¹ := by
    have sum : ∑ s : G × Bool → Str A B, |(entry d (fun k => (s k).1) : ℝ)| ≤
        2 ^ (Fintype.card (G × Bool) * N * work d) * 2 ^ (H * work d) :=
      mod_cast sum_abs_strings_le hA (short d) (small d)
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    refine (mul_le_mul_of_nonneg_right sum (by positivity)).trans ?_
    simp only [← pow_add]
    refine pow_le_pow_right₀ one_le_two ?_
    linarith [Nat.mul_le_mul_right (work d) hH, Nat.le_mul_of_pos_right N (pos d)]
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun d _ => (sum_mul ..).ge.trans (each d)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, mul_inv, ← mul_assoc, ← div_eq_mul_inv (Fintype.card Label : ℝ)]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (mod_cast few))

/-! ## Regions as networks of tiles -/

instance (𝒯 : Tower) (n : ℕ) : Nonempty (𝒯.V n) := let ⟨_, h⟩ := 𝒯.cube; let ⟨cube, _⟩ := h n; ⟨cube 0⟩

theorem Tower.two_le_card_fiber (𝒯 : Tower) : 2 ≤ Fintype.card 𝒯.Fiber :=
  𝒯.card_fiber ▸ Nat.pow_le_pow_right two_pos 𝒯.growth_pos

theorem Tower.card_vertex_add (𝒯 : Tower) (n J : ℕ) :
    Fintype.card (𝒯.V (n + J)) = Fintype.card (𝒯.V n) * Fintype.card 𝒯.Fiber ^ J := by
  rw [𝒯.card_vertex, 𝒯.card_vertex n, 𝒯.card_fiber]
  ring

theorem Tower.card_mul_le (𝒯 : Tower) (n J : ℕ) : Fintype.card (𝒯.V n) * 2 ^ J ≤ Fintype.card (𝒯.V (n + J)) :=
  𝒯.card_vertex_add n J ▸ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left 𝒯.two_le_card_fiber J)

namespace Regions

variable {𝒯 : Tower} {N : ℕ} {Top Ω : Type} (𝓡 : Regions 𝒯 n Top (Bits N) Ω)

instance (b d) : Decidable (𝓡.Valid b d) := inferInstanceAs (Decidable (∀ _, _))

/-- 1 if the labels are valid, and 0 otherwise. -/
def test (b : 𝓡.Branch) (d : 𝒯.V n → 𝓡.Label) : ℤ := if 𝓡.Valid b d then 1 else 0

theorem value_eq (y : Top → Ω) (t : 𝓡.Term) :
    𝓡.value y t = 𝓡.test t.1 (fun v => (t.2 v).1) *
      tileValue 𝒯.act (fun v d => 𝓡.entry t.1 d (fun c => y (𝓡.child t.1 (v, c))) (𝓡.place t.1 v)) t.2 := by
  rw [value, test, tileValue]
  split_ifs <;> simp_all

end Regions

end ThresholdCircuits
