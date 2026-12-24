import Tanner.Twists.Cosets
import Tanner.Twists.Garland

/-!
# Coverings of a saturated set expand (Lemma B.4 (b))

Over one left `H`-coset, a covering is a disjoint union of copies of the link. So the functions that are constant on the
lifted `Uᵢ`-cosets form three subspaces with pairwise correlation at most `λ`, and Garland's inequality applies.
-/

noncomputable section

namespace Tanner.Twists
open Finset Classical

variable {F Y : Type} [Field F] {m : ℕ} {θ θ' : ℝ} {O : Set (group F m)} {k : ZMod 3}

/-- A **covering** of `O` (Definition B.3), described by its total space `Y`. -/
structure Covering (O : Set (group F m)) (Y : Type) where
  /-- The element of `O` below a point. -/
  base : Y → group F m
  /-- The two points lie in a common lifted `Uᵢ`-coset. -/
  Adj : ZMod 3 → Y → Y → Prop
  base_mem : ∀ y, base y ∈ O
  equivalence : ∀ i, Equivalence (Adj i)
  /-- A step in the covering lies over a step in `O`. -/
  project : ∀ {i y y'}, Adj i y y' → SameCoset i (base y) (base y')
  /-- A step in `O` lifts to the covering. -/
  lift : ∀ {i y g}, g ∈ O → SameCoset i (base y) g → ∃ y', Adj i y y' ∧ base y' = g
  /-- A closed walk in a left coset of `Hₖ` lifts to a closed walk. -/
  closed : ∀ {k y y'}, Relation.ReflTransGen (fun y y' => ∃ i ≠ k, Adj i y y') y y' → base y = base y' → y = y'

namespace Covering
variable (C : Covering O Y)

def Connected : Prop := ∀ y y', Relation.ReflTransGen (fun y y' => ∃ i, C.Adj i y y') y y'

/-- The two points are joined by a walk that lies over one left coset of `Hₖ`. -/
def SameSheet (k : ZMod 3) : Y → Y → Prop := Relation.ReflTransGen fun y y' => ∃ i ≠ k, C.Adj i y y'

theorem equivalence_sameSheet (k : ZMod 3) : Equivalence (C.SameSheet k) :=
  have : Std.Symm fun y y' => ∃ i ≠ k, C.Adj i y y' := ⟨fun _ _ ⟨i, ne, step⟩ => ⟨i, ne, (C.equivalence i).symm step⟩⟩
  ⟨fun _ => .refl, Relation.ReflTransGen.stdSymm.symm _ _, .trans⟩

/-- A sheet lies over one coset. -/
theorem exists_edge {y₀ y : Y} (h : C.SameSheet k y₀ y) : ∃ e, ofEdge (C.base y₀) k e = C.base y := by
  induction h with
  | refl => exact ⟨0, ofEdge_zero⟩
  | tail _ step ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨i, hi, adjacent⟩ := step
    obtain ⟨t, ht⟩ := C.project adjacent
    obtain rfl | rfl := ne_iff_succ_or_succ_succ.1 hi
    · exact ⟨turn e t, by rw [ofEdge_turn, he, ← ht]⟩
    · exact ⟨slide e t, by rw [ofEdge_slide, he, ← ht]⟩

/-- Walks lift. -/
theorem exists_lift {y₀ : Y} {g : group F m} (h : JoinedIn O {i | i ≠ k} (C.base y₀) g) :
    ∃ y, C.SameSheet k y₀ y ∧ C.base y = g := by
  induction h with
  | refl => exact ⟨y₀, .refl, rfl⟩
  | tail _ step ih =>
    obtain ⟨y, hy, rfl⟩ := ih
    obtain ⟨mem, i, hi, same⟩ := step
    obtain ⟨y', adjacent, above⟩ := C.lift mem same
    exact ⟨y', hy.tail ⟨i, hi, adjacent⟩, above⟩

/-- The functions that are constant on the lifted `Uᵢ`-cosets, as a subspace of a Euclidean space. -/
def space (i : ZMod 3) : Submodule ℝ (EuclideanSpace ℝ Y) :=
  (constantOn (C.Adj i)).comap (WithLp.linearEquiv 2 ℝ (Y → ℝ)).toLinearMap

variable [Fintype F] [Fintype Y] (hO : Saturated θ O) (hm : 2 ≤ m) (hq : 256 ≤ Fintype.card F) (hθ : θ ≤ 1 / 100)
include hO hm hq hθ

/-- Each sheet is a copy of the link of `O`, so the bound on the correlation holds sheet by sheet. -/
theorem correlationAtMost (k : ZMod 3) : CorrelationAtMost (linkBound F θ) (C.space (k + 1)) (C.space (k + 2)) := by
  intro a ha b hb
  have sheets := C.equivalence_sameSheet k
  suffices ∀ y₀, ∃ c, ∑ y with C.SameSheet k y₀ y, surplus (linkBound F θ) (a y - c) (b y - c) ≤ 0 by
    obtain ⟨c, hc, sum⟩ := exists_constantOn (φ := fun y c => surplus (linkBound F θ) (a y - c) (b y - c)) sheets this
    refine ⟨.toLp 2 c, ⟨fun y y' h => hc y y' (.single ⟨_, ne_iff_succ_or_succ_succ.2 (.inl rfl), h⟩),
      fun y y' h => hc y y' (.single ⟨_, ne_iff_succ_or_succ_succ.2 (.inr rfl), h⟩)⟩, ?_⟩
    rw [real_inner_comm, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simpa [surplus, PiLp.inner_apply, sq, ← mul_sum, sum_add_distrib] using sum
  intro y₀
  have : Nonempty Y := ⟨y₀⟩
  -- The sheet of y₀ has exactly one point σ e over each edge e of the link.
  choose! σ sheet above using fun e (he : ofEdge (C.base y₀) k e ∈ O) =>
    C.exists_lift (hO.joinedIn_coset hq hθ (C.base_mem y₀) he)
  have unique : ∀ e y, C.SameSheet k y₀ y → ofEdge (C.base y₀) k e = C.base y → σ e = y := fun e y hy same =>
    have he := same ▸ C.base_mem y
    C.closed (sheets.trans (sheets.symm (sheet e he)) hy) ((above e he).trans same)
  have adjacent : ∀ i ≠ k, ∀ e e', ofEdge (C.base y₀) k e ∈ O → ofEdge (C.base y₀) k e' ∈ O →
      SameCoset i (ofEdge (C.base y₀) k e) (ofEdge (C.base y₀) k e') → C.Adj i (σ e) (σ e') := by
    intro i hi e e' he he' same
    rw [← above e he] at same
    obtain ⟨y, step, base⟩ := C.lift he' same
    rwa [unique e' y ((sheet e he).tail ⟨i, hi, step⟩) base.symm]
  obtain ⟨c, hc⟩ := hO.correlation (by linarith) (C.base_mem y₀) k (a := fun e => a (σ e)) (b := fun e => b (σ e))
    (fun e e' he he' h => ha _ _ (adjacent _ (ne_iff_succ_or_succ_succ.2 (.inl rfl)) e e' he he' h))
    (fun e e' he he' h => hb _ _ (adjacent _ (ne_iff_succ_or_succ_succ.2 (.inr rfl)) e e' he he' h))
  refine ⟨c, le_of_eq_of_le (sum_bij (fun e _ => σ e) ?_ ?_ ?_ fun _ _ => rfl).symm hc⟩ <;>
    simp only [mem_filter, mem_univ, true_and]
  · exact sheet
  · exact fun e he e' he' same => ofEdge_injective hm ((above e he).symm.trans (same ▸ above e' he'))
  · intro y hy
    obtain ⟨e, he⟩ := C.exists_edge hy
    exact ⟨e, he ▸ C.base_mem y, unique e y hy he⟩

/-- **The spectral gap** (equation B.1). On a connected covering, a function that is nearly constant on the lifted
cosets of each `Uᵢ` is nearly constant. -/
theorem spectral_gap [Nonempty Y] (connected : C.Connected) (f : Y → ℝ) {a : ZMod 3 → Y → ℝ}
    (ha : ∀ i, a i ∈ constantOn (C.Adj i)) :
    ∃ c, (1 - 2 * linkBound F θ) * ∑ y, (f y - c) ^ 2 ≤ ∑ i, ∑ y, (f y - a i y) ^ 2 := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have correlation := C.correlationAtMost hO hm hq hθ
  obtain ⟨c, ⟨⟨h₀, h₁⟩, h₂⟩, near⟩ := garland (linkBound_nonneg (hO.nonneg (C.base_mem y₀)) (by linarith))
    (V₀ := C.space 0) (V₁ := C.space 1) (V₂ := C.space 2) (correlation 2) (correlation 0) (correlation 1) (.toLp 2 f)
    (a₀ := .toLp 2 (a 0)) (a₁ := .toLp 2 (a 1)) (a₂ := .toLp 2 (a 2)) (ha 0) (ha 1) (ha 2)
  have constant : ∀ y, c y = c y₀ := fun y => by
    induction connected y₀ y with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨i, step⟩ := step
      obtain rfl | rfl | rfl := cases_mod_three i
      exacts [(h₀ _ _ step).symm.trans ih, (h₁ _ _ step).symm.trans ih, (h₂ _ _ step).symm.trans ih]
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, constant] at near
  exact ⟨c y₀, by rwa [sum_mod_three]⟩

/-- **Lemma B.4 (b).** In a connected covering, a nonempty set that nearly fills every lifted `U`-coset that it meets
nearly fills the covering. -/
theorem large_of_nearlyFills (connected : C.Connected) {X : Set Y} (nonempty : X.Nonempty)
    (fills : ∀ i, NearlyFills (C.Adj i) θ' X) : (1 - 4 * θ') * Fintype.card Y ≤ X.ncard := by
  have : Nonempty Y := ⟨nonempty.choose⟩
  have size : (0 : ℝ) < X.ncard := Nat.cast_pos.2 ((Set.ncard_pos).2 nonempty)
  have total : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  obtain large | small := le_total 1 θ'
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) total.le).trans size.le
  choose a constant near using fun i => (fills i).exists_near (C.equivalence i) small
  obtain ⟨c, gap⟩ := C.spectral_gap hO hm hq hθ connected (ind X) constant
  have variance : ∑ y, (ind X y - c) ^ 2 ≤ X.ncard * (4 * θ') := by
    rw [sum_mod_three] at gap
    linarith [near 0, near 1, near 2,
      mul_le_mul_of_nonneg_right (linkBound_le hq hθ) (sum_nonneg fun y (_ : y ∈ univ) => sq_nonneg (ind X y - c))]
  have := le_of_mul_le_mul_left ((variance_le X c).trans variance) size
  exact (le_div_iff₀ total).1 (by linarith)

end Covering

end Tanner.Twists
