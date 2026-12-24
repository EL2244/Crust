import ThreeXors.Pads.Splitting.MovingWindows

/-! # A table as a sum of its translates

Lemma 18.21, for functions with values in any abelian group. Given pairwise disjoint windows, a function equals a signed
sum of its translates plus a sum of functions that are each blind to one window (`exists_eq_sum_moves`). Each of these
translations changes the point inside every one of the windows, and nowhere else (`moves`). -/

open scoped Classical

noncomputable section

namespace Pke.BiasedNoise.Node

open Finset Pke.Keys

variable {X J : Type} [Fintype X] [DecidableEq X]

/-- The exact translation vectors of Section 18.5: they are nonzero on each of the sets `H j`, `j ∈ A`, and vanish
elsewhere. -/
def moves (H : J → Finset X) (A : Finset J) : Finset (X → F2) :=
  {d | (∀ c, d c ≠ 0 → ∃ j ∈ A, c ∈ H j) ∧ ∀ j ∈ A, ∃ c ∈ H j, d c ≠ 0}

theorem mem_moves {H : J → Finset X} {A : Finset J} {d : X → F2} :
    d ∈ moves H A ↔ (∀ c, d c ≠ 0 → ∃ j ∈ A, c ∈ H j) ∧ ∀ j ∈ A, ∃ c ∈ H j, d c ≠ 0 := by simp [moves]

/-- The vectors that vanish outside `W`. -/
def inside (W : Finset X) : Finset (X → F2) := {d | ∀ c ∉ W, d c = 0}

theorem mem_inside {W : Finset X} {d : X → F2} : d ∈ inside W ↔ ∀ c ∉ W, d c = 0 := by simp [inside]

theorem moves_empty (H : J → Finset X) : moves H ∅ = {0} := by
  ext d
  simp [mem_moves, funext_iff]

/-- Summing over all translations inside a set gives a function that is blind to the set. -/
theorem free_sum_inside {M : Type} [AddCommMonoid M] (W : Finset X) (T : (X → F2) → M) :
    Free (fun _ => W) fun x => ∑ d ∈ inside W, T (x + d) := fun x x' h =>
  sum_equiv (Equiv.addRight (x - x'))
    (fun d => by
      simp only [mem_inside, Equiv.coe_addRight, Pi.add_apply, Pi.sub_apply]
      exact forall₂_congr fun c hc => by rw [h c hc, sub_self, add_zero])
    fun d _ => congrArg T (by rw [Equiv.coe_addRight]; ring)

/-- An exact translation vector for `insert j A` is, in one way only, a nonzero vector inside `H j` plus an exact
translation vector for `A`. -/
theorem sum_moves_insert [DecidableEq J] {M : Type} [AddCommMonoid M] {H : J → Finset X}
    (hH : ∀ j j', j ≠ j' → Disjoint (H j) (H j')) {A : Finset J} {j : J} (hj : j ∉ A) (f : (X → F2) → M) :
    ∑ d ∈ moves H (insert j A), f d = ∑ e ∈ (inside (H j)).erase 0, ∑ d ∈ moves H A, f (e + d) := by
  have hd : ∀ j' ∈ A, ∀ c ∈ H j', c ∉ H j := fun j' hj' c hc hc' =>
    disjoint_left.1 (hH j' j fun e => hj (e ▸ hj')) hc hc'
  have hz : ∀ d ∈ moves H A, ∀ c ∈ H j, d c = 0 := fun d hd' c hc => by_contra fun h =>
    let ⟨j', hj', hc'⟩ := (mem_moves.1 hd').1 c h
    hd j' hj' c hc' hc
  -- Split a vector into its parts inside and outside H j.
  rw [← sum_product']
  refine sum_nbij' (fun d => ((H j).piecewise d 0, (H j).piecewise 0 d)) (fun p => p.1 + p.2) ?_ ?_ ?_ ?_ ?_
  -- The two parts are of the required kinds.
  · intro d hm
    obtain ⟨h₁, h₂⟩ := mem_moves.1 hm
    simp only [mem_product, mem_erase, mem_inside, mem_moves]
    refine ⟨⟨fun h => ?_, fun c hc => by simp [hc]⟩, fun c h => ?_, fun j' hj' => ?_⟩
    · obtain ⟨c, hc, h'⟩ := h₂ j (mem_insert_self ..)
      exact h' (by simpa [hc] using congrFun h c)
    · by_cases hc : c ∈ H j
      · simp [hc] at h
      · simpa [hc] using h₁ c (by simpa [hc] using h)
    · obtain ⟨c, hc, h'⟩ := h₂ j' (mem_insert_of_mem hj')
      exact ⟨c, hc, by simpa [hd j' hj' c hc] using h'⟩
  -- Conversely, the sum of two such parts is an exact translation vector.
  · rintro ⟨e, d⟩ hp
    simp only [mem_product, mem_erase, mem_inside] at hp
    obtain ⟨⟨he₀, he⟩, hm⟩ := hp
    obtain ⟨h₁, h₂⟩ := mem_moves.1 hm
    refine mem_moves.2 ⟨fun c h => ?_, fun j' hj' => ?_⟩
    · by_cases hc : c ∈ H j
      · exact ⟨j, mem_insert_self .., hc⟩
      · obtain ⟨j', hj', hc'⟩ := h₁ c (by simpa [he c hc] using h)
        exact ⟨j', mem_insert_of_mem hj', hc'⟩
    · rcases mem_insert.1 hj' with rfl | hj'
      · obtain ⟨c, hc⟩ := Function.ne_iff.1 he₀
        have hc' : c ∈ H j' := by_contra fun h => hc (he c h)
        exact ⟨c, hc', by simpa [hz d hm c hc'] using hc⟩
      · obtain ⟨c, hc, h⟩ := h₂ j' hj'
        exact ⟨c, hc, by simpa [he c (hd j' hj' c hc)] using h⟩
  -- Splitting and adding undo each other.
  · intro d _
    ext c
    by_cases hc : c ∈ H j <;> simp [hc]
  · rintro ⟨e, d⟩ hp
    simp only [mem_product, mem_erase, mem_inside] at hp
    obtain ⟨⟨-, he⟩, hm⟩ := hp
    refine Prod.ext (funext fun c => ?_) (funext fun c => ?_) <;> by_cases hc : c ∈ H j
    · simp [hc, hz d hm c hc]
    · simp [hc, he c hc]
    · simp [hc, hz d hm c hc]
    · simp [hc, he c hc]
  · intro d _
    congr 1
    ext c
    by_cases hc : c ∈ H j <;> simp [hc]

/-- A form of Lemma 18.21. Up to functions that are each blind to one window, a function is the signed sum of its
translates by the exact translation vectors. -/
theorem exists_eq_sum_moves {M : Type} [AddCommGroup M] {H : J → Finset X}
    (hH : ∀ j j', j ≠ j' → Disjoint (H j) (H j')) (A : Finset J) (T : (X → F2) → M) :
    ∃ U : J → (X → F2) → M, (∀ j, Free (fun _ => H j) (U j)) ∧
      ∀ x, T x = ∑ j ∈ A, U j x + (-1 : ℤ) ^ #A • ∑ d ∈ moves H A, T (x + d) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ _ _ => rfl, fun x => by simp [moves_empty]⟩
  | insert j A hj ih =>
    obtain ⟨U, hU, hT⟩ := ih
    -- The sum over the nonzero translations inside H j is the sum over all of them, which is blind to H j, minus the
    -- untranslated term.
    let D (x : X → F2) : M := ∑ d ∈ moves H A, T (x + d)
    refine ⟨Function.update U j fun x => (-1 : ℤ) ^ #A • ∑ e ∈ inside (H j), D (x + e), fun j' => ?_, fun x => ?_⟩
    · rcases eq_or_ne j' j with rfl | h
      · rw [Function.update_self]
        exact (free_sum_inside _ D).comp _
      · rw [Function.update_of_ne h]
        exact hU j'
    · have h0 : (0 : X → F2) ∈ inside (H j) := mem_inside.2 fun _ _ => rfl
      have hA : ∀ V, ∑ j' ∈ A, Function.update U j V j' x = ∑ j' ∈ A, U j' x := fun V =>
        sum_congr rfl fun j' hj' => by rw [Function.update_of_ne fun e : j' = j => hj (e ▸ hj')]
      rw [sum_insert hj, Function.update_self, hA, card_insert_of_notMem hj, sum_moves_insert hH hj,
        ← add_sum_erase _ _ h0, hT x, pow_succ, mul_neg_one, neg_smul, smul_add]
      simp only [D, add_zero, add_assoc]
      abel

end Pke.BiasedNoise.Node
