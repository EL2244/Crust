import Mathlib

/-!
# The Beneš network

Every permutation of the strings of `k` bits is a product of `2 k - 1` permutations, each of which changes only one bit. The bits
are taken in a fixed order, up and down again. Each factor is a layer of `2 ^ (k - 1)` switches.
-/

namespace Complexity.Benes

open Function

/-- The union of two perfect matchings is bipartite. -/
theorem exists_coloring {X : Type} [Finite X] {u v : X → X} (uu : ∀ x, u (u x) = x) (vv : ∀ x, v (v x) = x)
    (hu : ∀ x, u x ≠ x) (hv : ∀ x, v x ≠ x) : ∃ c : X → Bool, ∀ x, c (u x) ≠ c x ∧ c (v x) ≠ c x := by
  classical
  let g (x : X) := v (u x)
  have inj : Injective g := (LeftInverse.injective vv).comp (LeftInverse.injective uu)
  -- a point and its partner lie on different orbits of `g`
  have apart (j : ℕ) : (∀ x, g^[j] x ≠ u x) ∧ ∀ x, g^[j + 1] x ≠ u x := by
    induction j with
    | zero => exact ⟨fun x => (hu x).symm, fun x => hv (u x)⟩
    | succ j ih =>
      refine ⟨ih.2, fun x h => ih.1 (g x) (inj ?_)⟩
      rw [iterate_succ_apply', iterate_succ_apply] at h
      exact h.trans (by simp only [g, uu, vv])
  let orbit (x : X) : Set X := Set.range fun j => g^[j] x
  have next (x) : orbit (g x) = orbit x := by
    obtain ⟨d, back⟩ : ∃ d, g^[d] (g x) = x := by
      obtain ⟨_ | d, pos, h⟩ := inj.mem_periodicPts x
      exacts [absurd pos (lt_irrefl 0), ⟨d, h⟩]
    exact Set.ext fun y => ⟨fun ⟨j, h⟩ => ⟨j + 1, h⟩, fun ⟨j, h⟩ => ⟨j + d, by simpa only [iterate_add_apply, back] using h⟩⟩
  let name (x : X) := Finite.equivFin (Set X) (orbit x)
  have differ (x) : name x ≠ name (u x) := fun h => by
    obtain ⟨j, hj⟩ : u x ∈ orbit x := (Finite.equivFin _).injective h ▸ ⟨0, rfl⟩
    exact (apart j).1 x hj
  have same (x) : name (v x) = name (u x) := congrArg (Finite.equivFin (Set X)) (by simpa only [g, uu] using next (u x))
  have key (x) : decide (name (u x) < name x) ≠ decide (name x < name (u x)) := by
    rcases lt_or_gt_of_ne (differ x) with h | h <;> simp [h, h.le]
  refine ⟨fun x => decide (name x < name (u x)), fun x => ⟨?_, ?_⟩⟩
  · simpa only [uu] using key x
  · dsimp only
    rw [← same (v x), vv, same]
    exact key x

variable {ι : Type} [Finite ι]

/-- The permutation changes no bit other than `i`. -/
def Switches (i : ι) (σ : Equiv.Perm (ι → Bool)) : Prop := ∀ x, ∀ j ≠ i, σ x j = x j

/-- After a layer of switches on each side, a permutation leaves the bit `i` alone. -/
theorem exists_layers (σ : Equiv.Perm (ι → Bool)) (i : ι) :
    ∃ a b : Equiv.Perm (ι → Bool), Switches i a ∧ Switches i b ∧ ∀ x, b (σ x) i = a x i := by
  classical
  let u (x : ι → Bool) := update x i (!x i)
  have uu (x) : u (u x) = x := by simp [u]
  have hu (x) : u x ≠ x := fun h => by simpa [u] using congrFun h i
  have layer (c : (ι → Bool) → Bool) (hc : ∀ x, c (u x) ≠ c x) : ∃ a : Equiv.Perm (ι → Bool), Switches i a ∧ ∀ x, a x i = c x := by
    have inj : Injective fun x => update x i (c x) := fun x y h => by
      have rest (j) (hj : j ≠ i) : x j = y j := by simpa [hj] using congrFun h j
      have color : c x = c y := by simpa using congrFun h i
      by_cases bit : x i = y i
      · exact funext fun j => (eq_or_ne j i).elim (· ▸ bit) (rest j)
      · refine absurd ((congrArg c (funext fun j => ?_)).trans color.symm) (hc x)
        rcases eq_or_ne j i with rfl | hj
        · simpa [u] using Bool.not_eq.2 bit
        · simpa [u, hj] using rest j hj
    refine ⟨.ofBijective _ (Finite.injective_iff_bijective.1 inj), fun x j hj => update_of_ne hj _ _, fun x => ?_⟩
    change update x i (c x) i = c x
    simp
  obtain ⟨c, hc⟩ := exists_coloring (u := u) (v := fun x => σ.symm (u (σ x))) uu (by simp [uu]) hu
    fun x h => hu _ (σ.symm_apply_eq.1 h)
  obtain ⟨a, ha, ea⟩ := layer c fun x => (hc x).1
  obtain ⟨b, hb, eb⟩ := layer (fun y => c (σ.symm y)) fun y => by simpa using (hc (σ.symm y)).2
  exact ⟨a, b, ha, hb, fun x => by rw [ea, eb, σ.symm_apply_apply]⟩

/-- **Beneš's theorem.** A permutation that changes only the bit `i` and the bits in `l` is a product of layers of switches, for
the bits `l`, then `i`, then `l` backwards. -/
theorem exists_factors (l : List ι) (i : ι) (σ : Equiv.Perm (ι → Bool)) (h : ∀ x, ∀ j ≠ i, j ∉ l → σ x j = x j) :
    ∃ layers : List (Equiv.Perm (ι → Bool)), List.Forall₂ Switches (l ++ i :: l.reverse) layers ∧ layers.prod = σ := by
  induction l generalizing σ with
  | nil => exact ⟨[σ], .cons (fun x j hj => h x j hj List.not_mem_nil) .nil, by simp⟩
  | cons k l ih =>
    obtain ⟨a, b, ha, hb, keep⟩ := exists_layers σ k
    obtain ⟨middle, switches, prod⟩ := ih (b * σ * a⁻¹) <| a.surjective.forall.2 fun x j hj hl => by
      rw [show (b * σ * a⁻¹) (a x) = b (σ x) by simp]
      rcases eq_or_ne j k with rfl | ne
      · exact keep x
      · rw [hb _ j ne, ha _ j ne, h x j hj (by simp [ne, hl])]
    have rest := List.rel_append switches (.cons ha .nil)
    refine ⟨b⁻¹ :: (middle ++ [a]), .cons (fun x j hj => by simpa using (hb (b⁻¹ x) j hj).symm) (by simpa using rest), ?_⟩
    simp [prod]

end Complexity.Benes
