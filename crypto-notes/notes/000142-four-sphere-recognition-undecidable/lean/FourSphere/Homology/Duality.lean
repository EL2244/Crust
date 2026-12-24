import FourSphere.Homology.Skeleta

/-!
# Poincaré duality in dimensions 3 and 4

A 3-cycle is a boundary around each triangle, because the link of the triangle is connected. In an oriented manifold two
such local solutions differ by a constant, and if the fundamental group is perfect they can be glued. Modulo 2 every
manifold is oriented, and the case of coefficients modulo 2 gives an orientation over the integers.
-/
namespace FourSphere.Homology

open Finset

variable {A N : Type} [CommRing A] [AddCommGroup N] {K : SimplicialComplex} {t τ σ : Finset ℕ} {o z : Finset ℕ → A}

/-- An orientation is a 4-cycle with signs as its coefficients. -/
structure IsOrientation (K : SimplicialComplex) (o : Finset ℕ → A) : Prop where
  cycle : boundary K 4 o = 0
  sign : ∀ σ, o σ * o σ = 1

theorem incidence_mul_self (sub : τ ⊆ σ) (card : τ.card + 1 = σ.card) : incidence σ τ * incidence σ τ = 1 := by
  rcases incidence_eq_or sub card with h | h <;> simp [h]

/-- A cocycle that lives around `t` has the same value, up to sign, at the two ends of an edge of the link. -/
theorem cocycle_around {f : Finset ℕ → N} (around : ∀ τ, ¬t ⊆ τ → f τ = 0) {u v : ℕ} (hu : u ∉ t) (hv : v ∉ t)
    (ne : u ≠ v) (cocycle : coboundary f (insert u (insert v t)) = 0) :
    incidence (insert u t) t • f (insert u t) = incidence (insert v t) t • f (insert v t) := by
  have new : u ∉ insert v t := by simp [hu, ne]
  have two_terms {N : Type} [AddCommGroup N] {f : Finset ℕ → N} (around : ∀ τ, ¬t ⊆ τ → f τ = 0) :
      coboundary f (insert u (insert v t)) =
        sign (insert u (insert v t)) u • f (insert v t) + sign (insert u (insert v t)) v • f (insert u t) := by
    rw [coboundary, sum_insert new, sum_insert hv, erase_insert new, erase_insert_of_ne ne, erase_insert hv,
      sum_eq_zero fun w hw => by rw [around _ fun sub => notMem_erase w _ (sub hw), smul_zero], add_zero]
  have signs := (two_terms (f := (incidence · t)) fun _ => incidence_eq_zero).symm.trans (coboundary_coboundary ..)
  rw [two_terms around, add_eq_zero_iff_eq_neg] at cocycle
  obtain a | a : sign (insert u (insert v t)) u = 1 ∨ sign (insert u (insert v t)) u = -1 := neg_one_pow_eq_or .. <;>
    obtain b | b : sign (insert u (insert v t)) v = 1 ∨ sign (insert u (insert v t)) v = -1 := neg_one_pow_eq_or .. <;>
    rcases incidence_eq_or (subset_insert u t) (card_insert_of_notMem hu).symm with c | c <;>
    rcases incidence_eq_or (subset_insert v t) (card_insert_of_notMem hv).symm with d | d <;>
    simp [a, b, c, d, neg_eq_iff_eq_neg] at signs cocycle ⊢ <;> simp [cocycle]

variable (manifold : IsPLManifold 4 K.space)
include manifold

/-- Around a triangle, every 3-cycle is a boundary. -/
theorem exists_local_solution (cycle : boundary K 3 z = 0) (t : Finset ℕ) (card : t.card = 3) :
    ∃ c, ∀ τ ∈ level K 4, t ⊆ τ → boundary K 4 c τ = z τ := by
  refine exists_boundary_of_cocycles {τ | t ⊆ τ} (fun N _ f around cocycle => ?_) cycle
  have constant := @eq_around_triangle _ _ manifold t card (fun τ => incidence τ t • f τ)
      fun σ hσ τ le τ' le' sub sub' _ _ => by
    obtain ⟨u, hu, rfl⟩ := exists_eq_insert_iff.2 ⟨sub, by omega⟩
    obtain ⟨v, hv, rfl⟩ := exists_eq_insert_iff.2 ⟨sub', by omega⟩
    rcases eq_or_ne u v with rfl | ne
    · rfl
    exact cocycle_around around hu hv ne
      (cocycle _ (mem_level.2 ⟨K.down_closed σ hσ _ (insert_subset (le (by simp)) le'),
      by rw [card_insert_of_notMem (by simp [hu, ne])]; omega⟩))
  obtain ⟨n, hn⟩ : ∃ n, ∀ τ ∈ level K 4, t ⊆ τ → n = incidence τ t • f τ := by
    by_cases ex : ∃ τ ∈ level K 4, t ⊆ τ
    · exact ex.elim fun _ h => ⟨_, fun _ hτ => constant h.1 hτ h.2⟩
    · exact ⟨0, fun τ hτ sub => (ex ⟨τ, hτ, sub⟩).elim⟩
  refine ⟨fun ρ => (if ρ = t then 1 else 0 : ℤ) • n, fun τ hτ => ?_⟩
  rw [show coboundary _ τ = incidence τ t • n by simp only [incidence, coboundary, sum_smul, smul_assoc]]
  by_cases sub : t ⊆ τ
  · rw [hn τ hτ sub, smul_smul, incidence_mul_self sub (by rw [card, (mem_level.1 hτ).2]), one_smul]
  · rw [around τ sub, incidence_eq_zero sub, zero_smul]

/-- The boundary of a 4-chain has two terms at each tetrahedron. -/
theorem exists_two_terms (hτ : τ ∈ level K 4) : ∃ (σ₁ σ₂ : Finset ℕ) (a b : ℤ), (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
    (∀ σ, σ ∈ level K 5 ∧ τ ⊆ σ ↔ σ = σ₁ ∨ σ = σ₂) ∧ ∀ c : Finset ℕ → A, boundary K 4 c τ = a * c σ₁ + b * c σ₂ := by
  obtain ⟨face, card⟩ := mem_level.1 hτ
  obtain ⟨σ₁, σ₂, ne, sides⟩ := exists_two_sides manifold face card
  replace sides (σ) : σ ∈ level K 5 ∧ τ ⊆ σ ↔ σ = σ₁ ∨ σ = σ₂ := by
    rw [← sides, mem_level, and_assoc]
    exact and_congr_right fun hσ => ⟨fun h => lt_of_le_of_ne h.2 (by rintro rfl; omega),
      fun h => ⟨by have := card_lt_card h; have := card_le_five manifold hσ; omega, h.le⟩⟩
  have unit {σ} (h : σ ∈ level K 5 ∧ τ ⊆ σ) := incidence_eq_or h.2 (by rw [card, (mem_level.1 h.1).2])
  have first := (sides _).2 (.inl rfl)
  have second := (sides _).2 (.inr rfl)
  refine ⟨σ₁, σ₂, _, _, unit first, unit second, sides, fun c => ?_⟩
  rw [boundary_apply, ← sum_subset (s₁ := {σ₁, σ₂}) (by simp [insert_subset_iff, first.1, second.1]), sum_pair ne]
  exact fun σ hσ other => by simp [incidence_eq_zero fun sub => other (by simpa using (sides σ).1 ⟨hσ, sub⟩)]

/-- A 4-chain has no boundary at a tetrahedron exactly if it is a constant multiple of the orientation there. -/
theorem IsOrientation.boundary_eq_zero_iff (ho : IsOrientation K o) (hτ : τ ∈ level K 4) (c : Finset ℕ → A) :
    boundary K 4 c τ = 0 ↔ ∀ σ, σ ∈ level K 5 ∧ τ ⊆ σ → ∀ σ', σ' ∈ level K 5 ∧ τ ⊆ σ' → c σ * o σ = c σ' * o σ' := by
  obtain ⟨σ₁, σ₂, a, b, ha, hb, sides, terms⟩ := exists_two_terms (A := A) manifold hτ
  have cycle : a * o σ₁ + b * o σ₂ = 0 := (terms o).symm.trans (congrFun ho.cycle τ)
  have ha : (a : A) * a = 1 := by rcases ha with rfl | rfl <;> simp
  have hb : (b : A) * b = 1 := by rcases hb with rfl | rfl <;> simp
  have h₁ := ho.sign σ₁
  have h₂ := ho.sign σ₂
  simp only [terms, sides, forall_eq_or_imp, forall_eq]
  clear sides terms
  generalize (a : A) = a, (b : A) = b at *
  grind

variable (potentials : HasPotentials K.space)
include potentials

/-- Functions on the 4-simplices around each triangle can be glued, if they have the same jumps across tetrahedra. -/
theorem glue_around_triangles (a : Finset ℕ → Finset ℕ → N)
    (agree : ∀ τ ∈ level K 4, ∀ t ⊆ τ, ∀ t' ⊆ τ, t.card = 3 → t'.card = 3 →
      ∀ σ, σ ∈ level K 5 ∧ τ ⊆ σ → ∀ σ', σ' ∈ level K 5 ∧ τ ⊆ σ' → a t σ - a t σ' = a t' σ - a t' σ') :
    ∃ g : Finset ℕ → N, ∀ t, t.card = 3 → ∀ σ ∈ level K 5, ∀ σ' ∈ level K 5,
      t ⊆ σ → t ⊆ σ' → g σ - g σ' = a t σ - a t σ' := by
  have (ρ) (hρ : ρ ∈ K.faces) (large : 4 ≤ ρ.card) : ∃ σ, σ ∈ level K 5 ∧ ρ ⊆ σ := by
    rcases (card_le_five manifold hρ).eq_or_lt with h | h
    · exact ⟨ρ, mem_level.2 ⟨hρ, h⟩, subset_rfl⟩
    · obtain ⟨σ, _, -, -, -, -, sides, -⟩ := exists_two_terms (A := ℤ) manifold (mem_level.2 ⟨hρ, by omega⟩)
      exact ⟨σ, (sides σ).2 (.inl rfl)⟩
  choose! top above using this
  have top_eq {σ} (hσ : σ ∈ K.faces) (five : 5 ≤ σ.card) : top σ = σ :=
    have h := above σ hσ (by omega)
    (eq_of_subset_of_card_le h.2 ((mem_level.1 h.1).2.trans_le five)).symm
  obtain ⟨g, hg⟩ := (potentials.offEdges manifold).glue (U := fun t : {t : Finset ℕ // t.card = 3} => openStar t)
    (fun _ => isOpen_openStar)
    (fun x hx => let ⟨t, sub, card⟩ := exists_subset_card_eq (n := 3) hx.2; ⟨⟨t, card⟩, (mem_openStar hx.1).2 sub⟩)
    (fun t x => a t (top (support x))) fun ⟨t, card⟩ ⟨t', card'⟩ x hx sub sub' => by
      refine ⟨openStar (support x), isOpen_openStar, (mem_openStar hx.1).2 subset_rfl, fun y hy near => ?_⟩
      rw [mem_openStar hx.1] at sub sub'
      rw [mem_openStar hy.1] at near
      have faceX := support_mem_faces hx.1
      have faceY := support_mem_faces hy.1
      rcases lt_trichotomy (support x).card 4 with h | h | h
      · obtain rfl : t = t' := (eq_of_subset_of_card_le sub (by dsimp only; omega)).trans
          (eq_of_subset_of_card_le sub' (by dsimp only; omega)).symm
        rfl
      · exact agree _ (mem_level.2 ⟨faceX, h⟩) t sub t' sub' card card' _
          ((above _ faceY (h ▸ card_le_card near)).imp_right near.trans) _ (above _ faceX h.ge)
      · rw [eq_of_subset_of_card_le near ((card_le_five manifold faceY).trans h), sub_self, sub_self]
  refine ⟨g ∘ barycentre, fun t card σ hσ σ' hσ' sub sub' => ?_⟩
  -- Go from the centre of the triangle to the centre of each 4-simplex.
  have ne : t.Nonempty := card_pos.1 (by omega)
  have spoke {σ} (hσ : σ ∈ level K 5) (sub : t ⊆ σ) :
      g (barycentre σ) - g (barycentre t) = a t σ - a t (top (support (barycentre t))) := by
    rw [mem_level] at hσ
    rw [hg ⟨t, card⟩ ((joinedIn_barycentre ne sub).mono fun _ h =>
        ⟨h.1, ⟨σ, hσ.1, h.2⟩, card.ge.trans (card_le_card ((mem_openStar ⟨σ, hσ.1, h.2⟩).1 h.1))⟩),
      support_barycentre (ne.mono sub), top_eq hσ.1 hσ.2.ge]
  rw [← sub_sub_sub_cancel_right _ _ (g (barycentre t)), Function.comp_apply, Function.comp_apply, spoke hσ sub,
    spoke hσ' sub', sub_sub_sub_cancel_right]

/-- An oriented 4-manifold with a perfect fundamental group has no homology in dimension 3. -/
theorem IsOrientation.acyclic_three (ho : IsOrientation K o) : Acyclic K A 3 := by
  intro z cycle
  choose! c solves using exists_local_solution manifold cycle
  obtain ⟨g, hg⟩ := glue_around_triangles manifold potentials (fun t σ => c t σ * o σ)
    fun τ hτ t sub t' sub' card card' σ hσ σ' hσ' => by
      have := (ho.boundary_eq_zero_iff manifold hτ (c t - c t')).1
        (by rw [map_sub, Pi.sub_apply, solves t card τ hτ sub, solves t' card' τ hτ sub', sub_self]) σ hσ σ' hσ'
      simp only [Pi.sub_apply] at this
      linear_combination this
  refine ⟨g * o, fun τ hτ => ?_⟩
  obtain ⟨t, sub, card⟩ := exists_subset_card_eq (n := 3) (s := τ) (by simp [(mem_level.1 hτ).2])
  rw [← solves t card τ hτ sub, ← sub_eq_zero, ← Pi.sub_apply, ← map_sub, ho.boundary_eq_zero_iff manifold hτ]
  intro σ hσ σ' hσ'
  simp only [Pi.sub_apply, Pi.mul_apply]
  linear_combination hg t card σ hσ.1 σ' hσ'.1 (sub.trans hσ.2) (sub.trans hσ'.2) + g σ * ho.sign σ - g σ' * ho.sign σ'

/-- A 4-manifold with a perfect fundamental group is orientable. The sum of all 4-simplices has a boundary `2w`, and `w`
bounds modulo 2. Reversing the simplices that it bounds leaves a boundary that is divisible by 4, and so zero. -/
theorem exists_orientation : ∃ o : Finset ℕ → ℤ, IsOrientation K o := by
  have even (τ) : 2 ∣ boundary K 4 (fun _ => (1 : ℤ)) τ := by
    by_cases hτ : τ ∈ level K 4
    · obtain ⟨_, _, a, b, _, _, -, terms⟩ := exists_two_terms (A := ℤ) manifold hτ
      simp only [terms, Int.cast_id]
      omega
    · simp [boundary_eq_zero _ hτ]
  choose w twice using even
  have cycle : boundary K 3 w = 0 := by
    have := boundary_boundary (K := K) (k := 3) fun _ => (1 : ℤ)
    rw [show boundary K 4 (fun _ => (1 : ℤ)) = (2 : ℤ) • w from funext twice, map_smul] at this
    exact funext fun t => by simpa using congrFun this t
  have modTwo : IsOrientation K fun _ => ((1 : ℤ) : ZMod 2) :=
    ⟨funext fun τ => (boundary_cast _).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 ⟨_, twice τ⟩), by simp⟩
  obtain ⟨c, bounds⟩ := modTwo.acyclic_three manifold potentials (fun τ => w τ)
    (funext fun t => by simp [boundary_cast, cycle])
  have bit (σ) : ∃ n : ℤ, (n = 0 ∨ n = 1) ∧ (n : ZMod 2) = c σ :=
    ⟨(c σ).val, by have := (c σ).val_lt; omega, by simp⟩
  choose n bit lifts using bit
  refine ⟨fun σ => 1 - 2 * n σ, funext fun τ => ?_, fun σ => by rcases bit σ with h | h <;> simp [h]⟩
  by_cases hτ : τ ∈ level K 4
  · obtain ⟨σ₁, σ₂, a, b, ha, hb, -, terms⟩ := exists_two_terms (A := ℤ) manifold hτ
    have same := bounds τ hτ
    have twice := twice τ
    have := bit σ₁
    have := bit σ₂
    rw [← funext lifts, boundary_cast, ZMod.intCast_eq_intCast_iff_dvd_sub] at same
    simp only [terms, Int.cast_id, Pi.zero_apply] at same twice ⊢
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
  · exact boundary_eq_zero _ hτ

end FourSphere.Homology
