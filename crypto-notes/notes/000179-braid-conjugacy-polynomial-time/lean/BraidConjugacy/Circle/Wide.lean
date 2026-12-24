import BraidConjugacy.Circle.Returns

/-!
# Many loops force a wide crossing

Let many simple loops divide the circle into wedges. Then some closest return is the same for every choice of `r` in one
wedge and `s` in another. This is the counterpart of the paper's Lemma 11.2, and it has the same cause: a surface
holds only a few disjoint loops. If there were no such return, we could comb a family of disjoint loops
along the middle of each group of wedges in turn. Each time it would gain a member that starts there, and its old
members would hardly move.
-/

noncomputable section

namespace BraidConjugacy

/-- The simple loops of a surface of finite type, or of a part of it. -/
structure Surface (G : Type*) [Group G] [LinearOrder G] where
  loops : Set G
  simple {x : G} : x ∈ loops → Simple x
  inv_mem {x : G} : x ∈ loops → x⁻¹ ∈ loops
  returns_subset {r s : G} : r ∈ loops → s ∈ loops → returns r s ⊆ loops
  /-- A bound on the number of disjoint loops. -/
  bound : ℕ
  card_le (A : Finset G) : (∀ a ∈ A, a ∈ loops) → (∀ a ∈ A, ∀ b ∈ A, Apart a b) → A.card ≤ bound
  /-- The length of a loop. -/
  length : G → ℕ
  finite (N : ℕ) : {x | x ∈ loops ∧ length x ≤ N}.Finite
  /-- If a lift of `s` meets `x`, then its two ends can be reached by following `x` and then `s`. -/
  length_le {x u s : G} : x ∈ Set.uIcc u (u * s) →
    length u ≤ length x + length s ∧ length u + length (u * s) ≤ 2 * length x + length s⁻¹

/-- The number of wedges that suffices on a surface with at most `D` disjoint loops. -/
def wedgesFor (D : ℕ) : ℕ := (D + 1) * (2 * D + 3)

variable {G : Type*} [Group G] [LinearOrder G] [SurfaceGroup G] (S : Surface G)

/-- The loops `σ j` with `j < k` are disjoint. -/
structure Surface.Family (k : ℕ) (σ : ℕ → G) : Prop where
  mem : ∀ j < k, σ j ∈ S.loops
  apart : ∀ i < k, ∀ j < k, Apart (σ i) (σ j)

variable {S}

/-- A loop that misses a family can replace one of its members, or be added to it. -/
theorem Surface.Family.update {k l j : ℕ} {σ : ℕ → G} {x : G} (h : S.Family k σ) (hx : x ∈ S.loops)
    (apart : ∀ i < k, Apart x (σ i)) (hl : ∀ i < l, i ≠ j → i < k) : S.Family l fun i => if i = j then x else σ i := by
  refine ⟨fun i hi => ?_, fun i hi i' hi' => ?_⟩
  · split_ifs with e
    exacts [hx, h.mem i (hl i hi e)]
  · split_ifs with e e' e'
    exacts [S.simple hx, apart _ (hl _ hi' e'), (apart _ (hl _ hi e)).symm, h.apart _ (hl _ hi e) _ (hl _ hi' e')]

/-- **Combing.** Replace a member of the family by the loop of the first crossing with `r`, again and again, until that
loop starts near `r`. -/
theorem Surface.Family.comb {k : ℕ} {σ : ℕ → G} {r lo hi : G} (h : S.Family k σ) (hr : r ∈ S.loops) (hlo : lo ≤ r)
    (hhi : r ≤ hi) : ∃ τ, S.Family (k + 1) τ ∧ (lo ≤ τ k ∧ τ k ≤ hi) ∧
      ∀ j < k, τ j = σ j ∨ (τ j)⁻¹ ∈ crossings r (σ j) ∧ ((τ j)⁻¹ < lo ∨ hi < (τ j)⁻¹) := by
  induction hN : ∑ j ∈ Finset.range k, (crossings r (σ j)).ncard using Nat.strongRecOn generalizing σ with
  | _ N ih =>
  have stop {x : G} (hx : x ∈ S.loops) (apart : ∀ i < k, Apart x (σ i)) (near : lo ≤ x ∧ x ≤ hi) :
      ∃ τ, S.Family (k + 1) τ ∧ (lo ≤ τ k ∧ τ k ≤ hi) ∧
        ∀ j < k, τ j = σ j ∨ (τ j)⁻¹ ∈ crossings r (σ j) ∧ ((τ j)⁻¹ < lo ∨ hi < (τ j)⁻¹) :=
    ⟨_, h.update (j := k) hx apart (by omega), by simpa using near, fun j hj => .inl (ite_eq_right hj.ne)⟩
  by_cases none : ∀ i < k, Apart r (σ i)
  · exact stop hr none ⟨hlo, hhi⟩
  obtain ⟨i, hi', v, hv⟩ : ∃ i < k, ∃ v, v ∈ crossings r (σ i) := by simpa [Apart] using none
  obtain ⟨_, ⟨j, hj, rfl⟩, u, hu, first⟩ := exists_first (A := σ '' {j | j < k}) ((Set.finite_lt_nat k).image σ)
    (by rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩; exact h.apart i hi j hj) ⟨i, hi', rfl⟩ hv
  have apart (i : ℕ) (hi : i < k) : Apart u (σ i) := apart_of_first (h.apart j hj i hi) hu (first _ ⟨i, hi, rfl⟩)
  have mem := S.returns_subset hr (h.mem j hj) ⟨hu, simple_of_apart (S.simple hr) hu (apart j hj)⟩
  by_cases near : lo ≤ u ∧ u ≤ hi
  · exact stop mem apart near
  have fewer := ncard_crossings_inv_lt (S.simple hr) hu
  obtain ⟨τ, family, last, moved⟩ := ih _ (hN ▸ Finset.sum_lt_sum
      (fun i _ => by split_ifs with e; exacts [e ▸ fewer.le, le_rfl]) ⟨j, Finset.mem_range.2 hj, by simpa using fewer⟩)
    (h.update (l := k) (j := j) (S.inv_mem mem) (fun i hi => (apart i hi).inv_left) (by omega)) rfl
  refine ⟨τ, family, last, fun i hi => ?_⟩
  have := moved i hi
  split_ifs at this with e
  · subst e
    rcases this with e | ⟨cross, far⟩
    · rw [e, inv_inv]
      exact .inr ⟨hu, by simpa only [not_and_or, not_le] using near⟩
    · exact .inr ⟨crossings_inv_subset (S.simple hr) hu cross, far⟩
  · exact this

/-- `u` is a crossing of every `r` between `r₀` and `r₁` with every `s` between `s₀` and `s₁`. -/
def Wide (r₀ r₁ s₀ s₁ u : G) : Prop := ∀ r s, r₀ ≤ r → r ≤ r₁ → s₀ ≤ s → s ≤ s₁ → u ∈ crossings r s

variable (S)

/-- **Some return is wide.** -/
theorem Surface.exists_wide (a : ℕ → G) (mem : ∀ i ≤ wedgesFor S.bound, a i ∈ S.loops)
    (lt : ∀ i < wedgesFor S.bound, a i < a (i + 1)) :
    ∃ i < wedgesFor S.bound, ∃ j < wedgesFor S.bound, ∃ u ∈ S.loops, Wide (a i) (a (i + 1)) (a j) (a (j + 1)) u := by
  by_contra narrow
  have mono {i j : ℕ} (h : i < j) (hj : j ≤ wedgesFor S.bound) : a i < a j :=
    strictMonoOn_Iic_of_lt_succ lt (h.le.trans hj) hj h
  -- `c j` is the middle of the group of wedges with number `j`.
  obtain ⟨c, room, spaced⟩ : ∃ c : ℕ → ℕ, (∀ j ≤ S.bound, S.bound < c j ∧ c j + S.bound + 1 < wedgesFor S.bound) ∧
      ∀ i j, i < j → c i + 2 * S.bound + 3 ≤ c j := by
    refine ⟨fun j => j * (2 * S.bound + 3) + S.bound + 1, fun j hj => ?_, fun i j h => ?_⟩ <;> dsimp only
    · have := Nat.mul_le_mul_right (2 * S.bound + 3) hj
      rw [wedgesFor, Nat.succ_mul S.bound]
      omega
    · have := Nat.mul_le_mul_right (2 * S.bound + 3) (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
  -- After `k` combings we have `k` disjoint loops, each within `k` wedges of its middle.
  have grow (k : ℕ) (hk : k ≤ S.bound + 1) :
      ∃ σ, S.Family k σ ∧ ∀ j < k, a (c j - k) ≤ σ j ∧ σ j ≤ a (c j + k) := by
    induction k with
    | zero => exact ⟨a, ⟨by simp, by simp⟩, by simp⟩
    | succ k ih =>
      obtain ⟨σ, family, near⟩ := ih (by omega)
      have ck := room k (by omega)
      have lo : a (c k - 1) < a (c k) := mono (by omega) (by omega)
      have hi : a (c k) < a (c k + 1) := mono (by omega) (by omega)
      have mono' {i j : ℕ} (h : i ≤ j) (hj : j ≤ wedgesFor S.bound) : a i ≤ a j :=
        h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun h => (mono h hj).le
      obtain ⟨τ, family', last, moved⟩ := family.comb (mem (c k) (by omega)) lo.le hi.le
      refine ⟨τ, family', fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
      swap
      · exact ⟨(mono' (by omega) (by omega)).trans last.1, last.2.trans (mono' (by omega) (by omega))⟩
      have cj := room j (by omega)
      have below : a (c j - (k + 1)) ≤ σ j := (mono' (by omega) (by omega)).trans (near j hj').1
      have above : σ j ≤ a (c j + (k + 1)) := (near j hj').2.trans (mono' (by omega) (by omega))
      rcases moved j hj' with e | ⟨cross, far⟩
      · exact e ▸ ⟨below, above⟩
      -- A member that moved across a whole wedge, up or down, would give a wide return.
      have loop := S.inv_mem (family'.mem j hj)
      rcases mem_crossings_iff_fromLeft.1 cross with l | l
      · refine ⟨below.trans (by simpa using l.lt_inv.le), not_lt.1 fun h => narrow ?_⟩
        refine ⟨c k - 1, by omega, c j + k, by omega, _, loop, fun r s r₀ r₁ s₀ s₁ => ?_⟩
        rw [show c k - 1 + 1 = c k by omega] at r₁
        exact (l.mono ((far.resolve_right (l.lt.trans hi).not_gt).trans_le r₀) r₁ ((near j hj').2.trans s₀)
          (by simpa using s₁.trans_lt h)).mem
      · rw [inv_inv] at l
        refine ⟨not_lt.1 fun h => narrow ?_, l.lt.le.trans above⟩
        refine ⟨c k, by omega, c j - (k + 1), by omega, _, loop, fun r s r₀ r₁ s₀ s₁ => ?_⟩
        rw [show c j - (k + 1) + 1 = c j - k by omega] at s₁
        exact inv_mem_crossings.2 (l.mono (h.trans_le s₀) (s₁.trans (near j hj').1) r₀
          (r₁.trans_lt (far.resolve_left (lo.trans l.lt_inv).not_gt))).mem
  -- In the end there are too many disjoint loops.
  obtain ⟨σ, family, near⟩ := grow _ le_rfl
  have distinct {i j : ℕ} (h : i < j) (hj : j < S.bound + 1) : σ i < σ j :=
    (near i (h.trans hj)).2.trans_lt <| (mono (by have := spaced i j h; omega)
      (by have := room j (by omega); omega)).trans_le (near j hj).1
  have := S.card_le ((Finset.range (S.bound + 1)).image σ)
    (by simpa only [Finset.forall_mem_image, Finset.mem_range] using fun j hj => family.mem j hj)
    (by simpa only [Finset.forall_mem_image, Finset.mem_range] using fun i hi j hj => family.apart i hi j hj)
  rw [Finset.card_image_of_injOn, Finset.card_range] at this
  · omega
  intro i hi j hj e
  rcases lt_trichotomy i j with h | h | h
  exacts [absurd e (distinct h (Finset.mem_range.1 hj)).ne, h, absurd e (distinct h (Finset.mem_range.1 hi)).ne']

end BraidConjugacy
