import MappingClasses.Returns.FirstCrossing
import MappingClasses.Arcs.Systems
import MappingClasses.Cover.Loops

/-!
# Some closest return is wide

Let many simple arcs divide one turn about a puncture into wedges. Then some closest return is *wide*: it is a return of
`r` to `s` for every `r` in one wedge and every `s` in another. The reason is that a surface holds only a few
disjoint arcs (compare Section 11 of note 000179 on braids).

Suppose that no return is wide. Divide the wedges into groups, and take an arc `r` in the middle of each group in turn.
We *comb* a family of disjoint arcs along `r`, by repeated surgery at the first crossing, until the family gains a
member that starts near `r`. An old member that moved by more than a wedge would give a wide return. So the members stay
apart, and in the end there are too many.
-/

noncomputable section

namespace MappingClasses.Leaf

open Equiv

variable {T : Triangulation} {p r r₀ r₁ s s₀ s₁ x : Cusp} {u : Perm Cusp} {k : ℕ} {σ : ℕ → Cusp}

/-- A chord that crosses two arcs crosses every arc between them. -/
theorem mem_meets_of_between (h₀ : u ∈ T.meets p r₀ s) (h₁ : u ∈ T.meets p r₁ s) (ne : r ≠ p) (lo : ¬ Ccw p r r₀)
    (hi : ¬ Ccw p r₁ r) : u ∈ T.meets p r s :=
  ⟨h₀.1, by by_picture [h₀.2, h₁.2, ne, lo, hi]⟩

theorem rises_of_mem_meets (h : u ∈ T.meets p r s) (lt : Ccw p (u p) r) : Rises p r s u := by by_picture [lt, h.2]

/-- The closest return `u` rises across every `r` from `r₀` to `r₁`, with every `s` from `s₀` to `s₁`. -/
structure Wide (T : Triangulation) (p r₀ r₁ s₀ s₁ : Cusp) (u : Perm Cusp) : Prop where
  mem : u ∈ T.deck
  isArc : T.IsArc (p, u p)
  /-- The lift of `s` begins below the first wedge. -/
  near : Ccw p (u p) r₀
  /-- It ends above that wedge. -/
  far : Ccw p r₁ (u s₀)
  /-- The reverse of the arc of `u` lies above the second wedge. -/
  back : Ccw p s₁ (u⁻¹ p)

theorem Wide.rises (h : Wide T p r₀ r₁ s₀ s₁ u) (hr : r ≠ p) (hs : s ≠ p) (r_lo : ¬ Ccw p r r₀) (r_hi : ¬ Ccw p r₁ r)
    (s_lo : ¬ Ccw p s s₀) (s_hi : ¬ Ccw p s₁ s) : Rises p r s u :=
  have lt : Ccw p (u p) r := by by_picture [h.near, r_lo, hr]
  Rises.mono ⟨by by_picture [lt, r_hi, h.far.ne₁₂], h.far⟩ h.mem lt r_hi s_lo (by by_picture [h.back, s_hi, hs])

/-! ## Combing -/

/-- The arcs from `p` to the cusps `σ j` with `j < k` are simple and disjoint. -/
structure Family (T : Triangulation) (p : Cusp) (k : ℕ) (σ : ℕ → Cusp) : Prop where
  ne : ∀ j < k, p ≠ σ j
  apart : ∀ i < k, ∀ j < k, T.Apart (p, σ i) (p, σ j)

/-- An arc that misses a family can replace one of its members, or be added to it. -/
theorem Family.update {l j : ℕ} (h : Family T p k σ) (hx : T.IsArc (p, x)) (apart : ∀ i < k, T.Apart (p, x) (p, σ i))
    (hl : ∀ i < l, i ≠ j → i < k) : Family T p l (Function.update σ j x) := by
  refine ⟨fun i hi => ?_, fun i hi i' hi' => ?_⟩ <;> simp only [Function.update_apply]
  · split_ifs with e
    exacts [hx.ne, h.ne i (hl i hi e)]
  · split_ifs with e e' e'
    exacts [hx.apart, apart _ (hl _ hi' e'), (apart _ (hl _ hi e)).symm, h.apart _ (hl _ hi e) _ (hl _ hi' e')]

/-- Replace a member of the family by the arc of the first crossing with `r`, again and again, until that arc starts
near `r`. -/
theorem Family.comb (h : Family T p k σ) (hr : T.IsArc (p, r)) {Near : Cusp → Prop} (near : Near r) :
    ∃ τ, Family T p (k + 1) τ ∧ Near (τ k) ∧
      ∀ j < k, τ j = σ j ∨ ∃ u ∈ T.returns p r (σ j), τ j = u⁻¹ p ∧ ¬ Near (u p) := by
  induction hN : ∑ j ∈ Finset.range k, (T.meets p r (σ j)).ncard using Nat.strongRecOn generalizing σ with
  | _ N ih =>
  have stop {x : Cusp} (hx : T.IsArc (p, x)) (apart : ∀ i < k, T.Apart (p, x) (p, σ i)) (near : Near x) :
      ∃ τ, Family T p (k + 1) τ ∧ Near (τ k) ∧
        ∀ j < k, τ j = σ j ∨ ∃ u ∈ T.returns p r (σ j), τ j = u⁻¹ p ∧ ¬ Near (u p) :=
    ⟨_, h.update (j := k) hx apart (by omega), by simpa using near, fun j hj => .inl (by simp [hj.ne])⟩
  by_cases none : ∀ i < k, T.Apart (p, r) (p, σ i)
  · exact stop hr none near
  obtain ⟨i, hi, v, hv⟩ : ∃ i < k, ∃ v, v ∈ T.meets p r (σ i) := by
    simpa [Triangulation.Apart, Triangulation.meets] using none
  obtain ⟨_, ⟨j, hj, rfl⟩, u, hu, first⟩ := exists_return_apart (A := σ '' Set.Iio k)
    (by rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩; exact h.apart i hi j hj) hr ⟨i, hi, rfl⟩ hv
  have apart (i : ℕ) (hi : i < k) : T.Apart (p, u p) (p, σ i) := first _ ⟨i, hi, rfl⟩
  by_cases far : Near (u p)
  · exact stop hu.2 apart far
  have fewer := ncard_meets_inv_lt hr hu.1
  obtain ⟨τ, family, last, moved⟩ := ih _ (hN ▸ Finset.sum_lt_sum
      (fun i _ => by rw [Function.update_apply]; split_ifs with e; exacts [e ▸ fewer.le, le_rfl])
      ⟨j, Finset.mem_range.2 hj, by simpa using fewer⟩)
    (h.update (l := k) (j := j) (hu.2.inv hu.1.1) (fun i hi => (apart i hi).inv_left hu.1.1) (by omega)) rfl
  refine ⟨τ, family, last, fun i hi => ?_⟩
  have := moved i hi
  rw [Function.update_apply] at this
  split_ifs at this with e
  · subst e
    obtain e | ⟨w, hw, rest⟩ := this
    exacts [.inr ⟨u, hu, e, far⟩, .inr ⟨w, ⟨meets_inv_subset hr hu.1 hw.1, hw.2⟩, rest⟩]
  · exact this

/-- One turn about a puncture holds at most `T.size` disjoint arcs. -/
theorem Family.not_within_turn (h : Family T p (T.size + 1) σ) :
    ¬ ∀ j ≤ T.size, ∀ i < j, Ccw p (σ i) (σ j) ∧ Ccw p (σ j) (T.loop p (σ i)) := fun within => by
  have system : T.IsArcSystem ((fun j => (p, σ j)) '' Set.Iio (T.size + 1)) :=
    ⟨by rintro _ ⟨j, hj, rfl⟩; exact h.ne j hj, by rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩; exact h.apart i hi j hj⟩
  obtain ⟨i, j, hij, hj, γ, hγ, fixed, e⟩ :=
    system.exists_sameArc (fun j => (p, σ j)) fun j hj => ⟨j, Nat.lt_succ_of_le hj, rfl⟩
  obtain ⟨n, rfl⟩ := Triangulation.exists_eq_zpow_loop hγ fixed
  dsimp only at e
  obtain ⟨more, less⟩ := within j hj i hij
  have : 0 < n := (Triangulation.ccw_zpow_loop_iff (T := T) more.ne₁₂.symm).1 (by rwa [e, zpow_zero])
  have : n < 1 := (Triangulation.ccw_zpow_loop_iff (T := T) more.ne₁₂.symm).1 (by rwa [e, zpow_one])
  omega

/-! ## The wide return -/

/-- The number of wedges that suffices on a surface with `D` oriented edges. -/
def wedges (D : ℕ) : ℕ := (D + 1) * (2 * D + 3)

/-- **Some return is wide** for two of the wedges between the simple arcs `a i`, if these increase within one turn. -/
theorem exists_wide (a : ℕ → Cusp) (simple : ∀ i ≤ wedges T.size, T.IsArc (p, a i))
    (lt : ∀ i < wedges T.size, Ccw p (a i) (a (i + 1))) (turn : Ccw p (a (wedges T.size)) (T.loop p (a 0))) :
    ∃ i < wedges T.size, ∃ j < wedges T.size, ∃ u, Wide T p (a i) (a (i + 1)) (a j) (a (j + 1)) u := by
  by_contra narrow
  have mono (i j : ℕ) (h : i < j := by omega) (hj : j ≤ wedges T.size := by omega) : Ccw p (a i) (a j) := by
    induction h with
    | refl => exact lt i hj
    | step _ ih => exact (ih (by omega)).trans (lt _ hj)
  have mono' (i j : ℕ) (h : i ≤ j := by omega) (hj : j ≤ wedges T.size := by omega) : a i = a j ∨ Ccw p (a i) (a j) :=
    (Nat.eq_or_lt_of_le h).imp (congrArg a) fun h => mono i j
  -- `c j` is the middle of the group of wedges with number `j`.
  obtain ⟨c, room, spaced⟩ : ∃ c : ℕ → ℕ, (∀ j ≤ T.size, T.size < c j ∧ c j + T.size + 1 < wedges T.size) ∧
      ∀ i j, i < j → c i + 2 * T.size + 3 ≤ c j :=
    ⟨fun j => j * (2 * T.size + 3) + T.size + 1, fun j hj => by unfold wedges; constructor <;> nlinarith,
      fun i j h => by nlinarith⟩
  -- After `k` combings we have `k` disjoint arcs, each within `k` wedges of its middle.
  have grow (k : ℕ) (hk : k ≤ T.size + 1) :
      ∃ σ, Family T p k σ ∧ ∀ j < k, ¬ Ccw p (σ j) (a (c j - k)) ∧ ¬ Ccw p (a (c j + k)) (σ j) := by
    induction k with
    | zero => exact ⟨a, ⟨by simp, by simp⟩, by simp⟩
    | succ k ih =>
      obtain ⟨σ, family, near⟩ := ih (by omega)
      have ck := room k (by omega)
      have lo := mono (c k - 1) (c k)
      have hi := mono (c k) (c k + 1)
      obtain ⟨τ, family', last, moved⟩ := family.comb (simple (c k) (by omega))
        (Near := fun x => ¬ Ccw p x (a (c k - 1)) ∧ ¬ Ccw p (a (c k + 1)) x) ⟨lo.asymm, hi.asymm⟩
      refine ⟨τ, family', fun j hj => ?_⟩
      obtain rfl | hj' := (Nat.lt_succ_iff_lt_or_eq.1 hj).symm
      · by_picture [lo, hi, mono' (c j - (j + 1)) (c j - 1), mono' (c j + 1) (c j + (j + 1)), last]
      have cj := room j (by omega)
      have below := mono (c j - (k + 1)) (c j - k)
      have above := mono (c j + k) (c j + (k + 1))
      obtain e | ⟨u, hu, e, far⟩ := moved j hj' <;> rw [e]
      · by_picture [below, above, near j hj']
      -- A member that moved across a whole wedge, up or down, would give a wide return.
      have du := hu.1.1
      obtain l | l := rises_or_rises hu.1
      · refine ⟨by by_picture [below, (near j hj').1, ((rises_iff du).1 l).2], fun h => narrow ?_⟩
        refine ⟨c k - 1, by omega, c j + k, by omega, u, du, hu.2, by by_picture [lo, hi, l.1, far], ?_, h⟩
        rw [show c k - 1 + 1 = c k by omega]
        exact (l.mono du l.1 not_ccw_self_right (near j hj').2 (above.trans h)).2
      · have back : Ccw p (a (c k)) (u p) := ((rises_iff (inv_mem du)).1 l).2
        refine ⟨fun h => narrow ?_, by by_picture [above, (near j hj').2, l.1]⟩
        refine ⟨c j - (k + 1), by omega, c k, by omega, u⁻¹, inv_mem du, hu.2.inv du, h, ?_, ?_⟩
        · rw [show c j - (k + 1) + 1 = c j - k by omega]
          by_picture [l.2, (near j hj').1, below.ne₁₃]
        · rw [inv_inv]
          by_picture [lo, hi, back, far]
  -- In the end there are too many disjoint arcs.
  obtain ⟨σ, family, near⟩ := grow _ le_rfl
  refine family.not_within_turn fun j hj i hij => ?_
  have ci := room i (by omega)
  have cj := room j hj
  have cij := spaced i j hij
  have ne := family.ne i (by omega)
  have ne' := family.ne j (by omega)
  have first : ¬ Ccw p (σ i) (a 0) := by by_picture [mono' 0 (c i - (T.size + 1)), (near i (by omega)).1]
  rw [← Triangulation.ccw_apply_iff (T.loop_mem p), T.loop_apply_self] at first
  constructor
  · by_picture [mono (c i + (T.size + 1)) (c j - (T.size + 1)), (near i (by omega)).2, (near j (by omega)).1, ne, ne']
  · by_picture [mono (c j + (T.size + 1)) (wedges T.size), turn, (near j (by omega)).2, ne', first,
      (T.ccw_loop ne.symm).ne₁₃]

end MappingClasses.Leaf
