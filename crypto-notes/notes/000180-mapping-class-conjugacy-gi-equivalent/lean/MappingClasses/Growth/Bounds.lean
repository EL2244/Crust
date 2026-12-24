import MappingClasses.Growth.Sprout
import MappingClasses.Cover.Norm

/-!
# A sprout stays close to the arcs from which it is made

A sprout is pieced together from at most two arcs of the system and one image of such an arc. So it is not much longer
than they are, and it crosses no curve that they do not cross.
-/

noncomputable section

namespace MappingClasses.Growth

open Equiv Triangulation

variable {T : Triangulation} {E : Set Chord} {β γ f : Perm Cusp} {p q u v x y z : Cusp} {c : Chord} {N : ℕ}

/-! ## Weights -/

/-- An edge that crosses a spoke crosses one of the two sides at its corner, or else it would cross its own
translate. -/
theorem IsMonogon.weight_spoke_le (h : IsMonogon T E γ x y z) (fixed : γ p = p) :
    weight y p ≤ weight y x + weight y z := by
  simp only [weight_eq_ncard]
  refine (Set.ncard_le_ncard ?_ ((finite_edgesCrossed y x).union (finite_edgesCrossed y z))).trans
    (Set.ncard_union_le ..)
  rintro ⟨u, v⟩ ⟨edge, (across : Ccw v u y ∧ Ccw u v p)⟩
  have same : Ccw p (γ v) y ↔ Ccw p v z := by rw [← ccw_apply_iff (x := p) (z := z) h.mem, fixed, h.last]
  have simple : ¬ Linked u v (γ u) (γ v) := (isArc_of_farey (T := T) edge).apart γ h.mem
  have : Ccw u v x ∨ Ccw u v z := by
    by_picture [h.order_of_fixed fixed, across, h.ccw_of_fixed fixed across.2.ne₁₃, h.ccw_of_fixed fixed across.2.ne₂₃,
      same, simple]
  exact this.imp (⟨edge, across.1, ·⟩) (⟨edge, across.1, ·⟩)

/-- A segment that escapes begins at the corner, or crosses one of the two sides there. -/
theorem IsMonogon.exists_linked (h : IsMonogon T E γ x y z) (free : ∀ p, γ p ≠ p) (far : q ∉ leftOf γ)
    (between : Ccw x p z) : p = y ∨ ∃ u, (y, u) ∈ E ∧ Linked y u q p := by
  have : p = y ∨ Linked y x q p ∨ Linked y z q p := by by_picture [(h.order_of_far free far).2, between]
  exact this.imp_right fun linked => linked.elim (⟨x, h.system.swap_mem h.corner.first, ·⟩) (⟨z, h.corner.second, ·⟩)

theorem Slides.exists_linked (h : Slides E y q v) (hE : T.IsLiftedSystem E) :
    v = q ∨ ∃ u, (v, u) ∈ E ∧ Linked y q v u :=
  h.imp And.right fun ⟨u, first⟩ => ⟨u, hE.swap_mem first.mem, .inr ⟨first.right, first.left⟩⟩

/-- A sprout has at most three times the weight of the arcs of the system and their first images. -/
theorem Sprout.weight_le (h : Sprout T f E x y c) (hE : T.IsLiftedSystem E) (size : T.size ≤ N)
    (short : ∀ n ≤ T.size, ∀ {u v}, (u, v) ∈ E → weight ((f ^ n) u) ((f ^ n) v) ≤ N) : weight c.1 c.2 ≤ 3 * N := by
  have old {u v} (mem : (u, v) ∈ E) : weight u v ≤ N := short 0 (Nat.zero_le _) mem
  cases h with
  | ear corner =>
    have := old corner.first
    have := old corner.second
    have turned := hE.apply_mem (T.loop_mem y) corner.second
    rw [loop_apply_self] at turned
    exact (T.weight_le_add corner.ccw (by
      by_picture [corner.ccw, T.ccw_loop corner.ccw.ne₂₃.symm, corner.empty turned])).trans (by omega)
  | spoke monogon fixed =>
    have := old (hE.swap_mem monogon.corner.first)
    have := old monogon.corner.second
    exact (monogon.weight_spoke_le fixed).trans (by omega)
  | @segment γ z n q v monogon free le _ first slides =>
    obtain ⟨far, p, ⟨_, rfl, same⟩, between⟩ := first.escapes
    have image : weight q p ≤ N := by
      obtain same | same := same
      exacts [same.swap.weight_eq.ge.trans (short n le (hE.swap_mem monogon.corner.first)),
        same.swap.weight_eq.ge.trans (short n le monogon.corner.first)]
    have half : weight y q ≤ 2 * N := by
      obtain rfl | ⟨u, mem, linked⟩ := monogon.exists_linked free far between
      · rw [weight_comm]; omega
      · have := linked.weight_add_le; have := old mem; omega
    show weight y v ≤ 3 * N
    obtain rfl | ⟨u, mem, linked⟩ := slides.exists_linked hE
    · omega
    · have := linked.weight_add_le; have := old mem; omega

/-! ## Curves -/

/-- Two chords that cross each other, but not an axis, lie on the same side of it. -/
theorem not_separates_of_linked (hβ : IsHyperbolic β) (linked : Linked x y u v) (h : ¬ Separates β x y)
    (h' : ¬ Separates β u v) : ¬ Separates β x u := by
  have := hβ.not_linked (a := x) (b := y) (x := u) (y := v)
  have := hβ.not_linked (a := u) (b := v) (x := x) (y := y)
  have := linked.symm
  grind [Separates]

/-- The corners accumulate at the puncture from both sides, so it lies on their side of an axis. -/
theorem IsMonogon.not_separates_spoke (h : IsMonogon T E γ x y z) (fixed : γ p = p) (hβ : IsHyperbolic β)
    (old : ∀ {u v}, (u, v) ∈ E → ¬ Separates β u v) : ¬ Separates β y p := by
  have next : T.loop p y = z := by simp [← h.last, h.runsBeside.eq_loop_inv fixed]
  have side (k : ℤ) : ¬ Separates β ((T.loop p ^ k) y) ((T.loop p ^ (k + 1)) y) := by
    simpa only [zpow_add_one, Perm.mul_apply, next] using
      old (h.system.apply_mem (zpow_mem (T.loop_mem p) k) h.corner.second)
  have corners (k : ℤ) : ¬ Separates β y ((T.loop p ^ k) y) := by
    induction k using Int.induction_on with
    | zero => simp [Separates]
    | succ k ih => have := side k; grind [Separates]
    | pred k ih => have := side (-k - 1); rw [sub_add_cancel] at this; grind [Separates]
  have ne : y ≠ p := (h.order_of_fixed fixed).2.ne₁₂.symm
  have beside : ¬ Separates β p (β p) := not_not.2 hβ.apply_mem_leftOf.symm
  obtain ⟨k, floor⟩ := T.exists_floor_loop ne (hβ.apply_ne p)
  have meets : (T.loop p ^ k) y = β p ∨ Linked ((T.loop p ^ k) y) ((T.loop p ^ (k + 1)) y) p (β p) := by
    by_picture [floor, (ccw_zpow_loop_iff (T := T) ne).2 (lt_add_one k)]
  have : ¬ Separates β ((T.loop p ^ k) y) p :=
    meets.elim (fun eq => eq ▸ mt .symm beside) fun linked => not_separates_of_linked hβ linked (side k) beside
  exact not_not.2 ((not_not.1 (corners k)).trans (not_not.1 this))

/-- An axis that misses the system and all its images misses the sprout too. -/
theorem Sprout.not_separates (h : Sprout T f E x y c) (hE : T.IsLiftedSystem E) (hβ : IsHyperbolic β)
    (apart : ∀ n : ℕ, ∀ a ∈ E, ∀ b ∈ T.arcs {f ^ n • a}, ¬ Separates β b.1 b.2) : ¬ Separates β c.1 c.2 := by
  have old {u v} (mem : (u, v) ∈ E) : ¬ Separates β u v := apart 0 _ mem (u, v) (subset_arcs rfl)
  cases h with
  | ear corner => exact not_not.2 ((not_not.1 (old corner.first)).trans (not_not.1 (old corner.second)))
  | spoke monogon fixed => exact monogon.not_separates_spoke fixed hβ old
  | @segment γ z n q v monogon free _ _ first slides =>
    obtain ⟨far, p, mem, between⟩ := first.escapes
    have image : ¬ Separates β p q := apart n _ monogon.corner.first _ mem
    have half : ¬ Separates β y q := by
      obtain rfl | ⟨u, mem, linked⟩ := monogon.exists_linked free far between
      exacts [image, not_separates_of_linked hβ linked (old mem) (mt .symm image)]
    obtain rfl | ⟨u, mem, linked⟩ := slides.exists_linked hE
    exacts [half, not_separates_of_linked hβ linked half (old mem)]

end MappingClasses.Growth
