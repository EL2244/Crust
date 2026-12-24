import BraidConjugacy.Rotation.Spine

/-!
# Loops inside one face

A loop that misses a spine stays in one face of it, and a face is a disc with at most one hole or cone point. If the
loop crosses itself, it goes around that point more than once, and going around just once is a simple self-crossing.
-/

noncomputable section

namespace BraidConjugacy.Rotation

variable {G : Type*} [Group G] [LinearOrder G] {S : Set G} {p q p' q' p'' q'' u v z : G}

/-- No edge separates the chord from `p` to `q` and the chord from `p'` to `q'`. -/
def SameFace (S : Set G) (p q p' q' : G) : Prop :=
  ∀ x y, x⁻¹ * y ∈ S → (Cyc x p y ∨ Cyc x q y ↔ Cyc x p' y ∨ Cyc x q' y)

theorem SameFace.symm (h : SameFace S p q p' q') : SameFace S p' q' p q := fun x y e => (h x y e).symm

theorem SameFace.trans (h : SameFace S p q p' q') (h' : SameFace S p' q' p'' q'') : SameFace S p q p'' q'' :=
  fun x y e => (h x y e).trans (h' x y e)

theorem sameFace_of_cross (c : Clear S p q) (c' : Clear S p' q') (h : Cross p q p' q') : SameFace S p q p' q' :=
  fun x y e => by by_picture [h, c x y e, c' x y e]

/-- A side of a quadrilateral whose diagonals lie in a face is an edge or lies in that face. -/
theorem side_in_face (hS : IsSpine S) (c : Clear S p q) (c' : Clear S p' q') (h : Cross p q p' q') (ne : p⁻¹ * p' ∉ S) :
    Clear S p p' ∧ SameFace S p q p p' := by
  refine ⟨fun x y e => by by_picture [h, c x y e, c' x y e], fun x y e => ?_⟩
  have h₁ : ¬ (p = x ∧ p' = y) := fun ⟨h₁, h₂⟩ => ne (h₁ ▸ h₂ ▸ e)
  have h₂ : ¬ (p = y ∧ p' = x) := fun ⟨h₁, h₂⟩ => ne (by simpa [h₁, h₂] using hS.inv_mem _ e)
  by_picture [h, c x y e, c' x y e, h₁, h₂]

variable [CircularGroup G]

theorem SameFace.mul (h : SameFace S p q p' q') (g : G) :
    SameFace S (g * p) (g * q) (g * p') (g * q') := fun x y e => by
  simpa only [← cyc_mul_iff g⁻¹ (a := x), inv_mul_cancel_left] using
    h (g⁻¹ * x) (g⁻¹ * y) (by simpa [mul_assoc] using e)

/-- Every self-crossing is met twice, once from the left. -/
theorem exists_left_crossing (h : ¬ Simple u) : ∃ v, 1 < v ∧ v < u ∧ u < v * u := by
  obtain ⟨v, hv⟩ : ∃ v, v ∈ crossings u u := by simpa [Simple, Apart] using h
  obtain k | k := mem_crossings_iff_fromLeft.1 hv <;> exact ⟨_, k.one_lt, k.lt, k.lt_mul⟩

/-- A face contains no two parallel lifts of one loop. Otherwise it would contain infinitely many, and no path of edges
could get from their starts to their ends. -/
theorem not_sameFace_of_nested (hS : IsSpine S) (c : Clear S 1 u) (h₁ : 1 < z) (h₂ : z < z * u) (h₃ : z * u < u) :
    ¬ SameFace S 1 u z (z * u) := fun same => by
  -- Multiplication by `z` takes the arc from `1` to `u` into itself, and preserves its order.
  have far : u < z⁻¹ := by
    have := CircularGroup.cyc_mul z⁻¹ (a := z) (b := z * u) (c := 1) (.inr (.inr ⟨h₁, h₂⟩))
    rw [inv_mul_cancel, inv_mul_cancel_left, mul_one, cyc_one_iff] at this
    exact this.2
  have mono {x y : G} (xy : x < y) (yu : y ≤ u) : z ≤ z * x ∧ z * x < z * y ∧ z * y ≤ z * u :=
    ⟨by simpa using mul_le_mul_of_lt_inv (CircularGroup.one_le x) ((xy.trans_le yu).trans far),
      mul_lt_mul_of_lt_inv xy (yu.trans_lt far), mul_le_mul_of_lt_inv yu far⟩
  have zu := (h₂.trans h₃).le
  have zz := (mono h₁ zu).2.1
  have nested := mono h₂ h₃.le
  rw [mul_one] at zz
  have back {x : G} (l : z ≤ x) (r : x < z * z) : z⁻¹ * x < z := by
    obtain rfl | l := l.eq_or_lt
    · simpa using h₁
    have := CircularGroup.cyc_mul z⁻¹ (.inl ⟨l, r⟩)
    simp only [inv_mul_cancel, inv_mul_cancel_left] at this
    by_picture [h₁, this]
  -- The translates of the arc from `1` to `z` form a set that no edge leaves, so they cover the circle.
  let Start (p : G) : Prop := ∃ k : ℤ, z ^ k * p < z
  have shift {p : G} (j : ℤ) : Start (z ^ j * p) → Start p := fun ⟨k, h⟩ => ⟨k + j, by rwa [zpow_add, mul_assoc]⟩
  have early {p : G} (h : p ≤ z * z) : Start p := by
    obtain rfl | h := h.eq_or_lt
    · exact shift (-1) ⟨-1, by simpa using h₁⟩
    obtain l | l := lt_or_ge p z
    exacts [⟨0, by simpa using l⟩, ⟨-1, by simpa using back l h⟩]
  have step (s : G) (hs : s ∈ S) (p : G) : Start p → Start (p * s) := by
    rintro ⟨k, h⟩
    refine shift k (shift 1 (early ?_))
    rw [zpow_one, ← mul_assoc (z ^ k), ← mul_assoc]
    obtain ⟨l, r, -⟩ := mono h zu
    generalize z * (z ^ k * p) = x at l r
    have e : x⁻¹ * (x * s) ∈ S := by simpa using hs
    have far : SameFace S z (z * u) (z * z) (z * (z * u)) := by simpa using same.mul z
    by_picture [h₁.trans_le l, r, nested.2.1, nested.2.2.trans_lt h₃, c _ _ e, same.trans far _ _ e]
  have all (g : G) : ∀ p, Start p ↔ Start (p * g) := by
    induction hS.generates g using Subgroup.closure_induction with
    | mem s hs => exact fun p => ⟨step s hs p, fun h => by simpa using step _ (hS.inv_mem s hs) _ h⟩
    | one => simp
    | mul a b _ _ ha hb => exact fun p => by rw [← mul_assoc, ← hb, ← ha]
    | inv a _ ha => exact fun p => by simpa using (ha (p * a⁻¹)).symm
  -- But none of them contains `u`.
  obtain ⟨k, h⟩ := (all u 1).1 ⟨0, by simpa using h₁⟩
  rw [one_mul] at h
  have powers (m : ℕ) : z ≤ z ^ (m + 1) ∧ z ^ (m + 1) < z ^ (m + 1) * u ∧ z ^ (m + 1) * u < u := by
    induction m with
    | zero => simpa using ⟨h₂, h₃⟩
    | succ m ih =>
      have := mono ih.2.1 ih.2.2.le
      rw [pow_succ' z (m + 1), mul_assoc]
      exact ⟨this.1, this.2.1, this.2.2.trans_lt h₃⟩
  obtain (_ | m) | m := k
  · exact not_lt_of_ge zu (by simpa using h)
  · exact lt_asymm ((powers m).1.trans_lt (powers m).2.1) (by rwa [Int.ofNat_eq_natCast, zpow_natCast] at h)
  · have k := CircularGroup.cyc_mul (z ^ (m + 1))⁻¹ (.inl (powers m).2)
    rw [inv_mul_cancel, inv_mul_cancel_left, ← zpow_negSucc] at k
    obtain ⟨-, k⟩ | ⟨k, -⟩ | ⟨k, -⟩ := k
    exacts [not_lt_of_ge zu (k.trans h), not_lt_of_ge zu (k.trans h), not_lt_of_ge (CircularGroup.one_le _) k]

theorem IsSpine.simple (hS : IsSpine S) (h : u ∈ S) : Simple u := fun v => hS.clear u h v (v * u) (by simpa using h)

/-- **A loop that misses a spine and crosses itself has a simple self-crossing**, namely the leftmost one. -/
theorem exists_lasso_of_clear (hS : IsSpine S) (fin : (crossings u u).Finite) (c : Clear S 1 u) (h : ¬ Simple u) :
    ∃ y, y ∈ returns u u := by
  have cross {u v : G} (h : 1 < v ∧ v < u ∧ u < v * u) : Cross 1 u v (v * u) :=
    .inl ⟨.inl ⟨h.1, h.2.1⟩, .inl ⟨h.1.trans h.2.1, h.2.2⟩⟩
  have lift {u : G} (c : Clear S 1 u) (v : G) : Clear S v (v * u) := by simpa using c.mul v
  obtain ⟨y, hy, least⟩ := Set.exists_min_image {v | 1 < v ∧ v < u ∧ u < v * u} id (fin.subset fun _ => cross)
    (exists_left_crossing h)
  refine ⟨y, cross hy, Classical.byContradiction fun h => ?_⟩
  obtain ⟨v, hv⟩ := exists_left_crossing h
  obtain ⟨cy, uy⟩ := side_in_face hS c (lift c y) (cross hy) fun e => h (hS.simple (by simpa using e))
  have face_y := sameFace_of_cross c (lift c y) (cross hy)
  have face_v : SameFace S 1 u v (v * u) :=
    (uy.trans (sameFace_of_cross cy (lift cy v) (cross hv))).trans (by simpa using uy.symm.mul v)
  have vu : v * u < u := lt_of_le_of_ne
    (le_of_not_gt fun k => not_lt_of_ge (least v ⟨hv.1, hv.2.1.trans hy.2.1, k⟩) hv.2.1) (by simpa using hv.1.ne')
  obtain k | k := lt_or_gt_of_ne (show v ≠ v * u by simpa using (hy.1.trans hy.2.1).ne')
  · exact not_sameFace_of_nested hS c hv.1 k vu face_v
  have h₁ := CircularGroup.cyc_mul v⁻¹ (.inl ⟨hv.2.1, hy.2.1.trans hy.2.2⟩)
  have h₂ := CircularGroup.cyc_mul v⁻¹ (a := v) (b := y * u) (c := v * u)
    (.inr (.inr ⟨k, hv.2.1.trans (hy.2.1.trans hy.2.2)⟩))
  simp only [inv_mul_cancel, inv_mul_cancel_left, cyc_one_iff] at h₁ h₂
  rw [← mul_assoc] at h₁ h₂
  exact not_sameFace_of_nested hS c h₁.1 h₁.2 h₂.2 (by simpa [mul_assoc] using (face_v.symm.trans face_y).mul v⁻¹)

end BraidConjugacy.Rotation
