import BraidConjugacy.Circle.FirstCrossing

/-!
# Closest returns form a chain

A crossing with a simple loop is a closest return: no other crossing comes before it both on `r` and on `s`. So the
returns come along `r` in the reverse of their order along `s`. The returns before a given one do not depend on how `r`
continues, and those after it do not depend on how `s` continues.
-/

noncomputable section

namespace BraidConjugacy

variable {G : Type*} [Group G] [LinearOrder G] {r r' s u v x : G}

/-- A loop that makes the crossings `u` and `v` with `s` makes `u` first, or `u = v`. -/
def Before (s u v : G) : Prop := Encloses u (u * s) v (v * s)

/-- The number of closest returns to `s` up to and including `u`, for any loop that makes the return `u`. -/
def index (s u : G) : ℕ := {w | (∃ r, w ∈ returns r s) ∧ Before s w u}.ncard

variable [SurfaceGroup G]

theorem finite_returns (r s : G) : (returns r s).Finite := (SurfaceGroup.finite_crossings r s).subset fun _ h => h.1

/-- A deck transformation that maps a finite set into itself is trivial. -/
theorem eq_one_of_mapsTo {K : Set G} (hK : K.Finite) (hv : v ∈ K) (h : ∀ z ∈ K, x * z ∈ K) : x = 1 := by
  have mem (k : ℕ) : x ^ k * v ∈ K := by
    induction k with
    | zero => simpa
    | succ k ih => simpa [pow_succ', mul_assoc] using h _ ih
  exact by_contra fun hx => Set.infinite_of_injective_forall_mem
    ((mul_left_injective v).comp (injective_pow_iff_not_isOfFinOrder.2 (not_isOfFinOrder_of_isMulTorsionFree hx))) mem hK

theorem Before.antisymm (hu : u ∈ crossings r s) (h : Before s u v) (h' : Before s v u) : u = v := by
  rw [mem_crossings] at hu
  obtain e | ⟨rfl, e⟩ : u = v ∨ v = u * s ∧ u = v * s := by
    simp only [Before, encloses_iff] at h h'
    grind (splits := 40)
  · exact e
  · have : s ^ 2 = 1 := by rwa [mul_assoc, left_eq_mul, ← sq] at e
    rw [sq_eq_one.1 this, mul_one]

/-- The closed arc of the circle from `a` to `b`. -/
private def Arc (a b z : G) : Prop := z = a ∨ z = b ∨ Cyc a z b

/-- No deck transformation turns over the strip between two lifts of `s` and puts it back inside itself. -/
private theorem eq_one_of_reverses (hv : FromLeft r s v) (h₁ : u * s ≤ v) (h₂ : v * s ≤ u ∨ u = 1) (hx : x * u = v)
    (left : ∀ z, Arc (x * v * s) v z → Arc (u * s) v z) (right : ∀ z, Arc (v * s) (x * v) z → Arc (v * s) u z) :
    x = 1 := by
  have turn {a b z : G} (h : Arc a b z) : Arc (x * a) (x * b) (x * z) := by simpa [Arc, cyc_mul_iff] using h
  -- It would permute the lifts of `s` inside the strip, which are finitely many because they cross `r`.
  refine eq_one_of_mapsTo (v := v)
    (K := {z | Arc (u * s) v z ∧ Arc (v * s) u (z * s) ∨ Arc (v * s) u z ∧ Arc (u * s) v (z * s)}) ?_
    (.inl ⟨.inr (.inl rfl), .inl rfl⟩) ?_
  · refine (((SurfaceGroup.finite_crossings r s).insert s⁻¹).insert 1).subset fun z hz => ?_
    have l {z : G} (h : Arc (u * s) v z) : z < r := by
      have := hv.lt
      clear * - this h h₁
      simp only [Arc, cyc_def] at h
      grind
    have r {z : G} (h : Arc (v * s) u z) (hz : z ≠ 1) : r < z := by
      have := hv.lt_mul
      have h₀ := CircularGroup.one_le z
      clear * - this h h₂ hz h₀
      simp only [Arc, cyc_def] at h
      grind
    refine or_iff_not_imp_left.2 fun z₁ => or_iff_not_imp_left.2 fun z₂ => ?_
    have z₂ : z * s ≠ 1 := fun e => z₂ (eq_inv_of_mul_eq_one_left e)
    exact mem_crossings.2 (hz.imp (fun h => ⟨one_lt_of_ne z₁, l h.1, r h.2 z₂⟩)
      fun h => ⟨one_lt_of_ne z₂, l h.2, r h.1 z₁⟩)
  · have l {z : G} (h : Arc (u * s) v z) : Arc (v * s) u (x * z) := right _ (by simpa [← mul_assoc, hx] using turn h)
    have r {z : G} (h : Arc (v * s) u z) : Arc (u * s) v (x * z) := left _ (by simpa [← mul_assoc, hx] using turn h)
    rintro z (h | h)
    · exact .inr ⟨l h.1, mul_assoc x z s ▸ r h.2⟩
    · exact .inl ⟨r h.1, mul_assoc x z s ▸ l h.2⟩

/-- **A simple crossing is a closest return.** -/
theorem eq_of_before_of_before (hs : Simple s) (hu : u ∈ crossings r s) (hv : FromLeft r s v) (simple : Simple v)
    (h : Before s u v) (h' : Before r u⁻¹ v⁻¹) : u = v := by
  obtain ⟨v₁, v₂, v₃⟩ := id hv
  obtain ⟨v₄, v₅, v₆⟩ := fromLeft_iff.1 hv
  simp only [Before, encloses_iff] at h h'
  rcases mem_crossings_iff_fromLeft.1 hu with hu | hu <;> obtain ⟨u₁, u₂, u₃⟩ := id hu <;>
    obtain ⟨u₄, u₅, u₆⟩ := fromLeft_iff.1 hu
  · have := hu.inv_lt_inv hv simple
    grind
  -- For opposite directions, `r` and a second lift of `r` run opposite ways between the two lifts of `s`.
  rw [inv_inv] at u₄ u₅ u₆
  obtain ⟨l, r'⟩ : u * s ≤ v ∧ v * s ≤ u := by grind
  have inside : v⁻¹ ≤ u⁻¹ * r := by grind
  obtain ⟨x, rfl⟩ : ∃ x, u = x * v := ⟨u * v⁻¹, by simp⟩
  have x₁ : x * v * s < x := by simpa using mul_lt_mul_of_inv_le u₂.le v₆
  have x₂ : x ≤ r := by
    simpa only [mul_inv_cancel_right, mul_inv_cancel_left] using mul_le_mul_of_inv_le (u₂.trans v₆).le inside
  have x₃ : v ≤ x := not_lt.1 fun h => simple x (FromLeft.mem ⟨u₄.trans x₁, h, v₂.trans u₆⟩)
  have l' : x⁻¹ * v * s ≤ v := by
    simpa [mul_assoc] using mul_le_mul_of_inv_le (g := x⁻¹) (by simpa using x₂.trans v₃.le) r'
  have r'' : v * s ≤ x⁻¹ * v ∨ x⁻¹ * v = 1 := x₃.lt_or_eq.imp
    (fun h => by simpa [mul_assoc] using mul_le_mul_of_lt_inv (g := x⁻¹) l (by simpa using h)) fun h => by simp [h]
  -- The lifts of `s` at `x * v` and `x⁻¹ * v` are nested, so `x` or `x⁻¹` turns a strip over into itself.
  have nested := Apart.not_cross hs (x * v) (x⁻¹ * v)
  suffices x = 1 by simp [this]
  obtain h | h : x⁻¹ * v * s ≤ x * v * s ∧ (x * v ≤ x⁻¹ * v ∨ x⁻¹ * v = 1) ∨
      x * v * s ≤ x⁻¹ * v * s ∧ v * s ≤ x⁻¹ * v ∧ x⁻¹ * v ≤ x * v := by
    clear * - nested l l' r' r'' v₂ v₃ u₄
    simp only [Cross, cyc_def] at nested
    grind (splits := 40)
  · refine eq_one_of_reverses hv l' r'' (by simp) (fun z => ?_) fun z => ?_ <;>
    · have := CircularGroup.one_le z
      clear * - this h l l' r' v₁ v₂ v₃
      simp only [Arc, cyc_def]
      grind (splits := 40)
  · refine inv_eq_one.1 (eq_one_of_reverses hv l (.inl r') (by simp) (fun z => ?_) fun z => ?_) <;>
    · clear * - h l l' r'
      simp only [Arc, cyc_def]
      grind (splits := 40)

/-- The later of two returns along `r` is the earlier one along `s`. -/
theorem Before.inv (hr : Simple r) (hs : Simple s) (hu : u ∈ crossings r s) (hv : v ∈ returns r s)
    (h : Before s u v) : Before r v⁻¹ u⁻¹ := by
  refine (encloses_total hr (inv_mem_crossings.2 hv.1) (inv_mem_crossings.2 hu)).elim id fun h' => ?_
  obtain rfl : u = v := by
    rcases mem_crossings_iff_fromLeft.1 hv.1 with l | l
    · exact eq_of_before_of_before hs hu l hv.2 h h'
    · exact inv_injective (eq_of_before_of_before hr (inv_mem_crossings.2 hu) l hv.2.inv h' (by simpa using h))
  exact h'

/-- The returns to `u⁻¹` come after `u`. -/
theorem before_of_mem_crossings_inv (hr : Simple r) (hs : Simple s) (hu : u ∈ returns r s)
    (hv : v ∈ crossings r u⁻¹) : Before s u v := by
  have hv' := inv_mem_crossings.2 (crossings_inv_subset hr hu.1 hv)
  suffices Before r v⁻¹ u⁻¹ by simpa using this.inv hs hr hv' (inv_mem_returns hu)
  refine (encloses_total hr hv' (inv_mem_crossings.2 hu.1)).resolve_right ?_
  rw [← inv_mem_crossings, mem_crossings] at hv
  rw [encloses_iff]
  grind

/-- The returns after the first one, `u`, are the returns to `u⁻¹`, and possibly one at the very end of `r`. -/
theorem IsFirst.cases (h : IsFirst r s u) (hr : Simple r) (hs : Simple s) (hv : v ∈ returns r s) :
    v = u ∨ v ∈ returns r u⁻¹ ∨ Apart r u ∧ v = r * u := by
  have closer := Before.inv hr hs h.mem hv (h.encloses v hv.1)
  obtain e | e | e : v⁻¹ = u⁻¹ ∨ v⁻¹ ∈ crossings u⁻¹ r ∨ v⁻¹ * r = u⁻¹ := by
    have := inv_mem_crossings.2 hv.1
    rw [mem_crossings] at this ⊢
    simp only [Before, encloses_iff] at closer
    grind (splits := 40)
  · exact .inl (inv_injective e)
  · exact .inr (.inl ⟨inv_mem_crossings.1 e, hv.2⟩)
  obtain rfl : v = r * u := by simp [inv_mul_eq_iff_eq_mul.1 e]
  suffices Apart r u⁻¹ from .inr (.inr ⟨by simpa using this.inv_right, rfl⟩)
  intro w₀ hw₀
  -- A further return would come after `r * u`, and so give a crossing before `u` on the next lift of `r`.
  have simple := (h.mem_returns hr hs).2.inv
  obtain ⟨w, hw⟩ := exists_isFirst simple hw₀
  have hw' := crossings_inv_subset hr h.mem hw.mem
  have inside := mem_crossings.1 (inv_mem_crossings.2 hw.mem)
  have later : Before s (r * u) w := by
    suffices Before r w⁻¹ (r * u)⁻¹ by
      simpa only [inv_inv] using this.inv hs hr (inv_mem_crossings.2 hw') (inv_mem_returns hv)
    refine (encloses_total hr (inv_mem_crossings.2 hw') (inv_mem_crossings.2 hv.1)).resolve_right ?_
    rw [e]
    clear * - inside
    rw [encloses_iff]
    grind
  obtain ⟨z, rfl⟩ : ∃ z, w = r * z := ⟨r⁻¹ * w, by simp⟩
  have next := cross_of_mem_crossings r h.mem
  have c₁ := mem_crossings.1 hv.1
  have c₂ := mem_crossings.1 hw'
  have hz : z ∈ crossings r s := (cross_mul_iff r).1 <| by
    rw [mul_one, ← mul_assoc]
    clear * - next c₁ c₂ later
    simp only [Before, encloses_iff, Cross, cyc_def] at *
    grind (splits := 80)
  -- As `u` is the first crossing, the chord of `z` has the same ends as that of `u`.
  have ends (y : G) (hy : y ∈ Set.uIcc u (u * s)) (hy' : r * y ∈ Set.uIcc (r * u) (r * u * s)) :
      y = u ∨ y = u * s := by
    have : Cross 1 y u (u * s) → Cross r (r * y) (r * u) (r * u * s) := cross_of_mem_crossings r
    have c₃ := mem_crossings.1 h.mem
    by_contra! ne
    replace this := this (cross_one_iff.2 (by clear * - ne hy c₃; rw [Set.mem_uIcc] at hy; grind (splits := 40)))
    clear * - this hy' c₁
    simp only [Set.mem_uIcc, Cross, cyc_def] at *
    grind (splits := 80)
  have first := h.encloses z hz
  have z₁ := ends z first.left (Encloses.left later)
  have z₂ := ends (z * s) first.right (mul_assoc r z s ▸ Encloses.right later)
  obtain rfl : u = z := Before.antisymm h.mem first <| by
    rw [mem_crossings] at hz
    clear * - z₁ z₂ hz
    simp only [Before, encloses_iff]
    grind (splits := 40)
  rw [e] at inside
  simp at inside

/-! ## Counting returns -/

/-- The index can be counted along any loop that makes the crossing. -/
theorem index_eq (hu : u ∈ crossings r s) : index s u = {w | w ∈ returns r s ∧ Before s w u}.ncard := by
  refine congrArg Set.ncard (Set.ext fun w => and_congr_left fun h => ⟨?_, fun h => ⟨r, h⟩⟩)
  exact fun ⟨_, hw⟩ => ⟨mem_crossings_of_encloses hw.1 hu h, hw.2⟩

omit [SurfaceGroup G] in
theorem index_act {Γ : Type*} [Group Γ] [MulDistribMulAction Γ G] [PreservesOrder Γ G] (γ : Γ) (s u : G) :
    index (γ • s) (γ • u) = index s u := by
  have before (w : G) : Before (γ • s) (γ • w) (γ • u) ↔ Before s w u := by
    simp only [Before, encloses_iff, ← smul_mul', act_le_act]
  rw [index, index, ← Set.ncard_image_of_injective {w | _ ∧ Before s w u} (MulAction.injective γ)]
  refine congrArg Set.ncard (Set.ext fun w => ⟨fun ⟨⟨r, hr⟩, h⟩ => ?_, ?_⟩)
  · exact ⟨γ⁻¹ • w, ⟨⟨γ⁻¹ • r, by simpa using act_mem_returns γ⁻¹ hr⟩, (before _).1 (by simpa using h)⟩, by simp⟩
  · rintro ⟨w, ⟨⟨r, hr⟩, h⟩, rfl⟩
    exact ⟨⟨_, act_mem_returns γ hr⟩, (before w).2 h⟩

theorem index_le_ncard (hu : u ∈ crossings r s) : index s u ≤ (returns r s).ncard :=
  index_eq hu ▸ Set.ncard_le_ncard (fun _ h => h.1) (finite_returns r s)

/-- The index gives the order of the returns. -/
theorem before_of_index_le (hs : Simple s) (hu : u ∈ returns r s) (hv : v ∈ returns r s)
    (h : index s u ≤ index s v) : Before s u v := by
  by_contra hn
  have h' := (encloses_total hs hu.1 hv.1).resolve_left hn
  rw [index_eq hu.1, index_eq hv.1] at h
  refine h.not_gt (Set.ncard_lt_ncard ?_ ((finite_returns r s).subset fun _ h => h.1))
  exact ⟨fun w hw => ⟨hw.1, Encloses.trans hw.2 h'⟩, fun sub => hn (sub ⟨hu, Encloses.refl⟩).2⟩

theorem eq_of_index_eq (hs : Simple s) (hu : u ∈ returns r s) (hv : v ∈ returns r s) (h : index s u = index s v) :
    u = v :=
  (before_of_index_le hs hu hv h.le).antisymm hu.1 (before_of_index_le hs hv hu h.ge)

/-- Counting the returns up to `u` along `r` and along `s` counts each return once, and `u` twice. -/
theorem index_add_index (hr : Simple r) (hs : Simple s) (hu : u ∈ returns r s) :
    index s u + index r u⁻¹ = (returns r s).ncard + 1 := by
  have flip : index r u⁻¹ = {w | w ∈ returns r s ∧ Before s u w}.ncard := by
    rw [index_eq (inv_mem_returns hu).1, ← Set.ncard_image_of_injective _ inv_injective]
    refine congrArg Set.ncard (Set.ext fun w => ⟨?_, fun h => ?_⟩)
    · rintro ⟨w, h, rfl⟩
      exact ⟨inv_mem_returns h.1, by simpa using h.2.inv hs hr h.1.1 (inv_mem_returns hu)⟩
    · exact ⟨w⁻¹, ⟨inv_mem_returns h.1, h.2.inv hr hs hu.1 h.1⟩, inv_inv w⟩
  rw [flip, index_eq hu.1, ← Set.ncard_union_add_ncard_inter _ _ ((finite_returns r s).subset fun _ h => h.1)
    ((finite_returns r s).subset fun _ h => h.1), ← Set.ncard_singleton u]
  congr 2 <;> ext w
  · exact ⟨fun h => h.elim (·.1) (·.1), fun h => (encloses_total hs h.1 hu.1).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
  · exact ⟨fun h => h.1.2.antisymm h.1.1.1 h.2.2, by rintro rfl; exact ⟨⟨hu, Encloses.refl⟩, hu, Encloses.refl⟩⟩

end BraidConjugacy
