import BraidConjugacy.Circle.Axis

/-!
# Stepping over the attracting leaf

A basin can be so narrow that no short loop starts in it. To find them all we go from one to the next. The chord of a
closest return of the attracting leaf has one end on each side of the leaf, and the end on the far side is a loop in the
next basin. This is the counterpart of the paper's Lemma 13.1.
-/

noncomputable section

namespace BraidConjugacy

variable {G Γ : Type*} [Group G] [LinearOrder G] [SurfaceGroup G] [Group Γ] [MulDistribMulAction Γ G]
  [PreservesOrder Γ G] {g : Γ} {a r s u v x y : G} {m : ℤ}

/-- The returns of `r` to `a`, and the returns of `r` to those. -/
def nearby (r a : G) : Set G := {b | b ∈ returns r a ∨ ∃ u ∈ returns r a, b ∈ returns r u}

omit [SurfaceGroup G] [PreservesOrder Γ G] in
theorem OnAxis.mem_returns (h : OnAxis g a m 0 v) (hr : r ∈ basin g a) (late : g ^ m • a ≤ r) : v ∈ returns r a :=
  ⟨h.mem r hr a mem_basin_self late (by simp), h.simple⟩

omit [SurfaceGroup G] in
theorem OnAxis.later (h : OnAxis g a m 0 v) (up : a < g • a) (t : ℕ) : OnAxis g a (t + m) 0 (g ^ (t : ℤ) • v) :=
  (h.zpow_smul t).mono up le_rfl (by omega)

/-- A loop on the axis starts in one of the two basins beside the attracting leaf. -/
theorem OnAxis.cases (h : OnAxis g a m 0 v) (ha : Simple a) (up : a < g • a) (moved : g • v ≠ v) :
    v ∈ basin g a ∨ Adjacent g a v := by
  have le : a ≤ v := not_lt.1 fun lt => by
    have late : a ≤ g ^ max m 0 • a := by simpa using iterate_le up (le_max_right m 0)
    have := (mem_crossings.1 (h.mem_returns (zpow_smul_mem_basin _) (iterate_le up (le_max_left m 0))).1).resolve_right
      fun h => (lt.trans_le late).not_gt h.2.2
    exact ha v (FromLeft.mem ⟨this.1, lt, late.trans_lt this.2.2⟩)
  refine (mem_basin_or_above mem_basin_self le).imp_right fun above => ⟨above, fun x hx => ?_⟩
  by_contra! never
  refine moved (fixed_of_finite ((SurfaceGroup.finite_crossings x a).insert x) fun t => ?_)
  have := (mem_crossings.1 ((h.later up t).mem_returns (zpow_smul_mem_basin _) le_rfl).1).resolve_left
    fun h => (above.zpow_smul t _).not_gt h.2.1
  exact (never t).eq_or_lt.imp Eq.symm fun lt => mem_crossings.2 (.inr ⟨this.1, this.2.1.trans (hx _), lt⟩)

theorem OnAxis.fromLeft (h : OnAxis g a m 0 v) (up : a < g • a) (hv : v ∈ basin g a) (hr : r ∈ basin g a)
    (late : g ^ m • a ≤ r) : FromLeft r a v := by
  refine (mem_crossings_iff_fromLeft.1 (h.mem_returns hr late).1).resolve_right fun l => ?_
  have lt : r < v := by simpa using l.lt_inv
  simpa [mem_crossings] using (h.mem_returns hv (late.trans lt.le)).1

/-- The image of a return on the axis comes later. -/
theorem OnAxis.smul_mem (h : OnAxis g a m 0 u) (ha : Simple a) (up : a < g • a) (moved : g • u ≠ u)
    (hr : r ∈ basin g a) (late : g ^ (1 + m) • a ≤ r) : g • u ∈ crossings r u⁻¹ := by
  have late' := (iterate_le up (show m ≤ 1 + m by omega)).trans late
  have h' : OnAxis g a (1 + m) 0 (g • u) := by simpa using h.later up 1
  rcases h.cases ha up moved with hu | hu
  · have l := h.fromLeft up hu hr late'
    have l' := h'.fromLeft up (by simpa using zpow_smul_mem hu 1) hr late
    exact (l'.mono l'.lt le_rfl l.lt_inv.le (l.inv_lt_inv l' h'.simple (lt_smul_of_mem_basin up hu))).mem
  · have above : r < g • u := by simpa using (hu.above.zpow_smul 1).lt hr
    have l := (mem_crossings_iff_fromLeft.1 (h.mem_returns hr late').1).resolve_left (·.lt.not_gt (hu.above.lt hr))
    have l' := (mem_crossings_iff_fromLeft.1 (h'.mem_returns hr late).1).resolve_left (·.lt.not_gt above)
    have closer : (g • u)⁻¹ < u⁻¹ := (lt_or_gt_of_ne (by simpa using moved)).resolve_right fun lt =>
      hu.smul_lt.not_gt (by simpa using l.inv_lt_inv l' h'.simple.inv lt)
    exact inv_mem_crossings.1 (l'.mono closer l.lt.le le_rfl l'.lt_inv).mem

/-- If the chord of the return `v` to `u⁻¹` had a far end that did not come down to the leaf, then the iterates of that
end would have bounded length. -/
theorem Surface.adjacent_far_end (S : Surface G) (hS : S.Invariant g) (ha : a ∈ S.loops) (up : a < g • a)
    (hu : OnAxis g a m 0 u) (hv : v ∈ basin g a) (cross : v ∈ crossings (g ^ m • a) u⁻¹) (mem : v * u⁻¹ ∈ S.loops)
    (above : Above g a (v * u⁻¹)) (moved : g • (v * u⁻¹) ≠ v * u⁻¹) : Adjacent g a (v * u⁻¹) := by
  refine ⟨above, fun x hx => ?_⟩
  by_contra! never
  refine moved (fixed_of_finite (S.finite (2 * S.length x + S.length a)) fun t => ⟨hS _ _ mem, ?_⟩)
  -- The chord meets `x`, and its length is that of a return that comes before its near end.
  have far := never t
  rw [smul_mul', smul_inv'] at far ⊢
  have near := (hx.lt (zpow_smul_mem hv t)).le
  have h₁ := (S.length_le (Set.mem_uIcc_of_le near far)).2
  have before : Before a (g ^ (t : ℤ) • u) (g ^ (t : ℤ) • v) :=
    before_of_mem_crossings_inv ((S.simple ha).act _) (S.simple ha)
      ((hu.later up t).mem_returns (zpow_smul_mem_basin _) le_rfl)
      (by rwa [← zpow_smul_zpow, ← smul_inv', act_mem_crossings])
  have h₂ := (S.length_le (Encloses.left before)).1
  rw [inv_inv] at h₁
  omega

/-- **The next basin.** A few iterations reveal a fixed loop, or a loop just beyond the attracting leaf. -/
theorem Surface.exists_adjacent (S : Surface G) (hS : S.Invariant g) (ha : a ∈ S.loops) (up : a < g • a) {m : ℕ}
    (hm : iterationsFor S.bound + 2 ≤ m) : RevealsFixed g m a ∨ ∃ b ∈ nearby (g ^ (m : ℤ) • a) a, Adjacent g a b := by
  obtain ⟨k, hk, h⟩ | ⟨u, moved, axis⟩ := S.exists_onAxis hS ha up
  · exact .inl ⟨k, by omega, h⟩
  have sa := S.simple ha
  have sr := sa.act (g ^ (m : ℤ))
  have hu : OnAxis g a m 0 u := axis.mono up (by omega) le_rfl
  have next {r : G} (hr : r ∈ basin g a) (late : g ^ (m : ℤ) • a ≤ r) : g • u ∈ crossings r u⁻¹ :=
    axis.smul_mem sa up moved hr ((iterate_le up (by omega)).trans late)
  -- `v` is the return after `u`. It is the same for all late iterates.
  obtain ⟨v, first⟩ := exists_isFirst hu.simple.inv (next (zpow_smul_mem_basin _) le_rfl)
  have encloses := first.encloses _ (next (zpow_smul_mem_basin _) le_rfl)
  have stays {r : G} (hr : r ∈ basin g a) (late : g ^ (m : ℤ) • a ≤ r) : v ∈ crossings r u⁻¹ :=
    mem_crossings_of_encloses first.mem (next hr late) encloses
  have sv := (first.mem_returns sr hu.simple.inv).2
  have ru := hu.mem_returns (zpow_smul_mem_basin _) le_rfl
  have hv : OnAxis g a m 0 v := ⟨sv, fun r ⟨_, p, _, hp⟩ s hs late early => by
    have key (q : ℤ) (h : g ^ (m : ℤ) • a ≤ g ^ q • a) := crossings_inv_subset (sa.act _)
      (hu.mem _ (zpow_smul_mem_basin q) s hs h early) (stays (zpow_smul_mem_basin q) h)
    exact mem_crossings_of_between (key m le_rfl) (key p (late.trans hp)) (Set.mem_uIcc_of_le late hp)⟩
  have rv := hv.mem_returns (zpow_smul_mem_basin _) le_rfl
  by_cases fixed : g • v = v
  · exact .inl ⟨m, le_rfl, v, rv, fixed⟩
  obtain near | far := hv.cases sa up fixed
  swap
  · exact .inr ⟨v, .inl rv, far⟩
  -- `v` is the near end of its chord, and the far end is `v * u⁻¹`.
  have rb : v * u⁻¹ ∈ returns (g ^ (m : ℤ) • a) u := by simpa using first.inv.mem_returns sr hu.simple.inv.inv
  have left {r : G} (hr : r ∈ basin g a) (late : g ^ (m : ℤ) • a ≤ r) : FromLeft r u⁻¹ v :=
    have l := hv.fromLeft up near hr late
    ⟨l.1, l.2, ((mem_crossings.1 (stays hr late)).resolve_right fun h => l.2.not_gt h.2.2).2.2⟩
  have above : Above g a (v * u⁻¹) := fun k => (iterate_le up (le_max_left k m)).trans_lt
    (left (zpow_smul_mem_basin _) (iterate_le up (le_max_right k m))).lt_mul
  by_cases fixed : g • (v * u⁻¹) = v * u⁻¹
  swap
  · exact .inr ⟨_, .inr ⟨u, ru, rb⟩, S.adjacent_far_end hS ha up hu near first.mem
      (S.returns_subset (hS _ _ ha) (S.returns_subset (hS _ _ ha) ha ru) rb) above fixed⟩
  -- A fixed far end is a loop around which `g` twists, and it is already a return of the second iterate.
  obtain ⟨b, rfl⟩ : ∃ b, v = b * u := ⟨v * u⁻¹, by simp⟩
  rw [mul_inv_cancel_right] at rb above fixed encloses
  have fixed' : g • b⁻¹ = b⁻¹ := by rw [smul_inv', fixed]
  have lt : b⁻¹ < u := ((mem_crossings_iff_fromLeft.1 rb.1).resolve_left (·.lt.not_gt (above _))).lt
  have below (k : ℤ) : b⁻¹ < g ^ k • a := not_le.1 fun h => by
    rcases mem_basin_or_above (zpow_smul_mem_basin k) h with h | h
    · exact (lt_smul_of_mem_basin up h).ne' fixed'
    · have adj := (hu.cases sa up moved).resolve_left fun hu => (h.lt hu).not_gt lt
      exact (smul_lt_of_mem_basin adj.smul_lt (adj.mem_basin h lt.le)).ne fixed'
  obtain ⟨t, t₀, t₁⟩ := exists_floor up near
  have le : g ^ (t - 1) • a ≤ u := by
    rw [← act_le_act g, smul_zpow_smul, sub_add_cancel]
    exact t₀.trans ((le_min le_rfl (above.lt near).le).trans encloses.left.1)
  exact .inl (revealsFixed_of_mem (i := t + 1) (j := t - 1) ⟨mem_crossings.2 (.inr ⟨one_lt_mul_of_ne (below _).ne,
    (mul_le_mul_of_inv_le (below _).le le).trans_lt t₁, above _⟩), rb.2⟩ fixed (by omega) (by omega))

/-! ## The fixed loops beside a basin -/

/-- A fixed loop that crosses two iterates of `a` runs around the tube that `a` enters first. Its two ends are the fixed
simple loops nearest to `a`. -/
theorem brackets_of_fixed {i j : ℤ} (ha : Simple a) (up : a < g • a) (fixed : g • y = y)
    (l : FromLeft (g ^ i • a) (g ^ j • a) y) :
    y < a ∧ a < y⁻¹ ∧ ∀ x, Simple x → g • x = x → y < x → y⁻¹ ≤ x := by
  have outside {x : G} (hx : g • x = x) : x ∉ basin g a := fun h => (lt_smul_of_mem_basin up h).ne' hx
  have below {x z z' : G} (hx : g • x = x) (hz : z ∈ basin g a) (h : x < z) (hz' : z' ∈ basin g a) : x < z' :=
    not_le.1 fun h' => outside hx (basin_convex hz' hz h' h.le)
  have above {x z z' : G} (hx : g • x = x) (hz : z ∈ basin g a) (h : z < x) (hz' : z' ∈ basin g a) : z' < x :=
    not_le.1 fun h' => outside hx (basin_convex hz hz' h.le h')
  have fixed' : g • y⁻¹ = y⁻¹ := by rw [smul_inv', fixed]
  have lo {z : G} : z ∈ basin g a → y < z := below fixed (zpow_smul_mem_basin i) l.lt
  have hi {z : G} : z ∈ basin g a → z < y⁻¹ := above fixed' (zpow_smul_mem_basin j) l.lt_inv
  -- A fixed deck transformation that keeps one loop in the basin keeps them all there.
  have maps {w c : G} (hw : g • w = w) (mono : ∀ z ∈ basin g a, ∀ z' ∈ basin g a, z ≤ z' → w * z ≤ w * z')
      (hc : c ∈ basin g a) (hwc : w * c ∈ basin g a) (z : G) (hz : z ∈ basin g a) : w * z ∈ basin g a := by
    obtain ⟨p, q, hp, hq⟩ := mem_basin_trans (mem_basin_symm hc) hz
    have mem (k : ℤ) : w * g ^ k • c ∈ basin g a := by
      simpa only [smul_mul', zpow_smul_of_fixed hw] using zpow_smul_mem hwc k
    exact basin_convex (mem p) (mem q) (mono _ (zpow_smul_mem hc p) _ hz hp) (mono _ hz _ (zpow_smul_mem hc q) hq)
  -- If a fixed simple loop `x` were nearer to `a`, then `y` or `y⁻¹` would map a set of crossings of `x` with `a`
  -- into itself.
  refine ⟨lo mem_basin_self, hi mem_basin_self, fun x sx hx x₀ => not_lt.1 fun x₁ => l.one_lt.ne' ?_⟩
  rcases lt_or_gt_of_ne (show x ≠ a from fun e => outside hx (e ▸ mem_basin_self)) with h | h
  · have back : y * x ≤ x := not_lt.1 fun h => sx y (FromLeft.mem ⟨l.1, x₀, h⟩)
    have := maps fixed (fun _ _ _ hz' h => mul_le_mul_of_lt_inv h (hi hz')) (zpow_smul_mem_basin j)
      ⟨i, j, l.3.le, not_lt.1 fun h => ha.act (g ^ j) y (FromLeft.mem ⟨l.1, lo (zpow_smul_mem_basin j), h⟩)⟩
    exact eq_one_of_mapsTo (K := {z | 1 < z ∧ z < x ∧ z * a ∈ basin g a})
      ((SurfaceGroup.finite_crossings x a).subset fun z hz =>
        FromLeft.mem ⟨hz.1, hz.2.1, below hx mem_basin_self h hz.2.2⟩) ⟨l.1, x₀, this a mem_basin_self⟩
      fun z hz => ⟨one_lt_mul_of_ne (hz.2.1.trans x₁).ne', (mul_lt_mul_of_lt_inv hz.2.1 x₁).trans_le back,
        (mul_assoc y z a).symm ▸ this _ hz.2.2⟩
  · have back {x : G} (sx : Simple x) (x₀ : y < x) (x₁ : x < y⁻¹) : x ≤ y⁻¹ * x := not_lt.1 fun h =>
      sx y⁻¹ (mem_crossings.2 (.inr ⟨one_lt_mul_of_ne (by simpa using x₀.ne), h, x₁⟩))
    have := maps fixed' (fun _ hz _ _ h => mul_le_mul_of_inv_le (by simpa using (lo hz).le) h) (zpow_smul_mem_basin i)
      ⟨i, j, back (ha.act _) l.lt (hi (zpow_smul_mem_basin i)), (fromLeft_iff.1 l).2.1.le⟩
    exact inv_eq_one.1 <| eq_one_of_mapsTo (K := {z | x < z ∧ z * a ∈ basin g a})
      ((SurfaceGroup.finite_crossings x a).subset fun z hz =>
        mem_crossings.2 (.inr ⟨one_lt_of_lt (lo hz.2), above hx mem_basin_self h hz.2, hz.1⟩))
      ⟨x₁, this a mem_basin_self⟩ fun z hz =>
        ⟨(back sx x₀ x₁).trans_lt (mul_lt_mul_of_inv_le (by simpa using x₀.le) hz.1),
          (mul_assoc y⁻¹ z a).symm ▸ this _ hz.2⟩

end BraidConjugacy
