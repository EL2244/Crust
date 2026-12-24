import BraidConjugacy.Circle.FirstCrossing

/-!
# Basins

A homeomorphism `g` moves each loop steadily up or down the circle, or fixes it. The loops that lie between two iterates
of `a` form the basin of `a`. For a pseudo-Anosov braid, the ends of a basin are a leaf of the repelling lamination and
a leaf of the attracting one. We never need these limits, only the iterates that approach them.
-/

noncomputable section

namespace BraidConjugacy

variable {G Γ : Type*} [Group G] [LinearOrder G] [Group Γ] [MulDistribMulAction Γ G] {g γ : Γ} {a b x y z r s u : G}

/-- The loops that lie between two iterates of `a`. -/
def basin (g : Γ) (a : G) : Set G := {x | ∃ i j : ℤ, g ^ i • a ≤ x ∧ x ≤ g ^ j • a}

/-- `x` lies above the basin of `a`. -/
def Above (g : Γ) (a x : G) : Prop := ∀ i : ℤ, g ^ i • a < x

/-- The iterates of `b` come down to the limit that the iterates of `a` go up to. -/
structure Adjacent (g : Γ) (a b : G) : Prop where
  above : Above g a b
  tendsto : ∀ x, Above g a x → ∃ t : ℕ, g ^ (t : ℤ) • b < x

omit [LinearOrder G] in
theorem zpow_smul_zpow (g : Γ) (i j : ℤ) (a : G) : g ^ i • g ^ j • a = g ^ (i + j) • a := by rw [zpow_add, mul_smul]

omit [LinearOrder G] in
theorem smul_zpow_smul (g : Γ) (i : ℤ) (a : G) : g • g ^ i • a = g ^ (i + 1) • a := by
  rw [add_comm, ← zpow_smul_zpow, zpow_one]

omit [LinearOrder G] in
theorem zpow_smul_smul (g : Γ) (i : ℤ) (a : G) : g ^ i • g • a = g ^ (i + 1) • a := by
  rw [← zpow_smul_zpow, zpow_one]

omit [LinearOrder G] in
theorem zpow_smul_of_fixed (h : g • a = a) (i : ℤ) : g ^ i • a = a := MulAction.mem_fixedBy_zpow h i

theorem zpow_smul_mem_basin (i : ℤ) : g ^ i • a ∈ basin g a := ⟨i, i, le_rfl, le_rfl⟩

theorem mem_basin_self : a ∈ basin g a := by simpa using zpow_smul_mem_basin (g := g) (a := a) 0

theorem basin_convex (hx : x ∈ basin g a) (hz : z ∈ basin g a) (h : x ≤ y) (h' : y ≤ z) : y ∈ basin g a :=
  let ⟨i, _, hi, _⟩ := hx
  let ⟨_, j, _, hj⟩ := hz
  ⟨i, j, hi.trans h, h'.trans hj⟩

theorem basin_inv : basin g⁻¹ a = basin g a := Set.ext fun _ =>
  ⟨fun ⟨i, j, h⟩ => ⟨-i, -j, by simpa using h⟩, fun ⟨i, j, h⟩ => ⟨-i, -j, by simpa using h⟩⟩

theorem Above.lt (h : Above g a y) (hx : x ∈ basin g a) : x < y := let ⟨_, j, _, hj⟩ := hx; hj.trans_lt (h j)

theorem mem_basin_or_above (hx : x ∈ basin g a) (h : x ≤ y) : y ∈ basin g a ∨ Above g a y :=
  or_iff_not_imp_left.2 fun hy i => not_le.1 fun h' => hy (basin_convex hx (zpow_smul_mem_basin i) h h')

variable [PreservesOrder Γ G]

theorem strictMono_iterates (h : a < g • a) : StrictMono fun i : ℤ => g ^ i • a :=
  strictMono_int_of_lt_succ fun i => by simpa only [zpow_smul_smul] using (act_lt_act (g ^ i)).2 h

theorem iterate_le (h : a < g • a) {i j : ℤ} (hij : i ≤ j) : g ^ i • a ≤ g ^ j • a :=
  (strictMono_iterates h).monotone hij

theorem lt_inv_smul (h : g • a < a) : a < g⁻¹ • a := by simpa using (act_lt_act g⁻¹).2 h

theorem iterate_ge (h : g • a ≤ a) {i j : ℤ} (hij : i ≤ j) : g ^ j • a ≤ g ^ i • a :=
  antitone_int_of_succ_le (f := (g ^ · • a)) (fun i => by rwa [← zpow_smul_smul, act_le_act]) hij

theorem injective_iterates (h : g • a ≠ a) : Function.Injective fun i : ℤ => g ^ i • a := by
  rcases lt_or_gt_of_ne h with h | h
  · exact fun i j e => neg_injective ((strictMono_iterates (lt_inv_smul h)).injective (by simpa using e))
  · exact (strictMono_iterates h).injective

/-- A loop with a finite orbit is fixed. -/
theorem fixed_of_finite {K : Set G} (hK : K.Finite) (h : ∀ t : ℕ, g ^ (t : ℤ) • a ∈ K) : g • a = a :=
  by_contra fun hn => Set.infinite_of_injective_forall_mem ((injective_iterates hn).comp Nat.cast_injective) h hK

/-- A homeomorphism that fixes two loops fixes their crossings. -/
theorem fixed_of_mem_crossings [SurfaceGroup G] (hr : γ • r = r) (hs : γ • s = s) (hu : u ∈ crossings r s) :
    γ • u = u :=
  fixed_of_finite (SurfaceGroup.finite_crossings r s) fun t => by
    simpa only [zpow_smul_of_fixed hr, zpow_smul_of_fixed hs] using (act_mem_crossings (γ ^ (t : ℤ))).2 hu

theorem zpow_smul_mem (h : x ∈ basin g a) (t : ℤ) : g ^ t • x ∈ basin g a :=
  let ⟨i, j, hi, hj⟩ := h
  ⟨t + i, t + j, by rwa [← zpow_smul_zpow, act_le_act], by rwa [← zpow_smul_zpow, act_le_act]⟩

theorem mem_basin_symm (h : x ∈ basin g a) : a ∈ basin g x :=
  let ⟨i, j, hi, hj⟩ := h
  ⟨-j, -i, by simpa using (act_le_act (g ^ (-j))).2 hj, by simpa using (act_le_act (g ^ (-i))).2 hi⟩

theorem mem_basin_trans (h : x ∈ basin g a) (h' : y ∈ basin g x) : y ∈ basin g a :=
  let ⟨i, j, hi, hj⟩ := h'
  basin_convex (zpow_smul_mem h i) (zpow_smul_mem h j) hi hj

theorem act_mem_basin (γ : Γ) (h : x ∈ basin g a) : γ • x ∈ basin (γ * g * γ⁻¹) (γ • a) :=
  let ⟨i, j, h⟩ := h
  ⟨i, j, by simpa only [conj_zpow, mul_smul, inv_smul_smul, act_le_act] using h⟩

/-- Each loop of the basin lies between two consecutive iterates. -/
theorem exists_floor (h : a < g • a) (hx : x ∈ basin g a) : ∃ i : ℤ, g ^ i • a ≤ x ∧ x < g ^ (i + 1) • a := by
  obtain ⟨i, j, hi, hj⟩ := hx
  obtain ⟨k, hk, last⟩ := Int.exists_greatest_of_bdd (P := fun k => g ^ k • a ≤ x)
    ⟨j, fun _ hk => (strictMono_iterates h).le_iff_le.1 (hk.trans hj)⟩ ⟨i, hi⟩
  exact ⟨k, hk, not_le.1 fun le => (last _ le).not_gt (lt_add_one k)⟩

/-- All the loops of a basin move in the same direction. -/
theorem lt_smul_of_mem_basin (h : a < g • a) (hx : x ∈ basin g a) : x < g • x :=
  let ⟨i, hi, hi'⟩ := exists_floor h hx
  hi'.trans_le (by rwa [← smul_zpow_smul, act_le_act])

theorem smul_lt_of_mem_basin (h : g • a < a) (hx : x ∈ basin g a) : g • x < x := by
  simpa using (act_lt_act g).2 (lt_smul_of_mem_basin (lt_inv_smul h) (by rwa [basin_inv]))

/-! ## Adjacent basins -/

theorem Above.zpow_smul (h : Above g a x) (t : ℤ) : Above g a (g ^ t • x) := fun i => by
  simpa only [zpow_smul_zpow, add_sub_cancel] using (act_lt_act (g ^ t)).2 (h (i - t))

theorem Adjacent.smul_lt (h : Adjacent g a b) : g • b < b := by
  obtain ⟨t, ht⟩ := h.tendsto b h.above
  refine not_le.1 fun h' => ht.not_ge ?_
  rcases h'.eq_or_lt with e | h'
  · rw [zpow_smul_of_fixed e.symm]
  · simpa using iterate_le h' (Int.natCast_nonneg t)

/-- No loop lies between two adjacent basins. -/
theorem Adjacent.mem_basin (h : Adjacent g a b) (hx : Above g a x) (hb : x ≤ b) : x ∈ basin g b :=
  let ⟨_, ht⟩ := h.tendsto x hx
  basin_convex (zpow_smul_mem_basin _) mem_basin_self ht.le hb

/-- Adjacency depends only on the two basins. -/
theorem Adjacent.of_mem_basin (h : Adjacent g a b) (hx : x ∈ basin g a) (hy : y ∈ basin g b) : Adjacent g x y := by
  obtain ⟨i, j, hi, hj⟩ := hy
  refine ⟨fun k => ((h.above.zpow_smul i).lt (zpow_smul_mem hx k)).trans_le hi, fun z hz => ?_⟩
  obtain ⟨t, ht⟩ := h.tendsto (g ^ (-j) • z) fun k =>
    (hz.zpow_smul _).lt (zpow_smul_mem (mem_basin_symm hx) k)
  refine ⟨t, ((act_le_act _).2 hj).trans_lt ?_⟩
  rw [zpow_smul_zpow, add_comm, ← zpow_smul_zpow]
  simpa using (act_lt_act (g ^ j)).2 ht

theorem Adjacent.act (h : Adjacent g a b) (hγ : Commute γ g) : Adjacent g (γ • a) (γ • b) := by
  have swap (i : ℤ) (x : G) : g ^ i • γ • x = γ • g ^ i • x := by rw [← mul_smul, ← mul_smul, (hγ.zpow_right i).eq]
  refine ⟨fun i => by simpa only [swap, act_lt_act] using h.above i, fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, x = γ • y := ⟨γ⁻¹ • x, by simp⟩
  simpa only [swap, act_lt_act] using h.tendsto y fun i => by simpa only [swap, act_lt_act] using hx i

end BraidConjugacy
