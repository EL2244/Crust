import AnyHardCode.Advice.Algorithms.Cosets
import AnyHardCode.Advice.Algorithms.StringIsomorphism
import AnyHardCode.Advice.Descent.Estimates
import AnyHardCode.LargeField.Solver.Rounding
import AnyHardCode.Tactic.ByParts

/-! # A test that tells two copies apart narrows the search

Let a test see only the orbit of its input under a subgroup `K` of small index in `H`. Then every object `y` colors the cosets of
`K`: the coset `g K` gets the value of the test at `g⁻¹ • y`. If the coloring of `x` is not constant, only a proper subgroup
preserves it. String isomorphism takes it to the coloring of any copy of `x`, and leaves a search in that subgroup.

The solver knows the values only to within 3. So it uses two colors, and draws the line between them in the middle of a gap of
more than 12 among its estimates. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Cryptography Equiv Finset PermGroups
open LargeField (IsCut)
open scoped Pointwise

section
variable {V X : Type} [Fintype V] [DecidableEq V] [Coded V] [MulAction (Perm V) X] {H K : Subgroup (Perm V)} {φ : X → ℝ} {x : X}
  {level : ℕ} {θ : Finset (Set (Perm V))} {estimate : cosets H K → ℕ}

/-- The elements of `H` that preserve the set `θ` of cosets of `K`. -/
def narrowed (H K : Subgroup (Perm V)) (θ : Finset (Set (Perm V))) : Subgroup (Perm V) where
  carrier := matching H (cosets H K) θ θ
  one_mem' := ⟨H.one_mem, by simp⟩
  mul_mem' hg hh := ⟨H.mul_mem hg.1 hh.1, fun C mem => by rw [mul_smul, hg.2 _ (invariant_cosets _ hh.1 C mem), hh.2 C mem]⟩
  inv_mem' hg := ⟨H.inv_mem hg.1, fun C mem => by rw [← hg.2 _ (invariant_cosets _ (H.inv_mem hg.1) C mem), smul_inv_smul]⟩

/-- At `x` the test `φ` lies well above the level on some cosets `θ`, and well below it on the others. -/
structure Separates (H K : Subgroup (Perm V)) (φ : X → ℝ) (x : X) (level : ℕ) (θ : Finset (Set (Perm V))) : Prop where
  nonempty : θ.Nonempty
  proper : θ ⊂ cosets H K
  above : ∀ C ∈ θ, level + 3 < φ ((pick C)⁻¹ • x)
  below : ∀ C ∈ cosets H K, C ∉ θ → φ ((pick C)⁻¹ • x) + 3 ≤ level

/-- The cosets whose estimates exceed the level. -/
def exceeding (estimate : cosets H K → ℕ) (level : ℕ) : Finset (Set (Perm V)) :=
  open Classical in ({C | level < estimate C} : Finset _).image (·.1)

omit [Coded V] in
theorem mem_exceeding {C} : C ∈ exceeding estimate level ↔ ∃ mem, level < estimate ⟨C, mem⟩ := by simp [exceeding]

theorem Separates.narrowed_lt (h : Separates H K φ x level θ) : narrowed H K θ < H := by
  obtain ⟨C, inside⟩ := h.nonempty
  obtain ⟨C', mem, outside⟩ := exists_of_ssubset h.proper
  obtain ⟨⟨g, hg, rfl⟩, g', hg', rfl⟩ := And.intro (mem_cosets.1 (h.proper.1 inside)) (mem_cosets.1 mem)
  refine lt_of_le_not_ge (fun _ => And.left) fun all => outside ?_
  simpa [mul_smul] using ((all (H.mul_mem hg' (H.inv_mem hg))).2 _ (h.proper.1 inside)).2 inside

/-- The color of a coset does not depend on its representative. -/
theorem apply_pick (blind : ∀ y, ∀ k ∈ K, φ (k • y) = φ y) (g : Perm V) (y : X) :
    φ ((pick (g • (K : Set (Perm V))))⁻¹ • y) = φ (g⁻¹ • y) := by
  obtain ⟨k, mem, same⟩ := pick_mem (Set.Nonempty.smul_set (a := g) (s := (K : Set (Perm V))) ⟨1, K.one_mem⟩)
  simpa [← same, mul_smul] using blind (g⁻¹ • y) _ (K.inv_mem mem)

/-- Distant values leave a gap among the estimates. -/
theorem exists_cut (blind : ∀ y, ∀ k ∈ K, φ (k • y) = φ y) (accurate : ∀ C, |estimate C - φ ((pick C.1)⁻¹ • x)| ≤ 3)
    (spread : ∃ g ∈ H, ∃ h ∈ H, 12 * K.relIndex H + 6 < φ (g • x) - φ (h • x)) :
    ∃ C, IsCut estimate 12 C ∧ ∃ C', estimate C < estimate C' := by
  obtain ⟨g, hg, h, hh, spread⟩ := spread
  have value (g) (mem : g ∈ H) : ∃ C, |estimate C - φ (g • x)| ≤ 3 :=
    ⟨_, by simpa only [apply_pick blind, inv_inv] using accurate ⟨_, mem_cosets.2 ⟨g⁻¹, H.inv_mem mem, rfl⟩⟩⟩
  obtain ⟨⟨high, near⟩, low, near'⟩ := And.intro (value g hg) (value h hh)
  have far : estimate low + Fintype.card (cosets H K) * 12 < estimate high := by
    rw [abs_le] at near near'
    rify [Fintype.card_coe, card_cosets]
    linarith
  by_contra! none
  exact far.not_ge (LargeField.le_of_cutsAbove_eq (filter_congr fun C _ => by grind))

/-- A gap separates the cosets. -/
theorem separates_of_gap (accurate : ∀ C, |estimate C - φ ((pick C.1)⁻¹ • x)| ≤ 3) {C : cosets H K}
    (gap : IsCut estimate 12 C ∧ ∃ C', estimate C < estimate C') :
    Separates H K φ x (estimate C + 6) (exceeding estimate (estimate C)) where
  nonempty := gap.2.elim fun C' higher => ⟨_, mem_exceeding.2 ⟨C'.2, higher⟩⟩
  proper := (ssubset_iff_of_subset fun _ mem => (mem_exceeding.1 mem).1).2 ⟨_, C.2, by simp [mem_exceeding]⟩
  above C' mem := by
    obtain ⟨mem, higher⟩ := mem_exceeding.1 mem
    have far := (gap.1 ⟨C', mem⟩).resolve_left higher.not_ge
    rify at far ⊢
    linarith [(abs_le.1 (accurate ⟨C', mem⟩)).2]
  below C' mem outside := by
    have lower := not_lt.1 fun higher => outside (mem_exceeding.2 ⟨mem, higher⟩)
    rify at lower ⊢
    linarith [(abs_le.1 (accurate ⟨C', mem⟩)).1]

/-- The estimates at a copy `h • x` show the image of `θ` under `h`, which determines `h` up to the narrowed group. -/
theorem Separates.aligns (separates : Separates H K φ x level θ) (blind : ∀ y, ∀ k ∈ K, φ (k • y) = φ y) {h : Perm V}
    (mem : h ∈ H) (accurate : ∀ C, |estimate C - φ ((pick C.1)⁻¹ • h • x)| ≤ 3) :
    (pick (matching H (cosets H K) θ (exceeding estimate level)))⁻¹ * h ∈ narrowed H K θ := by
  have image (C) (hC : C ∈ cosets H K) : h • C ∈ exceeding estimate level ↔ C ∈ θ := by
    have moved := invariant_cosets h mem C hC
    have same : φ ((pick (h • C))⁻¹ • h • x) = φ ((pick C)⁻¹ • x) := by
      obtain ⟨g, -, rfl⟩ := mem_cosets.1 hC
      rw [smul_smul h g, apply_pick blind, apply_pick blind]
      simp [mul_smul]
    have near := abs_le.1 (same ▸ accurate ⟨_, moved⟩)
    rw [mem_exceeding, exists_prop_of_true moved, ← Nat.cast_lt (α := ℝ)]
    exact ⟨fun _ => by_contra fun outside => by linarith [separates.below C hC outside],
      fun inside => by linarith [separates.above C inside]⟩
  obtain ⟨found, matches'⟩ := pick_mem (C := matching H (cosets H K) θ (exceeding estimate level)) ⟨h, mem, image⟩
  have quotient := H.mul_mem (H.inv_mem found) mem
  exact ⟨quotient, fun C hC => by rw [← matches' _ (invariant_cosets _ quotient C hC), mul_smul, smul_inv_smul, image C hC]⟩

end

/-! ## The circuits -/

variable {α : Type} {e : α → Tree} {V X J : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  [∀ a, Coded (X a)] [∀ a, MulAction (Perm (V a)) (X a)] [∀ a, Fintype (J a)] [∀ a, Coded (J a)] {O : α → Oracle}
  {H K : ∀ a, Subgroup (Perm (V a))} {x y : ∀ a, X a} {n N level : α → ℕ} {θ : ∀ a, Finset (Set (Perm (V a)))}

theorem ptime_narrowed (babai : HasStringIso e N) (hN : PBound e N) (index : ∀ a, (K a).relIndex (H a) ≤ N a) (hH : PTime e H)
    (hK : PTime e K) (hθ : PTime e θ) : PTime e fun a => narrowed (H a) (K a) (θ a) :=
  .of_coeSubgroup <| babai.ptime_matching .cosets hH (ptime_cosets hH hK (hN.of_le index)) hθ hθ (fun _ => invariant_cosets)
    fun a => card_cosets.trans_le (index a)

/-- Among polynomially many tests, one of which has distant values, the solver finds one that separates the cosets. -/
theorem finds_separation {K : ∀ a, J a → Subgroup (Perm (V a))} {test : ∀ a, J a → X a → Law (List Word × F2)}
    (action : PAction e (fun a => Perm (V a)) X) (hJ : Listed e J) (hH : PTime e H) (hK : PTime (ext e J) fun p => K p.1 p.2)
    (index : PBound (ext e J) fun p => (K p.1 p.2).relIndex (H p.1)) (hx : PTime e x) (hn : PTime e n)
    (htest : PApprox (ext (ext e J) fun p => X p.1) fun p => test p.1.1 p.1.2 p.2)
    (blind : ∀ a j y, ∀ k ∈ K a j, test a j (k • y) = test a j y)
    (spread : ∀ a, ∃ j, ∃ g ∈ H a, ∃ h ∈ H a, 12 * (K a j).relIndex (H a) + 6 <
      n a * (O a).eve.success (test a j (g • x a)) - n a * (O a).eve.success (test a j (h • x a))) :
    Finds e O fun a (s : J a × ℕ × Finset (Set (Perm (V a)))) =>
      Separates (H a) (K a s.1) (fun y => n a * (O a).eve.success (test a s.1 y)) (x a) s.2.1 s.2.2 := by
  classical
  have := hH.coeSubgroup.points
  have := ptime_cosets hH.weaken hK index
  have places : Listed e fun a => Σ j, cosets (H a) (K a j) := .sigma hJ (.coeFinset this)
  refine (finds_estimates (μ := fun a p => test a p.1 ((pick p.2.1)⁻¹ • x a)) O places (by polytime) hn).andThen
    fun e' a estimate accurate ha _ => ?_
  have : PTime (ext e' fun b => J (a b)) fun p => cosets (H (a p.1)) (K (a p.1) p.2) := this.pull _ (ha.ext_map J)
  obtain ⟨p, _, gap⟩ := PDec.exists_ptime (places.pull a ha)
    (p := fun b p => IsCut (estimate b ⟨p.1, ·⟩) 12 p.2 ∧ ∃ C, estimate b p < estimate b ⟨p.1, C⟩) (by by_parts) fun b =>
      Sigma.exists.2 <| (spread (a b)).imp fun j =>
        exists_cut (φ := fun y => n (a b) * (O (a b)).eve.success (test (a b) j y)) (fun y k mem => by rw [blind _ j y k mem])
          (accurate b ⟨j, ·⟩)
  exact PTime.finds (y := fun b => ((p b).1, estimate b (p b) + 6, exceeding (estimate b ⟨(p b).1, ·⟩) (estimate b (p b))))
    (by by_parts) fun b => separates_of_gap (accurate b ⟨(p b).1, ·⟩) (gap b)

/-- With such a test, it moves any copy into the orbit of `x` under the narrowed group. -/
theorem finds_alignment {test : ∀ a, X a → Law (List Word × F2)} (babai : HasStringIso e N) (hN : PBound e N)
    (index : ∀ a, (K a).relIndex (H a) ≤ N a) (action : PAction e (fun a => Perm (V a)) X) (hH : PTime e H) (hK : PTime e K)
    (hy : PTime e y) (hn : PTime e n) (hlevel : PTime e level) (hθ : PTime e θ) (htest : PApprox (ext e X) fun p => test p.1 p.2)
    (blind : ∀ a y, ∀ k ∈ K a, test a (k • y) = test a y)
    (separates : ∀ a, Separates (H a) (K a) (fun y => n a * (O a).eve.success (test a y)) (x a) (level a) (θ a)) :
    Finds e O fun a g => ∀ h ∈ H a, h • x a = y a → g⁻¹ * h ∈ narrowed (H a) (K a) (θ a) := by
  classical
  have := hH.coeSubgroup.points
  have points := ptime_cosets hH hK (hN.of_le index)
  refine (finds_estimates (μ := fun a (C : cosets (H a) (K a)) => test a ((pick C.1)⁻¹ • y a)) O (.coeFinset points)
    (by polytime) hn).andThen fun e' a estimate accurate ha _ => ?_
  have := hlevel.pull a ha
  have := points.pull a ha
  exact ((babai.pull a ha).ptime_matching (θ' := fun b => exceeding (estimate b) (level (a b))) .cosets (hH.pull a ha) this
    (hθ.pull a ha) (by by_parts) (fun _ => invariant_cosets) fun b => card_cosets.trans_le (index (a b))).pick.finds
    fun b h mem copy => (separates (a b)).aligns (fun y k mem => by rw [blind _ y k mem]) mem (copy ▸ accurate b)

end AnyHardCode.Advice
