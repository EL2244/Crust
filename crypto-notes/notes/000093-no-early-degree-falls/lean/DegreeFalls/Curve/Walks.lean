import DegreeFalls.Curve.Steps

/-!
# No walk through transcendental points closes up (Lemma 6.2)

The points of a walk generate a function field in one variable. By induction, this field can be expanded in power
series at any point that stays away from the simple poles of the colours other than the next one. Expanding at the
simple pole of the next colour shows that the equation of the next step is irreducible. So the next point is not in the
field, and in particular it is new. Since all solutions of that equation are then conjugate, an expansion of the longer
walk is found by stepping backwards from its end.
-/

namespace DegreeFalls.Curve
open Function Polynomial
open scoped PowerSeries LaurentSeries

variable {K L : Type} [Field K] [Field L] [Algebra 𝔽₂ K] {k : Colour → ℕ} {χ : Colour}

variable (K) in
/-- The field `L` embeds in the Laurent series so that its element `g` becomes any given transcendental point that
avoids the simple poles of the colours other than `χ`. -/
def Expands (χ : Colour) (g : L) : Prop :=
  ∀ w : K⸨X⸩, Transcendental 𝔽₂ w → AvoidsPoles χ w → ∃ h : L →+* K⸨X⸩, h g = w

/-- The rational functions can be evaluated at any transcendental point. -/
private theorem exists_evaluation {w : K} (hw : Transcendental 𝔽₂ w) : ∃ h : RatFunc 𝔽₂ →+* K, h .X = w :=
  ⟨(algebraMap _ K).comp (RatFunc.algEquivOfTranscendental w hw).toRingHom, RatFunc.algEquivOfTranscendental_X w hw⟩

private theorem transcendental_uniformizer : Transcendental 𝔽₂ ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) := by
  simpa using ((transcendental_X K).restrictScalars (algebraMap 𝔽₂ K).injective).ringHom_of_comp_eq (RingHom.id 𝔽₂)
    (algebraMap K[X] K⸨X⸩) surjective_id (algebraMap_hahnSeries_injective ℤ) (RingHom.ext_zmod _ _)

/-- The equation of the next step is irreducible, as one sees by expanding at the simple pole of its colour. -/
theorem Expands.irreducible {g : L} (expands : Expands K χ g) {n : ℕ} (hn : 0 < n) :
    Irreducible (stepPoly n (coord χ g)) := by
  obtain ⟨w, pole⟩ := (coord_bijective χ).2 ((PowerSeries.X : K⟦X⟧) : K⸨X⸩)
  obtain ⟨h, rfl⟩ := expands w ((transcendental_coord_iff (χ := χ)).1 (pole ▸ transcendental_uniformizer))
    ⟨PowerSeries.X, by simp, pole⟩
  exact irreducible_stepPoly hn h ((map_coord h χ g).trans pole)

/-- If the equation is irreducible, then there is one generic step from `g`, of which every step is an image. -/
theorem exists_generic_step (hk : 2 ≤ k χ) {g : L} (irreducible : Irreducible (stepPoly (k χ - 1) (coord χ g))) :
    ∃ (L' : Type) (_ : Field L') (g' : L'), ∀ (Ω : Type) [Field Ω] [CharP Ω 2] [Algebra 𝔽₂ Ω] (h : L →+* Ω) (w' : Ω),
      Transcendental 𝔽₂ (h g) → w' ≠ h g → phi k χ w' = phi k χ (h g) →
        ∃ h' : L' →+* Ω, Set.range h ⊆ Set.range h' ∧ h' g' = w' := by
  have := Fact.mk irreducible
  obtain ⟨g', hg'⟩ := (coord_bijective χ).2 (AdjoinRoot.root (stepPoly (k χ - 1) (coord χ g)))⁻¹
  refine ⟨_, inferInstance, g', fun Ω _ _ _ h w' generic moves same => ?_⟩
  have root : (stepPoly (k χ - 1) (coord χ g)).eval₂ h (coord χ w')⁻¹ = 0 := by
    rw [← eval_map, map_stepPoly, map_coord, eval_stepPoly hk generic moves same]
  refine ⟨AdjoinRoot.lift h _ root, Set.range_subset_iff.2 fun a => ⟨AdjoinRoot.of _ a, AdjoinRoot.lift_of root⟩,
    (coord_bijective χ).1 ?_⟩
  rw [← map_coord, hg', map_inv₀, AdjoinRoot.lift_root, inv_inv]

variable [CharP K 2]

/-- A step leaves the field of the walk so far, because its equation is irreducible of degree at least `2`. -/
theorem Expands.notMem_range (hk : 3 ≤ k χ) {g : L} (expands : Expands K χ g) (f : L →+* K)
    (generic : Transcendental 𝔽₂ (f g)) {u' : K} (moves : u' ≠ f g) (same : phi k χ u' = phi k χ (f g)) :
    u' ∉ Set.range f := by
  rintro ⟨a, rfl⟩
  have root : (stepPoly (k χ - 1) (coord χ g)).IsRoot (coord χ a)⁻¹ := by
    rw [← isRoot_map_iff f.injective, map_stepPoly, map_inv₀, map_coord, map_coord]
    exact eval_stepPoly (by omega) generic moves same
  exact (expands.irreducible (by omega)).not_isRoot_of_natDegree_ne_one (by rw [natDegree_stepPoly]; omega) root

variable [IsAlgClosed K]

/-- The first `j` steps of a walk lie in a field that can be expanded in power series at the end of the walk. -/
theorem IsWalk.exists_field (hk : ∀ χ, Odd (k χ) ∧ 3 ≤ k χ) {χ : ℕ → Colour} {u : ℕ → K} (walk : IsWalk (phi k) χ u)
    (generic : ∀ j, Transcendental 𝔽₂ (u j)) (j : ℕ) :
    ∃ (L : Type) (_ : Field L) (f : L →+* K) (g : L), (∀ i ≤ j, u i ∈ Set.range f) ∧ f g = u j ∧ Expands K (χ j) g := by
  induction j with
  | zero =>
    obtain ⟨f, hf⟩ := exists_evaluation (generic 0)
    exact ⟨_, inferInstance, f, _, fun i hi => Nat.le_zero.1 hi ▸ ⟨_, hf⟩, hf, fun _ hw _ => exists_evaluation hw⟩
  | succ j ih =>
    obtain ⟨L, _, f, g, earlier, last, expands⟩ := ih
    obtain ⟨odd, large⟩ := hk (χ j)
    obtain ⟨L', _, g', step⟩ := exists_generic_step (k := k) (by omega) (expands.irreducible (by omega))
    obtain ⟨f', sub, next⟩ := step K f (u (j + 1)) (last ▸ generic j) (last ▸ walk.moves j) (last ▸ walk.same_value j)
    refine ⟨L', inferInstance, f', g', fun i hi => ?_, next, fun w' hw' avoids' => ?_⟩
    · obtain hi | rfl := Nat.le_succ_iff.1 hi
      exacts [sub (earlier i hi), ⟨g', next⟩]
    · obtain ⟨w, avoids, moves, same⟩ := avoids'.exists_step_back odd large hw' (walk.turns j)
      have hw := transcendental_of_phi_eq (by omega) hw' same.symm
      obtain ⟨h, rfl⟩ := expands w hw avoids
      exact (step _ h w' hw moves same).imp fun _ => And.right

/-- **Lemma 6.2.** A walk from a transcendental point never returns to a point that it has visited. -/
theorem IsWalk.injective (hk : ∀ χ, Odd (k χ) ∧ 3 ≤ k χ) {χ : ℕ → Colour} {u : ℕ → K} (walk : IsWalk (phi k) χ u)
    (start : Transcendental 𝔽₂ (u 0)) : Injective u := by
  have generic (j : ℕ) : Transcendental 𝔽₂ (u j) := by
    induction j with
    | zero => exact start
    | succ j ih => exact transcendental_of_phi_eq (Nat.le_of_succ_le (hk _).2) ih (walk.same_value j)
  refine .of_lt_imp_ne fun i j lt eq => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt lt)
  obtain ⟨L, _, f, g, earlier, last, expands⟩ := walk.exists_field hk generic j
  exact expands.notMem_range (hk _).2 f (last ▸ generic j) (last ▸ walk.moves j) (last ▸ walk.same_value j)
    (eq ▸ earlier i (Nat.le_of_lt_succ lt))

end DegreeFalls.Curve
