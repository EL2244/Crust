import Choiceless.Gauss
import Choiceless.LowerBound
import Choiceless.Systems
/-!
# Linear equations

Theorems 1.1 and 1.2. The systems with and without a twist belong to one grid family (`Systems.lean`), so the lower
bound for grid families applies to them (`LowerBound.lean`).
-/
namespace Choiceless

/-- The untwisted and the twisted system belong to one grid family, and only the first is solvable. -/
theorem solvability_separates (p : ℕ) [Fact (1 < p)] : SeparatesGridFamilies p Set.univ (solvableSystems p) :=
  ⟨_, fun m _ => ⟨_, inferInstance, inferInstance, systems p m, 0, point p 0, card_atoms_le,
    ⟨trivial, (untwisted p m).mem_solvableSystems_iff.2 untwisted_solvable⟩,
    ⟨trivial, mt (twisted p m).mem_solvableSystems_iff.1 twisted_unsolvable⟩⟩⟩

/-- **Theorem 1.1.** -/
theorem not_definable : NotDefinable := fun p _ definable =>
  (solvability_separates p).not_definable ⟨_, definable, fun _ _ => Iff.rfl⟩

/-- The same holds if a run that exceeds its bounds is regarded as rejecting. -/
theorem not_definable_by_cutoff : NotDefinableByCutoff := fun p _ P steps objects ⟨q, poly⟩ defines =>
  (solvability_separates p).not_accepted P steps objects q poly fun 𝔄 _ => Set.ext_iff.1 defines 𝔄

/-- **CPT does not capture polynomial time.** -/
theorem does_not_capture : DoesNotCapture := fun captures =>
  (solvability_separates 2).not_capturesOn (solvability_in_polyTime 2) (captures (linear 2))

/-- **Theorem 1.2.** -/
theorem exponential_bound : ExponentialBound := by
  refine fun p _ => ⟨⟨32 * p ^ 18, fun m hm => ?_⟩, fun P => ?_⟩
  · have : NeZero m := ⟨by omega⟩
    refine ⟨untwisted_solvable, twisted_unsolvable, rfl, ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨le_card_atoms, card_atoms_le, six_unknowns 0⟩, le_card_atoms, card_atoms_le, six_unknowns (point p 0)⟩
  · obtain ⟨ε, pos, lower_bound⟩ := lower_bound P
    refine ⟨ε, pos, fun m hm differ => ?_⟩
    have : NeZero m := ⟨by omega⟩
    -- With few objects on any member of the family, the program would give that member's answer on both systems.
    have needs (c : C₀ p m) : P.NeedsMoreThan (system c).toStructure (2 ^ (ε * m)) := by_contra fun small =>
      have same c' := (lower_bound (systems p m) c c' small).accepts
      differ ((same 0).symm.trans (same (point p 0)))
    simpa using And.intro (needs 0) (needs (point p 0))

/-- The same bound for a program that knows the order of the cells. -/
theorem exponential_bound_with_order : ExponentialBoundWithOrder := fun p _ P => by
  obtain ⟨ε, pos, lower_bound⟩ := lower_bound P
  refine ⟨ε, pos, fun m hm number differ c _ => by_contra fun small => ?_⟩
  have : NeZero m := ⟨by omega⟩
  have same c' := (lower_bound (locatedSystems p m number) c c' small).accepts
  exact differ ((same 0).symm.trans (same (point p 0)))

/-- **The bound in the abstract.** Take a grid whose side is proportional to the cube root of `N`. -/
theorem cube_root_bound : CubeRootBound := by
  intro p _ P tests
  obtain ⟨⟨C, pairs⟩, hard⟩ := exponential_bound p
  obtain ⟨ε, pos, needs⟩ := hard P
  refine ⟨ε / (2 * (C + 1 : ℕ)), by positivity, (Filter.eventually_gt_atTop C).mono fun N large => ?_⟩
  obtain ⟨m, hm, fits, side⟩ := exists_side C.succ_pos large
  obtain ⟨solvable, unsolvable, -, sizes⟩ := pairs m hm
  obtain ⟨i, run, many⟩ :=
    needs m hm (by rw [tests, tests]; exact fun h => unsolvable (h.1 solvable)) _ List.mem_cons_self
  refine ⟨untwisted p m, (sizes _ List.mem_cons_self).2.1.trans ((Nat.mul_le_mul_right _ C.le_succ).trans fits),
    i, run, lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) many⟩
  calc _ ≤ ε / (2 * (C + 1 : ℕ)) * (2 * (C + 1 : ℕ) * m) := mul_le_mul_of_nonneg_left side (by positivity)
    _ = ε * m := by field_simp

end Choiceless
