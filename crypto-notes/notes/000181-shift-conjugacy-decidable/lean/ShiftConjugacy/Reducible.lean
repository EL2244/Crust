import ShiftConjugacy.Reducible.JointGraph
import ShiftConjugacy.Reducible.Cycles
/-!
# Periodic and reducible shifts (Section 13)

Shifts that are not mixing bring no new obstruction. A shift equivalence (R, S) pairs off the irreducible components of
A and B, and the transitions between the components do not affect whether R is realizable. A component of period π is a
tower over a primitive piece of A^π, and one such piece decides the question for the component.

`RealizableOn K L A B R` says that the block of R with rows K and columns L is realizable.
-/
namespace ShiftConjugacy
open Matrix Finset Components
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ} {S : Matrix κ ι ℤ} {l π : ℕ} {v : ι} {w : κ}

/-- **Theorem 13.2.** An order isomorphism is realizable if and only if its restriction to every irreducible component
is. Steps restrict to components (`restrict_steps`). Conversely, the components of the joint graph are put together one
at a time, and `triangular` takes care of the edges between them. -/
theorem realizable_iff_components (h : NonnegEquivalence A B R S l) (hl : 0 < l) :
    RealizableBySteps A B R ↔ ∀ v w, Partner A R S v w → RealizableOn (component A v) (component B w) A B R :=
  ⟨fun r _ _ => h.realizableOn hl r, fun r => h.realizable_of_joint (h.realizableOn_joint hl r)⟩

/-- A closed path of length n at `w` gives one of length n + l at `v`, and n may be 0. -/
theorem period_dvd_of_partner (h : NonnegEquivalence A B R S l) (out : R v w ≠ 0) (back : S w v ≠ 0) :
    period A v ∣ period B w :=
  have lag : period A v ∣ l := zero_add l ▸ period_dvd (h.round_trip out (pow_zero_ne_zero B w) back)
  Nat.dvd_setGcd_iff.2 fun _ cycle => (Nat.dvd_add_left lag).1 (period_dvd (h.round_trip out cycle back))

/-- Corresponding components have the same period. -/
theorem period_of_partner (h : NonnegEquivalence A B R S l) (out : R v w ≠ 0) (back : S w v ≠ 0) :
    period B w = period A v :=
  Nat.dvd_antisymm (period_dvd_of_partner h.symm back out) (period_dvd_of_partner h out back)

/-- **The reduction in Proposition 13.1.** On a component of period π, it is enough to realize R on one piece of A^π.
Both components are towers over their pieces, and R respects the floors (`realizable_of_base`). -/
theorem realizableOn_component_of_piece (h : NonnegEquivalence A B R S l) (out : R v w ≠ 0) (back : S w v ≠ 0)
    (cycle : OnCycle A v) (hπ : period A v = π)
    (r : RealizableOn (component (A ^ π) v) (component (B ^ π) w) (A ^ π) (B ^ π) R) :
    RealizableOn (component A v) (component B w) A B R := by
  obtain ⟨p, rfl⟩ : ∃ p, π = p + 1 := Nat.exists_eq_add_of_le' (hπ ▸ cycle.period_pos)
  obtain ⟨c, hc, classesA⟩ := exists_cyclicClasses h.nonneg_A hπ
  obtain ⟨d, hd, classesB⟩ := exists_cyclicClasses h.nonneg_B ((period_of_partner h out back).trans hπ)
  refine realizable_of_base classesA classesB ?_ (fun i j edge => ?_) (by rw [component_pow, component_pow]; exact r)
  · rw [block_mul _ fun i hi k hk j a r => mem_component.2
        ⟨(reaches_of_mem hi).trans (.edge a), h.reaches r (returns_of_mem hk) back⟩,
      block_mul _ fun i hi k hk j r b => mem_component.2
        ⟨h.symm.reaches back (reaches_of_mem hi) r, (Reaches.edge b).trans (returns_of_mem hk)⟩, h.AR]
  · obtain ⟨n, path⟩ := (returns_of_mem j.2).exists_pow h.nonneg_B
    obtain ⟨m, lag⟩ := hπ ▸ zero_add l ▸ period_dvd (h.round_trip out (pow_zero_ne_zero B w) back)
    rw [hd j n path, hc i _ (h.round_trip edge path back), lag, Nat.add_mul_mod_self_left]

end ShiftConjugacy
