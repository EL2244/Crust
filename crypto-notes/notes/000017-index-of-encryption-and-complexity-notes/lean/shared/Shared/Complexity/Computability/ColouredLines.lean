import Mathlib

/-!
# A space of coloured lines

Take many copies of the line `ℤ`, coloured with two colours in every possible way, and let `shift` move along them. The
orbits of `shift ^ m` are again coloured lines, and every colouring occurs as often as before. So `shift ^ m` is conjugate to
`shift` by a permutation that keeps the colours. This replaces the HNN extensions in the proof of the theorem of Novikov and
Boone.
-/

namespace Complexity.ColouredLines

open Function

/-- A colouring of `ℤ`. -/
abbrev Pattern : Type := ℤ → Prop

/-- A line is its colouring and the name of the copy. -/
abbrev Line : Type := Pattern × Pattern

/-- A line and a place on it. -/
abbrev Point : Type := Line × ℤ

/-- The colour of a point. -/
def colour (p : Point) : Prop := p.1.1 p.2

/-- One step along every line. -/
def shift : Equiv.Perm Point := ⟨fun p => (p.1, p.2 + 1), fun p => (p.1, p.2 - 1), fun p => by simp, fun p => by simp⟩

theorem shift_apply (p : Point) : shift p = (p.1, p.2 + 1) := rfl

theorem shift_pow (m : ℕ) (p : Point) : (shift ^ m) p = (p.1, p.2 + m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, shift_apply]; simp [add_assoc]

/-- The lines correspond to the residue classes modulo `m` on the lines, with the same colourings. -/
theorem exists_equiv_classes {m : ℕ} (pos : 0 < m) (r : ℤ) :
    ∃ E : Line ≃ Line × Fin m, ∀ j, (fun y => (E j).1.1 (m * y + (E j).2.val + r)) = j.1 := by
  let pattern (c : Line × Fin m) : Pattern := fun y => c.1.1 (m * y + c.2.val + r)
  obtain ⟨name, inj⟩ : ∃ name : Line × Fin m → Pattern, Injective name := by
    refine ⟨fun c z => if z % 3 = 0 then c.1.1 (z / 3) else if z % 3 = 1 then c.1.2 (z / 3) else z / 3 = c.2.val,
      fun c c' h => Prod.ext (Prod.ext (funext fun y => ?_) (funext fun y => ?_)) (Fin.ext ?_)⟩
    · simpa using congrFun h (3 * y)
    · simpa [show (3 * y + 1) / 3 = y by omega] using congrFun h (3 * y + 1)
    · simpa [show (3 * (c.2.val : ℤ) + 2) / 3 = c.2.val by omega] using congrFun h (3 * c.2.val + 2)
  have ne : (m : ℤ) ≠ 0 := by omega
  have fibre (π : Pattern) : Nonempty ({j : Line // j.1 = π} ≃ {c // pattern c = π}) := by
    refine Embedding.antisymm ⟨fun j => ⟨((fun z => π ((z - r) / m), j.1.2), ⟨0, pos⟩), ?_⟩, fun j j' h => ?_⟩
      ⟨fun c => ⟨(π, name c.1), rfl⟩, fun c c' h => Subtype.ext (inj (congrArg (·.1.2) h))⟩
    · simp [pattern, Int.mul_ediv_cancel_left _ ne]
    · exact Subtype.ext (Prod.ext (j.2.trans j'.2.symm) (congrArg (·.1.1.2) h))
  exact ⟨Equiv.ofFiberEquiv fun π => (fibre π).some, Equiv.ofFiberEquiv_map (g := pattern) _⟩

/-- A permutation that keeps the colours, turns one step into `m` steps, and sends a standard point to a given one. -/
theorem exists_stretch {m : ℕ} (pos : 0 < m) (L : Line) (r : ℤ) : ∃ s : Equiv.Perm Point,
    s * shift = shift ^ m * s ∧ (∀ p, colour (s p) ↔ colour p) ∧ s ((fun y => L.1 (m * y + r), L.2), 0) = (L, r) := by
  classical
  obtain ⟨E, hE, base⟩ : ∃ E : Line ≃ Line × Fin m, (∀ j, (fun y => (E j).1.1 (m * y + (E j).2.val + r)) = j.1) ∧
      E (fun y => L.1 (m * y + r), L.2) = (L, ⟨0, pos⟩) := by
    obtain ⟨E, hE⟩ := exists_equiv_classes pos r
    have same : (fun y => L.1 (m * y + r)) = (E.symm (L, ⟨0, pos⟩)).1 := by simpa using hE (E.symm (L, ⟨0, pos⟩))
    refine ⟨(Equiv.swap (fun y => L.1 (m * y + r), L.2) (E.symm (L, ⟨0, pos⟩))).trans E,
      fun j => (hE _).trans ?_, by simp⟩
    rw [Equiv.swap_apply_def]
    split_ifs with h h
    exacts [h ▸ same.symm, h ▸ same, rfl]
  let f (p : Point) : Point := ((E p.1).1, m * p.2 + (E p.1).2.val + r)
  have mpos : (0 : ℤ) < m := by omega
  have bij : Bijective f := by
    refine ⟨fun p q h => ?_, fun ⟨j, z⟩ => ?_⟩
    · obtain ⟨line, place⟩ := Prod.mk.inj h
      have hp := (E p.1).2.isLt
      have hq := (E q.1).2.isLt
      have le {y y' : ℤ} (h : m * y < m * y' + m) : y ≤ y' :=
        Int.le_of_lt_add_one (Int.lt_of_mul_lt_mul_left (by linarith) mpos.le)
      have eq : p.2 = q.2 := le_antisymm (le (by omega)) (le (by omega))
      rw [eq] at place
      exact Prod.ext (E.injective (Prod.ext line (Fin.ext (by omega)))) eq
    · have low := Int.emod_nonneg (z - r) mpos.ne'
      have high := Int.emod_lt_of_pos (z - r) mpos
      have split := Int.mul_ediv_add_emod (z - r) m
      refine ⟨(E.symm (j, ⟨((z - r) % m).toNat, by omega⟩), (z - r) / m), ?_⟩
      simp only [f, E.apply_symm_apply, Prod.mk.injEq, true_and]
      omega
  refine ⟨.ofBijective f bij, Equiv.ext fun p => ?_, fun p => (congrFun (hE p.1) p.2).to_iff, ?_⟩
  · show f (p.1, p.2 + 1) = (shift ^ m) (f p)
    rw [shift_pow]
    exact congrArg (Prod.mk _) (by dsimp only [f]; ring)
  · show f _ = _
    simp [f, base]

/-- If two progressions on a line are coloured alike, a permutation that keeps all colours takes one to the other. -/
theorem exists_transfer {m a : ℕ} (hm : 0 < m) (ha : 0 < a) (L : Line) {r b : ℤ}
    (h : ∀ y, L.1 (m * y + r) ↔ L.1 (a * y + b)) :
    ∃ s : Equiv.Perm Point, s * shift ^ m = shift ^ a * s ∧ (∀ p, colour (s p) ↔ colour p) ∧ s (L, r) = (L, b) := by
  obtain ⟨s, step, keep, base⟩ := exists_stretch hm L r
  obtain ⟨s', step', keep', base'⟩ := exists_stretch ha L b
  refine ⟨s' * s⁻¹, mul_right_cancel (b := s) ?_, fun p => ?_, ?_⟩
  · rw [mul_assoc _ _ s, ← step]
    simp [mul_assoc, step']
  · rw [Equiv.Perm.mul_apply, keep', ← keep, ← Equiv.Perm.mul_apply, mul_inv_cancel]
    rfl
  · rw [← base, ← Equiv.Perm.mul_apply, inv_mul_cancel_right, ← base']
    simp only [h]

end Complexity.ColouredLines
