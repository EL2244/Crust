import MappingClasses.Groups.Stokes
import MappingClasses.Closed.Realization.Pictures.Faces
import MappingClasses.Closed.Realization.Pictures.Quasimorphism

/-!
# The degree of a map between punctured surfaces

The winding numbers of the boundary circles around one puncture add up to the degree, whichever puncture we take. If the
surface splits into a positive and a negative part, the same holds for their absolute values. This *absolute degree* is
at most the ratio of the two Euler characteristics, because a loop around a puncture turns the same way at every edge,
and so has a high score (`Quasimorphism`).
-/

noncomputable section

namespace MappingClasses

open Equiv Finset Orbifold Triangulation

namespace Pictures

variable {Q : Triangulation} {σ : Shape} {p : ℕ → Cusp} {k : ℕ → ℤ}

variable (Q σ p) in
/-- The boundary circles that wind around the puncture under `x`. -/
def circlesAt (x : Cusp) : Finset ℕ := σ.holes.toFinset.filter fun j => Q.puncture (p j) = Q.puncture x

/-- Count the crossings with an edge that joins two punctures. -/
private theorem sum_circlesAt_eq
    (h : ∀ χ : Q.deck →* Multiplicative ℤ, ∃ Y, Spans σ (fun j => χ (loopAt Q (p j)) ^ k j) Y) (x y : Cusp) :
    ∑ j ∈ circlesAt Q σ p x, k j = ∑ j ∈ circlesAt Q σ p y, k j := by
  induction farey_connected x y with
  | refl => rfl
  | tail _ edge ih =>
    obtain ⟨χ, mul, loop⟩ := Q.exists_count_crossings edge
    obtain ⟨Y, relator, conj⟩ := h (.mk' (fun γ => .ofAdd (χ γ.1)) fun γ δ => mul _ γ.2 _ δ.2)
    rw [Shape.relator_eq_prod, ← List.prod_toFinset _ σ.nodup,
      ← prod_congr rfl fun j hj => isConj_iff_eq.1 (conj j (List.mem_toFinset.1 hj))] at relator
    have zero : ∑ j ∈ σ.holes.toFinset, k j * χ (Q.loop (p j)) = 0 := relator
    simp only [loop, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, ← sum_filter] at zero
    exact ih.trans (sub_eq_zero.1 zero).symm

/-- The degree is the same at all punctures. -/
theorem Spans.degree_eq {Y : Letter → Q.deck} (h : Spans σ (fun j => loopAt Q (p j) ^ k j) Y) (x y : Cusp) :
    ∑ j ∈ circlesAt Q σ p x, k j = ∑ j ∈ circlesAt Q σ p y, k j :=
  sum_circlesAt_eq (fun χ => ⟨_, (h.map χ).congr fun _ _ => isConj_iff_eq.2 (map_zpow ..)⟩) x y

/-- If the surface splits, the absolute degree is also the same at all punctures. -/
theorem Splits.degree_eq (h : Splits Q σ p k) (x y : Cusp) :
    ∑ j ∈ circlesAt Q σ p x, (k j).natAbs = ∑ j ∈ circlesAt Q σ p y, (k j).natAbs := by
  refine Int.natCast_inj.1 ?_
  rw [Nat.cast_sum, Nat.cast_sum]
  refine sum_circlesAt_eq (fun χ => (h fun b => cond b χ⁻¹ χ).imp fun _ spans => spans.congr fun j _ => ?_) x y
  rw [isConj_iff_eq, ← zpow_orient _ (k j), zpow_natCast]
  cases decide (k j < 0) <;> simp [orient]

/-- There is a measure of length for which a peripheral loop is as long as its number of edges. It counts the right
turns against the left turns, and does the opposite on a second copy of the surface. -/
private theorem exists_length (Q : Triangulation) : ∃ (H : Type) (_ : Group H) (R : H → ℤ) (c : Bool → Fin Q.size → H),
    IsQuasi R ∧ (∀ b, Q.IsCocycle (c b)) ∧
      ∀ b p (n : ℕ), (valence Q p * n : ℕ) ≤ R (orient b (around (c b) p) ^ n) + 1 := by
  let edge (l : (Fin Q.size × Bool) × Bool) := cond l.2 l.1.1 (Q.rev l.1.1)
  have back (l) : edge (l.1, !l.2) = Q.rev (edge l) := by obtain ⟨_, _ | _⟩ := l <;> simp [edge, Q.rev_rev]
  have read (b e) : edge (paint b (letter Q e)) = e := by unfold letter; split <;> simp [edge, paint, Q.rev_rev]
  let turn (e e' : Fin Q.size) : ℤ := (if e' = Q.next e then 1 else 0) - if e = Q.next e' then 1 else 0
  obtain ⟨R, quasi, straight⟩ := exists_isQuasi
    (t := fun l l' => if l.1.2 = l'.1.2 then cond l.1.2 1 (-1) * turn (Q.rev (edge l)) (edge l') else 0)
    (fun l l' => by cases l.1.2 <;> simp only [turn] <;> split_ifs <;> decide)
    fun l l' => by cases l.1.2 <;> cases l'.1.2 <;> simp [back, Q.rev_rev, turn]
  refine ⟨_, _, R, fun b e => .mk [paint b (letter Q e)], quasi,
    fun b e => by simp [letter_rev, signed, paint, FreeGroup.invRev], fun b p n => ?_⟩
  have right (m : ℕ) : turn (Q.rev (dart Q p m)) (dart Q p (m + 1)) = 1 := by
    have ne (e) : e ≠ Q.next (Q.next e) := fun eq => Q.next_ne e ((congrArg Q.next eq).trans (Q.next_next_next e))
    simp [turn, dart, pow_succ', ne]
  have power (x : FreeGroup (Fin Q.size × Bool)) : R (orient b x ^ n) = cond b 1 (-1) * R (x ^ n) := by
    cases b <;> simp [orient, quasi.inv]
  rw [power, ← spell_dart]
  obtain _ | N := valence Q p * n
  · simp [quasi.one]
  rw [straight _ (cond b 1 (-1)) (by cases b <;> decide) fun m => by rw [read, read, right]; simp [paint]]
  cases b <;> simp

/-- **Kneser's inequality.** The absolute degree `d` times `-χ = Q.size / 6` of the target is at most `-χ` of the
source. Circles that do not wind at all are filled in. -/
theorem Splits.degree_mul_le (h : Splits Q σ p k) {d : ℕ} (degree : ∀ x, ∑ j ∈ circlesAt Q σ p x, (k j).natAbs = d)
    {i : ℕ} (hi : i ∈ σ.holes) (ne : k i ≠ 0) :
    d * Q.size + 8 ≤ 6 * (σ.holes.toFinset.filter (k · ≠ 0)).card + 12 * σ.genus := by
  obtain ⟨H, _, R, c, quasi, hc, long⟩ := exists_length Q
  obtain ⟨Y, spans⟩ := h fun b => (hc b).hom
  have pos (x) : valence Q x ≠ 0 := (Q.valence_pos _).ne'
  have area := quasi.sum_le (a := fun j => valence Q (p j) * (k j).natAbs)
    (spans.congr fun j _ => isConj_zpow (isConj_around (hc (k j < 0)) (p j)).symm (k j))
    (fun j n => by
      rw [← zpow_orient _ (k j), inv_inv, ← pow_mul]
      exact le_trans (by push_cast; linarith) (long ..))
    (fun j zero => by simp [show k j = 0 by simpa [pos] using zero]) hi (by simp [pos, ne])
  obtain ⟨s, hs⟩ := Q.exists_isTransversal
  have edges : ∑ x ∈ s, valence Q x = Q.size := by
    have each (x : Cusp) := (exists_over_dart x).choose_spec.sum_edgesAt (n := valence Q x) rfl fun _ => 1
    simpa using (sum_congr rfl fun x _ => (each x).symm).trans (hs.sum_edgesAt fun _ => 1)
  have length : d * Q.size = ∑ j ∈ σ.holes.toFinset, valence Q (p j) * (k j).natAbs := by
    rw [← edges, mul_sum,
      sum_congr rfl fun x _ => by rw [← degree x, mul_comm, mul_sum, circlesAt, sum_filter], sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [eq_comm (a := Q.puncture (p j))]
    exact hs.sum_ite (f := fun x => valence Q x * (k j).natAbs) fun x same => by simp only [valence, dart, same]
  simpa [length, pos] using area

end Pictures

end MappingClasses
