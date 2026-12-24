import MappingClasses.Pieces.Iterate
import MappingClasses.Cover.Lifts

/-!
# Going around orbits

These are the two steps of Lemma 7.7 that do not involve the surface. A conjugator between first-return maps is carried
around the orbit of its piece, and twists that sum to zero along each orbit of curves are passed along until they
cancel.
-/

noncomputable section

namespace MappingClasses

open Equiv Finset

/-- A function `d` that sums to zero around every cycle of `τ` has the form `z - z ∘ τ`. If `d` is the same on both
sides of each curve, then `z` can be chosen so too. We let `z x` be the largest partial sum along the orbit of `x`. -/
theorem exists_potential_of_sum_eq_zero {α : Type*} {τ : Perm α} {opp : α → α} {d : α → ℤ}
    (comm : ∀ x (j : ℕ), (τ ^ j) (opp x) = opp ((τ ^ j) x)) (symm : ∀ x, d (opp x) = d x)
    (zero : ∀ x, ∃ q, 0 < q ∧ (τ ^ q) x = x ∧ ∑ j ∈ range q, d ((τ ^ j) x) = 0) :
    ∃ z : α → ℤ, ∀ x, z (opp x) = z x ∧ z x = d x + z (τ x) := by
  let S (x : α) (k : ℕ) : ℤ := ∑ j ∈ range k, d ((τ ^ j) x)
  have add (x : α) (m k : ℕ) : S x (m + k) = S x m + S ((τ ^ m) x) k := by
    simp only [S, sum_range_add]
    simp only [add_comm m, pow_add, Perm.mul_apply]
  have (x : α) : ∃ z, IsGreatest (Set.range (S x)) z := by
    obtain ⟨q, pos, back, sum⟩ := zero x
    have periodic : Function.Periodic (S x) q := fun k => by rw [add_comm, add, back, show S x q = 0 from sum, zero_add]
    obtain ⟨m, -, max⟩ := exists_max_image (range q) (S x) ⟨0, mem_range.2 pos⟩
    exact ⟨_, ⟨m, rfl⟩, Set.forall_mem_range.2 fun k => periodic.map_mod_nat k ▸ max _ (mem_range.2 (k.mod_lt pos))⟩
  let z (x : α) : ℤ := Classical.epsilon (IsGreatest (Set.range (S x)))
  have spec (x : α) : IsGreatest (Set.range (S x)) (z x) := Classical.epsilon_spec (this x)
  refine ⟨z, fun x => ⟨by simp only [z, S, comm, symm], ?_⟩⟩
  have succ (k : ℕ) : S x (1 + k) = d x + S (τ x) k := by rw [add]; simp [S]
  obtain ⟨q, pos, back, sum⟩ := zero x
  obtain ⟨k, hk⟩ := (spec x).1
  obtain ⟨l, hl⟩ := (spec (τ x)).1
  refine le_antisymm ?_ (hl ▸ (spec x).2 ⟨_, succ l⟩)
  have around := succ (q + k - 1)
  rw [show 1 + (q + k - 1) = q + k by omega, add, back, show S x q = 0 from sum, hk] at around
  have := (spec (τ x)).2 ⟨q + k - 1, rfl⟩
  omega

namespace Dissection

variable {D D' : Dissection} {η : Fin D.ends ≃ Fin D'.ends} {i : Fin D.count} {j : Fin D'.count} {u : Perm Cusp}

/-- The class `u` from the piece `i` to the piece `j` induces `η` on the ends. -/
structure InducesOnEnds (D D' : Dissection) (η : Fin D.ends → Fin D'.ends) (i : Fin D.count) (j : Fin D'.count)
    (u : Perm Cusp) : Prop where
  isLift : IsLift (D.piece i) (D'.piece j) u
  ends : ∀ x, D.pieceOf x = i → D'.pieceOf (η x) = j ∧ D'.puncture (η x) = (D'.piece j).puncture (u (D.cusp x))

theorem InducesOnEnds.pieceOf_eq_iff (h : InducesOnEnds D D' η i j u) (valid : D.Valid) (valid' : D'.Valid)
    (x : Fin D.ends) : D'.pieceOf (η x) = j ↔ D.pieceOf x = i := by
  refine ⟨fun hx => ?_, fun hx => (h.ends x hx).1⟩
  obtain ⟨y, ⟨hy, name⟩, -⟩ := valid.existsUnique_end i (u⁻¹ (D'.cusp (η x)))
  subst hy hx
  obtain ⟨same, name'⟩ := h.ends y rfl
  rw [h.isLift.puncture_eq_iff.2 name] at name'
  rw [η.injective (valid'.end_ext same (by simpa [puncture] using name'))]

/-- The two pieces have the same period, by condition (i). -/
theorem InducesOnEnds.period_eq (h : InducesOnEnds D D' η i j u) (valid : D.Valid) (valid' : D'.Valid)
    (act : ∀ x, η (D.act x) = D'.act (η x)) : D'.period j = D.period i := by
  obtain ⟨x, rfl⟩ := valid.pieceOf_surjective i
  have (n : ℕ) : (D'.next ^ n) j = D'.pieceOf (η ((D.act ^ n) x)) := by
    induction n with
    | zero => exact (h.ends x rfl).1.symm
    | succ n ih => simp only [pow_succ', Perm.mul_apply, ih, act, valid'.pieceOf_act]
  refine (D'.isLeast_period j).unique ?_
  simpa only [this, h.pieceOf_eq_iff valid valid', valid.pieceOf_act_pow] using D.isLeast_period (D.pieceOf x)

/-- The two classes carry a class between pieces one step along their orbits. -/
theorem InducesOnEnds.next (h : InducesOnEnds D D' η i j u) (valid : D.Valid) (valid' : D'.Valid)
    (act : ∀ x, η (D.act x) = D'.act (η x)) :
    InducesOnEnds D D' η (D.next i) (D'.next j) ((D'.map j).1 * u * (D.map i).1⁻¹) := by
  have lift := ((valid'.isLift j).mul h.isLift).mul (valid.isLift i).inv
  refine ⟨lift, fun x hx => ?_⟩
  obtain ⟨x, rfl⟩ := D.act.surjective x
  obtain rfl : D.pieceOf x = i := D.next.injective ((valid.pieceOf_act x).symm.trans hx)
  obtain ⟨rfl, name⟩ := h.ends x rfl
  have moved := valid.puncture_act x
  rw [puncture, hx] at moved
  rw [act, valid'.puncture_act, lift.puncture_eq_iff.2 moved, (valid'.isLift _).puncture_eq_iff.2 name]
  exact ⟨valid'.pieceOf_act _, by simp⟩

/-- Each orbit of pieces can be numbered from a first piece. -/
theorem exists_first_pieces (D : Dissection) : ∃ (first : Fin D.count → Fin D.count) (k : Fin D.count → ℕ),
    ∀ i, first (D.next i) = first i ∧ k i < D.period (first i) ∧ (D.next ^ k i) (first i) = i := by
  let first (i : Fin D.count) : Fin D.count := (Quotient.mk (Perm.SameCycle.setoid D.next) i).out
  choose n hn using fun i => Perm.SameCycle.exists_nat_pow_eq (Quotient.mk_out (s := Perm.SameCycle.setoid D.next) i)
  refine ⟨first, fun i => n i % D.period (first i), fun i =>
    ⟨?_, Nat.mod_lt _ (D.period_pos _), (D.next_pow_mod_period ..).trans (hn i)⟩⟩
  exact congrArg Quotient.out (Quotient.sound (Perm.SameCycle.refl D.next i).apply_left)

/-- A matching of the ends is induced by classes between the pieces that conjugate all the restrictions at once. -/
theorem IsMatching.exists_conjugators (h : D.IsMatching D' η) (valid : D.Valid) (valid' : D'.Valid) :
    ∃ (σ : Fin D.count → Fin D'.count) (ψ : Fin D.count → Perm Cusp), ∀ i, InducesOnEnds D D' η i (σ i) (ψ i) ∧
      ψ (D.next i) * (D.map i).1 * ((D'.map (σ i)).1 * ψ i)⁻¹ ∈ (D'.piece (σ (D.next i))).deck := by
  choose σ ψ conj ends using h.iso
  have start (i) : InducesOnEnds D D' η i (σ i) (ψ i) := ⟨(conj i).isLift, ends i⟩
  -- The paper's `f'ⁿ ψ f⁻ⁿ`, on the `n`-th image of the piece `i`.
  let carried (i : Fin D.count) (n : ℕ) : Perm Cusp := (D'.iterate (σ i) n).1 * ψ i * (D.iterate i n).1⁻¹
  have succ (i n) : carried i (n + 1) =
      (D'.map ((D'.next ^ n) (σ i))).1 * carried i n * (D.map ((D.next ^ n) i)).1⁻¹ := by
    simp [carried, iterate_succ, mul_assoc]
  have induces (i n) : InducesOnEnds D D' η ((D.next ^ n) i) ((D'.next ^ n) (σ i)) (carried i n) := by
    induction n with
    | zero => simpa [carried, iterate_zero] using start i
    | succ n ih => simpa only [succ, pow_succ', Perm.mul_apply] using ih.next valid valid' h.act
  have comm (i) (n : ℕ) : (D'.next ^ n) (σ i) = σ ((D.next ^ n) i) := by
    obtain ⟨x, hx⟩ := valid.pieceOf_surjective ((D.next ^ n) i)
    rw [← ((induces i n).ends x hx).1, (ends _ x hx).1]
  have period (i) := (start i).period_eq valid valid' h.act
  obtain ⟨first, k, spec⟩ := D.exists_first_pieces
  refine ⟨σ, fun i => carried (first i) (k i), fun i => ?_⟩
  obtain ⟨same, lt, here⟩ := spec i
  obtain ⟨-, lt', there⟩ := spec (D.next i)
  refine ⟨by simpa only [comm, here] using induces (first i) (k i), ?_⟩
  have step : (D.next ^ (k i + 1)) (first i) = D.next i := by rw [pow_succ', Perm.mul_apply, here]
  rw [same] at lt' there
  suffices carried (first i) (k (D.next i)) * (carried (first i) (k i + 1))⁻¹ ∈ (D'.piece (σ (D.next i))).deck by
    simpa only [succ, comm, here, same, mul_inv_rev, inv_inv, mul_assoc] using this
  obtain lt | last := (Nat.succ_le_of_lt lt).lt_or_eq
  · rw [D.next_pow_inj _ lt' lt (there.trans step.symm), mul_inv_cancel]
    exact one_mem _
  · -- Back at the first piece, the first-return maps are conjugate.
    rw [← Nat.succ_eq_add_one, last] at step ⊢
    rw [D.next_pow_period] at step
    rw [D.next_pow_inj _ lt' (D.period_pos _) (there.trans step.symm), ← step]
    simpa [carried, iterate_zero, firstReturn, period, mul_assoc] using (conj (first i)).mem

end Dissection

end MappingClasses
