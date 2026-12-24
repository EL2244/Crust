import ShiftConjugacy.Reducible.Blocks
/-!
# Restriction to components (Section 13.1)

A shift equivalence pairs off the irreducible components of A and B, and restricts to each pair. Restriction takes a
step to a step and respects composition, so the restrictions of a realizable isomorphism are realizable. This is the
easy half of Theorem 13.2.
-/
namespace ShiftConjugacy.Components
open Matrix Finset
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
variable {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ} {S S' : Matrix κ ι ℤ} {l l' n : ℕ}
  {i i' v : ι} {j j' w w' : κ}

/-- The components of `v` and `w` correspond: an edge of R leads from `v` to `w`, and an edge of S leads back to the
component of `v`. -/
def Partner (A : Matrix ι ι ℤ) (R : Matrix ι κ ℤ) (S : Matrix κ ι ℤ) (v : ι) (w : κ) : Prop :=
  R v w ≠ 0 ∧ ∃ v', S w v' ≠ 0 ∧ Reaches A v' v

/-- The restriction of R to the vertices `K` and `L` is realizable. -/
abbrev RealizableOn (K : Finset ι) (L : Finset κ) (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (R : Matrix ι κ ℤ) : Prop :=
  RealizableBySteps (block K K A) (block L L B) (block K L R)

namespace NonnegEquivalence
variable (h : NonnegEquivalence A B R S l)
include h

/-- A path that goes over to B and comes back gives a path in A. -/
theorem round_trip (out : R i j ≠ 0) (path : (B ^ n) j j' ≠ 0) (back : S j' i' ≠ 0) : (A ^ (n + l)) i i' ≠ 0 := by
  rw [pow_add, ← h.RS, ← Matrix.mul_assoc, pow_intertwine h.AR]
  exact mul_entry_ne_zero (h.nonneg_R.mul (h.nonneg_B.pow n)) h.nonneg_S
    (mul_entry_ne_zero h.nonneg_R (h.nonneg_B.pow n) out path) back

theorem reaches (out : R i j ≠ 0) (path : Reaches B j j') (back : S j' i' ≠ 0) : Reaches A i i' :=
  let ⟨_, path⟩ := path.exists_pow h.nonneg_B; .of_pow (h.round_trip out path back)

/-- Every irreducible component has a partner. Go `l` times round a cycle, and factor the first `l` edges as RS. -/
theorem exists_partner (hv : OnCycle A v) : ∃ w, Partner A R S v w := by
  obtain ⟨n, hn, cycle⟩ := hv
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  have := pow_mul_ne_zero h.nonneg_A cycle l
  rw [add_mul, pow_add, Nat.succ_eq_add_one, zero_add, one_mul, ← h.RS] at this
  obtain ⟨v', first, rest⟩ := exists_middle this
  obtain ⟨w, out, back⟩ := exists_middle first
  exact ⟨w, out, v', back, .of_pow rest⟩

theorem onCycle_partner (hl : 0 < l) (p : Partner A R S v w) : OnCycle A v ∧ OnCycle B w := by
  obtain ⟨out, v', back, path⟩ := p
  obtain ⟨n, hn⟩ := path.exists_pow h.nonneg_A
  exact ⟨.of_return h.nonneg_A (by omega) (h.round_trip out (pow_zero_ne_zero B w) back) path,
    n + l, by omega, h.symm.round_trip back hn out⟩

theorem partner_reaches (p : Partner A R S v w) (out : R v j ≠ 0) : Reaches B w j :=
  let ⟨_, _, back, path⟩ := p; h.symm.reaches back path out

/-- The corresponding component depends only on R. -/
theorem partner_unique (h' : NonnegEquivalence A B R S' l') (p : Partner A R S v w) (p' : Partner A R S' v w') :
    component B w' = component B w :=
  component_eq (mem_component.2 ⟨h.partner_reaches p p'.1, h'.partner_reaches p' p.1⟩)

/-- The restrictions of R and S multiply to the restriction of RS. -/
theorem restrict_inverse (p : Partner A R S v w) :
    block (component A v) (component B w) R * block (component B w) (component A v) S =
        block (component A v) (component A v) (R * S) ∧
      block (component B w) (component A v) S * block (component A v) (component B w) R =
        block (component B w) (component B w) (S * R) := by
  obtain ⟨out, v', back, path⟩ := p
  constructor
  · exact block_mul _ fun i hi k hk j r s => mem_component.2
      ⟨h.symm.reaches back (path.trans (reaches_of_mem hi)) r, h.symm.reaches s (returns_of_mem hk) out⟩
  · exact block_mul _ fun i hi k hk j s r => mem_component.2
      ⟨h.reaches out (reaches_of_mem hi) s, (h.reaches r (returns_of_mem hk) back).trans path⟩

variable {C : Matrix μ μ ℤ} {R' : Matrix κ μ ℤ} {S' : Matrix μ κ ℤ} {z : μ}

/-- The correspondence of components respects composition. -/
theorem partner_trans (h' : NonnegEquivalence B C R' S' l') (p : Partner A R S v w) (p' : Partner B R' S' w z) :
    Partner A (R * R') (S' * S) v z := by
  obtain ⟨out, v', back, path⟩ := p
  obtain ⟨out', w', back', path'⟩ := p'
  -- The way back is an edge of S', a path in B and an edge of S. Move the path past S, using BS = SA.
  obtain ⟨n, hn⟩ := path'.exists_pow h.nonneg_B
  have := mul_entry_ne_zero (h.nonneg_B.pow n) h.nonneg_S hn back
  rw [pow_intertwine h.BS] at this
  obtain ⟨x, s, rest⟩ := exists_middle this
  exact ⟨mul_entry_ne_zero h.nonneg_R h'.nonneg_R out out', x, mul_entry_ne_zero h'.nonneg_S h.nonneg_S back' s,
    (Reaches.of_pow rest).trans path⟩

/-- So does restriction. A vertex with an edge from the first component and an edge to the third lies in the second. -/
theorem restrict_mul (h' : NonnegEquivalence B C R' S' l') (p : Partner A R S v w) (p' : Partner B R' S' w z) :
    block (component A v) (component B w) R * block (component B w) (component C z) R' =
      block (component A v) (component C z) (R * R') := by
  obtain ⟨-, v', back, path⟩ := p
  obtain ⟨-, w', back', path'⟩ := p'
  exact block_mul _ fun i hi k hk j r r' => mem_component.2
    ⟨h.symm.reaches back (path.trans (reaches_of_mem hi)) r, (h'.reaches r' (returns_of_mem hk) back').trans path'⟩

end NonnegEquivalence

/-- **Steps restrict to steps on each irreducible component.** -/
theorem restrict_steps (h : PositiveSteps A B R) : ∃ S l, 0 < l ∧ NonnegEquivalence A B R S l ∧
    ∀ v, OnCycle A v → ∃ w, Partner A R S v w ∧ PositiveSteps (block (component A v) (component A v) A)
      (block (component B w) (component B w) B) (block (component A v) (component B w) R) := by
  induction h with
  | @step _ _ _ _ _ _ A B R S hR hS hA hB =>
    have e : NonnegEquivalence A B R S 1 := by subst hA hB; exact ⟨.step R S, .mul hR hS, .mul hS hR, hR, hS⟩
    refine ⟨S, 1, one_pos, e, fun v hv => ?_⟩
    obtain ⟨w, p⟩ := e.exists_partner hv
    obtain ⟨RS, SR⟩ := e.restrict_inverse p
    exact ⟨w, p, .step (block _ _ S) (nonneg_block hR) (nonneg_block hS) (by rw [RS, hA]) (by rw [SR, hB])⟩
  | trans _ _ ih ih' =>
    obtain ⟨S, l, hl, e, ih⟩ := ih
    obtain ⟨S', l', -, e', ih'⟩ := ih'
    refine ⟨S' * S, l + l', by omega, e.trans e', fun v hv => ?_⟩
    obtain ⟨w, p, steps⟩ := ih v hv
    obtain ⟨z, p', steps'⟩ := ih' w (e.onCycle_partner hl p).2
    refine ⟨z, e.partner_trans e' p p', ?_⟩
    rw [← e.restrict_mul e' p p']
    exact .trans steps steps'

/-- The restrictions of a realizable isomorphism are realizable. -/
theorem NonnegEquivalence.realizableOn (h : NonnegEquivalence A B R S l) (hl : 0 < l) (r : RealizableBySteps A B R)
    (p : Partner A R S v w) : RealizableOn (component A v) (component B w) A B R := by
  have hv := (h.onCycle_partner hl p).1
  -- Delay R by the length of a cycle at v, so that w is still a partner.
  obtain ⟨n, cycle, steps⟩ : ∃ n, (A ^ n) v v ≠ 0 ∧ PositiveSteps A B (A ^ n * R) := by
    obtain ⟨m, hm, cycle⟩ := hv
    obtain ⟨a, steps⟩ := r
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
    refine ⟨_, pow_mul_ne_zero h.nonneg_A cycle a, ?_⟩
    rw [Nat.succ_mul, pow_add, Matrix.mul_assoc]
    exact (Steps.pow h.nonneg_A _).trans steps
  obtain ⟨S', l', -, e, restrict⟩ := restrict_steps steps
  obtain ⟨w', p', steps⟩ := restrict v hv
  have delayed := h.delay n 0
  rw [pow_zero, Matrix.one_mul] at delayed
  rw [delayed.partner_unique e ⟨mul_entry_ne_zero (h.nonneg_A.pow n) h.nonneg_R cycle p.1, p.2⟩ p'] at steps
  obtain ⟨-, v', back, path⟩ := p
  refine ⟨n, ?_⟩
  rwa [component_pow, block_mul _ fun i hi k hk j a r => mem_component.2
    ⟨(reaches_of_mem hi).trans (.of_pow a), (h.reaches r (returns_of_mem hk) back).trans path⟩]

/-! ## Powers -/

/-- A step (R, S) gives the step (R, S (RS)^n) between the powers. -/
theorem power_steps (h : PositiveSteps A B R) (n : ℕ) : PositiveSteps (A ^ (n + 1)) (B ^ (n + 1)) R := by
  induction h with
  | @step _ _ _ _ _ _ A B R S hR hS hA hB =>
    subst hA hB
    refine .step (S * (R * S) ^ n) hR (Nonneg.mul hS ((Nonneg.mul hR hS).pow n)) ?_ ?_
    · rw [← Matrix.mul_assoc, pow_succ']
    · rw [Matrix.mul_assoc, pow_intertwine (IsShiftEquivalence.step R S).AR, ← Matrix.mul_assoc, pow_succ']
  | trans _ _ ih ih' => exact .trans ih ih'

/-- A conjugacy of two shifts is a conjugacy of their powers. -/
theorem realizable_power (hA : Nonneg A) (h : RealizableBySteps A B R) (hn : 0 < n) :
    RealizableBySteps (A ^ n) (B ^ n) R := by
  obtain ⟨a, h⟩ := h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have delay := power_steps (.pow hA a) n
  exact (delay.realizable.mul_iff_right delay.isEquivalence).1 (power_steps h n).realizable

end ShiftConjugacy.Components
