import ShiftConjugacy.Signs.Primitive
import ShiftConjugacy.Reducible.Cycles
/-!
# Pieces

The pieces of a filtered shift equivalence of lag l are the components of A^l and of B^l that have an edge. The pieces
of v and w correspond if R v w ≠ 0 and S w v ≠ 0. We show that R and S restrict to a shift equivalence between
corresponding pieces, although their entries have both signs. The matrix on a piece is the block of A^π, where π divides
l and is a multiple of the period (`Gap A v π`). This block is primitive.
-/
namespace ShiftConjugacy.Signs
open Matrix Finset Components
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ} {S : Matrix κ ι ℤ} {l n π : ℕ}
  {i i' k v : ι} {j j' w : κ}

/-- A filtered shift equivalence over ℤ, of positive lag, between non-negative matrices. -/
structure FilteredEquivalence (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (R : Matrix ι κ ℤ) (S : Matrix κ ι ℤ) (l : ℕ) : Prop
    extends IsShiftEquivalence A B R S l where
  nonneg_A : Nonneg A
  nonneg_B : Nonneg B
  lag_pos : 0 < l
  filtered : Filtered R S

/-- The block of `M` from the piece of `v` to the piece of `w`. -/
noncomputable abbrev onPieces (a : Matrix ι ι ℤ) (b : Matrix κ κ ℤ) (v : ι) (w : κ) (M : Matrix ι κ ℤ) :=
  block (component a v) (component b w) M

/-- The diagonal block of `M` on the piece of `v`. -/
noncomputable abbrev onPiece (a : Matrix ι ι ℤ) (v : ι) (M : Matrix ι ι ℤ) := block (component a v) (component a v) M

theorem onPiece_pow (hA : Nonneg A) (hl : 0 < l) (gap : Gap A v π) (dvd : π ∣ l) (n : ℕ) :
    onPiece (A ^ l) v (A ^ π) ^ n = onPiece (A ^ l) v (A ^ (π * n)) := by
  rw [pow_mul]
  exact block_pow (gap.component_eq hA hl dvd ▸ fun _ hi _ hk _ => mem_component_of_between hi hk) n

/-- The edges of `a` form a transitive relation. -/
def TransitiveEdges (a : Matrix ι ι ℤ) : Prop := ∀ i j k, a i j ≠ 0 → a j k ≠ 0 → a i k ≠ 0

omit [Fintype ι] [DecidableEq ι] in
theorem TransitiveEdges.edge (h : TransitiveEdges A) (first : A i i' ≠ 0) (path : Reaches A i' k) : A i k ≠ 0 := by
  induction path with
  | refl => exact first
  | tail _ e ih => exact h _ _ _ ih e

omit [Fintype ι] [DecidableEq ι] in
theorem TransitiveEdges.edge' (h : TransitiveEdges A) (path : Reaches A i i') (last : A i' k ≠ 0) : A i k ≠ 0 := by
  induction path with
  | refl => exact last
  | tail _ e ih => exact ih (h _ _ _ e last)

omit [DecidableEq ι] in
theorem TransitiveEdges.mem_component (h : TransitiveEdges A) (loop : A v v ≠ 0) :
    i ∈ component A v ↔ A v i ≠ 0 ∧ A i v ≠ 0 :=
  Components.mem_component.trans ⟨fun g => ⟨h.edge loop g.1, h.edge' g.2 loop⟩, fun g => ⟨.edge g.1, .edge g.2⟩⟩

/-- A power of the block on a piece has only positive entries. -/
theorem TransitiveEdges.onPiece_ne_zero (h : TransitiveEdges (A ^ (π * n))) (hA : Nonneg A) (hl : 0 < π * n)
    (loop : (A ^ (π * n)) v v ≠ 0) (gap : Gap A v π) (i j) : (onPiece (A ^ (π * n)) v (A ^ π) ^ n) i j ≠ 0 := by
  rw [onPiece_pow hA hl gap (dvd_mul_right π n)]
  exact h.edge (h.edge' (returns_of_mem i.2) loop) (reaches_of_mem j.2)

namespace FilteredEquivalence
variable (h : FilteredEquivalence A B R S l)
include h

theorem symm : FilteredEquivalence B A S R l :=
  ⟨h.toIsShiftEquivalence.symm, h.nonneg_B, h.nonneg_A, h.lag_pos, And.symm h.filtered⟩

theorem edge (out : R i j ≠ 0) (back : S j i' ≠ 0) : (A ^ l) i i' ≠ 0 := h.RS ▸ h.filtered.1.1 i j i' out back

theorem transitive : TransitiveEdges (A ^ l) := h.RS ▸ h.filtered.1.2

/-- A path that goes over to B^l and comes back is an edge of A^l. -/
theorem round_trip (out : R i j ≠ 0) (path : Reaches (B ^ l) j j') (back : S j' i' ≠ 0) : (A ^ l) i i' ≠ 0 := by
  induction path generalizing i' with
  | refl => exact h.edge out back
  | tail _ e ih =>
    obtain ⟨x, s, r⟩ := exists_middle (h.SR ▸ e)
    exact h.transitive _ _ _ (ih s) (h.edge r back)

/-- Every vertex on a cycle lies in a piece, which corresponds to a piece of B. -/
theorem exists_partner (hv : OnCycle A v) : ∃ w, R v w ≠ 0 ∧ S w v ≠ 0 := by
  obtain ⟨n, hn, cycle⟩ := hv
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := pow_mul_ne_zero h.nonneg_A cycle l
  rw [pow_mul', pow_succ'] at this
  obtain ⟨x, first, rest⟩ := exists_middle this
  exact exists_middle (h.RS ▸ h.transitive.edge first (.of_pow rest))

variable (out : R v w ≠ 0) (back : S w v ≠ 0)
include out back

/-- A piece is primitive. -/
theorem primitive (gap : Gap A v π) (dvd : π ∣ l) : IsPrimitive (onPiece (A ^ l) v (A ^ π)) := by
  obtain ⟨n, rfl⟩ := dvd
  have nonneg : Nonneg (onPiece (A ^ (π * n)) v (A ^ π)) := nonneg_block (h.nonneg_A.pow π)
  exact ⟨nonneg, n, Nat.pos_of_mul_pos_left h.lag_pos, fun i j =>
    (nonneg.pow n i j).lt_of_ne' (h.transitive.onPiece_ne_zero h.nonneg_A h.lag_pos (h.edge out back) gap i j)⟩

theorem pow_mul_onPieces (gap : Gap A v π) (dvd : π ∣ l) (n : ℕ) :
    onPiece (A ^ l) v (A ^ π) ^ n * onPieces (A ^ l) (B ^ l) v w R =
      onPieces (A ^ l) (B ^ l) v w (A ^ (π * n) * R) := by
  rw [onPiece_pow h.nonneg_A h.lag_pos gap dvd, pow_mul]
  refine block_mul _ fun i hi k hk j a r => ?_
  have := h.round_trip r (returns_of_mem hk) back
  rw [← gap.component_eq h.nonneg_A h.lag_pos dvd] at hi ⊢
  obtain ⟨m, rfl⟩ := dvd
  exact mem_component_of_between hi self_mem_component (.of_pow a) (.of_pow (pow_mul A π m ▸ this))

theorem intertwines (gap : Gap A v π) (gap' : Gap B w π) (dvd : π ∣ l) :
    onPiece (A ^ l) v (A ^ π) * onPieces (A ^ l) (B ^ l) v w R =
      onPieces (A ^ l) (B ^ l) v w R * onPiece (B ^ l) w (B ^ π) := by
  have := h.pow_mul_onPieces out back gap dvd 1
  rw [pow_one, mul_one, pow_intertwine h.AR] at this
  refine this.trans (block_mul _ fun i hi k hk j r b => ?_).symm
  have := h.symm.round_trip back (reaches_of_mem hi) r
  rw [← gap'.component_eq h.nonneg_B h.lag_pos dvd] at hk ⊢
  obtain ⟨m, rfl⟩ := dvd
  exact mem_component_of_between self_mem_component hk (.of_pow (pow_mul B π m ▸ this)) (.edge b)

theorem mul_onPieces :
    onPieces (A ^ l) (B ^ l) v w R * onPieces (B ^ l) (A ^ l) w v S = onPiece (A ^ l) v (A ^ l) :=
  (block_mul _ fun _ hi _ hk _ r s => mem_component.2 ⟨.edge (h.symm.round_trip back (reaches_of_mem hi) r),
    .edge (h.symm.round_trip s (returns_of_mem hk) out)⟩).trans (congrArg _ h.RS)

/-- **R restricts to an equivalence between corresponding pieces.** -/
theorem restrict (gap : Gap A v π) (gap' : Gap B w π) (dvd : π ∣ l) :
    IsShiftEquivalence (onPiece (A ^ l) v (A ^ π)) (onPiece (B ^ l) w (B ^ π)) (onPieces (A ^ l) (B ^ l) v w R)
      (onPieces (B ^ l) (A ^ l) w v S) (l / π) :=
  ⟨h.intertwines out back gap gap' dvd, h.symm.intertwines back out gap' gap dvd,
    by rw [h.mul_onPieces out back, onPiece_pow h.nonneg_A h.lag_pos gap dvd, Nat.mul_div_cancel' dvd],
    by rw [h.symm.mul_onPieces back out, onPiece_pow h.nonneg_B h.lag_pos gap' dvd, Nat.mul_div_cancel' dvd]⟩

/-- Two corresponding pieces and the vertices that they reach are in the situation of `Decay`. -/
theorem topPiece : TopPiece R S (component (A ^ l) v) (univ.filter ((A ^ l) v · ≠ 0)) (component (B ^ l) w)
    (univ.filter ((B ^ l) w · ≠ 0)) := by
  have loop := h.edge out back
  refine ⟨h.RS ▸ h.nonneg_A.pow l, h.SR ▸ h.nonneg_B.pow l, fun i hi => ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [mem_filter, mem_univ, true_and, h.RS, h.SR]
  · exact h.transitive.edge loop (reaches_of_mem hi)
  · exact fun i hi j r => h.symm.round_trip back (.edge hi) r
  · exact fun j hj i s => h.round_trip out (.edge hj) s
  · exact fun i hi u hu => h.transitive.edge' (returns_of_mem hi) hu
  · exact fun j hj u hu => h.symm.transitive.edge' (returns_of_mem hj) hu
  · exact fun j hj i hi s => mem_component.2 ⟨.edge hj, .edge (h.symm.round_trip s (returns_of_mem hi) out)⟩

end FilteredEquivalence

omit [DecidableEq κ] [Fintype ι] in
/-- A positive sign is not negative. If Rx were negative on all of the piece, A^n R x would be negative at `v`. -/
theorem notNegative_of_eventuallyNonneg {K : Finset ι} {K' : Finset κ} (hA : Nonneg A) (hv : v ∈ K) (loop : A v v ≠ 0)
    (h : EventuallyNonneg (block K K A) (block K K' R)) : NotNegative R K K' := by
  intro x hx zero
  by_contra! negative
  obtain ⟨n, h⟩ := h
  have restrict : block K K' R *ᵥ (fun j => x j) = fun i : K => (R *ᵥ x) i := funext fun i =>
    (sum_coe_sort K' fun j => R i j * x j).trans (sum_subset (subset_univ _) fun j _ hj => by rw [zero j hj, mul_zero])
  have := mulVec_nonneg h (fun j => hx j) ⟨v, hv⟩
  rw [← mulVec_mulVec, restrict] at this
  have power := (nonneg_block hA (K := K) (L := K)).pow n
  have returns := loop_pow_ne_zero (A := block K K A) (v := ⟨v, hv⟩) (nonneg_block hA) loop n
  exact this.not_gt (sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos (power _ i) (negative i i.2).le)
    ⟨⟨v, hv⟩, mem_univ _, mul_neg_of_pos_of_neg ((power _ _).lt_of_ne' returns) (negative v hv)⟩)

omit [DecidableEq ι] in
/-- Induction from the bottom of a graph upward. -/
theorem induction_below (A : Matrix ι ι ℤ) {P : ι → Prop}
    (step : ∀ v, (∀ i, A v i ≠ 0 → i ∉ component A v → P i) → P v) (v : ι) : P v := by
  induction v using (InvImage.wf (fun v => {i | Reaches A v i}) wellFounded_lt).induction with | _ v ih => ?_
  exact step v fun i edge out =>
    ih i ⟨fun _ => (Reaches.edge edge).trans, fun sub => out (mem_component.2 ⟨.edge edge, sub Reaches.refl⟩)⟩

end ShiftConjugacy.Signs
