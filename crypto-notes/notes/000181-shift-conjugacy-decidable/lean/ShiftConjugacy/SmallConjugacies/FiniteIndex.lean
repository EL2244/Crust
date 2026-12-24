import ShiftConjugacy.SmallConjugacies.OnePiece
import ShiftConjugacy.SmallConjugacies.AllPieces
import ShiftConjugacy.SmallConjugacies.Patterns
/-!
# The cosets of the realizable automorphisms

The paper's group Γ consists of the automorphisms that are supported in the edges of A^p. They fix every piece, and
restriction to a piece is a homomorphism. So two of them that have the same sign and class on every piece differ by a
realizable one.
-/
namespace ShiftConjugacy.Signs
open Matrix Finset Components
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A X Y X' Y' : Matrix ι ι ℤ} {p q π : ℕ} {v : ι}

/-- (X, Y) represents an element of the paper's group Γ. -/
abbrev IsFilteredAut (A : Matrix ι ι ℤ) (p : ℕ) : Matrix ι ι ℤ → Matrix ι ι ℤ → Prop :=
  IsPatternAut A p fun i j => (A ^ p) i j ≠ 0

theorem supportedIn_reaches (dvd : π ∣ p) (hX : SupportedIn (fun i j => (A ^ p) i j ≠ 0) X) :
    SupportedIn (Reaches (A ^ π)) X := by
  obtain ⟨c, rfl⟩ := dvd
  exact fun i j x => .of_pow (n := c) (by rw [← pow_mul]; exact hX i j x)

namespace Settled
variable (h : Settled A p)
include h

/-- Γ is closed under quotients. -/
theorem quotient (aut : IsFilteredAut A p X Y) (aut' : IsFilteredAut A p X' Y') :
    IsFilteredAut A p (X * Y') (X' * Y) := by
  obtain ⟨hX, hY, l, e⟩ := aut
  obtain ⟨hX', hY', l', e'⟩ := aut'
  exact ⟨fun i k g => let ⟨j, x, y⟩ := exists_middle g; h.transitive i j k (hX _ _ x) (hY' _ _ y),
    fun i k g => let ⟨j, x, y⟩ := exists_middle g; h.transitive i j k (hX' _ _ x) (hY _ _ y), l + l',
    mul_add p l l' ▸ e.trans e'.symm⟩

/-- Restriction to a piece is multiplicative. -/
theorem onPiece_mul (gap : Gap A v π) (dvd : π ∣ p) (hX : SupportedIn (Reaches (A ^ π)) X)
    (hY : SupportedIn (Reaches (A ^ π)) Y) : onPiece (A ^ p) v X * onPiece (A ^ p) v Y = onPiece (A ^ p) v (X * Y) :=
  block_mul _ (gap.component_eq h.nonneg h.pos dvd ▸ fun _ hi _ hk _ x y =>
    mem_component_of_between hi hk (hX _ _ x) (hY _ _ y))

/-- An element of Γ restricts to an automorphism of each piece. -/
theorem restrict (gap : Gap A v π) (dvd : π ∣ p) (aut : IsFilteredAut A p X Y) :
    ∃ l, IsShiftEquivalence (onPiece (A ^ p) v (A ^ π)) (onPiece (A ^ p) v (A ^ π)) (onPiece (A ^ p) v X)
      (onPiece (A ^ p) v Y) l := by
  obtain ⟨hX, hY, l, e⟩ := aut
  have ⟨c, hc⟩ := dvd
  subst hc
  have edges : SupportedIn (Reaches (A ^ π)) (A ^ π) := fun _ _ => .edge
  refine ⟨c * l, ?_, ?_, ?_, ?_⟩ <;>
    simp only [h.onPiece_mul gap dvd, supportedIn_reaches dvd hX, supportedIn_reaches dvd hY, edges,
      onPiece_pow h.nonneg h.pos gap dvd, pow_intertwine e.AR, pow_intertwine e.BS, e.RS, e.SR, mul_assoc]

/-- On one piece, Γ falls into boundedly many cosets. -/
theorem exists_cosets_on_piece (le : p ≤ q) (loop : (A ^ p) v v ≠ 0) (gap : Gap A v π) (dvd : π ∣ p) :
    ∃ coset : Matrix ι ι ℤ → Bool × Fin (obBound q), ∀ X Y X' Y', IsFilteredAut A p X Y → IsFilteredAut A p X' Y' →
      coset X = coset X' → RealizableOn (component (A ^ p) v) (component (A ^ p) v) (A ^ π) (A ^ π) (X * Y') := by
  have ⟨c, hc⟩ := dvd
  subst hc
  have : Nonempty (component (A ^ (π * c)) v) := ⟨v, self_mem_component⟩
  have short : c ≤ q := (Nat.le_mul_of_pos_left c (Nat.pos_of_mul_pos_right h.pos)).trans le
  obtain ⟨coset, same⟩ := exists_cosets (nonneg_block (h.nonneg.pow π)) (Nat.pos_of_mul_pos_left h.pos) short
    (h.transitive.onPiece_ne_zero h.nonneg h.pos loop gap)
  refine ⟨fun X => coset (onPiece _ v X), fun X Y X' Y' aut aut' eq => ?_⟩
  obtain ⟨l, e⟩ := h.restrict gap dvd aut
  obtain ⟨l', e'⟩ := h.restrict gap dvd aut'
  have := same _ _ _ _ ⟨_, l, e⟩ e' eq
  rwa [h.onPiece_mul gap dvd (supportedIn_reaches dvd aut.1) (supportedIn_reaches dvd aut'.2.1)] at this

/-- An element of Γ fixes every piece. -/
theorem fixes_piece {w : ι} (aut : IsFilteredAut A p X Y) (out : X v w ≠ 0) (back : (A ^ p * Y) w v ≠ 0) {n : ℕ}
    (hn : 0 < n) : (A ^ p) v v ≠ 0 ∧ component (A ^ (p * n)) v = component (A ^ p) v ∧
      component (A ^ (p * n)) w = component (A ^ p) v := by
  obtain ⟨x, a, y⟩ := exists_middle back
  have out : (A ^ p) v w ≠ 0 := aut.1 _ _ out
  have back : (A ^ p) w v ≠ 0 := h.transitive _ _ _ a (aut.2.1 _ _ y)
  have same {v} (loop : (A ^ p) v v ≠ 0) : component (A ^ (p * n)) v = component (A ^ p) v :=
    ((Gap.of_cycle loop).component_eq h.nonneg (Nat.mul_pos h.pos hn) (dvd_mul_right _ _)).symm
  have loop := h.transitive _ _ _ out back
  refine ⟨loop, same loop, (same (h.transitive _ _ _ back out)).trans ?_⟩
  exact component_eq (mem_component.2 ⟨.edge out, .edge back⟩)

/-- So it is realizable if its diagonal block on each piece is. -/
theorem realizable_of_pieces (aut : IsFilteredAut A p X Y) (r : ∀ v π, (A ^ p) v v ≠ 0 → Gap A v π → π ∣ p →
    RealizableOn (component (A ^ p) v) (component (A ^ p) v) (A ^ π) (A ^ π) X) : RealizableBySteps A A X := by
  have ⟨hX, hY, l, e⟩ := aut
  have pattern : IsPattern A A p fun u v => (A ^ p) (u.elim id id) (v.elim id id) ≠ 0 :=
    ⟨fun _ _ _ => h.transitive _ _ _, fun _ _ => .rfl, fun _ _ => .rfl⟩
  have signs : PositiveSigns A A X (A ^ p * Y) (p * (l + 1)) := fun v w out back => by
    obtain ⟨loop, hv, hw⟩ := h.fixes_piece aut out back l.succ_pos
    unfold onPiece onPieces
    rw [hv, hw, pow_mul, ← component_pow, eventuallyNonneg_pow (nonneg_block (h.nonneg.pow p)) l.succ_pos]
    exact (r v p loop (.of_cycle loop) dvd_rfl).eventuallyNonneg
  refine (pattern.filtered h h e hX hY).realizable_of_pieces signs fun v w out back gap _ => ?_
  obtain ⟨loop, hv, hw⟩ := h.fixes_piece aut out back l.succ_pos
  rw [hv, hw]
  exact r v _ loop gap (period_dvd loop)

end Settled
end ShiftConjugacy.Signs
