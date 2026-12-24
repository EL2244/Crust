import ShiftConjugacy.SmallConjugacies.Obstructed
import ShiftConjugacy.Completeness
import ShiftConjugacy.Signs
/-!
# One piece

Between primitive matrices, an equivalence is realizable if and only if its sign is positive and its class is 0. There
are boundedly many signs and classes, so the realizable automorphisms have bounded index.
-/
namespace ShiftConjugacy.Signs
open Matrix Finset Components
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ} {S : Matrix κ ι ℤ} {l c p : ℕ}

/-- The only primitive matrix with a finite shift is (1). -/
theorem two_paths_or_one (hA : Nonneg A) (hc : 0 < c) (paths : ∀ i j, (A ^ c) i j ≠ 0) :
    (∀ i j, 2 ≤ (A ^ (c + c)) i j) ∨ A = 1 := by
  have one (i j) : 1 ≤ (A ^ c) i j := (hA.pow c i j).lt_of_ne' (paths i j)
  rcases subsingleton_or_nontrivial ι with _ | ⟨x, y, ne⟩
  · refine or_iff_not_imp_right.2 fun ne i j => ?_
    obtain rfl := Subsingleton.elim i j
    obtain ⟨c, rfl⟩ : ∃ n, c = n + 1 := Nat.exists_eq_add_of_le' hc
    obtain ⟨x, -, loop⟩ := exists_middle (pow_succ A c ▸ paths i i)
    obtain rfl := Subsingleton.elim i x
    have two : 2 ≤ A i i := by
      have : A i i ≠ 1 := fun e => ne (by ext x y; rw [Subsingleton.elim x i, Subsingleton.elim y i, e, one_apply_eq])
      have := hA i i
      omega
    rw [← add_assoc, pow_succ]
    exact two.trans ((le_mul_of_one_le_left (hA i i) ((hA.pow _ i i).lt_of_ne' (loop_pow_ne_zero hA loop _))).trans
      ((hA.pow _).le_mul hA i i i))
  · -- One path goes through x and another through y.
    refine .inl fun i j => ?_
    have through (z) : 1 ≤ (A ^ c) i z * (A ^ c) z j := one_le_mul_of_one_le_of_one_le (one i z) (one z j)
    rw [pow_add, Matrix.mul_apply]
    exact (add_le_add (through x) (through y)).trans
      (add_le_sum (fun z _ => zero_le_one.trans (through z)) (mem_univ x) (mem_univ y) ne)

theorem mixing_or_one (h : IsPrimitive A) : Mixing A ∨ A = 1 := by
  obtain ⟨_, hc, paths⟩ := h.exists_pos_pow
  obtain empty | nonempty := isEmpty_or_nonempty ι
  · exact .inr (Subsingleton.elim _ _)
  · exact (two_paths_or_one h.nonneg hc fun i j => (paths i j).ne').imp_left fun two => ⟨h.nonneg, nonempty, _, two⟩

/-- A matrix that is shift equivalent to I has eventually constant powers, so it is not mixing. -/
theorem not_equivalent_one (hA : Mixing A) : ¬ IsShiftEquivalence A 1 R S l := fun e => by
  obtain ⟨k, two⟩ := hA.two_paths
  obtain ⟨i⟩ := hA.nonempty
  have constant (n : ℕ) : A ^ (n + l) = A ^ l := by
    rw [pow_add, ← e.RS, ← Matrix.mul_assoc, pow_intertwine e.AR, one_pow, Matrix.mul_one]
  obtain ⟨k, rfl⟩ : ∃ n, k = n + 1 := Nat.exists_eq_succ_of_ne_zero fun e => by simpa [e] using two i i
  have cycle := pow_mul_ne_zero hA.nonneg (two_pos.trans_le (two i i)).ne' l
  have more := (hA.nonneg.pow (k + 1)).le_mul (hA.nonneg.pow l) i i i
  rw [Nat.succ_mul, constant] at cycle
  rw [← pow_add, constant] at more
  nlinarith [two i i, (hA.nonneg.pow l i i).lt_of_ne' cycle]

/-- **Theorem 3.1 for an equivalence of either sign**, with the matrix (1) allowed. -/
theorem realizable_iff_sign_and_class (hA : IsPrimitive A) (hB : IsPrimitive B) (e : IsEquivalence A B R) :
    RealizableBySteps A B R ↔ EventuallyNonneg A R ∧ (Mixing A → Ob.mk (orbits A) (residue A B R) = 0) := by
  refine ⟨fun r => ⟨r.eventuallyNonneg, fun m => ob_eq_zero_of_realizable m e r⟩, fun ⟨pos, ob⟩ => ?_⟩
  have ⟨S, l, pair⟩ := e
  obtain ⟨b, hS⟩ := inverse_positive hA hB pair pos
  obtain ⟨a, hR⟩ := pos
  have delayed := pair.delay a b
  rw [← realizableBySteps_pow_mul a]
  rcases mixing_or_one hA with mA | rfl <;> rcases mixing_or_one hB with mB | rfl
  · exact realizable_of_ob_eq_zero mA mB ⟨_, _, delayed, hR, hS⟩ ((ob_pow_mul mA e a).trans (ob mA))
  · exact (not_equivalent_one mA pair).elim
  · exact (not_equivalent_one mB pair.symm).elim
  · exact Steps.realizable (.step _ hR hS (delayed.RS.trans (one_pow _)) (delayed.SR.trans (one_pow _)))

theorem failsTest_iff [Nonempty ι] (hA : IsPrimitive A) (hB : IsPrimitive B) (e : IsEquivalence A B R) :
    FailsTest A B R ↔ ¬ RealizableBySteps A B R := by
  rw [realizable_iff_sign_and_class hA hB e, FailsTest, negative_iff_not_positive hA hB e]
  tauto

/-! ## The cosets of the realizable automorphisms -/

/-- Two automorphisms X and X' with the same sign and class differ by a realizable one. Here Y' is the inverse of X'. -/
theorem realizable_of_same_sign_and_class {X X' Y' : Matrix ι ι ℤ} (hA : IsPrimitive A) (e : IsEquivalence A A X)
    (e' : IsShiftEquivalence A A X' Y' l) (sign : EventuallyNonneg A X ↔ EventuallyNonneg A X')
    (ob : Mixing A → Ob.mk (orbits A) (residue A A X) = Ob.mk _ (residue A A X')) : RealizableBySteps A A (X * Y') := by
  have eX : IsEquivalence A A X' := ⟨_, _, e'⟩
  have eY : IsEquivalence A A Y' := ⟨_, _, e'.symm⟩
  refine (realizable_iff_sign_and_class hA hA (e.trans eY)).2 ⟨?_, fun mixing => ?_⟩
  · by_cases pos : EventuallyNonneg A X
    · exact pos.mul e.AR (inverse_positive hA hA e' (sign.1 pos))
    · have neg := (positive_or_negative hA hA e).resolve_left pos
      have neg' := (positive_or_negative hA hA eX).resolve_left (mt sign.2 pos)
      rw [← neg_mul_neg]
      exact neg.mul (by rw [mul_neg, neg_mul, e.AR]) (inverse_positive hA hA (neg_equivalence e') neg')
  · rw [residue_mul e eY, Ob.mk_add, ob mixing, ← Ob.mk_add, ← residue_mul eX eY, e'.RS]
    exact ob_eq_zero_of_steps mixing (.pow hA.nonneg l)

/-- A bound on the order of the obstruction group, if A^c has only positive entries for some c ≤ p. -/
def obBound (p : ℕ) : ℕ := (100 * (p + p + 1) ^ 2) ^ (100 * (p + p + 1) ^ 2)

theorem obBound_pos (p : ℕ) : 0 < obBound p := by unfold obBound; positivity

theorem exists_class_numbering (hA : Nonneg A) [Nonempty ι] (hc : 0 < c) (le : c ≤ p) (paths : ∀ i j, (A ^ c) i j ≠ 0) :
    ∃ number : Ob (orbits A) → Fin (obBound p), Mixing A → Function.Injective number := by
  rcases two_paths_or_one hA hc paths with two | rfl
  · have present (k) (hk : 100 * (p + p + 1) ^ 2 ≤ k) : 0 < orbits A k :=
      orbits_pos_of_two_paths hA two (le_trans (by gcongr) hk)
    have := Ob.finite present
    exact ⟨Fin.castLE (Ob.card_le present) ∘ Finite.equivFin _,
      fun _ => (Fin.castLE_injective _).comp (Equiv.injective _)⟩
  · exact ⟨fun _ => ⟨0, obBound_pos p⟩, fun m => (not_equivalent_one m (.pow 1 0 0)).elim⟩

/-- **The automorphisms fall into boundedly many cosets of the realizable ones**, one for each sign and class. -/
theorem exists_cosets (hA : Nonneg A) [Nonempty ι] (hc : 0 < c) (le : c ≤ p) (paths : ∀ i j, (A ^ c) i j ≠ 0) :
    ∃ coset : Matrix ι ι ℤ → Bool × Fin (obBound p), ∀ X X' Y' l, IsEquivalence A A X → IsShiftEquivalence A A X' Y' l →
      coset X = coset X' → RealizableBySteps A A (X * Y') := by
  classical
  obtain ⟨number, injective⟩ := exists_class_numbering hA hc le paths
  refine ⟨fun X => (decide (EventuallyNonneg A X), number (Ob.mk _ (residue A A X))), fun X X' Y' l e e' same => ?_⟩
  obtain ⟨sign, ob⟩ := Prod.mk.inj same
  have primitive : IsPrimitive A := ⟨hA, c, hc, fun i j => (hA.pow c i j).lt_of_ne' (paths i j)⟩
  exact realizable_of_same_sign_and_class primitive e e' (decide_eq_decide.1 sign) (injective · ob)

end ShiftConjugacy.Signs
