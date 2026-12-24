import ShiftConjugacy.Signs.Pieces
import ShiftConjugacy.Arithmetic.Patterns
/-!
# The pattern of a conjugacy

Some power A^p has the same edges as all its own powers. This p takes the place of the paper's n!, and a pattern of
permitted entries takes the place of the subspaces V_K and the bijection ι. A strong shift equivalence has a pattern,
and every shift equivalence in that pattern is filtered.
-/
namespace ShiftConjugacy.Signs
open Matrix Finset Components Sum
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ} {S : Matrix κ ι ℤ} {l p q size : ℕ}

/-- All positive powers of A^p have their zeros in the same places. -/
structure Settled (A : Matrix ι ι ℤ) (p : ℕ) : Prop where
  nonneg : Nonneg A
  pos : 0 < p
  same : ∀ {n}, 0 < n → ∀ i j, (A ^ (p * n)) i j ≠ 0 ↔ (A ^ p) i j ≠ 0

theorem Settled.mul (h : Settled A p) (hq : 0 < q) : Settled A (p * q) :=
  ⟨h.nonneg, Nat.mul_pos h.pos hq, fun hn i j => by rw [mul_assoc, h.same (Nat.mul_pos hq hn), h.same hq]⟩

theorem Settled.transitive (h : Settled A p) : TransitiveEdges (A ^ p) := fun i j k first second =>
  (h.same two_pos i k).1 (mul_two p ▸ pow_add_ne_zero h.nonneg first second)

/-- Two of the first 2^(size²) + 1 powers have their zeros in the same places. -/
theorem exists_repeated_zeros (A : Matrix ι ι ℤ) (small : Fintype.card ι ≤ size) :
    ∃ s t, s < t ∧ t ≤ 2 ^ (size * size) ∧ ∀ i j, (A ^ s) i j ≠ 0 ↔ (A ^ t) i j ≠ 0 := by
  obtain ⟨s, t, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun (n : Fin (2 ^ (size * size) + 1)) (x : ι × ι) => decide ((A ^ n.1) x.1 x.2 ≠ 0))
    (by simpa [Nat.lt_succ_iff] using Nat.pow_le_pow_right two_pos (Nat.mul_le_mul small small))
  have same (i j) := decide_eq_decide.1 (congrFun same (i, j))
  rcases ne.lt_or_gt with lt | lt
  exacts [⟨s, t, lt, t.is_le, same⟩, ⟨t, s, lt, s.is_le, fun i j => (same i j).symm⟩]

/-- From then on the zeros repeat with some period d, and a late multiple of d is settled. -/
theorem exists_settled (hA : Nonneg A) (small : Fintype.card ι ≤ size) :
    ∃ p ≤ (2 ^ (size * size)) ^ 2, Settled A p := by
  obtain ⟨s, t, lt, le, same⟩ := exists_repeated_zeros A small
  have extend {s t : ℕ} (h : ∀ i j, (A ^ s) i j ≠ 0 → (A ^ t) i j ≠ 0) (n i j) (path : (A ^ (s + n)) i j ≠ 0) :
      (A ^ (t + n)) i j ≠ 0 :=
    let ⟨x, first, rest⟩ := exists_middle (pow_add A s n ▸ path); pow_add_ne_zero hA (h i x first) rest
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le lt.le
  have periodic (n) (hn : s ≤ n) (k i j) : (A ^ (n + d * k)) i j ≠ 0 ↔ (A ^ n) i j ≠ 0 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih, show s + n + d * (k + 1) = s + d + (n + d * k) by ring, add_assoc s n]
      exact ⟨extend (fun i j => (same i j).2) _ i j, extend (fun i j => (same i j).1) _ i j⟩
  refine ⟨d * (s + d), by rw [sq]; exact Nat.mul_le_mul (by omega) le, hA, Nat.mul_pos (by omega) (by omega),
    fun {n} hn i j => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_add_of_le' hn
  rw [show d * (s + d) * (n + 1) = d * (s + d) + d * ((s + d) * n) by ring]
  exact periodic _ (lt.le.trans (Nat.le_mul_of_pos_left _ (by omega))) _ i j

omit [DecidableEq κ] in
theorem Settled.noNewPaths (h : Settled A p) (RS : R * S = A ^ (p * (l + 1)))
    (edge : ∀ i j k, R i j ≠ 0 → S j k ≠ 0 → (A ^ p) i k ≠ 0) : NoNewPaths R S := by
  simp only [NoNewPaths, RS, h.same l.succ_pos]
  exact ⟨edge, h.transitive⟩

/-- A transitive relation on the vertices of both graphs that agrees with A^p on one side and with B^p on the other. -/
structure IsPattern (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (p : ℕ) (P : ι ⊕ κ → ι ⊕ κ → Prop) : Prop where
  trans : ∀ u v w, P u v → P v w → P u w
  left : ∀ i j, P (inl i) (inl j) ↔ (A ^ p) i j ≠ 0
  right : ∀ i j, P (inr i) (inr j) ↔ (B ^ p) i j ≠ 0

/-- A shift equivalence that is supported in a pattern is filtered, once its lag is made positive. -/
theorem IsPattern.filtered {P : ι ⊕ κ → ι ⊕ κ → Prop} (pattern : IsPattern A B p P) (hA : Settled A p)
    (hB : Settled B p) (e : IsShiftEquivalence A B R S (p * l)) (hR : SupportedIn (fun i j => P (inl i) (inr j)) R)
    (hS : SupportedIn (fun j i => P (inr j) (inl i)) S) : FilteredEquivalence A B R (B ^ p * S) (p * (l + 1)) := by
  have e := e.delay 0 p
  rw [pow_zero, Matrix.one_mul, show 0 + p + p * l = p * (l + 1) by ring] at e
  have hS (j i) (h : (B ^ p * S) j i ≠ 0) : P (inr j) (inl i) :=
    let ⟨x, b, s⟩ := exists_middle h; pattern.trans _ _ _ ((pattern.right j x).2 b) (hS x i s)
  exact ⟨e, hA.nonneg, hB.nonneg, Nat.mul_pos hA.pos l.succ_pos,
    hA.noNewPaths e.RS fun i j k r s => (pattern.left i k).1 (pattern.trans _ _ _ (hR i j r) (hS j k s)),
    hB.noNewPaths e.SR fun i j k s r => (pattern.right i k).1 (pattern.trans _ _ _ (hS i j s) (hR j k r))⟩

/-- After a delay by p, the joint graph of a non-negative shift equivalence is transitive. These are the three cases
that start in A and meet B. -/
theorem Settled.joint_transitive (hA : Settled A p) (e : NonnegEquivalence A B R S (p * l)) :
    (∀ i j k, (A ^ p) i j ≠ 0 → (A ^ p * R) j k ≠ 0 → (A ^ p * R) i k ≠ 0) ∧
      (∀ i j k, (A ^ p * R) i j ≠ 0 → (B ^ p) j k ≠ 0 → (A ^ p * R) i k ≠ 0) ∧
      ∀ i j k, (A ^ p * R) i j ≠ 0 → (B ^ p * S) j k ≠ 0 → (A ^ p) i k ≠ 0 := by
  have e' := e.delay p p
  have first (i j k) (a : (A ^ p) i j ≠ 0) (h : (A ^ p * R) j k ≠ 0) : (A ^ p * R) i k ≠ 0 :=
    let ⟨x, a', r⟩ := exists_middle h; mul_entry_ne_zero (hA.nonneg.pow p) e.nonneg_R (hA.transitive i j x a a') r
  refine ⟨first, fun i j k r b => ?_, fun i j k r s => ?_⟩
  · obtain ⟨x, a, r⟩ := exists_middle (pow_intertwine e'.AR p ▸ mul_entry_ne_zero e'.nonneg_R (e.nonneg_B.pow p) r b)
    exact first i x k a r
  · rw [← hA.same (n := l + 2) (by omega), show p * (l + 2) = p + p + p * l by ring, ← e'.RS]
    exact mul_entry_ne_zero e'.nonneg_R e'.nonneg_S r s

/-- **The edges of a strong shift equivalence form a pattern**, after a delay. -/
theorem exists_pattern {R₀ : Matrix ι κ ℤ} (steps : PositiveSteps A B R₀) (hA : Settled A p) (hB : Settled B p) :
    ∃ R S l, IsShiftEquivalence A B R S (p * l) ∧ RealizableBySteps B A S ∧
      IsPattern A B p fun u v => fromBlocks (A ^ p) R S (B ^ p) u v ≠ 0 := by
  obtain ⟨S, l, e⟩ : ∃ S l, NonnegEquivalence A B R₀ S (p * l) := by
    obtain ⟨S, l, e, hR, hS⟩ := steps.isPositiveEquivalence
    obtain ⟨p, rfl⟩ : ∃ n, p = n + 1 := Nat.exists_eq_add_of_le' hA.pos
    exact ⟨_, l, by simpa [Nat.succ_mul] using NonnegEquivalence.delay ⟨e, hA.nonneg, hB.nonneg, hR, hS⟩ 0 (p * l)⟩
  obtain ⟨AR, RB, RS⟩ := hA.joint_transitive e
  obtain ⟨BS, SA, SR⟩ := hB.joint_transitive e.symm
  have e' := e.toIsShiftEquivalence.delay p p
  rw [show p + p + p * l = p * (l + 2) by ring] at e'
  refine ⟨_, _, _, e', ((realizableBySteps_pow_mul p).2 steps.realizable).symm e', ?_, fun _ _ => .rfl, fun _ _ => .rfl⟩
  rintro (i | i) (j | j) (k | k)
  exacts [hA.transitive i j k, AR i j k, RS i j k, RB i j k, SA i j k, SR i j k, BS i j k, hB.transitive i j k]

end ShiftConjugacy.Signs
