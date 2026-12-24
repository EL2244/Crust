import ShiftConjugacy.Arithmetic.Lifts
/-!
# Small lifts

An element of Λ[1/a] whose image in the quotient is small becomes a small matrix when it is changed by m times an
element of the radical. First its denominator is made small, which is possible because the powers of `a` are soon
periodic modulo any given number. Then its entries are made small by `SmallSolutions`.
-/
namespace ShiftConjugacy.Arithmetic
open Matrix
open scoped Nat
variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {O : Order V} {b : O.Basis ι}
  {e e' x x' : O.ring} {g : Matrix ι ι ℚ} {n c t m : ℕ}

/-- Bounds the power of `a` in the denominator of a lift. -/
def periodBound (n c t m : ℕ) : ℕ := (m * (t ! * c !)) ^ (n * n)

/-- Bounds the entries of a lift whose image is bounded by `t`. -/
def shrinkBound (n c t m : ℕ) : ℕ := solutionBound n (n + n * (n * (n * c * n)) + c * t * c) m

/-- Bounds the entries after `project`. -/
def projectBound (n s : ℕ) : ℕ := n * (n * n * s) * n + n * (n * (1 + n) * s) * (1 + n)

/-- The three steps together. Here `n` bounds the order, `c` its basis and `t` the image, and `m` is the modulus. -/
def liftBound (n c t m : ℕ) : ℕ := projectBound n (shrinkBound n c (t * c ^ periodBound n c t m) m)

namespace Order

/-- Up to powers of `a`, the two elements differ by `m` times an element of the radical. -/
def Congruent (O : Order V) (m : ℕ) (x' x : O.ring) : Prop :=
  ∃ (k k' : ℕ) (z : O.ring), O.Radical z ∧ O.a ^ k * x' = O.a ^ k' * x + m • z

/-- Modulo `m`, the powers of `a` soon become periodic. -/
theorem SizeLE.exists_period (h : O.SizeLE n) (hm : 0 < m) :
    ∃ i ≤ m ^ (n * n), ∃ p : ℕ, ∀ k : ℕ, ∃ z, O.a ^ i = O.a ^ (k * (p + 1) + i) + m • z := by
  obtain ⟨i, j, lt, le, congruent⟩ := exists_congruent (d := n * n)
    (by simpa using Nat.mul_le_mul h.card_le h.card_le) hm fun i (p : V × V) => (O.a ^ i).val p.1 p.2
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt lt
  choose Z hZ using congruent
  have eq : (O.a ^ (i + p + 1) - O.a ^ i).val = (m : ℤ) • of fun u v => Z (u, v) := Matrix.ext fun u v => hZ (u, v)
  obtain ⟨z₀, step⟩ : ∃ z₀, O.a ^ (i + p + 1) - O.a ^ i = m • z₀ :=
    ⟨⟨_, h.mem_of_smul_mem hm (eq ▸ Subtype.prop _)⟩, Subtype.ext (eq.trans (natCast_zsmul ..))⟩
  refine ⟨i, by omega, p, fun k => ?_⟩
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨z, ih⟩ := ih
    refine ⟨z - O.a ^ (k * (p + 1)) * z₀, ih.trans ?_⟩
    rw [smul_sub, ← mul_smul_comm, ← step, mul_sub, ← pow_add, ← pow_add,
      show k * (p + 1) + (i + p + 1) = (k + 1) * (p + 1) + i by ring]
    abel

namespace Basis.SizeLE
variable (size : b.SizeLE n c) (hm : 0 < m)
include size hm

/-- The power of `a` in a lift can be bounded. A small multiple Ng of the image has a lift w without denominator, and
g a^K has a lift y for large K. Periodicity gives a^i = a^(K+i) + mNz, so y a^i + mwz lifts g a^i. -/
theorem exists_exact_lift (t : ℕ) : ∃ i ≤ periodBound n c t m, ∀ {x g}, b.Lifts x g → Small t g →
    ∃ x', b.right x' = g * b.a.val ^ i ∧ O.Congruent m x' x := by
  obtain ⟨i, le, p, period⟩ := size.order.exists_period (Nat.mul_pos hm (Nat.mul_pos t.factorial_pos c.factorial_pos))
  refine ⟨i, le, fun {x g} lifts small => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, b.right w = (t ! * c !) • g := by
    obtain ⟨w, hw⟩ := b.exists_coord (small.mem ((c ! : ℚ) • b.coord 1) (size.denominators 1))
    refine ⟨w, b.right_eq (fun y => (lifts.commute (b.commute O.a y) (b.commute x y)).smul_left _) ?_⟩
    rw [hw, ← Nat.cast_smul_eq_nsmul ℚ, vecMul_smul, smul_vecMul, smul_smul, Nat.cast_mul]
  obtain ⟨k, hx⟩ := lifts
  obtain ⟨z, hz⟩ := period k
  obtain ⟨y, hy, delayed⟩ : ∃ y, b.right y = g * b.a.val ^ (k * (p + 1)) ∧ O.a ^ (k * p + i) * x = y * O.a ^ i :=
    ⟨x * O.a ^ (k * p), by rw [map_mul, hx, map_pow, right_a, mul_assoc, ← pow_add]; congr 2; ring,
      by rw [(O.central x).pow_left, pow_add, mul_assoc]⟩
  generalize k * (p + 1) = K at hy hz
  refine ⟨y * O.a ^ i + m • (w * z), ?_, K, k * p + i, (w * O.a ^ K - (t ! * c !) • y) * z,
    .mul_right (b.right_eq_zero.1 ?_) z, ?_⟩
  · conv_rhs => rw [← right_a, ← map_pow, hz]
    simp only [map_add, map_mul, map_nsmul, map_pow, right_a, hy, hw, mul_add, pow_add, mul_assoc, smul_mul_assoc,
      mul_smul_comm, smul_smul]
  · rw [map_sub, map_mul, map_nsmul, map_pow, right_a, hw, hy, smul_mul_assoc, sub_self]
  · rw [delayed, (O.central _).pow_left K]
    conv_rhs => rw [hz, add_comm K]
    simp only [add_mul, mul_add, sub_mul, pow_add, mul_assoc, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul,
      ((O.central z).pow_left K).eq]
    abel

/-- If the image is small, then the equations that fix it are small, so they have a small solution. -/
theorem exists_shrink (small : Small t (b.right x)) :
    ∃ y, O.Radical y ∧ EntriesLE (shrinkBound n c t m) (x - m • y).val := by
  have hV := size.order.card_le
  obtain ⟨y, entries, solves⟩ :=
    size.order.exists_small_solution (t := n + n * (n * (n * c * n)) + c * t * c) (by omega) hm x
  refine ⟨y, b.radical y fun j => ?_, entries⟩
  have cycle (z : O.ring) : ((b.vector j).val * O.a.val * z.val).trace = O.trace (z * b.vector j) := by
    rw [← trace_mul_cycle, mul_assoc]; rfl
  have bound : |O.trace (x * b.vector j)| ≤ (c * t * c : ℕ) := by
    have : |(b.coord 1 ᵥ* b.right x ᵥ* b.gram.val) j| ≤ _ := Small.abs_le ((size.one.mul small).mul size.gram) j j
    rw [coord_right, one_mul, coord_gram] at this
    exact_mod_cast this
  have zero := solves _ ((Tame.trace_mul hV (entriesLE_mul hV (size.vector j) size.order.a_le)).mono (by omega))
    (entriesLE_mono (n := c * t * c) (fun _ _ => by rwa [of_apply, cycle]) (by omega))
  rw [← cycle]
  rcases isEmpty_or_nonempty V with _ | ⟨⟨v⟩⟩
  exacts [Finset.sum_of_isEmpty _, congrFun₂ zero v v]

/-- **A small element of the quotient has a small lift**, congruent to any given one. -/
theorem exists_small_lift (t : ℕ) : ∃ i ≤ periodBound n c t m, ∀ {e e' x : O.ring} {g},
    IsIdempotentElem e → IsIdempotentElem e' → EntriesLE n e.val → EntriesLE n e'.val →
    e * x = x * e' → b.Lifts x g → Small t g →
    ∃ x', e * x' = x' * e' ∧ EntriesLE (liftBound n c t m) x'.val ∧ b.right x' = g * b.a.val ^ i ∧
      O.Congruent m x' x := by
  obtain ⟨i, le, exact⟩ := size.exists_exact_lift hm t
  refine ⟨i, le, fun {e e' x g} idem idem' he he' forth lifts small => ?_⟩
  obtain ⟨x₁, image, k, k', z, radical, congruent⟩ := exact lifts small
  obtain ⟨y, radical', entries⟩ := size.exists_shrink hm (x := x₁) (t := t * c ^ periodBound n c t m) <|
    image ▸ small.mul (((size.right _ size.order.a_le).pow i).mono (Nat.pow_le_pow_right size.gram.pos le))
  -- The lift takes e to e' modulo the radical. Projecting makes it do so exactly, and changes nothing else.
  have hV := size.order.card_le
  refine ⟨project e e' (x₁ - m • y), project_intertwines idem idem' _,
    entriesLE_add (entriesLE_mul hV (entriesLE_mul hV he entries) he')
      (entriesLE_mul hV (entriesLE_mul hV (entriesLE_sub entriesLE_one he) entries) (entriesLE_sub entriesLE_one he')),
    ?_, k, k', project e e' (z - O.a ^ k * y), b.right_eq_zero.1 ?_, ?_⟩
  · rw [map_project, map_sub, map_nsmul, b.right_eq_zero.2 radical', smul_zero, sub_zero, image]
    obtain ⟨j, hx⟩ := lifts
    refine project_eq (idem'.map _)
      (intertwine_mul ((b.cancel_pow (k := j)).1 ?_) ((b.central e').pow_left i).symm)
    rw [mul_assoc, ← hx, ← map_mul, forth, map_mul, hx, ((b.central e').pow_left j).right_comm]
  · simp [project, b.right_eq_zero.2 radical, b.right_eq_zero.2 radical']
  · have central (k) (y) := (O.central y).pow_left k
    rw [← project_mul (central k), mul_sub, congruent, mul_smul_comm, add_sub_assoc, ← smul_sub, project_add_smul,
      project_mul (central k'), project_eq idem' forth]

end Basis.SizeLE
end Order
end ShiftConjugacy.Arithmetic
