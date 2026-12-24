import Superquadratic.Balancing.Round
/-!
# Repeating the round (Section 8.3)

After k rounds, an expression with rᵏ leaves has become a tree of k levels whose nodes have fan-in O(r). The point of this
way of balancing is that it commutes with the connectives, given the equations of a constant number of brackets.
-/
namespace Superquadratic
open Expression
variable {V : Type}

/-- The property P of an assignment follows from the equations of at most n brackets, each of level at most t and
enclosing a short expression. -/
def ByEquations (r t n : ℕ) (P : (Atom V → Bool) → Prop) : Prop :=
  ∃ equations : List (Expression V), equations.length ≤ n ∧ (∀ G ∈ equations, G.Short r ∧ G.level < t) ∧
    ∀ a : Atom V → Bool, (∀ G ∈ equations, a (.bracket G) = G.eval a) → P a

namespace ByEquations
variable {r t n n' : ℕ} {P Q : (Atom V → Bool) → Prop}

theorem of_forall (h : ∀ a, P a) : ByEquations r t n P := ⟨[], n.zero_le, by simp, fun a _ => h a⟩

theorem single {G : Expression V} (short : G.Short r) (level : G.level < t) :
    ByEquations r t 1 fun a => a (.bracket G) = G.eval a :=
  ⟨[G], le_rfl, List.forall_mem_singleton.2 ⟨short, level⟩, fun _ h => h G (.head _)⟩

theorem mono (h : ByEquations r t n P) (le : n ≤ n') (imp : ∀ a, P a → Q a) : ByEquations r t n' Q :=
  h.imp fun _ ⟨few, small, holds⟩ => ⟨few.trans le, small, fun a h => imp a (holds a h)⟩

theorem and (hP : ByEquations r t n P) (hQ : ByEquations r t n' Q) : ByEquations r t (n + n') fun a => P a ∧ Q a := by
  obtain ⟨es, few, small, holds⟩ := hP
  obtain ⟨es', few', small', holds'⟩ := hQ
  exact ⟨es ++ es', by rw [List.length_append]; omega, List.forall_mem_append.2 ⟨small, small'⟩,
    fun a h => (List.forall_mem_append.1 h).imp (holds a) (holds' a)⟩

theorem forall_mem {α : Type} {n : α → ℕ} {P : α → (Atom V → Bool) → Prop} (h : ∀ x, ByEquations r t (n x) (P x))
    (l : List α) : ByEquations r t (l.map n).sum fun a => ∀ x ∈ l, P x a := by
  induction l with
  | nil => exact of_forall (by simp)
  | cons x l ih => exact ((h x).and ih).mono le_rfl fun _ both => List.forall_mem_cons.2 both

end ByEquations

namespace Expression

/-- k rounds of balancing. -/
def bal (r : ℕ) : ℕ → Expression V → Expression V
  | 0, E => E
  | k + 1, E => if E.Short r then E else (triple r E).lower.or ((triple r E).upper.and (bal r k (triple r E).rest))

variable {r k t : ℕ} {E F : Expression V} {a : Atom V → Bool}

theorem Short.bal_eq (h : E.Short r) : bal r k E = E := by
  cases k
  exacts [rfl, ite_eq_left h]

/-- Equation (8.1). -/
theorem eval_bal_succ : (bal r (k + 1) E).eval a =
    ((triple r E).lower.eval a || (triple r E).upper.eval a && (bal r k (triple r E).rest).eval a) := by
  rw [bal]
  split
  next short => simp only [short.triple_eq]; cases E.eval a <;> rfl
  next => simp

/-- **Lemma 8.5(a).** The level, -/
theorem level_bal (E : Expression V) : (bal r k E).level ≤ E.level + k := by
  induction k generalizing E with
  | zero => exact le_rfl
  | succ k ih =>
    have round := level_hat (r := r) E
    have := ih (triple r E).rest
    simp only [Triple.hat, or, level] at round
    rw [bal]
    split
    · omega
    · simp only [or, level]; omega

/-- the size, -/
theorem size_bal (E : Expression V) : (bal r k E).size ≤ 5 ^ k * E.size := by
  have grows (k n : ℕ) : n ≤ 5 ^ k * n := Nat.le_mul_of_pos_left _ (by positivity)
  induction k generalizing E with
  | zero => exact grows _ _
  | succ k ih =>
    rw [bal]
    split
    · exact grows _ _
    calc _ ≤ 5 ^ k * (triple r E).hat.size := by
          simp only [Triple.hat, or, size, mul_add]
          exact Nat.add_le_add (grows _ _) (Nat.add_le_add (grows _ _) (ih _))
      _ ≤ 5 ^ k * (5 * E.size) := Nat.mul_le_mul_left _ (Nat.le_of_add_right_le (size_hat E))
      _ = 5 ^ (k + 1) * E.size := by ring

/-- the brackets, -/
theorem ShortInside.bal [DecidableEq V] (r_pos : 0 < r) (h : E.ShortInside r) : (bal r k E).ShortInside r := by
  induction k generalizing E with
  | zero => exact h
  | succ k ih =>
    obtain ⟨lower, upper, rest⟩ := h.parts r_pos
    rw [Expression.bal]
    split
    · exact h
    · simp [lower, upper, ih rest]

/-- and the fan-in after k rounds. -/
theorem fanIn_bal (r_pos : 0 < r) (h : E.fanIn ≤ r ^ k) : (bal r k E).fanIn ≤ 20 * (r * k) + 1 := by
  induction k generalizing E with
  | zero => exact h
  | succ k ih =>
    rw [bal, Nat.mul_succ]
    split
    next short => exact short.trans (by omega)
    next long =>
      have shrinks := fanIn_rest r_pos E (Nat.lt_of_not_le long)
      rw [pow_succ'] at h
      have := ih (E := (triple r E).rest) (Nat.le_of_mul_le_mul_left (by omega) r_pos)
      have : _ ≤ _ := short_lower r_pos E
      simp only [or, fanIn, fanIn_upper]
      omega

/-- **Lemma 8.5(b).** Balancing commutes with negation. -/
theorem eval_bal_not : (bal r k (not E)).eval a = !(bal r k E).eval a := by
  induction k generalizing E with
  | zero => rfl
  | succ k ih =>
    simp only [eval_bal_succ, triple, eval, ih]
    exact (by decide : ∀ x y z : Bool, (x = true → y = true) → (!y || !x && !z) = !(x || y && z)) _ _ _
      (lower_implies_upper E a)

/-- **Lemma 8.5(c).** Given a constant number of equations, balancing commutes with conjunction. -/
theorem eval_bal_and (r_pos : 0 < r) (hE : E.level + k ≤ t) (hF : F.level + k ≤ t) :
    ByEquations r t (5 ^ k - 1) fun a => (bal r k (and E F)).eval a = ((bal r k E).eval a && (bal r k F).eval a) := by
  induction k generalizing E F with
  | zero => exact .of_forall fun _ => rfl
  | succ k ih =>
    by_cases first_kind : (triple r E).lower.fanIn + (triple r F).lower.fanIn ≤ 10 * r ∧ (E.Short r ∨ F.Short r)
    · -- The short conjunct is carried along unchanged, and no equation is needed.
      refine .of_forall fun a => ?_
      simp only [eval_bal_succ, triple, ite_eq_left first_kind]
      split
      next short => simp only [eval, short.triple_eq]; cases E.eval a <;> simp
      next long => simp only [eval, (first_kind.2.resolve_left long).triple_eq]; cases F.eval a <;> simp
    -- The remaining k rounds commute with the two connectives of Ĝ, whose two brackets are then opened.
    have hat (G : Expression V) (hG : G.level + (k + 1) ≤ t) :
        ByEquations r t (2 * (5 ^ k - 1) + 2) fun a => (bal r k (triple r G).hat).eval a = (bal r (k + 1) G).eval a := by
      have levels := level_hat (r := r) G
      simp only [Triple.hat, or, level] at levels
      have atom (G : Expression V) : bal r k (bracket G) = bracket G := Short.bal_eq (show 1 ≤ 10 * r by omega)
      have outer := ih (E := not (bracket (triple r G).lower))
        (F := not (and (bracket (triple r G).upper) (triple r G).rest))
        (by simp only [level]; omega) (by simp only [level]; omega)
      have inner := ih (E := bracket (triple r G).upper) (F := (triple r G).rest) (by simp only [level]; omega) (by omega)
      have lower := ByEquations.single (t := t) (short_lower r_pos G) (by omega)
      have upper := ByEquations.single (t := t) (short_upper r_pos G) (by omega)
      refine (outer.and (inner.and (lower.and upper))).mono (by omega) fun a ⟨outer, inner, lower, upper⟩ => ?_
      simp [Triple.hat, eval_bal_succ, eval_bal_not, outer, inner, atom, lower, upper]
    have := level_hat (r := r) E
    have := level_hat (r := r) F
    have : 0 < 5 ^ k := by positivity
    have both := ih (E := (triple r E).hat) (F := (triple r F).hat) (by omega) (by omega)
    refine (both.and ((hat E hE).and (hat F hF))).mono (by omega) fun a ⟨both, left, right⟩ => ?_
    rw [← left, ← right, ← both, eval_bal_succ, triple, ite_eq_right first_kind]
    rfl

end Expression
end Superquadratic
