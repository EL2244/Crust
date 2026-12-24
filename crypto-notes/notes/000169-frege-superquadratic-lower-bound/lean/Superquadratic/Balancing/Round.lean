import Superquadratic.Expressions
/-!
# One round of balancing (Section 8.2)

An expression E is written as E⁰ ∨ (E¹ ∧ E•), where E⁰ and E¹ are short and E• has r times fewer leaves than E. The
triple is built from the leaves upward. Short pieces are gathered into E⁰ and E¹ for as long as they fit; when they no
longer do, these are sealed in brackets and become leaves of E•.
-/
namespace Superquadratic.Expression
variable {V : Type} (r : ℕ)

@[simp] def or (E F : Expression V) : Expression V := not (and (not E) (not F))
@[simp] def imp (E F : Expression V) : Expression V := not (and E (not F))

abbrev Short (E : Expression V) : Prop := E.fanIn ≤ 10 * r

/-- The triple (E⁰, E¹, E•). -/
structure Triple (V : Type) where
  lower : Expression V
  upper : Expression V
  rest : Expression V

/-- Ê = [E⁰] ∨ ([E¹] ∧ E•). -/
def Triple.hat (t : Triple V) : Expression V := (bracket t.lower).or ((bracket t.upper).and t.rest)

/-- The triple of an expression. The two cases for ∧ are the conjunctions of the first and of the second kind. -/
def triple : Expression V → Triple V
  | not E => ⟨not (triple E).upper, not (triple E).lower, not (triple E).rest⟩
  | and E F =>
    if (triple E).lower.fanIn + (triple F).lower.fanIn ≤ 10 * r ∧ (E.Short r ∨ F.Short r) then
      ⟨and (triple E).lower (triple F).lower, and (triple E).upper (triple F).upper,
        if E.Short r then (triple F).rest else (triple E).rest⟩
    else ⟨const false, const true, and (triple E).hat (triple F).hat⟩
  | E => ⟨E, E, const false⟩

/-- Every bracket in E encloses a short expression. -/
def ShortInside [DecidableEq V] (E : Expression V) : Prop := ∀ F ∈ E.enclosed, F.Short r

variable {r} {E F : Expression V}

/-- **Lemma 8.4(a).** E⁰ and E¹ have equal fan-in, -/
theorem fanIn_upper (E : Expression V) : (triple r E).upper.fanIn = (triple r E).lower.fanIn := by
  induction E with
  | not E ih => exact ih.symm
  | and E F ihE ihF => rw [triple]; split <;> simp only [fanIn, ihE, ihF]
  | _ => rfl

/-- they are short, -/
theorem short_lower (r_pos : 0 < r) (E : Expression V) : (triple r E).lower.Short r := by
  induction E with
  | not E ih => exact (fanIn_upper E).trans_le ih
  | and E F => rw [triple]; split <;> simp only [Short, fanIn] <;> omega
  | _ => show 1 ≤ 10 * r; omega

theorem short_upper (r_pos : 0 < r) (E : Expression V) : (triple r E).upper.Short r :=
  (fanIn_upper E).trans_le (short_lower r_pos E)

/-- and E⁰ implies E¹. -/
theorem lower_implies_upper (E : Expression V) (a : Atom V → Bool) :
    (triple r E).lower.eval a = true → (triple r E).upper.eval a = true := by
  induction E with
  | not E ih => simpa [triple] using mt ih
  | and E F ihE ihF => rw [triple]; split <;> simp +contextual [ihE, ihF]
  | _ => exact id

/-- **Lemma 8.4(b).** A short expression is left as it is. -/
theorem Short.triple_eq (h : E.Short r) :
    (triple r E).lower = E ∧ (triple r E).upper = E ∧ (triple r E).rest.fanIn = 1 := by
  induction E with
  | not E ih => simp [triple, ih h]
  | and E F ihE ihF =>
    have both : E.fanIn + F.fanIn ≤ 10 * r := h
    have left : E.Short r := Nat.le_of_add_right_le both
    simp only [triple, ihE left, ihF (Nat.le_of_add_left_le both), both, left, true_or, and_self, ite_true]
  | _ => exact ⟨rfl, rfl, rfl⟩

/-- **Lemma 8.4(c).** Otherwise E• has r times fewer leaves, with some to spare for the induction. -/
theorem fanIn_rest (r_pos : 0 < r) (E : Expression V) (long : 10 * r < E.fanIn) :
    r * (triple r E).rest.fanIn + 4 * r + (triple r E).lower.fanIn ≤ E.fanIn + 1 := by
  induction E with
  | not E ih => simpa only [triple, fanIn, fanIn_upper] using ih long
  | and E F ihE ihF =>
    have short (E : Expression V) (h : E.fanIn ≤ 10 * r) :
        (triple r E).lower.fanIn = E.fanIn ∧ r * (triple r E).rest.fanIn = r := by simp [Short.triple_eq h]
    have := short E; have := short F
    have := (triple r E).lower.fanIn_pos; have := (triple r F).lower.fanIn_pos
    simp only [fanIn, triple, Short] at long ⊢
    split_ifs <;> simp only [fanIn, Triple.hat, or, mul_add] <;> omega
  | _ => simp only [fanIn] at long; omega

/-- **Lemma 8.4(d).** The round adds at most one level, -/
theorem level_hat (E : Expression V) : (triple r E).hat.level ≤ E.level + 1 := by
  simp only [Triple.hat, or, level, max_le_iff]
  induction E with
  | and E F ihE ihF => rw [triple]; split_ifs <;> simp only [Triple.hat, or, level] <;> omega
  | _ => simp only [triple, level]; omega

/-- multiplies the size by at most five, -/
theorem size_hat (E : Expression V) : (triple r E).hat.size + 2 ≤ 5 * E.size := by
  simp only [Triple.hat, or, size]
  induction E with
  | and E F ihE ihF => rw [triple]; split_ifs <;> simp only [Triple.hat, or, size] <;> omega
  | bracket E => have := E.size_pos; simp only [triple, size]; omega
  | _ => simp only [triple, size]; omega

variable [DecidableEq V]

@[simp] theorem shortInside_const {c : Bool} : (const c : Expression V).ShortInside r := by simp [ShortInside]
@[simp] theorem shortInside_not : (not E).ShortInside r ↔ E.ShortInside r := Iff.rfl
@[simp] theorem shortInside_and : (and E F).ShortInside r ↔ E.ShortInside r ∧ F.ShortInside r := Finset.forall_mem_union
@[simp] theorem shortInside_bracket : (bracket E).ShortInside r ↔ E.Short r ∧ E.ShortInside r :=
  Finset.forall_mem_insert ..

/-- and puts only short expressions in brackets. -/
theorem ShortInside.parts (r_pos : 0 < r) (h : E.ShortInside r) :
    (triple r E).lower.ShortInside r ∧ (triple r E).upper.ShortInside r ∧ (triple r E).rest.ShortInside r := by
  induction E with
  | not E ih => simp [triple, ih h]
  | and E F ihE ihF =>
    rw [shortInside_and] at h
    rw [triple]
    split_ifs <;> simp [Triple.hat, ihE h.1, ihF h.2, short_lower r_pos, short_upper r_pos]
  | _ => exact ⟨h, h, shortInside_const⟩

end Superquadratic.Expression
