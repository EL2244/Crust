import MatrixMortality.SL3.Carries
import MatrixMortality.Background.Paths

/-!
# A graph that spells the products (Lemma 7.4)

The graph tracks the state of the machine, the parity of the number of operations, and the length of the current block
of factors `A` modulo 6. So it can test the conditions of the rules, and Lemma 7.2 tests their ratios.
-/

namespace MatrixMortality.SL3

open Complexity Relation

/-! ## The graph -/

/-- The vertices. The paper's `end` is `finish`. If `r` is not one of the machine's rules, its vertices are
isolated. -/
inductive Vertex (M : CounterMachine 2)
  | start | finish | c (q : State M) (j : Bool) | a (r : Rule M) (j : Bool) (k : Fin 6) | b (r : Rule M) (j : Bool)
deriving Fintype

/-- Names for the finitely many labels. -/
inductive Factor
  | A (op : Op) (j : Bool) | B (op : Op) (j : Bool) | C (j : Bool) | C' (j : Bool) | loop (j ε : Bool)
deriving Fintype

/-- The element that a name stands for. -/
@[simp] def Factor.value : Factor → Affine
  | .A op j => SL3.A op j | .B op j => SL3.B op j | .C j => SL3.C j | .C' j => SL3.C' j | .loop j ε => lambda j ε 0 0

/-- The linear part of a label is `R_i^{εK}` for this pair `(i, ε)`. -/
@[simp] def Factor.letter : Factor → Bool × Bool
  | .A _ j => (!j, true) | .B _ j => (j, true) | .C j | .C' j => (!j, !j) | .loop j ε => (j, ε)

theorem Factor.linear_value (f : Factor) : linear f.value = R f.letter.1 (sign f.letter.2 * 400) := by
  cases f <;> exact linear_lambda

/-- The edges of the graph 𝒢, each written `⟨source, label, target⟩`. -/
inductive Graph (M : CounterMachine 2) : Set (Edge (Vertex M) Factor)
  | start : Graph M ⟨.start, .C false, .c (some M.start) false⟩
  | firstA {r j} : r ∈ rules M → Graph M ⟨.c (some r.src) j, .A r.op !j, .a r (!j) 1⟩
  | nextA {r j k} : r ∈ rules M → Graph M ⟨.a r j k, .A r.op j, .a r j (k + 1)⟩
  | firstB {r j k} : r ∈ rules M → r.op.Condition (Fin.val k) → Graph M ⟨.a r j k, .B r.op j, .b r j⟩
  | nextB {r j} : r ∈ rules M → Graph M ⟨.b r j, .B r.op j, .b r j⟩
  | separate {r j} : r ∈ rules M → Graph M ⟨.b r j, .C j, .c r.dst j⟩
  | halt {r j} : r ∈ rules M → r.dst = none → Graph M ⟨.b r j, .C' j, .finish⟩
  | loop (j ε) : Graph M ⟨.finish, .loop j ε, .finish⟩

variable {M : CounterMachine 2}

/-- The guesses belong to rules that lead from the state `q` to the halting state, and each `a` satisfies the condition
of its rule. -/
inductive Follows : (q : State M) → List Guess → Prop
  | nil : Follows none []
  | cons {r a b ha hb l} : r ∈ rules M → r.op.Condition a → Follows r.dst l →
    Follows (some r.src) (⟨r.op, a, b, ha, hb⟩ :: l)

variable {s t u : Vertex M} {e : Edge (Vertex M) Factor} {π : List (Edge (Vertex M) Factor)} {r : Rule M}
  {q : State M} {l : List Guess} {j : Bool} {g h : Affine} {v : Fin 2 → ℤ} {n : ℕ}

/-- The label of a path: the product of the labels of its edges, from left to right. -/
def label (π : List (Edge (Vertex M) Factor)) : Affine := (π.map (·.label.value)).prod

@[simp] theorem label_nil : label ([] : List (Edge (Vertex M) Factor)) = 1 := rfl

@[simp] theorem label_cons : label (e :: π) = e.label.value * label π := rfl

/-- Some path from `s` to `t` has the label `g`. -/
def Spells (s : Vertex M) (g : Affine) (t : Vertex M) : Prop := ∃ π, IsPath (Graph M) s π t ∧ label π = g

theorem Spells.cons {f : Factor} (he : Graph M ⟨s, f, t⟩) : Spells t g u → Spells s (f.value * g) u
  | ⟨_, path, eq⟩ => ⟨_, .cons (E := Graph M) he path, eq ▸ rfl⟩

theorem Spells.trans : Spells s g t → Spells t h u → Spells s (g * h) u
  | ⟨_, path, eq⟩, ⟨_, path', eq'⟩ => ⟨_, path.append path', by simp [← eq, ← eq', label]⟩

/-! ## Correct guesses are computations -/

/-- The machine halts with empty counters if and only if some guesses follow its rules and satisfy (7.5). -/
theorem halts_iff_guesses {config : State M × ℕ × ℕ} :
    ReflTransGen (Step M) config (none, 0, 0) ↔ ∃ l, Follows config.1 l ∧ Correct (pack config.2) l := by
  have condition_iff {op : Op} {c} : op.Condition (pack c) ↔ ∃ c', op.Acts c c' := by
    simpa using Op.condition_iff (op := op) (c := c) (w := 1) (by simp)
  constructor
  · intro halts
    induction halts using ReflTransGen.head_induction_on with
    | refl => exact ⟨[], .nil, rfl⟩
    | head step _ ih =>
      obtain @⟨r, c, c', hr, acts⟩ := step
      obtain ⟨l, follows, correct⟩ := ih
      exact ⟨⟨r.op, _, _, pack_pos c, pack_pos c'⟩ :: l, .cons hr (condition_iff.2 ⟨c', acts⟩) follows,
        rfl, acts.ratio, correct⟩
  · obtain ⟨q, c⟩ := config
    rintro ⟨l, follows : Follows q l, correct : Correct (pack c) l⟩
    induction follows generalizing c with
    | nil => exact eq_zero_of_pack_eq_one correct ▸ .refl
    | cons hr condition _ ih =>
      obtain ⟨rfl, ratio, correct⟩ := correct
      obtain ⟨c', acts⟩ := condition_iff.1 condition
      exact .head (.rule hr acts) (ih c' (ratio.unique acts.ratio ▸ correct))

/-! ## Every product (7.3) that follows the rules is spelled by a path -/

theorem spells_B (hr : r ∈ rules M) (rest : Spells (.b r j) g t) (b : ℕ) : Spells (.b r j) (B r.op j ^ b * g) t := by
  induction b with
  | zero => simpa
  | succ b ih => simpa [pow_succ', mul_assoc] using ih.cons (.nextB hr)

theorem spells_A (hr : r ∈ rules M) (rest : Spells (.b r j) g t) (a : ℕ) (k : Fin 6)
    (condition : r.op.Condition (k + a)) :
    Spells (.a r j k) (A r.op j ^ a * (B r.op j * g)) t := by
  induction a generalizing k with
  | zero => simpa using rest.cons (.firstB hr condition)
  | succ a ih => simpa [pow_succ', mul_assoc] using (ih (k + 1) (condition.congr (by omega))).cons (.nextA hr)

/-- Unless the machine has halted, a path from `c(q, j)` to the end spells the product after the separator `C_j`. -/
theorem Follows.spells (follows : Follows q l) (j : Bool) :
    q = none ∧ l = [] ∨ ∃ g, Spells (.c q j) g .finish ∧ pattern j l = C j * g := by
  induction follows generalizing j with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons r a b ha hb l hr condition _ ih =>
    have rest : Spells (.b r !j) (pattern (!j) l) .finish := by
      rcases ih !j with ⟨halt, rfl⟩ | ⟨g, rest, eq⟩
      · simpa [pattern] using Spells.cons (.halt (j := !j) hr halt) ⟨[], .nil, rfl⟩
      · exact eq ▸ rest.cons (.separate hr)
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    exact .inr ⟨_, (spells_A hr (spells_B hr rest b) a 1 (condition.congr (by omega))).cons (.firstA hr),
      by simp [pattern, pow_succ', mul_assoc]⟩

/-! ## Every path to the end has the translation part of such a product -/

/-- `v` is the translation part of what remains, at the given vertex, of a product (7.3) that follows the rules. -/
def Remains : Vertex M → (Fin 2 → ℤ) → Prop
  | .start, v => ∃ l, Follows (some M.start) l ∧ v = translation (pattern false l)
  | .c q j, v => ∃ l, Follows q l ∧ C j • v = translation (pattern j l)
  | .a r j k, v => ∃ (l : _) (a b : ℕ), Follows r.dst l ∧ r.op.Condition (k + a) ∧
      v = A r.op j ^ a • B r.op j ^ (b + 1) • translation (pattern j l)
  | .b r j, v => ∃ (l : _) (b : ℕ), Follows r.dst l ∧ v = B r.op j ^ b • translation (pattern j l)
  | .finish, v => v = 0

theorem Remains.cons (he : e ∈ Graph M) (h : Remains e.dst v) : Remains e.src (e.label.value • v) := by
  cases he with
  | start => exact h
  | @firstA r j hr =>
    obtain ⟨l, a, b, follows, condition, rfl⟩ := h
    exact ⟨⟨r.op, a + 1, b + 1, by omega, by omega⟩ :: l, .cons hr (condition.congr (by omega)) follows,
      by simp [pattern, translation_mul, pow_succ', mul_smul]⟩
  | nextA =>
    obtain ⟨l, a, b, follows, condition, rfl⟩ := h
    exact ⟨l, a + 1, b, follows, condition.congr (by omega), by simp [pow_succ', mul_smul]⟩
  | firstB _ condition =>
    obtain ⟨l, b, follows, rfl⟩ := h
    exact ⟨l, 0, b, follows, condition, by simp [pow_succ', mul_smul]⟩
  | nextB =>
    obtain ⟨l, b, follows, rfl⟩ := h
    exact ⟨l, b + 1, follows, by simp [pow_succ', mul_smul]⟩
  | separate =>
    obtain ⟨l, follows, eq⟩ := h
    exact ⟨l, 0, follows, by simpa⟩
  | halt _ halt => exact ⟨[], 0, halt ▸ .nil, by simp [show v = 0 from h, pattern, translation_eq_smul_zero]⟩
  | loop j ε => simp [show v = 0 from h, Remains, ← translation_eq_smul_zero, translation_lambda]

theorem Spells.remains (h : Spells s g .finish) : Remains s (translation g) := by
  obtain ⟨π, path, rfl⟩ := h
  induction π generalizing s with
  | nil => exact isPath_nil.1 path ▸ rfl
  | cons e π ih =>
    obtain ⟨he, rfl, rest⟩ := isPath_cons.1 path
    rw [label_cons, translation_mul]
    exact (ih rest).cons he

/-! ## The lemma -/

/-- The loops at the end can undo the linear part of any path. -/
theorem spells_undo (π : List (Edge (Vertex M) Factor)) :
    Spells (.finish : Vertex M) (.inr (linear (label π))⁻¹) .finish := by
  induction π with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons e π ih =>
    have inverse (i ε) : .inr (R i (sign ε * 400))⁻¹ = lambda i (!ε) 0 0 := by cases ε <;> simp [R_inv, lambda_zero]
    rw [label_cons, map_mul, mul_inv_rev, map_mul, Factor.linear_value, inverse]
    exact ih.trans ⟨[_], .cons (Graph.loop ..) .nil, mul_one _⟩

/-- **Lemma 7.4, (a) ⇒ (b).** If the machine halts with empty counters, some path has the label `(I, 6 · 2^n e₁)`. -/
theorem spells_of_halts (halts : Reaches M n none (0, 0)) :
    Spells (.start : Vertex M) (shift ![6 * 2 ^ n, 0]) .finish := by
  obtain ⟨l, follows, correct⟩ := halts_iff_guesses.1 halts
  obtain ⟨g, rest, eq⟩ := (follows.spells false).resolve_left (by simp)
  obtain ⟨π, path, spelled⟩ : Spells (.start : Vertex M) (pattern false l) .finish := eq ▸ rest.cons .start
  have part : translation (label π) = ![6 * 2 ^ n, 0] := by
    simpa [spelled, pack] using translation_pattern_iff.2 correct
  rw [← part, eq_mul_inv_of_mul_eq (shift_mul_linear _), ← map_inv]
  exact .trans ⟨π, path, rfl⟩ (spells_undo π)

/-- **Lemma 7.4, (c) ⇒ (a).** If some path has the translation part `6 · 2^n e₁`, the machine halts with empty
counters. -/
theorem halts_of_spells (h : Spells (.start : Vertex M) g .finish) (part : translation g = ![6 * 2 ^ n, 0]) :
    Reaches M n none (0, 0) := by
  obtain ⟨l, follows, eq⟩ := h.remains
  exact halts_iff_guesses.2 ⟨l, follows, translation_pattern_iff.1 (by simp [← eq, part, pack])⟩

/-- **Lemma 7.4**, for a machine that empties its counters before it halts. -/
theorem halts_tfae (empties : ∀ n c, M.HaltsWith n c → c = 0) (n : ℕ) : List.TFAE
    [M.Halts n, Spells (.start : Vertex M) (shift ![6 * 2 ^ n, 0]) .finish,
      ∃ g, Spells (.start : Vertex M) g .finish ∧ translation g = ![6 * 2 ^ n, 0]] := by
  tfae_have 1 → 2 := fun ⟨c, h⟩ => spells_of_halts (reaches_of_haltsWith (c := 0) (empties n c h ▸ h))
  tfae_have 2 → 3 := fun h => ⟨_, h, translation_shift _⟩
  tfae_have 3 → 1 := fun ⟨_, h, part⟩ => (halts_of_spells h part).halts
  tfae_finish

end MatrixMortality.SL3
