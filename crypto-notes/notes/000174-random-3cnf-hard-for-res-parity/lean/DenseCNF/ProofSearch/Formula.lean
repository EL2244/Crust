import DenseCNF.ProofSearch.Selector
import DenseCNF.ProofSearch.Resolving
import Shared.Complexity.PolyTime.Calculus.Coded
/-!
# The formula which says that `F` has a small refutation

The refutation is a tree that tries all `2 ^ n` assignments, though it has only `s = 2 ^ ℓ` nodes on each level. A node
holds a string and two pointers, and is stored in the selector gadget. The clauses of `F` are listed in a table `F q`,
indexed by addresses.

For uniformity every string has `n` bits, and a child on level `i + 1` overwrites bit `i` of its parent's string, where
the paper appends a bit. A leaf uses its first pointer as the index of a clause.
-/
noncomputable section
namespace DenseCNF.Search
open ProofSystems
open Complexity (allOf length_allOf)
variable {n ℓ : ℕ}

abbrev Address (ℓ : ℕ) := Fin ℓ → Bool

/-- A node has a level and an address. -/
abbrev Node (n ℓ : ℕ) := Fin (n + 1) × Address ℓ

/-- The bits of a node's string and of its two pointers. -/
abbrev Cell (n ℓ : ℕ) := Fin n ⊕ Bool × Fin ℓ

abbrev Var (n ℓ : ℕ) := Node n ℓ × GadgetBit (Cell n ℓ)

def selectorBit (u : Node n ℓ) (i : Fin 2) : Var n ℓ := (u, .inl i)
def stringBit (u : Node n ℓ) (t : Copy) (k : Fin n) : Var n ℓ := (u, .inr (t, .inl k))
def pointerBit (u : Node n ℓ) (t : Copy) (e : Bool) (j : Fin ℓ) : Var n ℓ := (u, .inr (t, .inr (e, j)))

/-- (11.2), for the copies `t` and `t'`: if pointer `e` of the node `(i, v)` is `v'` and its bit `k` is `b`, then
bit `k` of the node `(i + 1, v')` is also `b`, except that bit `i` is `e`. -/
def pointerClause (i : Fin n) (v v' : Address ℓ) (t t' : Copy) (e : Bool) (k : Fin n) (b : Bool) : Clause (Var n ℓ) :=
  differs (selectorBit (i.castSucc, v)) t ++ differs (selectorBit (i.succ, v')) t' ++
    differs (pointerBit (i.castSucc, v) t e) v' ++
    [(stringBit (i.castSucc, v) t k, !b), (stringBit (i.succ, v') t' k, if k = i then e else b)]

/-- (11.3), for the copy `t`: if the leaf `v` has the index `q`, then its string falsifies the literal `l`. -/
def leafClause (v q : Address ℓ) (t : Copy) (l : Literal (Fin n)) : Clause (Var n ℓ) :=
  differs (selectorBit (.last n, v)) t ++ differs (pointerBit (.last n, v) t false) q ++
    [(stringBit (.last n, v) t l.1, !l.2)]

/-- The paper's `Φ`. -/
def formula (F : Address ℓ → Clause (Fin n)) : CNF (Var n ℓ) :=
  ((allOf (Fin n × Address ℓ × Address ℓ × Copy × Copy × Bool × Fin n × Bool)).map
    fun (i, v, v', t, t', e, k, b) => pointerClause i v v' t t' e k b) ++
  (allOf (Address ℓ × Address ℓ × Copy)).flatMap fun (v, q, t) => (F q).map (leafClause v q t)

variable {F : Address ℓ → Clause (Fin n)}

theorem forall_mem_formula {P : Clause (Var n ℓ) → Prop} : (∀ C ∈ formula F, P C) ↔
    (∀ i v v' t t' e k b, P (pointerClause i v v' t t' e k b)) ∧ ∀ v q t, ∀ l ∈ F q, P (leafClause v q t l) := by
  simp only [formula, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map, Complexity.mem_allOf,
    forall_const, Prod.forall]

theorem pointerClause_mem (i v v' t t' e k b) : pointerClause i v v' t t' e k b ∈ formula F :=
  (forall_mem_formula.1 fun _ h => h).1 i v v' t t' e k b

theorem leafClause_mem (v q t) {l} (hl : l ∈ F q) : leafClause v q t l ∈ formula F :=
  (forall_mem_formula.1 fun _ h => h).2 v q t l hl

/-! ## What the formula says -/

/-- What the node `u` holds under the assignment `x`. -/
def contents (x : Var n ℓ → Bool) (u : Node n ℓ) : Cell n ℓ → Bool := selected fun j => x (u, j)

def string (z : Cell n ℓ → Bool) (k : Fin n) : Bool := z (.inl k)
def pointer (z : Cell n ℓ → Bool) (e : Bool) : Address ℓ := fun j => z (.inr (e, j))

variable {x : Var n ℓ → Bool}

theorem holds_pointerClause {i v v' t t' e k b} : (pointerClause i v v' t t' e k b).Holds x ↔
    ((selector fun j => x ((i.castSucc, v), j)) = t → (selector fun j => x ((i.succ, v'), j)) = t' →
      pointer (contents x (i.castSucc, v)) e = v' → string (contents x (i.castSucc, v)) k = b →
      string (contents x (i.succ, v')) k = if k = i then e else b) := by
  simp only [pointerClause, List.append_assoc, holds_append, holds_differs, Clause.holds_cons, Clause.not_holds_nil,
    or_false, Bool.eq_not, ← imp_iff_not_or]
  exact forall_congr' fun ht => forall_congr' fun ht' => by subst ht ht'; rfl

theorem holds_leafClause {v q t l} : (leafClause v q t l).Holds x ↔
    ((selector fun j => x ((.last n, v), j)) = t → pointer (contents x (.last n, v)) false = q →
      string (contents x (.last n, v)) l.1 ≠ l.2) := by
  simp only [leafClause, List.append_assoc, holds_append, holds_differs, Clause.holds_cons, Clause.not_holds_nil,
    or_false, Bool.eq_not, ← imp_iff_not_or]
  exact forall_congr' fun ht => by subst ht; rfl

/-- In a solution, every choice of the first `i` bits is held by some node on level `i`. -/
theorem exists_node (solution : (formula F).Holds x) (a : Fin n → Bool) (i : Fin (n + 1)) :
    ∃ v, ∀ k : Fin n, k.val < i → string (contents x (i, v)) k = a k := by
  induction i using Fin.induction with
  | zero => exact ⟨default, by simp⟩
  | succ i ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨pointer (contents x (i.castSucc, v)) (a i), fun k hk => ?_⟩
    rw [holds_pointerClause.1 (solution _ (pointerClause_mem i v _ _ _ (a i) k _)) rfl rfl rfl rfl]
    grind

/-- The formula is false for a trivial reason: there are too few leaves. -/
theorem formula_unsatisfiable (few : ℓ < n) : ¬(formula F).Satisfiable := by
  rintro ⟨x, solution⟩
  have onto : Function.Surjective fun v => string (contents x (.last n, v)) := fun a =>
    (exists_node solution a (.last n)).imp fun v hv => funext fun k => hv k k.isLt
  have : 2 ^ n ≤ 2 ^ ℓ := by simpa using Fintype.card_le_of_surjective _ onto
  exact this.not_gt (Nat.pow_lt_pow_right one_lt_two few)

/-! ## Its length -/

@[simp] theorem length_pointerClause (i : Fin n) (v v' : Address ℓ) (t t' e k b) :
    (pointerClause i v v' t t' e k b).length = ℓ + 6 := by
  simp only [pointerClause, differs, List.length_append, List.length_ofFn]; grind

@[simp] theorem length_leafClause (v q : Address ℓ) (t) (l : Literal (Fin n)) :
    (leafClause v q t l).length = ℓ + 3 := by
  simp only [leafClause, differs, List.length_append, List.length_ofFn]; grind

theorem size_formula : (formula F).size = 64 * (n * 2 ^ ℓ) ^ 2 * (ℓ + 6) +
    ((allOf (Address ℓ × Address ℓ × Copy)).map fun p => (F p.2.1).length * (ℓ + 3)).sum := by
  simp [CNF.size, formula, List.flatMap_def, List.sum_flatten, Function.comp_def, length_allOf]
  ring

theorem le_size_formula : (n * 2 ^ ℓ) ^ 2 ≤ (formula F).size := by
  rw [size_formula, Nat.mul_add]; omega

theorem size_formula_le (width : ∀ q, (F q).length ≤ 3) :
    (formula F).size ≤ (64 * n ^ 2 + 12) * (2 ^ ℓ) ^ 2 * (ℓ + 6) := by
  rw [size_formula]
  grw [List.sum_le_length_nsmul _ (3 * (ℓ + 6)) (List.forall_mem_map.2 fun p _ => Nat.mul_le_mul (width _) (by omega))]
  simp [length_allOf]
  exact le_of_eq (by ring)

end DenseCNF.Search
