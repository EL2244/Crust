import DenseCNF.ProofSearch.Formula
/-!
# The satisfiable case: a short refutation

A solution `a` of `F` exposes the false tree by following a single branch. From the leaves up to the root, we derive
that no node on level `i` holds the first `i` bits of `a`. We do this for each copy of a node directly, where the paper
first refutes the formula without the gadgets.
-/
noncomputable section
namespace DenseCNF.Search
open ProofSystems
open Complexity (allOf length_allOf)
variable {n ℓ : ℕ} {F : Address ℓ → Clause (Fin n)} (a : Fin n → Bool)

/-- The paper's `D_{i,v}`, for the copy `t`: the string of `u = (i, v)` differs from `a` in its first `i` bits. -/
def offBranch (u : Node n ℓ) (t : Copy) : Clause (Var n ℓ) :=
  ((List.finRange n).filter fun k : Fin n => k.val < u.1.val).map fun k => (stringBit u t k, !a k)

/-- The lines which say that the selected copy of every node on level `i` is off the branch. -/
def level (ℓ : ℕ) (i : Fin (n + 1)) : CNF (Var n ℓ) :=
  (allOf (Address ℓ × Copy)).map fun (v, t) => offBranch a (i, v) t ++ differs (selectorBit (i, v)) t

theorem length_level (i : Fin (n + 1)) : (level a ℓ i).length = 2 ^ ℓ * 4 := by simp [level, length_allOf]

/-- A leaf is off the branch, since it falsifies some clause and `a` does not. -/
theorem derives_leaves (solution : ∀ q, (F q).Holds a) :
    ∀ A ∈ level a ℓ (.last n), Derives (formula F) [] A (2 ^ ℓ * 2) := by
  refine List.forall_mem_map.2 fun (v, t) _ => Derives.by_cases (pointerBit (.last n, v) t false) fun q => ?_
  obtain ⟨l, hl, true_at_a⟩ := solution q
  have : (stringBit (.last n, v) t l.1, !l.2) ∈ offBranch a (.last n, v) t :=
    List.mem_map.2 ⟨l.1, by simp, by rw [true_at_a]⟩
  exact .of_clause (leafClause_mem v q t hl) (by simp only [leafClause]; grind)

/-- A node is off the branch, since otherwise the child that `a` chooses would be on it. -/
theorem derives_level (i : Fin n) :
    ∀ A ∈ level a ℓ i.castSucc, Derives (formula F) (level a ℓ i.succ) A (2 ^ ℓ * (4 * (4 * n + 2) + 1)) := by
  refine List.forall_mem_map.2 fun (v, t) _ => ?_
  -- Find the child and its selected copy.
  refine Derives.by_cases (pointerBit (i.castSucc, v) t (a i)) fun v' => ?_
  refine Derives.by_cases (selectorBit (i.succ, v')) fun t' => ?_
  have child : offBranch a (i.succ, v') t' ++ differs (selectorBit (i.succ, v')) t' ∈ level a ℓ i.succ :=
    List.mem_map.2 ⟨(v', t'), Complexity.mem_allOf _, rfl⟩
  have short : (offBranch a (i.succ, v') t').length ≤ n := by
    grw [offBranch, List.length_map, List.length_filter_le, List.length_finRange]
  -- It is off the branch, but each of its first `i + 1` bits agrees with `a`.
  refine (Derives.resolve_away (A := offBranch a (i.succ, v') t') (c := 3)
    (.infer₁ (.weaken (by grind)) (.of_mem child)) (List.forall_mem_map.2 fun k hk => ?_)).mono (by omega)
  have clause (b) : pointerClause i v v' t t' (a i) k b ∈ formula F := pointerClause_mem ..
  by_cases new : k = i
  · refine .infer₂ (.resolve (stringBit (i.castSucc, v) t k) ?_ ?_)
      (Derives.of_clause (clause false) (.refl _)) (Derives.of_clause (clause true) (.refl _)) <;>
    simp only [pointerClause] <;> grind
  · have : (stringBit (i.castSucc, v) t k, !a k) ∈ offBranch a (i.castSucc, v) t := List.mem_map.2 ⟨k, by grind, rfl⟩
    exact (Derives.of_clause (clause (a k)) (by simp only [pointerClause]; grind)).mono (by omega)

/-- From level `i`, we reach the root, and there the empty clause. -/
theorem derives_empty (i : Fin (n + 1)) :
    Derives (formula F) (level a ℓ i) [] (i * (64 * n + 36) * (2 ^ ℓ) ^ 2 + 4) := by
  induction i using Fin.induction with
  | zero =>
    refine (Derives.by_cases (selectorBit (0, default)) fun t => .of_mem ?_).mono (by simp)
    exact List.mem_map.2 ⟨(default, t), Complexity.mem_allOf _, by simp [offBranch]⟩
  | succ i ih =>
    refine (Derives.of_lemmas (derives_level a i) ih).mono (le_of_eq ?_)
    simp only [length_level, Fin.val_succ, Fin.val_castSucc]
    ring

/-- **Theorem 11.7 (a).** If `F` has a solution, then `Φ` has a resolution refutation of linear size. -/
theorem short_refutation (hn : 1 ≤ n) (solution : ∀ q, (F q).Holds a) :
    HasResolutionRefutation (formula F) (112 * (formula F).size) := by
  obtain ⟨lines, refutes, size⟩ := (Derives.of_lemmas (derives_leaves a solution) (derives_empty a _)).refutation
  refine ⟨lines, refutes, mod_cast size.trans ?_⟩
  grw [← le_size_formula, length_level, Fin.val_last]
  have : 1 ≤ (2 ^ ℓ) ^ 2 := Nat.one_le_pow _ _ (Nat.two_pow_pos ℓ)
  have := Nat.mul_le_mul_right ((2 ^ ℓ) ^ 2) hn
  have := Nat.mul_le_mul_right (n * (2 ^ ℓ) ^ 2) hn
  linarith

end DenseCNF.Search
