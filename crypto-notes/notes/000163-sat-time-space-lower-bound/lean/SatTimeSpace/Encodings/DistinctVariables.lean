import SatTimeSpace.Definitions.Formulas
import SatTimeSpace.LocalReduction.Constraints
/-!
# From φ to φ′ (Appendix B.1)

Each literal of φ becomes a variable of its own, in three copies, one for each position in a clause.
Further clauses forbid a literal and its negation to be true together. Then every clause has three
distinct variables, and the places of the negation signs do not depend on φ.

The formula φ has `m` clauses over `m` variables. The new variables are numbered from `N` on. There
are `N` blocks of 19 clauses, which go through the clauses and the variables of φ cyclically. The
repetition makes the clauses outnumber the variables.
-/
namespace SatTimeSpace.DistinctVariables
open ProofSystems (CNF)

/-- The paper's y_{i,g,p}, for the literal `l` at the position `p`. Its y_* is number N + 6 m. -/
def copy (N m : ℕ) (l : Literal) (p : ℕ) : ℕ := N + (6 * (l.2 % m) + 3 * l.1.toNat + p)

/-- A clause `c` of φ, and the clauses that make the copies of the variable `k` consistent. -/
def block (N m k : ℕ) (c : Clause) : CNF ℕ :=
  [(copy N m c.1 0, true), (copy N m c.2.1 1, true), (copy N m c.2.2 2, true)] ::
    (List.range 3).flatMap fun p => (List.range 3).flatMap fun p' => [true, false].map fun sign =>
      [(copy N m (false, k) p, false), (copy N m (true, k) p', false), (N + 6 * m, sign)]

/-- φ′. -/
def formula (N m : ℕ) (φ : ℕ → Clause) : CNF ℕ :=
  (List.range N).flatMap fun k => block N m k (φ (k % m))

variable {N m k : ℕ} {c : Clause} {φ : ℕ → Clause}

theorem forall_mem_block {P : ProofSystems.Clause ℕ → Prop} : (∀ C ∈ block N m k c, P C) ↔
    P [(copy N m c.1 0, true), (copy N m c.2.1 1, true), (copy N m c.2.2 2, true)] ∧
    ∀ p < 3, ∀ p' < 3, ∀ sign,
      P [(copy N m (false, k) p, false), (copy N m (true, k) p', false), (N + 6 * m, sign)] := by
  have both : ∀ sign, sign ∈ [true, false] := by decide
  rw [block, List.forall_mem_cons]
  simp only [List.forall_mem_flatMap, List.forall_mem_map, List.mem_range, both, true_imp_iff]

theorem forall_mem_formula {P : ProofSystems.Clause ℕ → Prop} :
    (∀ C ∈ formula N m φ, P C) ↔ ∀ k < N, ∀ C ∈ block N m k (φ (k % m)), P C := by
  simp only [formula, List.forall_mem_flatMap, List.mem_range]

/-! ## Its shape -/

theorem signs_fixed :
    (block N m k c).map (List.map Prod.snd) = (block N m 0 default).map (List.map Prod.snd) := rfl

theorem variables_between (hm : 0 < m) : ∀ C ∈ block N m k c, ∀ l ∈ C, N ≤ l.1 ∧ l.1 ≤ N + 6 * m := by
  have between : ∀ l, ∀ p < 3, N ≤ copy N m l p ∧ copy N m l p ≤ N + 6 * m := fun l p hp => by
    have := Nat.mod_lt l.2 hm
    have := l.1.toNat_le
    unfold copy
    omega
  rw [forall_mem_block]
  simp +contextual only [List.forall_mem_cons, between]
  simp [between]

theorem three_distinct (hm : 0 < m) :
    ∀ C ∈ block N m k c, C.length = 3 ∧ (C.map Prod.fst).Nodup := by
  have := Nat.mod_lt k hm
  refine forall_mem_block.2 ⟨⟨rfl, ?_⟩, fun p hp p' hp' sign => ⟨rfl, ?_⟩⟩ <;>
    simp [copy] <;> omega

theorem numVariables_le {ψ : CNF ℕ} {V : ℕ} : numVariables ψ ≤ V ↔ ∀ C ∈ ψ, ∀ l ∈ C, l.1 < V := by
  simp only [numVariables, Finset.sup_le_iff, List.mem_toFinset, List.forall_mem_flatten,
    Nat.add_one_le_iff]

theorem numVariables_formula (hm : 0 < m) (hN : 0 < N) :
    numVariables (formula N m φ) = N + 6 * m + 1 := by
  refine le_antisymm (numVariables_le.2 <| forall_mem_formula.2 fun k _ C hC l hl =>
    Nat.lt_succ_of_le (variables_between hm C hC l hl).2) ?_
  -- The variable y_* occurs in the first block.
  have first := forall_mem_formula.1 (numVariables_le.1 (le_refl (numVariables (formula N m φ)))) 0 hN
  exact (forall_mem_block.1 first).2 0 (by decide) 0 (by decide) true (N + 6 * m, true) (by simp)

theorem length_formula : (formula N m φ).length = N * 19 := by
  have length : ∀ k c, (block N m k c).length = 19 := fun _ _ => rfl
  simp [formula, length, List.map_const']

theorem isThreeCNF (hm : 0 < m) (hN : m ≤ N) : IsThreeCNF (formula N m φ) :=
  ⟨forall_mem_formula.2 fun _ _ => three_distinct hm, by
    rw [numVariables_formula hm (by omega), length_formula]; omega⟩

/-! ## It is satisfiable exactly if φ is -/

/-- Give each copy the value of its literal. -/
theorem satisfiable_of {la : ℕ} (below : ∀ i, (φ i).Below la) (h : Satisfiable φ la) :
    (formula N (2 ^ la) φ).Satisfiable := by
  obtain ⟨v, holds⟩ := h
  obtain ⟨y, value⟩ : ∃ y : ℕ → Bool, ∀ l, ∀ p < 3,
      y (copy N (2 ^ la) l p) = (v (l.2 % 2 ^ la) == l.1) := by
    refine ⟨fun i => v ((i - N) / 6) == decide (3 ≤ (i - N) % 6), fun ⟨sign, i⟩ p hp => ?_⟩
    have := sign.toNat_le
    dsimp only [copy]
    congr 1
    · congr 1; omega
    · cases sign <;> simp <;> omega
  refine ⟨y, forall_mem_formula.2 fun k _ => forall_mem_block.2 ⟨?_, fun p hp p' hp' sign => ?_⟩⟩
  · obtain ⟨h₁, h₂, h₃⟩ := below (k % 2 ^ la)
    have := holds _ (Nat.mod_lt k (Nat.two_pow_pos la))
    simpa only [ProofSystems.Clause.Holds, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, value _ 0 (by decide), value _ 1 (by decide),
      value _ 2 (by decide), Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂, Nat.mod_eq_of_lt h₃,
      beq_iff_eq, Clause.Holds] using this
  · cases truth : v (k % 2 ^ la)
    · exact ⟨_, .tail _ (.head _), by simp [value _ p' hp', truth]⟩
    · exact ⟨_, .head _, by simp [value _ p hp, truth]⟩

/-- Make a variable true if a copy of its positive literal is. -/
theorem of_satisfiable {la : ℕ} (below : ∀ i, (φ i).Below la) (hN : 2 ^ la ≤ N)
    (h : (formula N (2 ^ la) φ).Satisfiable) : Satisfiable φ la := by
  obtain ⟨y, holds⟩ := h
  have holds := fun k (hk : k < 2 ^ la) =>
    forall_mem_block.1 (forall_mem_formula.1 holds k (by omega))
  simp only [ProofSystems.Clause.Holds, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left] at holds
  let v (i : ℕ) : Bool := (List.range 3).any fun p => y (copy N (2 ^ la) (true, i) p)
  have sound : ∀ l : Literal, ∀ p < 3, l.2 < 2 ^ la → y (copy N (2 ^ la) l p) → v l.2 = l.1 := by
    rintro ⟨_ | _, i⟩ p hp hi copy_true
    · refine List.any_eq_false.2 fun p' hp' other => ?_
      simpa [copy_true, other] using
        (holds i hi).2 p hp p' (List.mem_range.1 hp') (!y (N + 6 * 2 ^ la))
    · exact List.any_eq_true.2 ⟨p, List.mem_range.2 hp, copy_true⟩
  refine ⟨v, fun k hk => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := below k
  have clause := (holds k hk).1
  rw [Nat.mod_eq_of_lt hk] at clause
  exact clause.imp (sound _ 0 (by decide) h₁)
    (Or.imp (sound _ 1 (by decide) h₂) (sound _ 2 (by decide) h₃))

end SatTimeSpace.DistinctVariables
