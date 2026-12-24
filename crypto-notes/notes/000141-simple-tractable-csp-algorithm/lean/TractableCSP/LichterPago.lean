import TractableCSP.LichterPago.Tseitin

/-!
# Why every partial solution is fixed in turn (Section 2.2)

If the equations are only a final check, then each prime can switch on the system that it is blind to. The algorithm takes
this choice away: a partial solution has to pick a half, and the prime of that half deletes it.
-/

noncomputable section
namespace TractableCSP.LichterPago
open Finset

variable {p d k n n₂ n₃ : ℕ} {X₂ : System 2 n₂} {X₃ : System 3 n₃}

/-! ## The language is tractable -/

/-- The four blocks are the two fields and the two values "off". -/
def block : Value → Bool ⊕ Bool := Sum.map Option.isSome Option.isSome

/-- The operation is x - y + z within a field, the remaining argument if two lie in the same block, and otherwise x. -/
def operation : Value → Value → Value → Value
  | .inl (some x), .inl (some y), .inl (some z) => .inl (some (x - y + z))
  | .inr (some x), .inr (some y), .inr (some z) => .inr (some (x - y + z))
  | x, y, z => if block x = block y then z else if block x = block z then y else x

/-- On one side, it is x - y + z if all three arguments are on, and otherwise returns one of them. -/
def onSide : Option (ZMod p) → Option (ZMod p) → Option (ZMod p) → Option (ZMod p)
  | some x, some y, some z => some (x - y + z)
  | x, y, z => if x.isSome = y.isSome then z else if x.isSome = z.isSome then y else x

theorem operation_holdsOrOff {side : Option (ZMod p) → Value}
    (commutes : ∀ x y z, operation (side x) (side y) (side z) = side (onSide x y z)) {e : Equation p}
    (t : Fin 3 → Fin 3 → Value) (mem : ∀ m, t m ∈ holdsOrOff side e) :
    (fun j => operation (t 0 j) (t 1 j) (t 2 j)) ∈ holdsOrOff side e := by
  -- If one of the three tuples is off, then the result is one of the tuples.
  obtain ⟨x, hx, t₀⟩ | t₀ := mem 0 <;> obtain ⟨y, hy, t₁⟩ | t₁ := mem 1 <;> obtain ⟨z, hz, t₂⟩ | t₂ := mem 2 <;>
    simp only [t₀, t₁, t₂, commutes]
  · refine .inl ⟨fun j => x j - y j + z j, ?_, fun _ => rfl⟩
    simp only [Holds, Fin.sum_univ_three] at hx hy hz ⊢
    linear_combination hx - hy + hz
  all_goals first | exact .inr fun _ => rfl | exact .inl ⟨_, ‹_›, fun _ => rfl⟩

/-- The pair (u, v) lies in the link. -/
def Linked (u v : Value) : Prop := ∃ a b, u = .inl a ∧ v = .inr b ∧ (a = none ↔ b ≠ none)

instance : DecidableRel Linked := fun _ _ => by unfold Linked; infer_instance

theorem operation_link (t : Fin 3 → Fin 2 → Value) (mem : ∀ m, t m ∈ link) :
    (fun j => operation (t 0 j) (t 1 j) (t 2 j)) ∈ link := by
  have checked : ∀ x x', Linked x x' → ∀ y y', Linked y y' → ∀ z z', Linked z z' →
      Linked (operation x y z) (operation x' y' z') := by decide +kernel
  exact checked _ _ (mem 0) _ _ (mem 1) _ _ (mem 2)

theorem is_tractable : IsTractable := by
  refine ⟨3, fun x => operation (x 0) (x 1) (x 2), Fin.cases operation_link fun i => ?_, by unfold IsTaylor; decide +kernel⟩
  have equations : ∀ (e : Equation 2 ⊕ Equation 3) (t : Fin 3 → Fin 3 → Value),
      (∀ m, t m ∈ e.elim (holdsOrOff .inl) (holdsOrOff .inr)) →
        (fun j => operation (t 0 j) (t 1 j) (t 2 j)) ∈ e.elim (holdsOrOff .inl) (holdsOrOff .inr)
    | .inl _ => operation_holdsOrOff (by decide)
    | .inr _ => operation_holdsOrOff (by decide)
  exact equations (number.symm i)

/-! ## The partial solutions of the instance -/

/-- The assignment s satisfies the constraints inside T. -/
structure SatisfiesOn (X₂ : System 2 n₂) (X₃ : System 3 n₃) (T : Finset (Fin n₂ ⊕ Fin n₃)) (s : Fin n₂ ⊕ Fin n₃ → Value) :
    Prop where
  two : ∀ e ∈ X₂, (∀ j, .inl (e.2 j) ∈ T) → (fun j => s (.inl (e.2 j))) ∈ holdsOrOff .inl e.1
  three : ∀ e ∈ X₃, (∀ j, .inr (e.2 j) ∈ T) → (fun j => s (.inr (e.2 j))) ∈ holdsOrOff .inr e.1
  linked : ∀ u v, .inl u ∈ T → .inr v ∈ T → ∃ a b, s (.inl u) = .inl a ∧ s (.inr v) = .inr b ∧ (a = none ↔ b ≠ none)

variable {T : Finset (Fin n₂ ⊕ Fin n₃)}

theorem satisfiesOn_iff {s : Fin n₂ ⊕ Fin n₃ → Value} : SatisfiesOn X₂ X₃ T s ↔
    ∀ c ∈ either X₂ X₃, (∀ j, c.2 j ∈ T) → (fun j => s (c.2 j)) ∈ orLanguage.rel c.1 := by
  have relation (e) : orLanguage.rel (number e).succ = e.elim (holdsOrOff .inl) (holdsOrOff .inr) :=
    congrArg (Sum.elim (holdsOrOff .inl) (holdsOrOff .inr)) (number.symm_apply_apply e)
  simp only [either, List.forall_mem_append, List.forall_mem_map, relation]
  exact ⟨fun ⟨two, three, linked⟩ => ⟨⟨two, three⟩, fun (u, v) _ seen => linked u v (seen (0 : Fin 2)) (seen (1 : Fin 2))⟩,
    fun ⟨⟨two, three⟩, linked⟩ => ⟨two, three, fun u v hu hv => linked (u, v) (by simp) (Fin.forall_fin_two.2 ⟨hu, hv⟩)⟩⟩

/-- The variables modulo 2 have the values x, and the others are off. -/
def firstOn (x : Fin n₂ → ZMod 2) : Fin n₂ ⊕ Fin n₃ → Value := Sum.map (fun u => some (x u)) fun _ => none

/-- The variables modulo 3 have the values x, and the others are off. -/
def secondOn (x : Fin n₃ → ZMod 3) : Fin n₂ ⊕ Fin n₃ → Value := Sum.map (fun _ => none) fun v => some (x v)

theorem satisfiesOn_firstOn {x : Fin n₂ → ZMod 2}
    (solves : ∀ e ∈ X₂, (∀ j, .inl (e.2 j) ∈ T) → Holds e.1 fun j => x (e.2 j)) : SatisfiesOn X₂ X₃ T (firstOn x) :=
  ⟨fun e mem seen => .inl ⟨_, solves e mem seen, fun _ => rfl⟩, fun _ _ _ => .inr fun _ => rfl, by simp [firstOn]⟩

theorem satisfiesOn_secondOn {x : Fin n₃ → ZMod 3}
    (solves : ∀ e ∈ X₃, (∀ j, .inr (e.2 j) ∈ T) → Holds e.1 fun j => x (e.2 j)) : SatisfiesOn X₂ X₃ T (secondOn x) :=
  ⟨fun _ _ _ => .inr fun _ => rfl, fun e mem seen => .inl ⟨_, solves e mem seen, fun _ => rfl⟩, by simp [secondOn]⟩

/-! ## The algorithm is not fooled -/

/-- **A prime refutes its own half.** Suppose that a surviving value of u switches on a system modulo p. Fix that value by
a table modulo p, discard the rows that do not contain it, and add up the others. The sum solves the system. -/
theorem solvable_of_switched_on {V D : Type} {Z : Family fun _ : V => D} (stable : Stable d k Z) (level : 4 ≤ k)
    (prime : p.Prime) (small : p ≤ d) {X : System p n} (place : Fin n → V) (read : D → ZMod p) {u : V} {z : V → D}
    (survives : z ∈ Z {u})
    (on : ∀ e ∈ X, ∀ T, u ∈ T → (∀ j, place (e.2 j) ∈ T) → ∀ y ∈ Z T, y u = z u →
      Holds e.1 fun j => read (y (place (e.2 j)))) : Solvable X := by
  classical
  have conditioned : Stable d 3 (Z.condition {u} z) := stable.condition survives level
  obtain ⟨ν, -, supported⟩ := conditioned.extendable ∅ _ conditioned.nonempty.some_mem p prime small
  refine ⟨fun v => ∑ i, read (ν.row i (place v)), fun e mem => ?_⟩
  -- The errors of the rows in the equation e cancel.
  let C : Finset V := univ.image fun j => place (e.2 j)
  have inside (j) : place (e.2 j) ∈ C := mem_image_of_mem _ (mem_univ j)
  have errors := (supported C card_image_le).sum_eq_zero (fun y => ∑ j, e.1.1 j * read (y (place (e.2 j))) - e.1.2)
    (fun x y agree => by simp [agree _ (inside _)]) fun y ⟨survives, agree⟩ =>
      sub_eq_zero.2 (on e mem _ (by simp) (fun j => mem_union_right _ (inside j)) y survives (agree u (by simp)))
  rw [sum_sub_distrib, sum_comm] at errors
  simpa [Holds, mul_sum, ν.total, sub_eq_zero] using errors

theorem not_fooled : NotFooled := by
  intro n₂ n₃ X₂ X₃ unsolvable₂ unsolvable₃ k d level primes accepts
  obtain ⟨Z, stable, solves⟩ := accepts.exists_stable (by omega)
  have satisfies {T y} (mem : y ∈ Z T) : SatisfiesOn X₂ X₃ T y := satisfiesOn_iff.2 (solves T y mem)
  have has_variable {p n} {X : System p n} (unsolvable : ¬ Solvable X) : Nonempty (Fin n) :=
    by_contra fun none => unsolvable ⟨0, fun e _ => (none ⟨e.2 0⟩).elim⟩
  obtain ⟨u⟩ := has_variable unsolvable₂
  obtain ⟨v⟩ := has_variable unsolvable₃
  -- A survivor on one variable of each system has to pick a half.
  obtain ⟨z, survives⟩ := stable.exists_tuple (U := {.inl u, .inr v}) (card_le_two.trans (by omega))
  obtain ⟨a, b, at_u, at_v, one_off⟩ := (satisfies survives).linked u v (by simp) (by simp)
  by_cases off : b = none
  · -- It switches off v, and thereby switches on X₂.
    refine unsolvable₂ (solvable_of_switched_on stable level Nat.prime_two (by omega) .inl (Sum.elim (·.getD 0) 0)
      (stable.value survives (v := .inr v) (by simp)) fun e mem T has_v seen y hy same => ?_)
    obtain ⟨x, holds, values⟩ | all_off := (satisfies hy).two e mem seen
    · simpa [values] using holds
    · simpa [all_off, same, at_v, off] using (satisfies hy).linked (e.2 0) v (seen 0) has_v
  · -- It switches off u, and thereby switches on X₃.
    refine unsolvable₃ (solvable_of_switched_on stable level Nat.prime_three primes .inr (Sum.elim 0 (·.getD 0))
      (stable.value survives (v := .inl u) (by simp)) fun e mem T has_u seen y hy same => ?_)
    obtain ⟨x, holds, values⟩ | all_off := (satisfies hy).three e mem seen
    · simpa [values] using holds
    · simpa [all_off, same, at_u, one_off.2 off] using (satisfies hy).linked u (e.2 0) has_u (seen 0)

/-- The instance says what it should: it has a solution exactly when one of the two systems has. -/
theorem hasSolution_either : HasSolution (either X₂ X₃) ↔ Solvable X₂ ∨ Solvable X₃ := by
  constructor
  · intro solution
    by_contra! neither
    exact not_fooled _ _ X₂ X₃ neither.1 neither.2 4 3 le_rfl le_rfl (solution.accepts 4 3)
  · have solution {s} (h : SatisfiesOn X₂ X₃ univ s) : HasSolution (either X₂ X₃) :=
      ⟨s, fun c mem => satisfiesOn_iff.1 h c mem fun _ => mem_univ _⟩
    rintro (⟨x, solves⟩ | ⟨x, solves⟩)
    · exact solution (satisfiesOn_firstOn fun e mem _ => solves e mem)
    · exact solution (satisfiesOn_secondOn fun e mem _ => solves e mem)

/-! ## A final check is fooled -/

theorem final_check_fooled : FinalCheckFooled := by
  intro k
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨n₂, X₂, unsolvable₂, L₂, denominator₂, -, solves₂⟩ := exists_deceptive_system 2 k
  obtain ⟨n₃, X₃, unsolvable₃, L₃, denominator₃, -, solves₃⟩ := exists_deceptive_system 3 k
  -- Switching on either system gives distributions for the whole instance.
  let first := L₂.map .inl (firstOn (n₃ := n₃)) (by simp [Agree, firstOn])
  let second := L₃.map .inr (secondOn (n₂ := n₂)) (by simp [Agree, secondOn])
  have first_solves : first.support ⊆ partialSolutions k (either X₂ X₃) := first.support_subset fun U size i =>
    satisfiesOn_iff.1 (satisfiesOn_firstOn fun e mem seen => solves₂ _ (card_placed_le _ size) i e mem (by simpa using seen))
  have second_solves : second.support ⊆ partialSolutions k (either X₂ X₃) := second.support_subset fun U size i =>
    satisfiesOn_iff.1 (satisfiesOn_secondOn fun e mem seen => solves₃ _ (card_placed_le _ size) i e mem (by simpa using seen))
  -- Their denominators are a power of 2 and a power of 3, so they combine into an integer solution.
  have integer := first.extendable_of_coprime second
    (((Nat.Coprime.pow n₂ n₃ (by decide)).coprime_dvd_left denominator₂).coprime_dvd_right denominator₃)
  refine ⟨n₂, n₃, X₂, X₃, unsolvable₂, unsolvable₃, by simp [hasSolution_either, unsolvable₂, unsolvable₃],
    _, Set.union_subset first_solves second_solves, ⟨fun _ => none, ?_⟩,
    fun z mem => mem.elim (first.consistent Set.subset_union_left) (second.consistent Set.subset_union_right),
    fun _ _ => integer.of_int⟩
  obtain ⟨μ, solves⟩ := integer
  by_contra outside
  exact zero_ne_one ((solves.support _ (by simp [vars]) outside).symm.trans solves.fixes.1)

end TractableCSP.LichterPago
