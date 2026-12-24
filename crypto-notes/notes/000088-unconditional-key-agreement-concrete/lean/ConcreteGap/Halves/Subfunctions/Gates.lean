import ConcreteGap.Halves.Subfunctions.Potential

/-!
# Counting subfunctions: one gate

Given descriptions of the two arguments of a gate, we split the case so that the gate has a description. Either both
arguments carry their functions, or one is a constant that lets the other pass, or the gate is constant.
-/

noncomputable section
namespace ConcreteGap.Subfunctions
open Complexity Finset Classical

variable {Par Var β : Type} {out : Par → β} {p : Finset Par} {U : List (Use Par Var)} {Z : Finset (Par → F2)} {x M : ℚ}
  {f g k : Par × Var → F2} {isAnd exact : Bool}

/-- The wire depends on the parameters only. -/
def IsParameter (f : Par × Var → F2) : Prop := ∀ a z z', f (a, z) = f (a, z')

/-- The claim, for a case in which the first use has a given description. -/
theorem Bounded.count_le (h : Bounded out ((k, exact) :: U) M) (hM : 0 ≤ M) (rest : Describes p U Z x) {m C y σ} {held : Bool}
    (holds : held → σ ∈ Z) (p') (sub : p' ⊆ p) (fits : ∀ a ∈ p', Carries k m y σ a ∨ IsConstant k C a) :
    count out p' ≤ M * (base ^ #Z * x) * price exact m #C held := by
  have table : ∀ exact m (C : Finset F2) (held mem : Bool), (held → mem) →
    price exact m #C (listed exact m && mem) ≤ price exact m #C held := by decide +kernel
  refine (h p' _ _ (.cons fits (rest.mono sub))).trans ?_
  rw [potential_cons, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (table _ _ _ _ _ (by simpa using holds))
    (mul_nonneg hM (mul_nonneg (pow_pos base_pos _).le rest.nonneg))

/-- Fixing a sign, if it is held. -/
theorem Describes.fix_held (h : Describes p U Z x) {σ : Par → F2} {s : F2} (constant : ∀ a ∈ p, σ a = s) {held : Bool}
    (holds : held → σ ∈ Z) : ∃ Z' x', Describes p U Z' x' ∧ (∀ τ ∈ Z, (held → σ ≠ τ) → τ ∈ Z') ∧
      base ^ #Z' * x' ≤ (discount / base) ^ held.toNat * (base ^ #Z * x) := by
  cases held
  · exact ⟨Z, x, h, fun _ mem _ => mem, by simp⟩
  obtain ⟨x', -, lighter, fixed⟩ := h.fix constant
  refine ⟨_, x', fixed, fun τ mem ne => mem_erase.2 ⟨(ne rfl).symm, mem⟩,
    (mul_le_mul_of_nonneg_left (lighter (holds rfl)) (pow_pos base_pos _).le).trans_eq ?_⟩
  have := base_pos.ne'
  rw [← card_erase_add_one (holds rfl), pow_succ, Bool.toNat_true]
  field_simp

variable [Nonempty Var]

/-- If the second argument is constant, the gate passes on the first, or it is an AND that is blocked. -/
theorem exists_passed (gate : ∀ w, k w = gateOp isAnd (f w) (g w)) (m : Sign) (y : Var → F2) (σ : Par → F2) (C : Finset F2) :
    ∃ y' σ', (passedSign isAnd m C ≠ .free → σ' = σ) ∧ ∀ a, Carries f m y σ a → IsConstant g C a →
      Carries k (passedSign isAnd m C) y' σ' a ∨ (isAnd ∧ 0 ∈ C ∧ ∀ z, k (a, z) = 0) := by
  cases isAnd
  · by_cases one : #C = 1
    · obtain ⟨c, rfl⟩ := card_eq_one.1 one
      refine ⟨(y · + c), σ, fun _ => rfl, fun a ⟨present, known, value⟩ ⟨d, mem, hd⟩ => .inl ?_⟩
      rw [show passedSign false m {c} = m by simp [passedSign, present]]
      exact ⟨present, known, fun z => by simp [gate, gateOp, value, hd, mem_singleton.1 mem, add_right_comm]⟩
    · by_cases none : m = .absent ∨ #C = 0
      · exact ⟨y, σ, fun _ => rfl, fun a carries ⟨d, mem, _⟩ => (none.elim carries.1 (card_ne_zero_of_mem mem)).elim⟩
      rw [show passedSign false m C = .free by simp only [passedSign, ite_eq_right none, ite_eq_right one]; rfl]
      exact ⟨y, fun a => σ a + g (a, Classical.arbitrary Var), (absurd rfl ·), fun a carries ⟨d, _, hd⟩ =>
        .inl ⟨nofun, nofun, fun z => by simp [gate, gateOp, carries.2.2, hd, add_assoc]⟩⟩
  · refine ⟨y, σ, fun _ => rfl, fun a ⟨present, known, value⟩ ⟨d, mem, hd⟩ => ?_⟩
    rcases (by decide : ∀ d : F2, d = 0 ∨ d = 1) d with rfl | rfl
    · exact .inr ⟨rfl, mem, fun z => by simp [gate, gateOp, hd]⟩
    · rw [show passedSign true m C = m by simp [passedSign, mem]]
      exact .inl ⟨present, known, fun z => by simp [gate, gateOp, hd, value]⟩

omit [Nonempty Var] in
/-- The cases in which both arguments carry their functions. Once the signs are fixed, the gate carries a new function. -/
theorem Bounded.count_branch_le (h : Bounded out ((k, exact) :: U) M) (hM : 0 ≤ M) (rest : Describes p U Z x)
    (gate : ∀ w, k w = gateOp isAnd (f w) (g w)) {m₁ m₂ y₁ y₂ σ₁ σ₂} {held₁ held₂ same : Bool} (holds₁ : held₁ → σ₁ ∈ Z)
    (holds₂ : held₂ → σ₂ ∈ Z) (equal : same → σ₁ = σ₂) (distinct : held₁ → held₂ → σ₁ = σ₂ → same)
    (both : ∀ a ∈ p, Carries f m₁ y₁ σ₁ a ∧ Carries g m₂ y₂ σ₂ a) :
    count out p ≤ M * (base ^ #Z * x) *
      (#(signPairs m₁ m₂ same) * ((discount / base) ^ (held₁.toNat + (held₂ && !same).toNat) * weight exact .known 0)) := by
  rw [mul_left_comm _ (#(signPairs m₁ m₂ same) : ℚ)]
  refine count_le_card_mul _ (fun s a => σ₁ a = s.1 ∧ σ₂ a = s.2) (fun a ha => ?_) fun s _ p' sub signs => ?_
  · obtain ⟨first, second⟩ := both a ha
    exact ⟨(σ₁ a, σ₂ a), mem_filter.2 ⟨mem_univ _, first.1, second.1, first.2.1, second.2.1, fun h => congrFun (equal h) a⟩,
      rfl, rfl⟩
  obtain ⟨Z₁, x₁, rest₁, kept, le₁⟩ := (rest.mono sub).fix_held (fun a ha => (signs a ha).1) holds₁
  obtain ⟨Z₂, x₂, rest₂, -, le₂⟩ := rest₁.fix_held (held := held₂ && !same) (fun a ha => (signs a ha).2)
    fun h => kept _ (by grind) (by grind)
  have bound := h.count_le hM rest₂ (m := .known) (C := ∅) (y := fun z => gateOp isAnd (y₁ z + s.1) (y₂ z + s.2)) (σ := 0)
    (held := false) nofun p' subset_rfl fun a ha => .inl ⟨nofun, fun _ => rfl, fun z => by
      simp [gate, (both a (sub ha)).1.2.2, (both a (sub ha)).2.2.2, signs a ha]⟩
  rw [show price exact .known #(∅ : Finset F2) false = weight exact .known 0 by simp [price, listed]] at bound
  have le := le₂.trans (mul_le_mul_of_nonneg_left le₁ (pow_pos (div_pos discount_pos base_pos) _).le)
  rw [pow_add]
  linarith [mul_le_mul_of_nonneg_left le (mul_nonneg hM (show 0 ≤ weight exact .known 0 from weight_nonneg exact .known ∅))]

/-- **The cases after a gate** have the total weight `gateCost`. -/
theorem Bounded.count_gate_le (h : Bounded out ((k, exact) :: U) M) (hM : 0 ≤ M) (rest : Describes p U Z x)
    (gate : ∀ w, k w = gateOp isAnd (f w) (g w)) {m₁ m₂ C₁ C₂ y₁ y₂ σ₁ σ₂}
    (fits₁ : ∀ a ∈ p, Carries f m₁ y₁ σ₁ a ∨ IsConstant f C₁ a) (fits₂ : ∀ a ∈ p, Carries g m₂ y₂ σ₂ a ∨ IsConstant g C₂ a)
    (held₁ held₂ same : Bool) (holds₁ : held₁ → σ₁ ∈ Z) (holds₂ : held₂ → σ₂ ∈ Z) (equal : same → σ₁ = σ₂)
    (distinct : held₁ → held₂ → σ₁ = σ₂ → same) :
    count out p ≤ M * (base ^ #Z * x) * gateCost isAnd exact m₁ m₂ C₁ C₂ held₁ held₂ same := by
  have nonneg := mul_nonneg hM (mul_nonneg (pow_pos base_pos #Z).le rest.nonneg)
  rw [gateCost, mul_add]
  refine count_le_add (fun a => Carries f m₁ y₁ σ₁ a ∧ Carries g m₂ y₂ σ₂ a) _ (fun a _ => Classical.em _) (fun p' sub both => ?_)
    fun p' sub other => ?_
  · have branch := h.count_branch_le hM (rest.mono sub) gate holds₁ holds₂ equal distinct both
    cases isAnd
    · rw [ite_eq_right Bool.false_ne_true, mul_min_of_nonneg _ _ nonneg]
      refine le_min branch ((h.count_le hM rest (m := .free) (C := ∅) (y := y₁ + y₂) (σ := σ₁ + σ₂) (held := false) nofun p' sub
        fun a ha => .inl ⟨nofun, nofun, fun z => ?_⟩).trans_eq (by simp [price, listed]))
      simp [gate, gateOp, (both a ha).1.2.2, (both a ha).2.2.2, add_add_add_comm]
    · exact branch
  obtain ⟨y₁', σ₁', keeps₁, passes₁⟩ := exists_passed gate m₁ y₁ σ₁ C₂
  obtain ⟨y₂', σ₂', keeps₂, passes₂⟩ := exists_passed (fun w => (gate w).trans (gateOp_comm _ _ _)) m₂ y₂ σ₂ C₁
  have cover (a) (ha : a ∈ p') : Carries k (passedSign isAnd m₁ C₂) y₁' σ₁' a ∨
      Carries k (passedSign isAnd m₂ C₁) y₂' σ₂' a ∨ IsConstant k (constants isAnd m₁ m₂ C₁ C₂) a := by
    rcases fits₁ a (sub ha) with first | first <;> rcases fits₂ a (sub ha) with second | second
    · exact absurd ⟨first, second⟩ (other a ha)
    · exact (passes₁ a first second).imp_right fun ⟨and, zero, blocked⟩ =>
        .inr ⟨0, mem_filter.2 ⟨mem_univ _, .inr ⟨and, rfl, .inl ⟨first.1, zero⟩⟩⟩, blocked⟩
    · exact .inr <| (passes₂ a second first).imp_right fun ⟨and, zero, blocked⟩ =>
        ⟨0, mem_filter.2 ⟨mem_univ _, .inr ⟨and, rfl, .inr ⟨second.1, zero⟩⟩⟩, blocked⟩
    · obtain ⟨⟨u, hu, left⟩, v, hv, right⟩ := first, second
      exact .inr (.inr ⟨_, mem_filter.2 ⟨mem_univ _, .inl ⟨u, hu, v, hv, rfl⟩⟩, fun z => by rw [gate, left, right]⟩)
  -- A passed argument keeps its sign, or the sign becomes free and need not be held.
  have passed {m y σ σ'} {held : Bool} (holds : held → σ ∈ Z) (keeps : m ≠ .free → σ' = σ) (C p'') (sub' : p'' ⊆ p')
      (fits : ∀ a ∈ p'', Carries k m y σ' a ∨ IsConstant k C a) :
      count out p'' ≤ M * (base ^ #Z * x) * price exact m #C held := by
    by_cases free : m = .free
    · simpa [price, listed, free] using h.count_le hM rest (held := false) nofun p'' (sub'.trans sub) fits
    · exact h.count_le hM rest (keeps free ▸ holds) p'' (sub'.trans sub) fits
  rw [mul_min_of_nonneg _ _ nonneg, mul_add, mul_add]
  refine le_min (count_le_add _ _ (fun a ha => ?_) (passed (y := y₁') holds₁ keeps₁ _) (passed (y := y₂') holds₂ keeps₂ ∅))
    (count_le_add _ _ (fun a ha => ?_) (passed (y := y₁') holds₁ keeps₁ ∅) (passed (y := y₂') holds₂ keeps₂ _)) <;>
    rcases cover a ha with case | case | case <;> simp only [case, true_or, or_true]

/-- A gate whose second argument is a parameter. -/
theorem Bounded.gate_parameter (h : Bounded out ((k, exact) :: U) M) (hM : 0 ≤ M) (gate : ∀ w, k w = gateOp isAnd (f w) (g w))
    (parameter : IsParameter g) : Bounded out ((f, isAnd && exact) :: U) (M * base) := by
  rintro p _ _ (_ | @⟨_, _, m, C, y, σ, _, Z, x, fits, rest⟩)
  have bound := h.count_gate_le hM rest gate fits (m₂ := .absent) (C₂ := univ) (y₂ := 0) (σ₂ := 0)
    (fun a _ => .inr ⟨_, mem_univ _, fun z => parameter a z (Classical.arbitrary Var)⟩)
    (listed (isAnd && exact) m && σ ∈ Z) false false (by simp) nofun nofun nofun
  rw [potential_cons]
  linarith [mul_le_mul_of_nonneg_left (gateCost_parameter isAnd exact m C (listed (isAnd && exact) m && σ ∈ Z)
    (Bool.and_le_left _ _)) (mul_nonneg hM (mul_nonneg (pow_pos base_pos #Z).le rest.nonneg))]

/-- A gate with any two arguments. -/
theorem Bounded.gate_wires (h : Bounded out ((k, exact) :: U) M) (hM : 0 ≤ M) (gate : ∀ w, k w = gateOp isAnd (f w) (g w)) :
    Bounded out ((f, true) :: (g, true) :: U) (M * base) := by
  rintro p _ _ (_ | @⟨_, _, m₁, C₁, y₁, σ₁, _, _, _, fits₁, _ | @⟨_, _, m₂, C₂, y₂, σ₂, _, Z, x, fits₂, rest⟩⟩)
  have bound := h.count_gate_le hM rest gate fits₁ fits₂ (listed true m₁ && σ₁ ∈ Z) (listed true m₂ && σ₂ ∈ Z)
    (listed true m₁ && listed true m₂ && σ₁ = σ₂) (by simp) (by simp) (by simp) (by simp +contextual)
  have table := gateCost_wires m₁ m₂ (listed true m₁ && σ₁ ∈ Z) (Bool.and_le_left _ _) (listed true m₂ && σ₂ ∈ Z)
    (Bool.and_le_left _ _) (listed true m₁ && listed true m₂ && σ₁ = σ₂) (Bool.le_iff_imp.2 (by simp +contextual))
    isAnd exact C₁ C₂
  have held : (listed true m₁ && σ₁ ∈ if listed true m₂ then insert σ₂ Z else Z) =
      (listed true m₁ && σ₁ ∈ Z || listed true m₁ && listed true m₂ && σ₁ = σ₂) := by
    cases listed true m₁ <;> cases listed true m₂ <;> simp [Bool.or_comm]
  rw [potential_cons, potential_cons, held]
  linarith [mul_le_mul_of_nonneg_left table (mul_nonneg hM (mul_nonneg (pow_pos base_pos #Z).le rest.nonneg))]

/-- **A gate costs the factor `base`.** Its use is replaced by uses of those arguments that are not parameters. -/
theorem Bounded.gate {op : F2 → F2 → F2} (h : Bounded out ((fun w => op (f w) (g w), exact) :: U) M) (hM : 0 ≤ M)
    (varies : ¬IsParameter fun w => op (f w) (g w)) :
    ∃ V : List (Use Par Var), (∀ u ∈ V, (u.1 = f ∨ u.1 = g) ∧ ¬IsParameter u.1) ∧ Bounded out (V ++ U) (M * base) := by
  obtain ⟨isAnd, u, v, α, β, γ, hu, hv, normal⟩ : ∃ isAnd u v α β γ, (u = f ∨ u = g) ∧ (v = f ∨ v = g) ∧
      ∀ w, op (f w) (g w) = gateOp isAnd (u w + α) (v w + β) + γ := by
    obtain ⟨isAnd, i, j, α, β, γ, normal⟩ := exists_gateOp op
    exact ⟨isAnd, cond i f g, cond j f g, α, β, γ, by cases i <;> simp, by cases j <;> simp,
      fun w => by cases i <;> cases j <;> exact normal _ _⟩
  simp only [normal] at h varies
  replace h := h.negate
  by_cases pu : IsParameter u <;> by_cases pv : IsParameter v
  · exact (varies fun a z z' => by simp only [pu a z z', pv a z z']).elim
  · exact ⟨[(v, isAnd && exact)], by simp [hv, pv],
      (h.gate_parameter (f := (v · + β)) (g := (u · + α)) hM (fun _ => gateOp_comm _ _ _)
        fun a z z' => congrArg (· + α) (pu a z z')).negate⟩
  · exact ⟨[(u, isAnd && exact)], by simp [hu, pu],
      (h.gate_parameter (f := (u · + α)) (g := (v · + β)) hM (fun _ => rfl) fun a z z' => congrArg (· + β) (pv a z z')).negate⟩
  · exact ⟨[(v, true), (u, true)], by simp [hu, hv, pu, pv],
      ((h.gate_wires (f := (u · + α)) (g := (v · + β)) hM fun _ => rfl).negate.perm (.swap _ _ _)).negate⟩

end ConcreteGap.Subfunctions
