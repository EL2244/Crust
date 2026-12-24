import OneWayToHiding.Circuits.Gates

/-! # The definitions mean what they should

That circuits are unitary is `Circuit.isUnitary_op`. That the outputs of an extractor form a distribution is
`Extractor.outputs_nonneg`, `Extractor.outputs_le_one` and `Program.outputs_union`. That attackers can have an advantage is part
of `TestIsNeeded`. Here we check that the hypotheses can be met, and that the limits on an extractor bind. -/

noncomputable section
namespace OneWayToHiding
open Matrix Shared.Quantum
variable {a b : ℕ} {Q : Type}

open Classical in
/-- An access swaps its data qubit with the addressed entry, and does nothing if one of the two is part of the address. -/
theorem Access.apply_eq [DecidableEq Q] (m : Access Q) (z : Q → Bool) : m.apply z =
    if m.data ∈ Set.range m.address ∨ m.array (z ∘ m.address) ∈ Set.range m.address then z
    else z ∘ Equiv.swap m.data (m.array (z ∘ m.address)) := by
  rw [Access.apply]
  generalize m.array (z ∘ m.address) = entry
  split_ifs with same overlap overlap
  · have equal : z m.data = z entry := by
      rcases overlap with ⟨i, hi⟩ | ⟨i, hi⟩ <;> simpa [hi, eq_comm] using congrFun same i
    exact funext fun q => Equiv.apply_swap_eq_self equal q
  · rfl
  · rfl
  · refine (same (funext fun i => congrArg z (Equiv.swap_apply_of_ne_of_ne ?_ ?_))).elim
    exacts [fun h => overlap (.inl ⟨i, h⟩), fun h => overlap (.inr ⟨i, h⟩)]

/-- Every circuit has a query depth. -/
theorem Circuit.hasQueryDepth_queries (C : Circuit a b Q) : C.HasQueryDepth C.queries := by
  induction C with
  | nil => exact .gates rfl
  | cons o C ih =>
    rw [Circuit.queries_cons]
    refine HasQueryDepth.append (C := [o]) ?_ ih
    cases o with
    | query w => exact .layer (L := [w]) (by simp)
    | _ => exact .gates rfl

open Classical in
/-- At query depth d, no qubit takes part in more than d queries. So d + 1 queries on one register do not have depth d. -/
theorem Circuit.HasQueryDepth.countP_le {C : Circuit a b Q} {d : ℕ} (h : C.HasQueryDepth d) (q : Q) :
    C.countP (fun o => ∃ w i, o = .query w ∧ w i = q) ≤ d := by
  induction h with
  | gates h =>
    refine (List.countP_eq_zero.2 fun o mem uses => ?_).le
    obtain ⟨w, i, rfl, -⟩ := of_decide_eq_true uses
    exact List.countP_eq_zero.1 h _ mem rfl
  | @layer L apart =>
    induction L with
    | nil => simp
    | cons v L ih =>
      obtain ⟨first, rest⟩ := List.pairwise_cons.1 apart
      rw [List.map_cons, List.countP_cons]
      split_ifs with uses
      · obtain ⟨w, i, same, hi⟩ := of_decide_eq_true uses
        cases same
        refine (congrArg (· + 1) (List.countP_eq_zero.2 fun o mem uses' => ?_)).le
        obtain ⟨w, j, rfl, hj⟩ := of_decide_eq_true uses'
        obtain ⟨w', mem', same⟩ := List.mem_map.1 mem
        cases same
        exact first _ mem' i j (hi.trans hj.symm)
      · exact ih rest
  | append _ _ ih ih' => rw [List.countP_append]; omega

theorem toffoliHadamard_subset_reflectionGates : toffoliHadamard ⊆ reflectionGates (√2 - 1) := by
  have root : √2 * √2 = 2 := Real.mul_self_sqrt two_pos.le
  have inverse : (√2)⁻¹ = √2 / 2 := inv_eq_of_mul_eq_one_right (by linarith)
  have entry (y x : Bool) : reflection (√2 - 1) y x = (((√2)⁻¹ * if y && x then -1 else 1 : ℝ) : ℂ) := by
    rw [reflection_apply, inverse]
    refine congrArg _ ?_
    rw [sub_eq_iff_eq_add, div_eq_iff (by positivity)]
    have cube : √2 * √2 * √2 = 2 * √2 := by rw [root]
    generalize √2 = r at *
    cases y <;> cases x <;> norm_num <;> linarith
  rintro g (rfl | rfl | rfl | rfl)
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · refine .inr (.inr (.inr (.inl (congrArg (QGate.mk 1) (Matrix.ext fun y x => ?_)))))
    rw [of_apply, entry]
    cases hy : y 0 <;> cases hx : x 0 <;> simp [oneQubit, hy, hx]

/-- Every circuit of Toffoli gates, Hadamard gates and queries fits with k = 0, and with n about its cost divided by h. -/
theorem Attacker.fits_of_toffoliHadamard (A : Attacker a b) (gates : ∀ g, .gate g ∈ A.circuit → g.gate ∈ toffoliHadamard)
    (ordinary : A.circuit.memory = 0) {h : ℕ} (pos : 0 < h) (width : 2 * (a + b) ≤ h) :
    A.Fits 0 h (A.circuit.cost ⟨h, h, h⟩ / h + 1) where
  gates := ⟨_, [], le_rfl, fun g hg => .inl (toffoliHadamard_subset_reflectionGates (gates g hg))⟩
  oneArray m _ mem := (Circuit.no_access_of_memory ordinary m mem).elim
  width := width
  cost := Nat.mul_comm h _ ▸ Nat.lt_mul_div_succ _ pos

/-- Every circuit with at most one array fits into `n` blocks, if it makes fewer than `n` queries and side queries together.
So the walk need not make many more queries than she does. Here `k` and `h` may be large; for the number of gates
see `ConstantOverhead`. -/
theorem Attacker.exists_fits (A : Attacker a b) (one : ∀ m m', .access m ∈ A.circuit → .access m' ∈ A.circuit → m = m') {n : ℕ}
    (few : A.circuit.countP (· matches .query _ | .sideQuery _) < n) : ∃ k h, A.Fits k h n := by
  have cost (h : ℕ) (isQuery : Operation a b A.Qubit → Bool) (both : ∀ w, isQuery (.query w) ∧ isQuery (.sideQuery w))
      (C : Circuit a b A.Qubit) : C.cost ⟨h, h, h⟩ ≤ C.length + C.countP isQuery * h := by
    induction C with
    | nil => exact Nat.zero_le _
    | cons o C ih => cases o <;> simp [Operation.cost, List.countP_cons, both, add_mul] <;> omega
  have room {length q h : ℕ} (few : q < n) (short : length < h) : length + q * h < n * h :=
    lt_of_lt_of_le (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right h few)
  refine ⟨A.circuit.length, A.circuit.length + 2 * (a + b) + 1, ?_, one, by omega, ?_⟩
  · exact ⟨0, A.circuit.filterMap fun | .gate g => some g.gate | _ => none, List.length_filterMap_le ..,
      fun g mem => .inr (List.mem_filterMap.2 ⟨_, mem, rfl⟩)⟩
  · exact lt_of_le_of_lt (cost _ _ (by exact fun _ => ⟨rfl, rfl⟩) _) (room few (by omega))

/-- A program with memory 0 is an ordinary circuit. -/
theorem Program.no_access_of_memory {P : Program a b Q} (h : P.memory = 0) (m : Access Q) : .apply (.access m) ∉ P := fun mem =>
  Circuit.no_access_of_memory h m (List.mem_filterMap.2 ⟨_, mem, rfl⟩)

/-- In `t` steps of the walk there are at most `t` queries, `t` side queries and `2t` tests. -/
theorem Extractor.WithinSteps.counts {A : Attacker a b} {E : Extractor A} {k h n l t : ℕ} (within : E.WithinSteps k h n l t)
    {P} (mem : P ∈ E.program.support) : P.countP (· matches .apply (.query _)) ≤ t ∧
      P.countP (· matches .apply (.sideQuery _)) ≤ t ∧ P.countP (· matches .test _) ≤ 2 * t := by
  have split (p : Prices) (P : Program a b (A.Qubit ⊕ E.Ancilla)) : P.countP (· matches .apply (.query _)) * p.query +
      P.countP (· matches .apply (.sideQuery _)) * p.side + P.countP (· matches .test _) * p.test ≤ P.cost p := by
    induction P with
    | nil => simp
    | cons i P ih =>
      rcases i with (_ | _ | _ | _) | _ | _ | _ <;>
        simp [List.countP_cons, Instruction.cost, Operation.cost, add_mul] at ih ⊢ <;> omega
  have bound (p : Prices) : P.cost p ≤ (t + 1) * stepGates k h l + t * (p.query + p.side + 2 * p.test) := by
    exact_mod_cast (within p P mem).1
  generalize (t + 1) * stepGates k h l = gates at bound
  have few {x y : ℕ} (le : x * (gates + 1) ≤ gates + y * (gates + 1)) : x ≤ y :=
    Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (a := gates + 1) (by rw [Nat.succ_mul]; omega))
  refine ⟨few ?_, few ?_, few ?_⟩
  · simpa using (split ⟨gates + 1, 0, 0⟩ P).trans (bound _)
  · simpa using (split ⟨0, gates + 1, 0⟩ P).trans (bound _)
  · simpa [mul_assoc, mul_left_comm t] using (split ⟨0, 0, gates + 1⟩ P).trans (bound _)

/-- An extractor that only watches makes her queries once, so it does not run her back through them. -/
theorem Extractor.OnlyWatches.queries {A : Attacker a b} {E : Extractor A} (h : E.OnlyWatches) {P} (mem : P ∈ E.program.support) :
    P.countP (· matches .apply (.query _)) = A.circuit.queries := by
  have kept := congrArg (List.countP (· matches .apply (.query _))) (h P mem)
  rw [List.countP_filter, List.countP_filter, List.countP_map] at kept
  refine Eq.trans (List.countP_congr fun i _ => ?_) (kept.trans (List.countP_congr fun o _ => ?_))
  · rcases i with (_ | _ | _ | _) | _ | _ | _ <;> simp
  · cases o <;> simp [Operation.map]

/-- A uniform secret is unpredictable, with p = 2^(-a). -/
theorem unpredictable_uniform {A : Attacker a b} (e : Environment A) :
    Unpredictable (law fun x : Bits a => (⟨{ e with S := {x} }, e.O, e.O, fun _ _ => ⟨rfl, rfl⟩⟩ : Setting A)) (1 / 2 ^ a) := by
  intro x view
  have rare : ((unif (Bits a)).pr fun y => x = y) = 1 / 2 ^ a := by
    simpa [Law.mass, eq_comm] using mass_unif x
  by_cases h : (e.start, e.O, e.side) = view <;> simp [h, rare]

/-- A known secret is not. -/
theorem not_unpredictable_pure {A : Attacker a b} (s : Setting A) {x} (mem : x ∈ s.S) {p : ℝ} (small : p < 1) :
    ¬Unpredictable (.pure s) p := fun h => by
  have := h x (s.start, s.O, s.side)
  simp [Law.pr, mem] at this
  linarith

/-- An extractor with any limit on false alarms never reports if `S` is empty. -/
theorem Extractor.FalseAlarms.silent {A : Attacker a b} {E : Extractor A} {F : ℝ} (h : E.FalseAlarms F) (e : Environment A)
    (empty : ∀ x, x ∉ e.S) : E.outputs e Set.univ = 0 := by
  refine le_antisymm ((h (.pure ⟨e, e.O, e.O, fun _ _ => ⟨rfl, rfl⟩⟩) 0 fun x view => ?_).trans_eq (mul_zero F))
    (E.outputs_nonneg ..)
  rw [zero_mul]
  exact le_of_eq (ite_eq_right fun both => empty x both.1)

end OneWayToHiding
