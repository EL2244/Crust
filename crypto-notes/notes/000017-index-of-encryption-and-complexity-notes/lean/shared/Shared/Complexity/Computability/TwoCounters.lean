import Shared.Complexity.Computability.Collatz

/-! # Two counters iterate a Collatz-like map -/

namespace Complexity

open Function CounterMachine

namespace TwoCounters

/-- The machine tests the first counter for zero, divides it by the modulus into the second counter, and multiplies it
back. -/
inductive Phase (m : ℕ)
  | test
  | divide (r : Fin (m + 1))
  | carry
  | multiply (r : Fin (m + 1))

instance {m : ℕ} : Finite (Phase m) :=
  .of_surjective (fun x : Bool × Bool × Fin (m + 1) =>
    bif x.1 then bif x.2.1 then Phase.test else .divide x.2.2 else bif x.2.1 then .carry else .multiply x.2.2) fun
    | .test => ⟨(true, true, 0), rfl⟩
    | .divide r => ⟨(true, false, r), rfl⟩
    | .carry => ⟨(false, true, 0), rfl⟩
    | .multiply r => ⟨(false, false, r), rfl⟩

variable {m B : ℕ} (a b : Fin (m + 1) → Fin (B + 2))

/-- The machine for the modulus `m + 1`, the slopes `a` and the offsets `b`. In the state `(j, phase)` it first adds `j` to
the first counter. -/
def instr : Fin (B + 2) × Phase m → Instr (Fin 2) (Option (Fin (B + 2) × Phase m))
  | (⟨j + 1, h⟩, phase) => .inc 0 (some (⟨j, by omega⟩, phase))
  | (⟨0, _⟩, .test) => .dec 0 (some (1, .divide 0)) none
  | (⟨0, _⟩, .divide r) =>
    .dec 0 (some (0, if h : r.val < m then .divide ⟨r + 1, by omega⟩ else .carry)) (some (0, .multiply r))
  | (⟨0, _⟩, .carry) => .inc 1 (some (0, .divide 0))
  | (⟨0, _⟩, .multiply r) => .dec 1 (some (a r, .multiply r)) (some (b r, .test))

/-- A configuration. -/
def config (j : Fin (B + 2)) (phase : Phase m) (x y : ℕ) : Option (Fin (B + 2) × Phase m) × (Fin 2 → ℕ) :=
  (some (j, phase), fun i => if i.val = 0 then x else y)

/-- The machine gets from one configuration to the other. -/
def Leads (c c' : Option (Fin (B + 2) × Phase m) × (Fin 2 → ℕ)) : Prop := ∃ t, (next (instr a b))^[t] c = c'

variable {a b}

theorem Leads.trans {c c' c''} : Leads a b c c' → Leads a b c' c'' → Leads a b c c''
  | ⟨t, h⟩, ⟨u, h'⟩ => ⟨u + t, by rw [iterate_add_apply, h, h']⟩

theorem Leads.step {c c' c''} (h' : Leads a b c' c'') (h : next (instr a b) c = c') : Leads a b c c'' :=
  Leads.trans ⟨1, h⟩ h'

theorem next_zero (phase : Phase m) (x y : ℕ) : next (instr a b) (config 0 phase x y) =
    (instr a b (⟨0, by omega⟩, phase)).exec fun i => if i.val = 0 then x else y := rfl

local macro "one_step" : tactic =>
  `(tactic| (rw [next_zero, instr]; simp [config, Instr.exec, funext_iff, Fin.forall_fin_two, *]))

theorem leads_add (j : Fin (B + 2)) (phase : Phase m) (x y : ℕ) :
    Leads a b (config j phase x y) (config 0 phase (x + j) y) := by
  obtain ⟨j, h⟩ := j
  induction j generalizing x with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    rw [show x + (⟨j + 1, h⟩ : Fin (B + 2)).val = x + 1 + j by simp only; omega]
    exact (ih (x + 1) (by omega)).step (by simp [next, instr, config, Instr.exec, funext_iff, Fin.forall_fin_two])

theorem leads_divide (x : ℕ) (r : Fin (m + 1)) (y : ℕ) : ∃ (r' : Fin (m + 1)) (y' : ℕ),
    (m + 1) * y + r + x = (m + 1) * y' + r' ∧ Leads a b (config 0 (.divide r) x y) (config 0 (.multiply r') 0 y') := by
  induction x generalizing r y with
  | zero => exact ⟨r, y, rfl, Leads.step ⟨0, rfl⟩ (by one_step)⟩
  | succ x ih =>
    by_cases h : r.val < m
    · obtain ⟨r', y', eq, leads⟩ := ih ⟨r + 1, by omega⟩ y
      exact ⟨r', y', by simp only at eq; omega, leads.step (by one_step)⟩
    · obtain ⟨r', y', eq, leads⟩ := ih 0 (y + 1)
      exact ⟨r', y', by rw [← eq, Nat.mul_succ, Fin.val_zero]; omega,
        (leads.step (c := config 0 .carry x y) (by one_step)).step (by one_step)⟩

theorem leads_multiply (r : Fin (m + 1)) (x y : ℕ) :
    Leads a b (config 0 (.multiply r) x y) (config 0 .test (x + a r * y + b r) 0) := by
  induction y generalizing x with
  | zero => exact (leads_add (b r) .test x 0).step (by one_step)
  | succ y ih =>
    rw [show x + a r * (y + 1) = x + a r + a r * y by ring]
    exact ((leads_add (a r) (.multiply r) x y).trans (ih _)).step (by one_step)

theorem next_test_zero : next (instr a b) (config 0 .test 0 0) = (none, 0) := by one_step

theorem next_test_succ (x : ℕ) : next (instr a b) (config 0 .test (x + 1) 0) = config 1 (.divide 0) x 0 := by one_step

end TwoCounters

open TwoCounters in
/-- A machine with two counters iterates the map until it reaches 0. -/
theorem IsCollatzLike.exists_counterMachine {g : ℕ → ℕ} (h : IsCollatzLike g) :
    ∃ M : CounterMachine 2, ∀ n c, M.HaltsWith n c ↔ (∃ t, g^[t] n = 0) ∧ c = 0 := by
  obtain ⟨_ | m, pos, h⟩ := h
  · omega
  choose slope _ affine using h
  obtain ⟨B, le⟩ : ∃ B, ∀ r : Fin (m + 1), slope r + g r ≤ B :=
    ⟨_, fun r => Finset.le_sup (f := fun r : Fin (m + 1) => slope r + g r) (Finset.mem_univ r)⟩
  let a (r : Fin (m + 1)) : Fin (B + 2) := ⟨slope r, by have := le r; omega⟩
  let b (r : Fin (m + 1)) : Fin (B + 2) := ⟨g r, by have := le r; omega⟩
  have round (n) : ∃ t, (next (instr a b))^[t + 1] (config 0 .test (n + 1) 0) = config 0 .test (g (n + 1)) 0 := by
    obtain ⟨r, y, eq, divide⟩ := leads_divide (a := a) (b := b) (n + 1) 0 0
    have : g (n + 1) = 0 + a r * y + b r := by
      rw [show n + 1 = (m + 1) * y + r by simpa using eq, affine, Nat.zero_add]
    simp only [iterate_succ_apply, next_test_succ, this]
    exact (leads_add 1 _ n 0).trans (divide.trans (leads_multiply r 0 y))
  obtain ⟨M, hM⟩ := exists_of_finite (instr a b) (0, .test)
  refine ⟨M, fun n c => (hM n c).trans ?_⟩
  show Leads a b (config 0 .test n 0) (none, c) ↔ _
  constructor
  · rintro ⟨t, ht⟩
    induction t using Nat.strong_induction_on generalizing n with | _ t ih =>
    obtain _ | t := t
    · cases ht
    obtain _ | n := n
    · rw [iterate_succ_apply, next_test_zero, iterate_next_none] at ht
      exact ⟨⟨0, rfl⟩, congrArg Prod.snd ht.symm⟩
    obtain ⟨u, hu⟩ := round n
    obtain ⟨⟨s, hs⟩, hc⟩ := ih t t.lt_succ_self (g (n + 1)) (by
      rw [← hu, ← iterate_add_apply, show t + (u + 1) = u + (t + 1) by omega, iterate_add_apply, ht, iterate_next_none])
    exact ⟨⟨s + 1, hs⟩, hc⟩
  · rintro ⟨⟨t, ht⟩, rfl⟩
    induction t generalizing n with
    | zero =>
      obtain rfl : n = 0 := ht
      exact Leads.step ⟨0, rfl⟩ (next_test_zero (a := a) (b := b))
    | succ t ih =>
      obtain _ | n := n
      · exact Leads.step ⟨0, rfl⟩ (next_test_zero (a := a) (b := b))
      · exact Leads.trans ⟨_, (round n).choose_spec⟩ (ih _ ht)

end Complexity
