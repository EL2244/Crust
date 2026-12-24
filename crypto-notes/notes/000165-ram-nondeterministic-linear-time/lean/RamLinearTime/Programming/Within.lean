import RamLinearTime.Background.Polynomial
import RamLinearTime.Programming.Stage

/-!
# Time `O(T)` on the word RAM

Our bounds are sensitive to any unbounded factor, so we need a way to describe algorithms that loses only constants. An algorithm
prepares some variables and arrays in time `O(T)`, and then has its results at hand. Two preparations can be made one after the other,
so what can be prepared is again a `ConstTime`, to which the tactic `const_time` applies. There is one more rule, `computed_steady`: an
automaton can be run for `O(T)` steps.
-/

namespace RamLinearTime

open Complexity.WordRAM

variable {α : Type}

/-- `τ = O(T)` -/
def Affords (T τ : α → ℕ) : Prop := ∃ K, ∀ a, τ a ≤ K * (T a + 1)

theorem Affords.of_le {T τ : α → ℕ} (le : ∀ a, τ a ≤ T a) : Affords T τ := ⟨1, fun a => by have := le a; omega⟩

/-- Besides `T` steps we always allow one step for each bit of a word. -/
def allowance (input : α → List ℕ) (T : α → ℕ) (a : α) : ℕ := T a + (scale (input a)).log2

theorem Affords.allowance {input : α → List ℕ} {T τ : α → ℕ} (h : Affords T τ) : Affords (allowance input T) τ :=
  h.imp fun K h a => (h a).trans (Nat.mul_le_mul_left K (Nat.succ_le_succ (Nat.le_add_right ..)))

/-- What a word RAM with the input `input a` can have at hand after a preparation of `O(T a + log (scale (input a)))` steps. The second
component of the situation is an index that is chosen only after the preparation. The preparation may be a part of a larger
program, in which the input is only at hand. -/
def within (input : α → List ℕ) (T : α → ℕ) : ConstTime (α × ℕ) where
  Num f := (polynomial fun q => scale (input q.1) + q.2).Num f ∧ ∀ S : Stage α, (S.atHand.List fun q => input q.1) →
    ∃ S', S.Leads (fun a => scale (input a)) (allowance input T) S' ∧ S'.atHand.Num f
  const c := ⟨ConstTime.const _ c, fun S _ => ⟨S, .refl, S.atHand.const c⟩⟩
  op o _ _ hf hg := ⟨ConstTime.op _ o hf.1 hg.1, fun S given =>
    let ⟨S', first, hf⟩ := hf.2 S given
    let ⟨S'', second, hg⟩ := hg.2 S' (first.list given)
    ⟨S'', first.trans second, S''.atHand.op o (second.num hf) hg⟩⟩

/-- The number `f a` is computed from `input a` in time `O(T a)`. -/
abbrev Computed (input : α → List ℕ) (T : α → ℕ) (f : α → ℕ) : Prop := (within input T).Num fun q => f q.1
/-- The truth of `p a` is found in that time. -/
abbrev Decided (input : α → List ℕ) (T : α → ℕ) (p : α → Prop) : Prop := (within input T).Test fun q => p q.1
/-- After that time, the length and any entry of the list `z a` are found in constant time. -/
abbrev Listed (input : α → List ℕ) (T : α → ℕ) (z : α → List ℕ) : Prop := (within input T).List fun q => z q.1

variable {input : α → List ℕ} {T : α → ℕ}

theorem within_index : (within input T).Num fun q => q.2 :=
  ⟨⟨1, fun q => by simp only [pow_one]; omega⟩, fun S _ => ⟨S, .refl, fun hole => ⟨hole, fun _ => rfl⟩⟩⟩

/-- If the entry at the index is at hand, then we have random access. -/
theorem within_array {F : α → ℕ → ℕ} (h : (within input T).Num fun q => F q.1 q.2) : (within input T).Array fun q => F q.1 := by
  obtain ⟨⟨k, small⟩, prepare⟩ := h
  refine fun i hi => ⟨?_, fun S given => ?_⟩
  · exact polynomial_of_le _ (fun q => (small (q.1, i q)).trans (Nat.pow_le_pow_left (by dsimp only; omega) k))
      ((((polynomial_self _).add hi.1).add (ConstTime.const _ 2)).pow k)
  · obtain ⟨S', first, hF⟩ := prepare S given
    obtain ⟨S'', second, hi⟩ := hi.2 S' (first.list given)
    exact ⟨S'', first.trans second, Stage.num_comp (second.num hF) hi⟩

theorem listed_input (input : α → List ℕ) (T : α → ℕ) : Listed input T input := by
  refine ⟨⟨⟨1, fun q => ?_⟩, fun S given => ⟨S, .refl, given.length⟩⟩, within_array (F := fun a i => (input a).getD i 0)
    ⟨⟨1, fun q => ?_⟩, fun S given => ⟨S, .refl, given.getD fun hole => ⟨hole, fun _ => rfl⟩⟩⟩⟩
  · grind [length_le_scale]
  · have (lt : q.2 < (input q.1).length) := le_scale (List.getElem_mem lt)
    grind

/-- What is computed is polynomially bounded. -/
theorem Computed.le_pow {f : α → ℕ} (h : Computed input T f) : ∃ k, ∀ a, f a ≤ (scale (input a) + 2) ^ k :=
  h.1.imp fun _ h a => h (a, 0)

/-- More time can only help. -/
theorem within_mono {f : α × ℕ → ℕ} {T' : α → ℕ} (h : (within input T).Num f) (le : Affords T' T) : (within input T').Num f := by
  obtain ⟨K, le⟩ := le
  refine ⟨h.1, fun S given => (h.2 S given).imp fun S' h => ⟨h.1.mono (C := K + 1) fun a => ?_, h.2⟩⟩
  simp only [allowance]
  nlinarith [le a, Nat.zero_le (K * (scale (input a)).log2)]

theorem Computed.mono {f T' : α → ℕ} (h : Computed input T f) (le : Affords T' T) : Computed input T' f := within_mono h le

theorem Decided.mono {p : α → Prop} {T' : α → ℕ} (h : Decided input T p) (le : Affords T' T) : Decided input T' p :=
  let ⟨f, hf, iff⟩ := h
  ⟨f, within_mono hf le, iff⟩

theorem Listed.mono {z : α → List ℕ} {T' : α → ℕ} (h : Listed input T z) (le : Affords T' T) : Listed input T' z :=
  ⟨within_mono h.length le, within_array (F := fun a i => (z a).getD i 0) (within_mono (h.getD within_index) le)⟩

theorem within_prepare (l : List (α × ℕ → ℕ)) (h : ∀ f ∈ l, (within input T).Num f) {S : Stage α}
    (given : S.atHand.List fun q => input q.1) :
    ∃ S', S.Leads (fun a => scale (input a)) (allowance input T) S' ∧ ∀ f ∈ l, S'.atHand.Num f := by
  induction l with
  | nil => exact ⟨S, .refl, nofun⟩
  | cons f l ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨S', first, hl⟩ := ih h.2
    obtain ⟨S'', second, hf⟩ := h.1.2 S' (first.list given)
    exact ⟨S'', first.trans second, List.forall_mem_cons.2 ⟨hf, fun g mem => second.num (hl g mem)⟩⟩

/-- **The rule for loops.** An automaton is run until the first time `τ` at which its state says `stop`. -/
theorem computed_steady {A : α → Automaton} {N τ : α → ℕ} (stop : α → ℕ → Prop) (steps : (within input T).Steps fun q => A q.1)
    (steady : ∀ a, (A a).Steady) (hN : Computed input T N) (below : ∀ a, (A a).Below (N a))
    (test : (within input T).Test fun q => stop q.1 q.2) (first : ∀ a, ∀ i ≤ τ a, stop a ((A a).state i) ↔ i = τ a)
    (time : Affords (allowance input T) τ) :
    (Computed input T fun a => (A a).state (τ a)) ∧ (within input T).Array fun q => (A q.1).memory (τ q.1) := by
  obtain ⟨k, small⟩ := hN.le_pow
  obtain ⟨K, fast⟩ := time
  obtain ⟨live, hlive, iff⟩ := test.not
  have index := within_index (input := input) (T := T)
  have run (S : Stage α) (given : S.atHand.List fun q => input q.1) :
      ∃ S' : Stage α, S.Leads (fun a => scale (input a)) (allowance input T) (S'.after A τ) := by
    obtain ⟨S', leads, parts⟩ := within_prepare (T := T) [fun q => N q.1, fun q => (A q.1).address 0 q.2,
      fun q => (A q.1).store 0 (q.2 % N q.1) (q.2 / N q.1), fun q => (A q.1).next 0 (q.2 % N q.1) (q.2 / N q.1), live]
      (by simp only [List.forall_mem_cons]; refine ⟨hN, ?_, ?_, ?_, hlive, nofun⟩ <;> const_time) given
    simp only [List.forall_mem_cons] at parts
    obtain ⟨bound, address, store, next, test, -⟩ := parts
    exact ⟨S', leads.trans (Stage.leads_after (K := k + K) (live := fun a s => live (a, s)) steady below bound address store next test
      (fun a i le => (not_iff_not.1 (iff (a, _))).symm.trans (first a i le))
      (fun a => (small a).trans (Nat.pow_le_pow_right (by omega) (by omega)))
      fun a => (fast a).trans (Nat.mul_le_mul_right _ (by omega)))⟩
  have fits {f : α × ℕ → ℕ} (lt : ∀ q, f q < N q.1) : (polynomial fun q => scale (input q.1) + q.2).Num f :=
    polynomial_of_le _ (fun q => (lt q).le) hN.1
  refine ⟨⟨fits fun q => (below q.1).state _, fun S given => ?_⟩,
    within_array (F := fun a => (A a).memory (τ a)) ⟨fits fun q => (below q.1).memory .., fun S given => ?_⟩⟩ <;>
    obtain ⟨S', leads⟩ := run S given
  · exact ⟨_, leads, fun _ => ⟨.var S'.names, fun h => h.2.1⟩⟩
  · exact ⟨_, leads, fun hole => ⟨.get S'.names hole, fun h => congrFun h.2.2 _⟩⟩

/-! ## Back to programs -/

theorem Decided.exists_command {p : α → Prop} (h : Decided input T p) (S : Stage α) (given : S.atHand.List fun q => input q.1) :
    ∃ (c : Cmd ℕ) (K : ℕ), ∀ {a s}, S.Ready a s → c.Ends ((scale (input a) + 2) ^ K) s fun s' =>
      s'.output = verdict (p a) ∧ s'.time ≤ s.time + K * (allowance input T a + 1) := by
  classical
  have bit : Computed input T fun a => if p a then 1 else 0 := by const_time
  obtain ⟨S', ⟨-, c, K, ends⟩, result⟩ := bit.2 S given
  obtain ⟨e, result⟩ := result (.const 0)
  exact ⟨c ;; .print e, K, fun ready => Cmd.ends_seq.2 ((ends ready).mono fun s' ⟨ready', spent⟩ =>
    Cmd.ends_print.2 ⟨by rw [ready'.silent, result ready'.holds]; rfl, spent⟩)⟩

theorem Decided.exists_program {p : α → Prop} (h : Decided input T p) : ∃ (P : Program) (K : ℕ), ∀ a w,
    (scale (input a) + 2) ^ K ≤ 2 ^ w → P.Outputs w (input a) [] (verdict (p a)) (K * (T a + (scale (input a)).log2 + 1)) := by
  obtain ⟨c, K, ends⟩ := h.exists_command ⟨0, fun a s => s.input = input a, fun h eq _ => eq.trans h⟩ (Stage.list_input id)
  obtain ⟨P, K', compiled⟩ := c.exists_program Function.injective_id
  refine ⟨P, (K + 1) * K', fun a w words => ?_⟩
  have le : scale (input a) + 2 ≤ (scale (input a) + 2) ^ (K + 1) := Nat.le_self_pow K.add_one_ne_zero _
  have fits := scale_le_iff.1 ((Nat.le_add_right ..).trans le)
  obtain ⟨_, out, rfl⟩ := compiled (r := []) (Q := (· = verdict (p a))) (by omega) ((pow_mul ..).ge.trans words) fits.1 fits.2
    ((ends (a := a) ⟨rfl, rfl, fun _ _ => rfl⟩).of_le (Nat.pow_le_pow_right (by omega) K.le_succ))
  refine out.mono ?_
  simp only [State.init, allowance]
  nlinarith [Nat.zero_le (K' * (T a + (scale (input a)).log2))]

attribute [irreducible] within

end RamLinearTime
