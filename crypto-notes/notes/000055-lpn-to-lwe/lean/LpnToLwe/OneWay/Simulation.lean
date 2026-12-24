import LpnToLwe.OneWay.Formula
import Shared.Complexity.Machines.Basic

/-!
# Simulating a Turing machine in linear space

To find the `i`-th output bit of a machine, we run it while keeping a list of facts about its configuration: the state,
the positions of the heads, the content of each cell, the number of bits printed so far (in binary), and the `i`-th
output bit if it has been printed. Each fact about the next configuration is a formula of linear size in these facts.
-/

noncomputable section
namespace LpnToLwe.Simulation
open Complexity Finset TuringMachine

/-- Adding 1 flips a binary digit if all lower digits are 1. -/
theorem testBit_add_one_iff (n j : ℕ) : (n + 1).testBit j ↔ ¬(n.testBit j ↔ ∀ k < j, n.testBit k) := by
  induction j generalizing n with
  | zero =>
    simp only [Nat.testBit_zero, decide_eq_true_eq, Nat.not_lt_zero, false_imp_iff, implies_true, iff_true]
    omega
  | succ j ih =>
    simp only [Nat.forall_lt_succ_left, Nat.testBit_add_one, Nat.testBit_zero, decide_eq_true_eq]
    by_cases odd : n % 2 = 1
    · rw [show (n + 1) / 2 = n / 2 + 1 by omega, ih, and_iff_right odd]
    · simp [show (n + 1) / 2 = n / 2 by omega, odd]

theorem eq_iff_testBit {m n N : ℕ} (hm : m < 2 ^ N) (hn : n < 2 ^ N) :
    (∀ k < N, m.testBit k = n.testBit k) ↔ m = n := by
  refine ⟨fun h => ?_, fun h _ _ => h ▸ rfl⟩
  rw [← Nat.mod_eq_of_lt hm, ← Nat.mod_eq_of_lt hn]
  exact Nat.eq_of_testBit_eq fun k => by by_cases hk : k < N <;> simp [Nat.testBit_mod_two_pow, hk, h]

variable (M : TuringMachine) {ℓ N : ℕ}

/-- The input tape for a string of bits. -/
def tapeOf (σ : Fin ℓ → F2) : List Bool := List.ofFn fun r => σ r = 1

/-- The names of the facts that we keep, when no head is further out than `N`. -/
inductive Item (N : ℕ)
  | state (q : Option (Fin M.states))
  | inputHead (h : Fin N)
  | head (k : Fin M.tapes) (z : Icc (-N : ℤ) N)
  | cell (k : Fin M.tapes) (z : Icc (-N : ℤ) N) (u : Option Bool)
  | digit (j : Fin N)
  | printed (u : Option Bool)
  deriving Fintype

theorem card_cells (N : ℕ) : #(Icc (-N : ℤ) N) = 2 * N + 1 := by rw [Int.card_Icc]; omega

/-- There are `O(N)` facts. -/
theorem few_items (N : ℕ) : Fintype.card (Item M N) ≤ (M.states + 8 * M.tapes + 4) * (N + 1) := by
  rw [← Fintype.card_congr (Item.proxyTypeEquiv M N)]
  simp only [Fintype.card_sum, Fintype.card_sigma, sum_const, card_univ, smul_eq_mul, Fintype.card_option,
    Fintype.card_fin, Fintype.card_coe, card_cells, Fintype.card_bool]
  nlinarith only [Nat.zero_le (M.states * N), N.zero_le, M.tapes.zero_le]

/-- What the machine sees: its state and the cells under its heads. -/
abbrev View : Type := Option (Fin M.states) × Option Bool × (Fin M.tapes → Option Bool)

variable {M}

/-- What the facts say about a configuration. -/
def asserts (i : ℕ) (c : M.Config) : Item M N → Prop
  | .state q => c.state = q
  | .inputHead h => c.inputHead = h
  | .head k z => c.head k = z
  | .cell k z u => c.tape k z = u
  | .digit j => c.output.length.testBit j
  | .printed u => c.output[i]? = u

/-- The view in a configuration. -/
def view (x : List Bool) (c : M.Config) : View M := (c.state, inputCell x c.inputHead, fun k => c.tape k (c.head k))

/-- The bits `A` hold the input and the facts about the configuration `c`, which is within the bounds. -/
structure Describes (A : Set ((Fin ℓ → F2) → F2)) (N i : ℕ) (c : (Fin ℓ → F2) → M.Config) : Prop where
  input : bitsOf id ⊆ A
  fact : ∀ φ : Item M N, Decided A 0 fun σ => asserts i (c σ) φ
  inputHead : ∀ σ, (c σ).inputHead ∈ range N
  head : ∀ k σ, (c σ).head k ∈ Icc (-N : ℤ) N
  length : ∀ σ, (c σ).output.length < 2 ^ N

variable {A : Set ((Fin ℓ → F2) → F2)} {i : ℕ} {c : (Fin ℓ → F2) → M.Config}

theorem decided_inputCell (input : bitsOf id ⊆ A) (h : ℕ) (u : Option Bool) :
    Decided A 1 fun σ => inputCell (tapeOf σ) h = u := by
  obtain _ | h := h
  · exact .const (none = u)
  by_cases inside : h < ℓ <;> simp only [inputCell, tapeOf, List.getElem?_ofFn, inside, dite_true, dite_false]
  exacts [Computes.op (fun a _ => 𝟙[some (decide (a = 1)) = u]) (.inr (input ⟨⟨h, inside⟩, rfl⟩)) (.inl rfl), .const _]

/-- The view is found by trying all positions of each head. -/
theorem Describes.view_eq (H : Describes A N i c) (v : View M) :
    Decided A (5 * (M.tapes + 1) * (N + 1)) fun σ => view (tapeOf σ) (c σ) = v := by
  have input := Decided.cases (p := fun σ => inputCell (tapeOf σ) (c σ).inputHead = v.2.1) _ _ H.inputHead
    (fun h mem => H.fact (.inputHead ⟨h, mem_range.1 mem⟩))
    fun h _ => ⟨_, decided_inputCell H.input h v.2.1, fun _ e => by rw [e]⟩
  have work (k : Fin M.tapes) := Decided.cases (p := fun σ => (c σ).tape k ((c σ).head k) = v.2.2 k) _ _ (H.head k)
    (fun z mem => H.fact (.head k ⟨z, mem⟩))
    fun z mem => ⟨_, H.fact (.cell k ⟨z, mem⟩ (v.2.2 k)), fun _ e => by simp only [asserts, e]⟩
  refine (Decided.connect And (H.fact (.state v.1)) (.connect And input (.all univ fun k _ => work k))).congr ?_
    fun σ => ?_
  · rw [card_cells, card_range, card_fin]; nlinarith [Nat.zero_le (M.tapes * N)]
  · simp only [asserts, view, Prod.ext_iff, funext_iff, mem_univ, true_imp_iff]

/-- Given the view, each fact about the next configuration is a short formula. -/
theorem Describes.next_of_view (H : Describes A N i c) (hi : i < 2 ^ N) (v : View M) (φ : Item M N) :
    ∃ p, Decided A (6 * (N + 1)) p ∧
      ∀ σ, view (tapeOf σ) (c σ) = v → (p σ ↔ asserts i (M.step (tapeOf σ) (c σ)) φ) := by
  have old := H.fact φ
  have digit (k : ℕ) (hk : k < N) := H.fact (.digit ⟨k, hk⟩)
  have cells := card_cells N
  obtain ⟨_ | q, x, w⟩ := v
  · exact ⟨_, old.le (by omega), by simp +contextual [view, step]⟩
  simp +contextual only [view, Prod.mk.injEq, step]
  generalize M.action q x w = a
  obtain q' | h | ⟨k, z⟩ | ⟨k, z, u⟩ | j | u := φ
  · exact ⟨_, (Decided.const (a.next = q')).le (by omega), fun _ _ => Iff.rfl⟩
  · exact ⟨_, (Decided.ofValue _ _ H.inputHead (fun h mem => H.fact (.inputHead ⟨h, mem_range.1 mem⟩))
      fun h₀ => min (h₀ + a.inputMove.offset).toNat (ℓ + 1) = h).le (by rw [card_range]; omega),
      fun _ _ => by simp [asserts, tapeOf]⟩
  · exact ⟨_, (Decided.ofValue _ _ (H.head k) (fun z mem => H.fact (.head k ⟨z, mem⟩))
      fun z₀ => z₀ + (a.move k).offset = z).le (by omega), fun _ _ => Iff.rfl⟩
  · exact ⟨_, (Decided.connect (fun here kept => here ∧ a.write k = u ∨ ¬here ∧ kept)
      (H.fact (.head k z)) old).le (by omega), fun σ _ => by
        by_cases here : (c σ).head k = z <;> simp [asserts, here, eq_comm (a := z.1)]⟩
  · obtain _ | β := a.print
    · exact ⟨_, old.le (by omega), fun _ _ => by simp [asserts]⟩
    exact ⟨_, (Decided.connect (fun P Q => ¬(P ↔ Q)) old (.all (range j)
      (p := fun k σ => (c σ).output.length.testBit k) fun k hk => digit k ((mem_range.1 hk).trans j.2))).le
        (by rw [card_range]; omega),
      fun σ _ => by simp only [asserts, mem_range, List.length_append]; exact (testBit_add_one_iff _ j).symm⟩
  · obtain _ | β := a.print
    · exact ⟨_, old.le (by omega), fun _ _ => by simp [asserts]⟩
    have now : Decided A (3 * N + 1) fun σ => (c σ).output.length = i :=
      (Decided.all (range N) (p := fun k σ => (c σ).output.length.testBit k ↔ i.testBit k) fun k hk =>
        .connect Iff (digit k (mem_range.1 hk)) (.const _)).congr (by rw [card_range]; omega) fun σ => by
          simpa using eq_iff_testBit (H.length σ) hi
    refine ⟨_, (Decided.connect (fun now kept => now ∧ some β = u ∨ ¬now ∧ kept) now old).le (by omega), fun σ _ => ?_⟩
    simp only [asserts, Option.toList_some]
    generalize (c σ).output = printed
    clear * -
    grind

variable (M) in
/-- Any function of the `i`-th output bit of a machine that takes space `N` and time `T` is computed with `O(N)`
registers in `O(T N²)` steps. -/
theorem computes_output : ∃ C : ℕ, ∀ ℓ N T i : ℕ, ℓ + 2 ≤ N → T < 2 ^ N → i ≤ T →
    (∀ σ : Fin ℓ → F2, M.UsesSpace (tapeOf σ) N) → ∀ g : Option Bool → F2,
      Computes (bitsOf id) (3 * (C * (N + 1)) + 10) ((T + 1) * (C * (N + 1) * (C * (N + 1))) + 10)
        {fun σ : Fin ℓ → F2 => g (M.run (tapeOf σ) T).output[i]?} := by
  obtain ⟨C, formulas, items⟩ :
      ∃ C, Fintype.card (View M) * (5 * M.tapes + 13) + 1 ≤ C ∧ M.states + 8 * M.tapes + 4 ≤ C :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  refine ⟨C, fun ℓ N T i hN hT hi space g => ?_⟩
  let state (t : ℕ) (φ : Item M N) (σ : Fin ℓ → F2) : F2 := 𝟙[asserts i (M.run (tapeOf σ) t) φ]
  have describes (t : ℕ) (ht : t ≤ T) : Describes (bitsOf id ∪ Set.range (state t)) N i fun σ => M.run (tapeOf σ) t :=
    ⟨Set.subset_union_left, fun φ => Computes.of_mem (.inr ⟨φ, rfl⟩),
      fun σ => mem_range.2 ((M.inputHead_le _ t).trans_lt (by rw [tapeOf, List.length_ofFn]; omega)),
      fun k σ => mem_Icc.2 (by have := space σ t k; omega), fun σ => (M.length_output_le _ t).trans_lt (by omega)⟩
  have first (φ : Item M N) :
      Decided (bitsOf id) (C * (N + 1)) fun σ : Fin ℓ → F2 => asserts i (M.run (tapeOf σ) 0) φ :=
    (Decided.const (asserts i (M.run [] 0) φ)).le (Nat.mul_pos (by omega) N.succ_pos)
  have next (t : ℕ) (ht : t < T) (φ : Item M N) := (Decided.cases univ _ (fun _ => mem_univ _)
    (fun v _ => (describes t ht.le).view_eq v) fun v _ => (describes t ht.le).next_of_view (by omega) v φ).le
      (n := C * (N + 1)) <| le_trans
        (by rw [card_univ]; nlinarith only [Nat.zero_le (Fintype.card (View M) * N), N.zero_le])
        (Nat.mul_le_mul_right _ formulas)
  have few := (few_items M N).trans (Nat.mul_le_mul_right _ items)
  have run := Computes.iterate (state := state) (n := T) (.family first) fun t ht => .family (next t ht)
  have result : Decided _ 10 _ := Decided.ofValue univ (fun σ => (M.run (tapeOf σ) T).output[i]?) (fun _ => mem_univ _)
    (fun u _ => (describes T le_rfl).fact (.printed u)) (g · = 1)
  refine ((run.trans result).le (by omega) (by gcongr)).congr fun σ => ?_
  rcases F2.eq_zero_or_one (g (M.run (tapeOf σ) T).output[i]?) with h | h <;> simp [h]

end LpnToLwe.Simulation
