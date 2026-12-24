import RandomWiring.Definitions.RandomMatrix
import Shared.Complexity.Boolean.Formula
import Shared.Complexity.Circuit.Boolean

/-! # Rules for the depth of formulas -/

namespace RandomWiring.HasDepth
open Complexity

variable {X Y ι : Type} [Bits X] [Bits Y] {d e k : ℕ} {f g : X → F2}

theorem mono (hf : HasDepth e f) (le : e ≤ d) : HasDepth d f := by
  induction hf generalizing d with
  | leaf input => exact leaf input
  | gate op _ _ left right =>
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    exact gate op (left (by omega)) (right (by omega))

theorem congr (hf : HasDepth e f) (same : ∀ x, g x = f x) : HasDepth e g := funext same ▸ hf

/-! ## Leaves and gates -/

theorem const (c : F2) : HasDepth e fun _ : X => c := leaf (const_mem_inputs c)

protected theorem bit (i : Idx X) : HasDepth e fun x : X => bit i x := leaf (bit_mem_inputs i)

theorem of_isProj (hf : IsProj f) : HasDepth e f := leaf (hf ())

protected theorem apply [Finite ι] (i : ι) : HasDepth e fun x : ι → F2 => x i := of_isProj (by fun_prop)

theorem add (hf : HasDepth e f) (hg : HasDepth e g) : HasDepth (e + 1) fun x => f x + g x := gate (· + ·) hf hg

theorem mul (hf : HasDepth e f) (hg : HasDepth e g) : HasDepth (e + 1) fun x => f x * g x := gate (· * ·) hf hg

theorem unary (op : F2 → F2) (hf : HasDepth e f) : HasDepth (e + 1) fun x => op (f x) := gate (fun b _ => op b) hf hf

/-! ## Substitution -/

/-- Depths add when formulas are substituted for the variables. -/
theorem comp {g : Y → F2} {f : X → Y} (hg : HasDepth d g) (hf : ∀ i, HasDepth e fun x => bit i (f x)) :
    HasDepth (e + d) fun x => g (f x) := by
  induction hg with
  | leaf input =>
    obtain ⟨i, rfl⟩ | ⟨c, rfl⟩ := input
    · exact (hf i).mono (Nat.le_add_right ..)
    · exact const c
  | gate op _ _ left right => exact gate op left right

/-- Renaming variables and fixing some of them costs nothing. -/
theorem comp_proj {g : Y → F2} {f : X → Y} (hg : HasDepth d g) (hf : IsProj f) : HasDepth d fun x => g (f x) :=
  (hg.comp (e := 0) fun i => leaf (hf i)).mono (by omega)

/-! ## Taking a formula apart -/

/-- A function of depth 0 is an input bit or a constant. -/
theorem mem_inputs : HasDepth 0 f → f ∈ inputs X
  | leaf input => input

/-- A function of positive depth is a gate on two functions of smaller depth. -/
theorem eq_gate (hf : HasDepth (e + 1) f) :
    ∃ (op : F2 → F2 → F2) (g g' : X → F2), HasDepth e g ∧ HasDepth e g' ∧ f = fun x => op (g x) (g' x) := by
  cases hf with
  | leaf input => exact ⟨fun b _ => b, f, f, leaf input, leaf input, rfl⟩
  | gate op left right => exact ⟨op, _, _, left, right, rfl⟩

/-! ## Arbitrary functions of a few bits -/

/-- A function that is determined by `l` functions of depth `e` has depth `e + 2 l`. -/
theorem of_determined (s : Finset ι) {f : ι → X → F2} (hf : ∀ i ∈ s, HasDepth e (f i))
    (determined : ∀ x x', (∀ i ∈ s, f i x = f i x') → g x = g x') : HasDepth (e + 2 * s.card) g := by
  classical
  -- Branch on one function after another. The set `A` holds the inputs that have reached the present branch.
  suffices branch : ∀ A : Set X, (∀ x ∈ A, ∀ x' ∈ A, (∀ i ∈ s, f i x = f i x') → g x = g x') →
      ∃ g', HasDepth (e + 2 * s.card) g' ∧ ∀ x ∈ A, g x = g' x by
    obtain ⟨g', depth, same⟩ := branch Set.univ fun x _ x' _ => determined x x'
    exact depth.congr fun x => same x trivial
  clear determined
  induction s using Finset.induction_on with
  | empty =>
    intro A constant
    obtain rfl | ⟨x', mem'⟩ := A.eq_empty_or_nonempty
    · exact ⟨_, const 0, by simp⟩
    · exact ⟨_, const (g x'), fun x mem => constant x mem x' mem' (by simp)⟩
  | insert i s new ih =>
    intro A determined
    rw [Finset.forall_mem_insert] at hf
    choose g' depth same using fun b : F2 => ih hf.2 {x | x ∈ A ∧ f i x = b} fun x mem x' mem' agree =>
      determined x mem.1 x' mem'.1 ((Finset.forall_mem_insert ..).2 ⟨mem.2.trans mem'.2.symm, agree⟩)
    have selector := hf.1.mono (Nat.le_add_right e (2 * s.card))
    refine ⟨_, ((selector.mul (depth 1)).add (gate (fun b c => (b + 1) * c) selector (depth 0))).mono ?_,
      fun x mem => ?_⟩
    · rw [Finset.card_insert_of_notMem new]
      omega
    · rw [same _ x ⟨mem, rfl⟩, ← F2.ite_one]
      rcases F2.eq_zero_or_one (f i x) with value | value <;> simp [value]

/-- Any function of a value with `l` bits, each of depth `e`, has depth `e + 2 l`. -/
theorem of_bits [Faithful Y] (g : Y → F2) {f : X → Y} (hf : ∀ i, HasDepth e fun x => bit i (f x)) :
    HasDepth (e + 2 * len Y) fun x => g (f x) := by
  have := of_determined (g := fun x => g (f x)) Finset.univ (fun i _ => hf i) fun x x' same =>
    congrArg g (Faithful.inj (funext fun i => same i (Finset.mem_univ i)))
  rwa [Finset.card_univ, card_idx] at this

/-! ## Sums and products -/

/-- A balanced tree of gates `op` combines `2 ^ k` functions in `k` levels. -/
theorem balanced (op : F2 → F2 → F2) (combine : List F2 → F2) (single : ∀ b, combine [b] = b)
    (append : ∀ l l', combine (l ++ l') = op (combine l) (combine l')) (s : Finset ι) {f : ι → X → F2}
    (hf : ∀ i ∈ s, HasDepth e (f i)) (few : s.card ≤ 2 ^ k) :
    HasDepth (e + k) fun x => combine (s.toList.map (f · x)) := by
  refine balanced_induction (P := fun k l => (∀ i ∈ l, i ∈ s) → HasDepth (e + k) fun x => combine (l.map (f · x)))
    (fun _ => const (combine [])) (fun i mem => ?_) (fun k l l' left right mem => ?_) (by simpa using few) (by simp)
  · exact (hf i (by simpa using mem)).congr fun x => single _
  · rw [List.forall_mem_append] at mem
    exact (gate op (left mem.1) (right mem.2)).congr fun x => by rw [List.map_append, append]

protected theorem sum (s : Finset ι) {f : ι → X → F2} (hf : ∀ i ∈ s, HasDepth e (f i)) (few : s.card ≤ 2 ^ k) :
    HasDepth (e + k) fun x => ∑ i ∈ s, f i x := by
  simpa using balanced (· + ·) List.sum (by simp) (by simp) s hf few

protected theorem prod (s : Finset ι) {f : ι → X → F2} (hf : ∀ i ∈ s, HasDepth e (f i)) (few : s.card ≤ 2 ^ k) :
    HasDepth (e + k) fun x => ∏ i ∈ s, f i x := by
  simpa using balanced (· * ·) List.prod (by simp) (by simp) s hf few

end RandomWiring.HasDepth
