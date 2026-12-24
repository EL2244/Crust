import Shared.Complexity.PolyTime

/-! Worked examples of proofs that a function takes polynomial time. -/

noncomputable section

namespace Complexity.Examples

open Finset Matrix

/-! ## Functions without loops

Write the function with the usual operations on lists, finite sets, tables and numbers. The tactic unfolds definitions,
and leaves open whatever it has no rule for. -/

/-- A graph, given by its adjacency matrix, and a number. -/
abbrev Instance := (Σ n, Fin n → Fin n → Bool) × ℕ

def HasClique : Set Instance := {I | ∃ s : Finset (Fin I.1.1), #s = I.2 ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → I.1.2 u v = true}
def HasIndependent : Set Instance := {I | ∃ s : Finset (Fin I.1.1), #s = I.2 ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → I.1.2 u v = false}
def complement : Instance → Instance := fun (⟨n, G⟩, k) => (⟨n, fun u v => !G u v⟩, k)

example : HasClique ≤ₚ HasIndependent :=
  ⟨complement, by polytime, fun (⟨n, G⟩, k) => by simp [HasClique, HasIndependent, complement]⟩

example : PolyDecidable {G : Σ n, Fin n → Fin n → Bool | ∃ u v w, G.2 u v ∧ G.2 v w ∧ G.2 w u} := by polytime

example : PolyDecidable {G : Σ n, Fin n → Fin n → Bool | ∀ u v, Relation.ReflTransGen (G.2 · · = true) u v} := by polytime

example : PolyTime fun G : Σ n, Fin n → Fin n → Bool => univ.sup fun u => #{v | G.2 u v} := by polytime

/-- Hypotheses, and theorems given in brackets or tagged `@[polytime]`, are called as subroutines. -/
example (f : ℕ → List Bool → List Bool) (A : Set (List Bool)) (hf : PolyTime fun p : ℕ × List Bool => f p.1 p.2)
    (hA : PolyDecidable A) : PolyTime fun x : List Bool => (List.range x.length).countP fun i =>
      open Classical in decide (f (i * i) (x.take i) ∈ A) := by
  polytime

example : PolyTime fun l : List (Option ℕ × Bool) =>
    match l with
    | (some (k + 1), true) :: _ :: rest => k + rest.length
    | _ => 0 := by
  polytime

example : PolyTime fun p : Σ q : ℕ, ZMod (q + 1) × Fin (q + 1) => ((2 * p.2.1 + 3).valMinAbs, p.2.2 + 1) := by polytime

/-- A fixed finite field, with the dimensions as part of the input. -/
example (F : Type) [Field F] [Fintype F] [Coded F] :
    PolyDecidable {I : Σ m n, Matrix (Fin m) (Fin n) F × (Fin m → F) | ∃ x, I.2.2.1 *ᵥ x = I.2.2.2} := by polytime

example : PolyTime fun A : Σ n, Matrix (Fin n) (Fin n) (ZMod 2) => ((A.2 * A.2ᵀ - 1)⁻¹, A.2.rank, A.2.det) := by polytime

/-! ## Numbers in binary

Take them out with `.val`, compute in `ℕ`, `ℤ`, `ℚ` or `ZMod q`, and put the result back with `Binary.mk`. -/

example : PolyTime fun l : List (Binary ℤ) => Binary.mk (l.map fun z => z.val ^ l.length / 7).sum := by polytime

example : PolyDecidable {p : Binary ℕ × ℕ | Nat.gcd p.1.val (2 ^ p.2 - 1) ≤ p.2.factorial} := by polytime

example : PolyDecidable {p : ℕ × ℕ | (p.1 : ℚ) / 3 ≤ 2 / 5 * p.2} := by polytime

/-! ## Structures and inductive types -/

structure Knapsack where
  items : ℕ
  weight : Fin items → Binary ℕ
  capacity : ℕ

/-- The capacity is written in binary, and the number of items in unary. -/
instance : Coded Knapsack :=
  .comap (fun K => ((⟨K.items, K.weight⟩ : Σ n, Fin n → Binary ℕ), Binary.mk K.capacity))
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl

example : PolyDecidable {K : Knapsack | ∑ i, (K.weight i).val ≤ K.capacity} := by polytime

example : PolyTime fun K : Knapsack => { K with capacity := K.capacity ^ 2 } := by polytime

inductive Token
  | number (n : ℕ)
  | pair (b : Bool) (n : ℕ)
  | stop

/-- A constructor is written as its number and its arguments. -/
instance : Coded Token where
  enc
    | .number n => tagged 0 (enc n)
    | .pair b n => tagged 1 (enc (b, n))
    | .stop => tagged 2 (enc ())
  enc_injective := by rintro (_ | _ | _) (_ | _ | _) <;> simp [enc_injective.eq_iff]

section
variable {α : Type} {e : α → Tree} {β : α → Type} [∀ a, Coded (β a)]

@[local ptime] theorem Token.ptime_number {n : α → ℕ} (hn : PTime e n) : PTime e fun a => Token.number (n a) := hn.tagged 0

/-- The tactic finds this rule by its name when it meets a match on a token. -/
theorem Token.ptimeCases {f : ∀ a, Token → β a} {t : α → Token} (ht : PTime e t)
    (number : PTime (ext e fun _ => ℕ) fun p => f p.1 (.number p.2))
    (pair : PTime (ext e fun _ => Bool × ℕ) fun p => f p.1 (.pair p.2.1 p.2.2)) (stop : PTime e fun a => f a .stop) :
    PTime e fun a => f a (t a) :=
  PFrom.all (.step (D := fun _ => ℕ) (c := fun p => .number p.2) ht number.restrict (by tags) <|
    .step (D := fun _ => Bool × ℕ) (c := fun p => .pair p.2.1 p.2.2) ht pair.restrict (by tags) <|
    .step₀ (c := fun _ => .stop) ht stop.restrict (by tags) <| .stop (by tags)) (by tags)

example : PolyTime fun l : List Token => l.map fun
    | .pair true n => Token.number (2 * n)
    | .number n => .number n
    | _ => .stop := by
  polytime
end

/-! ## Loops and recursion

A loop needs a reason why its state stays short. None has to be given if every value of the state's type is short. -/

example : PolyTime fun p : Σ n, (Fin n → Fin n) × ℕ × Finset (Fin n) => (fun s => s ∪ s.image p.2.1)^[p.2.2.1] p.2.2.2 := by
  polytime

/-- Otherwise give an invariant, here that the stack is no higher than the number of steps. -/
example : PolyTime fun x : List Bool => x.foldl (fun (s : List Bool) b => if s.head? = some b then s.tail else b :: s) [] := by
  refine (PTime.foldl_of_invariant (l := fun x => x) (fun _ i (s : List Bool) => s.length ≤ i)
    ((SmallIf.length_le (n := List.length) (by polytime) (by polytime)).mono fun _ _ ⟨_, hi, h⟩ => h.trans hi)
    (fun _ => le_rfl) (fun _ i s b _ h => ?_) (by polytime) (by polytime) (by polytime)).polyTime
  split_ifs <;> simp <;> omega

/-- The sums of all suffixes. -/
def suffixSums : List ℕ → List ℕ
  | [] => []
  | k :: l => (k + l.sum) :: suffixSums l

theorem suffixSums_small (l : List ℕ) : (suffixSums l).length = l.length ∧ ∀ k ∈ suffixSums l, k ≤ l.sum := by
  induction l with
  | nil => simp [suffixSums]
  | cons k l ih => simpa [suffixSums, ih.1] using fun j hj => (ih.2 j hj).trans (Nat.le_add_left ..)

/-- For a recursion, give the step and a bound on the values. -/
example : PolyTime suffixSums :=
  PTime.polyTime <| .listRecursion (σ := fun _ => suffixSums) (l := fun l => l) (fun _ k l r => (k + l.sum) :: r)
    (fun _ _ _ => rfl) (.list (n := List.length) (by polytime) (.le (n := List.sum) (by polytime)))
    (fun _ s hs => ⟨(suffixSums_small s).1.trans_le hs.length_le, fun k hk =>
      ((suffixSums_small s).2 k hk).trans (hs.sublist.sum_le_sum (by simp))⟩)
    (by polytime) (.const []) (by polytime)

end Complexity.Examples
