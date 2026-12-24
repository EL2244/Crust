import FregeModP.Background.Subformulas
import FregeModP.SmallRank.OneGate
/-!
# Step 1: approximating the formulas

`X` interprets the variables, and `Z Γ` approximates "no function in `Γ` is true". Together they turn every formula
into a Boolean function on the points.
-/
noncomputable section
namespace FregeModP
open Finset Classical
variable {p : ℕ} {Ω V : Type}

/-- The choices that determine the approximation of every formula. -/
structure Approximation (V Ω : Type) where
  X : V → Ω → Bool
  Z : Finset (Ω → Bool) → Ω → Bool

namespace Approximation
variable (α : Approximation V Ω)

/-- The paper's φ-hat. Variables, constants, negations and MOD gates are exact. A run of ∨s or of ∧s is one gate,
which is approximated by `Z`. -/
def hat : Formula p V → Ω → Bool
  | .var v => α.X v
  | .const b => fun _ => b
  | .not A => fun ω => !hat A ω
  | .or A B => fun ω =>
    !α.Z ((A.operands true ++ B.operands true).attach.map fun C ω => hat C.1 ω == true).toFinset ω
  | .and A B => α.Z ((A.operands false ++ B.operands false).attach.map fun C ω => hat C.1 ω == false).toFinset
  | .mod r args => fun ω => ((args.map fun A => hat A ω).count true : ZMod p) = r
termination_by A => A.size
decreasing_by
  all_goals rw [Formula.size]
  · omega
  · rcases List.mem_append.1 C.2 with h | h <;> have := Formula.size_le_of_mem_operands h <;> omega
  · rcases List.mem_append.1 C.2 with h | h <;> have := Formula.size_le_of_mem_operands h <;> omega
  · exact Nat.lt_succ_of_le (le_sum_map _ ‹_›)

/-- The event that the approximation of `A` has the value `s`. -/
def has (s : Bool) (A : Formula p V) : Ω → Bool := fun ω => α.hat A ω == s

/-- These events for a list of formulas. They are the inputs of a gate. -/
def inputs (s : Bool) (l : List (Formula p V)) : Finset (Ω → Bool) := (l.map (α.has s)).toFinset

/-- The sets to which `Z` is applied in a derivation: one for each subformula, and one for each line, which says that
this line and all earlier ones are true. -/
def gates : List (Formula p V) → Finset (Finset (Ω → Bool))
  | [] => ∅
  | A :: earlier => insert (α.inputs false (A :: earlier))
      ((A.subformulas.map fun C => α.inputs C.isOr (C.operands C.isOr)).toFinset ∪ gates earlier)

variable {α} {s : Bool} {l lines : List (Formula p V)} {A : Formula p V}

theorem forall_mem_inputs {P : (Ω → Bool) → Prop} : (∀ g ∈ α.inputs s l, P g) ↔ ∀ A ∈ l, P (α.has s A) := by
  simp [inputs]

theorem inputs_append (l l' : List (Formula p V)) : α.inputs s (l ++ l') = α.inputs s l ∪ α.inputs s l' := by
  simp [inputs]

theorem card_inputs : #(α.inputs s l) ≤ l.length := (List.toFinset_card_le _).trans (by simp)

theorem has_not : α.has (!s) A = fun ω => !α.has s A ω := funext fun ω => by cases s <;> simp [has]

theorem hat_or (A B : Formula p V) : α.hat (A.or B) = fun ω => !α.Z (α.inputs true ((A.or B).operands true)) ω := by
  rw [hat, inputs, ← List.attach_map_val (f := α.has true)]
  rfl

theorem hat_and (A B : Formula p V) : α.hat (A.and B) = α.Z (α.inputs false ((A.and B).operands false)) := by
  rw [hat, inputs, ← List.attach_map_val (f := α.has false)]
  rfl

/-- A formula is its own only operand, or it is a gate that is approximated by `Z`. -/
theorem operands_cases (α : Approximation V Ω) (s : Bool) (A : Formula p V) :
    A.operands s = [A] ∨ A.isOr = s ∧ α.has (!s) A = α.Z (α.inputs s (A.operands s)) := by
  unfold has
  cases A <;> cases s <;> simp [Formula.operands, Formula.isOr, hat_or, hat_and]

/-- `Z` is applied at most 2 S times, -/
theorem card_gates : #(α.gates lines) ≤ 2 * proofSize lines := by
  induction lines with
  | nil => simp [gates]
  | cons A earlier ih =>
    grw [gates, card_insert_le, card_union_le, List.toFinset_card_le, ih, List.length_map, A.length_subformulas]
    have := A.size_pos
    simp only [proofSize, List.map_cons, List.sum_cons]
    omega

/-- each time to at most S formulas, none of which is deeper than the lines. -/
theorem of_mem_gates {d : ℕ} {Γ : Finset (Ω → Bool)} (depth : ∀ A ∈ lines, A.depth ≤ d) (h : Γ ∈ α.gates lines) :
    ∃ (s : Bool) (l : List (Formula p V)), Γ = α.inputs s l ∧ l.length ≤ proofSize lines ∧ ∀ A ∈ l, A.depth ≤ d := by
  induction lines with
  | nil => simp [gates] at h
  | cons A earlier ih =>
    have total : proofSize (A :: earlier) = A.size + proofSize earlier := rfl
    simp only [gates, mem_insert, mem_union, List.mem_toFinset, List.mem_map] at h
    obtain rfl | ⟨C, hC, rfl⟩ | h := h
    · exact ⟨_, _, rfl, length_le_proofSize _, depth⟩
    · obtain ⟨small, shallow⟩ := Formula.le_of_mem_subformulas hC
      exact ⟨_, _, rfl, (C.length_operands _).trans (by omega),
        fun B hB => (Formula.depth_le_of_mem_operands hB).trans (shallow.trans (depth A (.head _)))⟩
    · obtain ⟨s, l, eq, short, shallow⟩ := ih (fun B hB => depth B (.tail _ hB)) h
      exact ⟨s, l, eq, by omega, shallow⟩

theorem suffix_mem_gates (h : l <:+ lines) : α.inputs false l = ∅ ∨ α.inputs false l ∈ α.gates lines := by
  induction lines with
  | nil => simp [List.suffix_nil.1 h, inputs]
  | cons A earlier ih =>
    rcases List.suffix_cons_iff.1 h with rfl | h
    · exact .inr (mem_insert_self ..)
    · exact (ih h).imp_right fun h => mem_insert_of_mem (mem_union_right _ h)

theorem subformula_mem_gates {C : Formula p V} (hA : A ∈ lines) (hC : C ∈ A.subformulas) :
    α.inputs C.isOr (C.operands C.isOr) ∈ α.gates lines := by
  induction hA with
  | head => exact mem_insert_of_mem (mem_union_left _ (List.mem_toFinset.2 (List.mem_map.2 ⟨C, hC, rfl⟩)))
  | tail _ _ ih => exact mem_insert_of_mem (mem_union_right _ ih)

/-! ## The degree -/

variable {E : Equations p Ω} [E.Filtered] {j : ℕ}

theorem has_mem (h : bit p (α.hat A) ∈ E.B j) (s : Bool) : bit p (α.has s A) ∈ E.B j := by
  unfold has
  cases s
  · simpa [bit_not] using E.one_sub_mem h
  · simpa using h

theorem gate_inputs {d : ℕ} {Γ : Finset (Ω → Bool)} (depth : ∀ A ∈ lines, A.depth ≤ d)
    (formulas : ∀ A : Formula p V, A.depth ≤ d → bit p (α.hat A) ∈ E.B j) (h : Γ ∈ α.gates lines) :
    #Γ ≤ proofSize lines ∧ ∀ g ∈ Γ, bit p g ∈ E.B j := by
  obtain ⟨s, l, rfl, short, shallow⟩ := of_mem_gates depth h
  exact ⟨card_inputs.trans short, forall_mem_inputs.2 fun A hA => has_mem (formulas A (shallow A hA)) s⟩

/-- A MOD gate is a polynomial of degree `p - 1` in its arguments. -/
theorem hat_mod_mem [Fact p.Prime] (r : ZMod p) (h : ∀ A ∈ l, bit p (α.hat A) ∈ E.B j) :
    bit p (α.hat (.mod r l)) ∈ E.B ((p - 1) * j) := by
  have count : (fun ω => ((l.map fun A => α.hat A ω).count true : ZMod p)) ∈ E.B j := by
    induction l with
    | nil => simpa using E.const_mem 0 j
    | cons A l ih =>
      rw [List.forall_mem_cons] at h
      exact mem_of_eq (add_mem (ih h.2) h.1) (funext fun ω => by cases value : α.hat A ω <;> simp [value])
  refine mem_of_eq (E.one_sub_mem (E.pow_mem (sub_mem count (E.const_mem r j)) (p - 1))) ?_
  rw [← indicator_vanishes]
  exact indicator_congr (by simp [hat, sub_eq_zero])

/-- If a gate multiplies the degree by τ, then a formula of depth `d` has degree c τ^d. -/
theorem hat_mem [Fact p.Prime] {c τ d : ℕ} (hτ : p - 1 ≤ τ) (hX : ∀ v, bit p (α.X v) ∈ E.B c)
    (hZ : ∀ i < d, ∀ Γ, (∀ g ∈ Γ, bit p g ∈ E.B (c * τ ^ i)) → bit p (α.Z Γ) ∈ E.B (c * τ ^ (i + 1)))
    (depth : A.depth ≤ d) : bit p (α.hat A) ∈ E.B (c * τ ^ d) := by
  induction d using Nat.strongRecOn generalizing A with | _ d shallower => ?_
  have gate (s : Bool) (A : Formula p V) (isGate : if s then A.isOr else A.isAnd) (depth : A.depth ≤ d) :
      bit p (α.Z (α.inputs s (A.operands s))) ∈ E.B (c * τ ^ d) := by
    obtain ⟨i, rfl⟩ : ∃ i, d = i + 1 :=
      ⟨d - 1, by have := Formula.depth_pos (A := A) (by cases s <;> simp_all); omega⟩
    refine hZ i (by omega) _ (forall_mem_inputs.2 fun C hC => has_mem ?_ s)
    have := Formula.depth_lt_of_mem_operands isGate hC
    exact shallower i (by omega) (fun i' h => hZ i' (by omega)) (by omega)
  induction A with
  | var v =>
    have := (Fact.out : p.Prime).two_le
    rw [hat]
    exact E.mono_B (hX v) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  | const b => rw [hat]; exact mem_of_eq (E.const_mem (if b then 1 else 0) _) (funext (bit_apply _))
  | not A ih => rw [hat, bit_not]; exact E.one_sub_mem (ih (by rwa [Formula.depth] at depth))
  | or A B => rw [hat_or, bit_not]; exact E.one_sub_mem (gate true (.or A B) rfl depth)
  | and A B => rw [hat_and]; exact gate false (.and A B) rfl depth
  | mod r args =>
    obtain ⟨i, rfl⟩ : ∃ i, d = i + 1 := ⟨d - 1, by rw [Formula.depth] at depth; omega⟩
    have arguments (A) (hA : A ∈ args) :=
      shallower i (by omega) (fun i' h => hZ i' (by omega)) (Formula.depth_mod_le.1 depth A hA)
    exact E.mono_B (hat_mod_mem r arguments) ((Nat.mul_le_mul_right _ hτ).trans (le_of_eq (by ring)))

end Approximation
end FregeModP
