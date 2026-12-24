import ConcreteGap.Halves.Subfunctions.Gates
import Shared.Complexity.Circuit.Wires

/-!
# Three gates hold at most two bits

A circuit with `D` gates and `w` outputs has at most `2^(0.667 D + w)` subfunctions. The paper has exactly `2/3`, and proves
it by rewriting the circuit. The proof here leaves the circuit alone and works backwards through its gates, with a potential
of the same kind; rational weights account for the last digit.
-/

noncomputable section
namespace ConcreteGap
open Complexity Finset Classical Subfunctions

variable {Par Var β : Type}

/-- The input wires of a circuit with parameters and variables: any function of the one or of the other. -/
def separated (Par Var : Type) : Set (Par × Var → F2) := {f | (∀ a z z', f (a, z) = f (a, z')) ∨ ∀ a a' z, f (a, z) = f (a', z)}

namespace Subfunctions
variable {out : Par → β} {U : List (Use Par Var)} {M : ℚ}

/-- At the outputs: a described wire carries at most twice as many functions as its weight. -/
theorem exists_output_uses [Nonempty Var] {Out : Type} (f : Out → Par × Var → F2) (s : Finset Out) :
    ∃ U : List (Use Par Var), (∀ u ∈ U, u.1 ∈ Set.range f ∧ ¬IsParameter u.1) ∧
      ∀ p Z x, Describes p U Z x → ∏ o ∈ s, count (fun a z => f o (a, z)) p ≤ 2 ^ #s * x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], nofun, by rintro p _ _ ⟨⟩; simp⟩
  | insert o s new ih =>
    obtain ⟨U, uses, bound⟩ := ih
    have nonneg (p) : 0 ≤ ∏ o ∈ s, count (fun a z => f o (a, z)) p := prod_nonneg fun _ _ => Nat.cast_nonneg _
    have shifts (y : Var → F2) (C : Finset F2) (p : Finset Par) (h : ∀ a ∈ p, ∃ c ∈ C, ∀ z, f o (a, z) = y z + c) :
        count (fun a z => f o (a, z)) p ≤ #C := by
      refine (count_le_card_mul C _ h (x := 1) fun c _ p' _ same => ?_).trans_eq (mul_one _)
      unfold count
      exact_mod_cast card_le_one.2 (by simp +contextual [same])
    simp only [prod_insert new, card_insert_of_notMem new, pow_succ]
    by_cases parameter : IsParameter (f o)
    · refine ⟨U, uses, fun p Z x described => ?_⟩
      have two : _ ≤ (2 : ℚ) := shifts 0 univ p fun a _ =>
        ⟨f o (a, Classical.arbitrary Var), mem_univ _, fun z => by simpa using parameter a z _⟩
      linarith [mul_le_mul_of_nonneg_right two (nonneg p), bound p Z x described]
    refine ⟨(f o, true) :: U, List.forall_mem_cons.2 ⟨⟨⟨o, rfl⟩, parameter⟩, uses⟩, ?_⟩
    rintro p _ _ (_ | @⟨_, _, m, C, y, σ, _, Z, x, fits, rest⟩)
    have table : ∀ m (C : Finset F2), (#{s : F2 | m ≠ .absent ∧ (m = .known → s = 0)} + #C : ℚ) ≤ 2 * weight true m #C := by
      decide +kernel
    have few := (count_le_add _ _ fits
      (fun p' _ h => shifts y _ p' fun a ha => ⟨σ a, mem_filter.2 ⟨mem_univ _, (h a ha).1, (h a ha).2.1⟩, (h a ha).2.2⟩)
      fun p' _ h => shifts 0 C p' (by simpa [IsConstant] using h)).trans (table m C)
    linarith [mul_le_mul_of_nonneg_right few (nonneg p), mul_le_mul_of_nonneg_left (bound p Z x rest) (weight_nonneg true m C)]

/-- All uses of one wire can be merged into one. -/
theorem Bounded.gather (h : Bounded out U M) (hM : 0 ≤ M) {g : Par × Var → F2} {exact : Bool} (used : (g, exact) ∈ U) :
    ∃ exact V, (∀ u ∈ V, u ∈ U ∧ u.1 ≠ g) ∧ Bounded out ((g, exact) :: V) M := by
  suffices ∀ n exact V, V.length = n → V ⊆ U → Bounded out ((g, exact) :: V) M → _ from
    this _ exact _ rfl List.erase_subset (h.perm (List.perm_cons_erase used))
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro exact V rfl sub bounded
    by_cases more : ∃ e, (g, e) ∈ V
    · obtain ⟨e, mem⟩ := more
      have perm := List.perm_cons_erase mem
      exact ih _ (by simp [perm.length_eq]) _ _ rfl (List.Subset.trans List.erase_subset sub)
        ((bounded.perm (perm.cons _)).fork hM)
    · exact ⟨exact, V, fun u hu => ⟨sub hu, fun same => more ⟨u.2, same ▸ hu⟩⟩, bounded⟩

/-- Going back through all gates. -/
theorem Bounded.circuit [Nonempty Var] {A S : Set (Par × Var → F2)} {D : ℕ} (circuit : AddGates A D S) (h : Bounded out U M)
    (hM : 0 ≤ M) (uses : ∀ u ∈ U, u.1 ∈ S ∧ ¬IsParameter u.1) :
    ∃ V : List (Use Par Var), (∀ u ∈ V, u.1 ∈ A ∧ ¬IsParameter u.1) ∧ Bounded out V (M * base ^ D) := by
  induction circuit generalizing U M with
  | start => exact ⟨U, uses, by simpa using h⟩
  | @gate D S f g op _ hf hg ih =>
    rw [pow_succ', ← mul_assoc]
    have nonneg := mul_nonneg hM base_pos.le
    by_cases used : ∃ exact, (fun w => op (f w) (g w), exact) ∈ U
    · obtain ⟨_, used⟩ := used
      obtain ⟨exact, rest, others, gathered⟩ := h.gather hM used
      obtain ⟨V, arguments, bounded⟩ := gathered.gate hM (uses _ used).2
      refine ih bounded nonneg fun u hu => (List.mem_append.1 hu).elim (fun hu => ?_) fun hu => ?_
      · exact (arguments u hu).imp_left (·.elim (· ▸ hf) (· ▸ hg))
      · exact (uses u (others u hu).1).imp_left (·.resolve_left (others u hu).2)
    · exact ih (h.mono (le_mul_of_one_le_right hM one_le_base)) nonneg fun u hu =>
        (uses u hu).imp_left (·.resolve_left fun same => used ⟨u.2, same ▸ hu⟩)

/-- At the inputs: a function of the variables alone is known. -/
theorem exists_description [Nonempty Par] (p : Finset Par) (uses : ∀ u ∈ U, u.1 ∈ separated Par Var ∧ ¬IsParameter u.1) :
    ∃ x ≤ 1, Describes p U ∅ x := by
  induction U with
  | nil => exact ⟨1, le_rfl, .nil⟩
  | cons u U ih =>
    obtain ⟨⟨input, varies⟩, uses⟩ := List.forall_mem_cons.1 uses
    obtain ⟨x, le, rest⟩ := ih uses
    have light : ∀ exact, weight exact .known 0 ≤ 1 := by decide +kernel
    refine ⟨_, mul_le_one₀ (light u.2) rest.nonneg le, ?_⟩
    simpa [listed] using Describes.cons (f := u.1) (exact := u.2) (m := .known) (C := ∅)
      (y := fun z => u.1 (Classical.arbitrary Par, z)) (σ := 0)
      (fun a _ => .inl ⟨nofun, fun _ => rfl, fun z => by simpa using input.resolve_left varies a _ z⟩) rest

theorem base_le : (base : ℝ) ≤ 2 ^ (0.667 : ℝ) := by
  refine le_of_pow_le_pow_left₀ (n := 1000) (by norm_num) (by positivity) ?_
  rw [← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul zero_le_two, show (0.667 * (1000 : ℕ) : ℝ) = (667 : ℕ) by norm_num,
    Real.rpow_natCast]
  exact_mod_cast (by decide +kernel : base ^ 1000 ≤ 2 ^ 667)

end Subfunctions

/-- **The number of subfunctions.** If a circuit with `D` gates computes `f a z` from the parameters `a` and the variables
`z`, then there are at most `2^(0.667 D + w)` different functions `f a`, where `w` is the number of outputs. -/
theorem ncard_subfunctions_le {Out : Type} [Fintype Out] [Finite Par] [Nonempty Par] [Nonempty Var] {D : ℕ}
    {S : Set (Par × Var → F2)} (circuit : AddGates (separated Par Var) D S) (f : Par → Var → Out → F2)
    (outputs : ∀ o, (fun w => f w.1 w.2 o) ∈ S) : ((Set.range f).ncard : ℝ) ≤ 2 ^ (0.667 * D + Fintype.card Out : ℝ) := by
  have := Fintype.ofFinite Par
  obtain ⟨U, uses, product⟩ := exists_output_uses (fun o (w : Par × Var) => f w.1 w.2 o) univ
  have atOutputs : Bounded f U (2 ^ Fintype.card Out) := fun p Z x described => by
    refine le_trans ?_ ((product p Z x described).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left described.nonneg (one_le_pow₀ one_le_base)) (by positivity)))
    unfold count
    rw [← Nat.cast_prod, Nat.cast_le, ← Fintype.card_piFinset]
    refine card_le_card_of_injOn (fun φ o z => φ z o) (fun φ hφ => ?_) fun φ _ ψ _ same =>
      funext₂ fun z o => congrFun₂ same o z
    obtain ⟨a, ha, rfl⟩ : ∃ a ∈ p, f a = φ := by simpa using hφ
    exact Fintype.mem_piFinset.2 fun o => by simpa using ⟨a, ha, rfl⟩
  obtain ⟨V, inputs, atInputs⟩ := atOutputs.circuit circuit (by positivity) fun u hu =>
    (uses u hu).imp_left fun ⟨o, same⟩ => same ▸ outputs o
  obtain ⟨x, light, described⟩ := exists_description univ inputs
  have total : ((Set.range f).ncard : ℚ) ≤ 2 ^ Fintype.card Out * base ^ D := by
    refine le_trans ?_ ((atInputs _ _ _ described).trans
      (mul_le_of_le_one_right (mul_nonneg (by positivity) (pow_pos base_pos _).le) (by simpa using light)))
    rw [count, ← Set.ncard_coe_finset]
    simp
  calc ((Set.range f).ncard : ℝ) ≤ 2 ^ Fintype.card Out * base ^ D := by exact_mod_cast total
    _ ≤ 2 ^ Fintype.card Out * (2 ^ (0.667 : ℝ)) ^ D :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by exact_mod_cast base_pos.le) base_le D) (by positivity)
    _ = _ := by rw [Real.rpow_add two_pos, Real.rpow_mul zero_le_two, Real.rpow_natCast, Real.rpow_natCast, mul_comm]

end ConcreteGap
