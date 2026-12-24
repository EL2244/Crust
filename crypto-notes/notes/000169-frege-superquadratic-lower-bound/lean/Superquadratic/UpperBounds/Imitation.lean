import Mathlib
import Shared.ProofSystems.Frege.DerivedRules
import Superquadratic.Definitions.ExtendedFrege
import Superquadratic.UpperBounds.Hilbert
/-!
# A complete system imitates small tautologies and modus ponens

Up to the names of the variables there are finitely many tautologies of at most k symbols. Fix a proof of each, and
substitute into it. Since the system may lack → and the constants, every line is first written with ¬, ∧ and ∨.
-/
namespace Superquadratic.UpperBounds
open ProofSystems ProofSystems.Frege Filter
variable {V W : Type} {F : System} {k c s t : ℕ}

/-- The system is implicationally complete for its language, which includes ¬, ∧ and ∨. -/
def IsComplete (F : System) : Prop := ∃ basis, F.Complete basis ∧ .and ∈ basis

/-- Substitutes σ for the variables and writes the result with ¬, ∧ and ∨. The formula Z serves to write the constants. -/
def respell (Z : Formula W) (σ : V → Formula W) : Formula V → Formula W
  | .var v => σ v
  | .const true => Z ⋎ ∼Z
  | .const false => Z ⋏ ∼Z
  | .not A => ∼(respell Z σ A)
  | .and A B => respell Z σ A ⋏ respell Z σ B
  | .or A B => respell Z σ A ⋎ respell Z σ B
  | .imp A B => ∼(respell Z σ A) ⋎ respell Z σ B

/-- The formula written with ¬, ∧ and ∨. -/
abbrev plain : Formula ℕ → Formula ℕ := respell (.var 0) .var

theorem plain_eq_self {A : Formula ℕ} (h : A.Over [.not, .and, .or]) : plain A = A := by
  induction A <;> simp_all [Formula.Over, plain, respell]

theorem size_plain_le (A : Formula ℕ) : (plain A).size ≤ 4 * A.size := by
  unfold plain
  fun_induction respell <;> simp only [Formula.size] <;> omega

/-- Each instance of the rule, with formulas of size at most s, takes F at most c lines of size at most c s. -/
def ImitatesRule (F : System) (c : ℕ) (Γ : List (Formula ℕ)) (C : Formula ℕ) : Prop :=
  ∀ (σ : ℕ → Formula ℕ) (s : ℕ), (∀ v, (σ v).size ≤ s) →
    F.Derives (·.size ≤ c * s) (Γ.map fun B => plain (B.subst σ)) (plain (C.subst σ)) c

theorem eventually_imitatesRule (hF : IsComplete F) {Γ : List (Formula ℕ)} {C : Formula ℕ} (h : Entails Γ C) :
    ∀ᶠ c in atTop, ImitatesRule F c Γ C := by
  obtain ⟨basis, hF, and_mem⟩ := hF
  -- The variable 0 is set aside for the constants.
  let shifted : Formula ℕ → Formula ℕ := respell (.var 0) fun v => .var (v + 1)
  have expressible B : (shifted B).Over basis := by
    unfold shifted; fun_induction respell <;> simp [Formula.Over, hF.not_mem, hF.or_mem, *]
  have eval x B : (shifted B).eval x = B.eval fun v => x (v + 1) := by
    unfold shifted; fun_induction respell <;> simp [Formula.eval, *]
  obtain ⟨lines, derivation, mem, -⟩ := hF.derives (Γ.map shifted) (shifted C) (by simp [expressible])
    fun x hx => (eval x C).trans (h _ (by simpa [eval] using hx))
  filter_upwards [eventually_ge_atTop (4 * proofSize lines)] with c hc σ s sizes
  let σ' : ℕ → Formula ℕ := fun | 0 => .var 0 | v + 1 => plain (σ v)
  have same B : (shifted B).subst σ' = plain (B.subst σ) := by
    unfold shifted plain; fun_induction respell _ (fun v => Formula.var (v + 1)) B <;> simp [Formula.subst, respell, σ', *]
  have pos := (σ 0).size_pos.trans_le (sizes 0)
  have sizes' : ∀ v, (σ' v).size ≤ 4 * s
    | 0 => show 1 ≤ 4 * s by omega
    | v + 1 => (size_plain_le _).trans (Nat.mul_le_mul_left 4 (sizes v))
  have := System.Derives.of_derivation (P := (·.size ≤ c * s)) derivation mem σ' fun B hB =>
    calc (B.subst σ').size ≤ B.size * (4 * s) := Formula.size_subst_le (by omega) sizes' B
      _ = 4 * B.size * s := by ring
      _ ≤ c * s := Nat.mul_le_mul_right s (by have := size_le_proofSize hB; omega)
  simp only [List.map_map, Function.comp_def, same] at this
  exact this.le (by have := length_le_proofSize lines; omega)

/-- There are finitely many formulas of size at most j in the variables below k. -/
theorem finite_small (k j : ℕ) : {C : Formula ℕ | C.size ≤ j ∧ ∀ v ∈ C.vars, v < k}.Finite := by
  induction j with
  | zero => exact Set.finite_empty.subset fun C h => h.1.not_gt C.size_pos
  | succ j ih =>
    refine ((((Set.finite_Iio k).image .var).union (Set.finite_range .const)).union
      ((ih.image .not).union (Set.finite_iUnion fun op : Op => ih.image2 op.apply ih))).subset fun C ⟨size, vars⟩ => ?_
    induction C using Op.induction with
    | var v => exact .inl (.inl ⟨v, vars v (.head _), rfl⟩)
    | const c => exact .inl (.inr ⟨c, rfl⟩)
    | not A => exact .inr (.inl ⟨A, ⟨Nat.le_of_succ_le_succ size, vars⟩, rfl⟩)
    | binary op A B =>
      rw [Op.size_apply] at size
      rw [Op.vars_apply, List.forall_mem_append] at vars
      exact .inr (.inr (Set.mem_iUnion.2 ⟨op, A, ⟨by omega, vars.1⟩, B, ⟨by omega, vars.2⟩, rfl⟩))

/-- F takes at most c lines for an axiom or for modus ponens, and makes them at most c times longer. -/
structure Imitates (F : System) (k c : ℕ) : Prop where
  ax {A : Formula ℕ} : IsAxiom k A → F.Derives (·.size ≤ c * A.size) [] (plain A) c
  mp (A B : Formula ℕ) : F.Derives (·.size ≤ c * (A ⇒ B).size) [plain (A ⇒ B), plain A] (plain B) c

theorem exists_imitates (hF : IsComplete F) (k : ℕ) : ∃ c, Imitates F k c := by
  classical
  have axioms := ((finite_small k k).sep Formula.Tautology).eventually_all.2 fun C hC =>
    eventually_imitatesRule hF (Γ := []) fun x _ => hC.2 x
  have mp := eventually_imitatesRule hF (Γ := [.var 0 ⇒ .var 1, .var 0]) (C := .var 1) fun x => by
    simp [Formula.eval]; grind
  obtain ⟨c, axioms, mp⟩ := (axioms.and mp).exists
  refine ⟨c, ?_, fun A B => mp (fun v => if v = 0 then A else B) _ fun v => by split <;> rw [Formula.size] <;> omega⟩
  rintro _ ⟨ι, C, σ, valid, size, rfl⟩
  -- Number the variables of C by their first occurrences.
  have renamed (f : ι → ℕ) (D : Formula ι) : (D.subst (.var ∘ f)).size = D.size ∧
      (D.subst (.var ∘ f)).vars = D.vars.map f ∧ D.vars.length ≤ D.size := by
    induction D <;> simp [Formula.subst, Formula.size, Formula.vars, *] <;> omega
  obtain ⟨size_eq, vars_eq, few⟩ := renamed (C.vars.idxOf ·) C
  have below : ∀ v ∈ C.vars.map (C.vars.idxOf ·), v < k :=
    List.forall_mem_map.2 fun v hv => (List.idxOf_lt_length_of_mem hv).trans_le (few.trans size)
  have := axioms _ ⟨⟨size_eq.trans_le size, vars_eq ▸ below⟩, fun x => (Formula.eval_subst ..).trans (valid _)⟩
    (fun i => (C.vars[i]?.map σ).getD (.const true)) (C.subst σ).size fun i => by
      cases hi : C.vars[i]? with
      | none => exact Formula.size_pos _
      | some v => exact size_le_size_subst σ (List.mem_of_getElem? hi)
  rwa [Formula.subst_subst, Formula.subst_congr (τ := σ) (σ := fun u => Formula.subst _ _) fun v hv => by
    simp [Formula.subst, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hv)]] at this

theorem Imitates.derives (hF : Imitates F k c) {A : Formula ℕ} (h : Provable k s t A) :
    F.Derives (·.size ≤ c * s) [] (plain A) (c * t) := by
  induction h with
  | ax isAxiom size pos =>
    exact ((hF.ax isAxiom).mono fun _ h => h.trans (Nat.mul_le_mul_left c size)).le (Nat.le_mul_of_pos_right c pos)
  | mp h _ lt ih₁ ih₂ =>
    refine (ih₁.trans₂ ih₂ ((hF.mp _ _).mono fun _ hB => hB.trans (Nat.mul_le_mul_left c h.size_le))).le ?_
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left c (Nat.add_one_le_of_lt lt))

/-- The number of lines and their sizes grow by a constant factor. -/
theorem Imitates.proof (hF : Imitates F k c) {A : Formula ℕ} (basic : A.Over [.not, .and, .or]) (h : Provable k s t A) :
    ∃ lines, F.Proof A lines ∧ lines.length ≤ c * t ∧ proofSize lines ≤ c * t * (c * s) := by
  obtain ⟨lines, derivation, mem, length, sizes⟩ := (hF.derives h).extend (H := fun _ => False) .nil (by simp)
  rw [List.length_nil, zero_add] at length
  exact ⟨lines, ⟨derivation, mem (by simp [plain_eq_self basic])⟩, length,
    (proofSize_le sizes).trans (Nat.mul_le_mul_right _ length)⟩

end Superquadratic.UpperBounds
