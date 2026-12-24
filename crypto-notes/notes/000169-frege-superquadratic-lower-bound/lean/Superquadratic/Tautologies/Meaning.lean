import Superquadratic.Definitions.Tautologies
import Superquadratic.Tautologies.Conditions
/-!
# The formulas say what Definition 7.1 says
-/
namespace Superquadratic
open ProofSystems.Frege

section
variable {V α : Type} {v : V → Bool} {A B : Formula V}

theorem eval_and : (A ⋏ B).eval v = true ↔ A.eval v = true ∧ B.eval v = true := by simp [Formula.eval]
theorem eval_or : (A ⋎ B).eval v = true ↔ A.eval v = true ∨ B.eval v = true := by simp [Formula.eval]
theorem eval_not : (∼A).eval v = true ↔ ¬A.eval v = true := by simp [Formula.eval]
theorem eval_imp : (A ⇒ B).eval v = true ↔ (A.eval v = true → B.eval v = true) := by
  cases h : A.eval v <;> simp [Formula.eval, h]
theorem eval_iff : (iff A B).eval v = true ↔ A.eval v = B.eval v := by
  cases h : A.eval v <;> simp [iff, Formula.eval, h]

theorem eval_all {l : List α} {f : α → Formula V} : (all l f).eval v = true ↔ ∀ a ∈ l, (f a).eval v = true := by
  induction l <;> simp_all [all, Formula.eval]

theorem eval_any {l : List α} {f : α → Formula V} : (any l f).eval v = true ↔ ∃ a ∈ l, (f a).eval v = true := by
  induction l <;> simp_all [any, Formula.eval]

/-- The value of a string of formulas. -/
def bitsOf (v : V → Bool) {n : ℕ} (A : Fin n → Formula V) : Fin n → Bit := fun k => toBit ((A k).eval v)

theorem eval_equal {n : ℕ} {A B : Fin n → Formula V} : (equal A B).eval v = true ↔ bitsOf v A = bitsOf v B := by
  simp [equal, eval_all, eval_iff, funext_iff, bitsOf]

@[simp] theorem bitsOf_constants {n : ℕ} (a : Fin n → Bit) : bitsOf v (constants a) = a :=
  funext fun k => toBit_decide (a k)

theorem toBit_plus : toBit ((plus A B).eval v) = toBit (A.eval v) + toBit (B.eval v) := by
  simp only [plus, iff, Formula.eval]
  cases A.eval v <;> cases B.eval v <;> rfl

theorem bitsOf_plus {n : ℕ} (A B : Fin n → Formula V) : (bitsOf v fun k => plus (A k) (B k)) = bitsOf v A + bitsOf v B :=
  funext fun _ => toBit_plus

theorem bitsOf_sum {n : ℕ} (l : List α) (A : α → Fin n → Formula V) :
    (bitsOf v fun k => (l.map (A · k)).foldr plus (.const false)) = (l.map fun a => bitsOf v (A a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons, bitsOf_plus, ih]

end

theorem mem_strings {n : ℕ} (a : Fin n → Bit) : a ∈ strings n := by
  obtain ⟨i, rfl⟩ := (finFunctionFinEquiv (m := 2)).symm.surjective a
  exact List.mem_map.2 ⟨i, List.mem_range.2 i.isLt, rfl⟩

variable [Parameters] {v : Variable → Bool}

theorem mem_sites (x : Site) : x ∈ sites := by
  simp only [sites, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨x.column.val, x.column.val_lt, x.height, List.mem_finRange _, by simp⟩

theorem mem_indexTuples (j : Fin 7 → Index) : j ∈ indexTuples := by
  refine List.mem_map.2 ⟨fun k => j ⟨k % 7, by omega⟩ ⟨k / 7, by omega⟩, mem_strings _, ?_⟩
  funext t k
  exact congrArg₂ j (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega))

theorem mem_constraints {C : Formula Variable} :
    C ∈ constraints ↔ (∃ x a, siteConstraint x a = C) ∨ ∃ j, tablesConstraint j = C := by
  simp only [constraints, List.mem_append, List.mem_flatMap, List.mem_map, mem_sites, mem_strings, mem_indexTuples, true_and]

/-- The value of a tile of formulas. -/
def tileOf (v : Variable → Bool) (θ : TileOf (Formula Variable)) : Tile := fun c part => bitsOf v (θ c part)

section
variable {B : Bucket} {φ : TileOf (Formula Variable) → Formula Variable} {Φ : Tile → Prop}

theorem eval_everyIn (h : ∀ θ, (φ θ).eval v = true ↔ Φ (tileOf v θ)) :
    (everyIn B φ).eval v = true ↔ ∀ θ ∈ stored v B, Φ θ := by
  simp only [everyIn, eval_all, eval_imp, h, List.mem_finRange, true_implies]
  exact ⟨fun h _ ⟨p, occupied, e⟩ => e ▸ h p occupied, fun h p occupied => h _ ⟨p, occupied, rfl⟩⟩

theorem eval_someIn (h : ∀ θ, (φ θ).eval v = true ↔ Φ (tileOf v θ)) :
    (someIn B φ).eval v = true ↔ ∃ θ ∈ stored v B, Φ θ := by
  simp only [someIn, eval_any, eval_and, h, List.mem_finRange, true_and]
  exact ⟨fun ⟨p, occupied, h⟩ => ⟨_, ⟨p, occupied, rfl⟩, h⟩, by rintro ⟨_, ⟨p, occupied, rfl⟩, h⟩; exact ⟨p, occupied, h⟩⟩

theorem eval_sameLabel {A A' : Part → Fin (21 * μ) → Formula Variable} :
    (sameLabel A A').eval v = true ↔ (fun part => bitsOf v (A part)) = fun part => bitsOf v (A' part) := by
  rw [sameLabel, eval_all, funext_iff]
  exact forall_congr' fun part => by cases part <;> simp [eval_equal]

theorem eval_liesIn {θ : TileOf (Formula Variable)} : (liesIn θ B).eval v = true ↔ tileOf v θ ∈ stored v B := by
  refine (eval_someIn (Φ := (· = tileOf v θ)) fun ϑ => ?_).trans exists_eq_right
  rw [eval_all, funext_iff]
  exact forall_congr' fun c => by cases c <;> simp [eval_sameLabel] <;> rfl

end

theorem eval_siteConstraint {x : Site} {a : Address} :
    (siteConstraint x a).eval v = true ↔ Conditions (tablesOf v) (stored v) x a := by
  have guarded (p : Prop) [Decidable p] (A : Formula Variable) :
      (if p then A else .const true).eval v = true ↔ (p → A.eval v = true) := by split <;> simp [*, Formula.eval]
  refine Iff.trans ?_ ⟨fun ⟨⟨h₁, h₂⟩, h₃, h₄, h₅, h₆, h₇⟩ => Conditions.mk h₁ h₂ h₃ h₄ h₅ h₆ h₇,
    fun h => And.intro (And.intro h.at_address h.passed_on) <| And.intro h.up <| And.intro h.side <| And.intro h.sum <|
      And.intro h.top h.bottom⟩
  simp only [siteConstraint, Condition.routing, eval_and, eval_all, guarded, List.mem_range, Nat.lt_succ_iff]
  refine and_congr (and_congr ?at_address ?passed_on)
    (and_congr ?up (and_congr ?side (and_congr ?sum (and_congr ?top ?bottom))))
  case at_address => exact forall₂_congr fun ℓ _ => eval_everyIn fun θ => by rw [eval_equal, bitsOf_constants]; rfl
  case passed_on => exact forall₂_congr fun ℓ _ => eval_everyIn fun θ => by rw [eval_or, eval_liesIn, eval_liesIn]
  case up => exact eval_everyIn fun θ => eval_someIn fun ϑ => by rw [eval_and, eval_sameLabel, eval_sameLabel]; rfl
  case side => exact eval_everyIn fun θ => eval_everyIn fun ϑ => by rw [eval_imp, eval_sameLabel, eval_sameLabel]; rfl
  case sum => exact eval_everyIn fun θ => by rw [eval_equal, bitsOf_plus, bitsOf_plus]; rfl
  case top =>
    refine imp_congr_right fun _ => eval_everyIn fun θ => eval_equal.trans (Eq.congr_right ?_)
    unfold entryAt entry
    split_ifs <;> rfl
  case bottom =>
    exact imp_congr_right fun _ => eval_someIn fun θ => by simp only [eval_and, eval_sameLabel, bitsOf_constants]; rfl

theorem eval_tablesConstraint {j : Fin 7 → Index} :
    (tablesConstraint j).eval v = true ↔ ∑ t, tablesOf v t (j t) ≠ 0 := by
  rw [tablesConstraint, eval_not, eval_equal, bitsOf_constants, bitsOf_sum _ fun t k => .var (Variable.table t (j t) k),
    Fin.sum_univ_def]
  rfl

end Superquadratic
