import DepthHierarchy.UpperBound.ShortArguments
/-!
# Repeating a refutation on the hidden values

Suppose that each literal `ℓ` is expressed by the disjunction of the formulas `P ℓ`. Then it is also expressed by the conjunction of
the negations of the formulas `P ¬ℓ`. We substitute the first form inside a disjunction and the second inside a conjunction, so that
its top gate merges with the gate above it. This is the translation of Lemma 13.2.
-/
namespace DepthHierarchy.Upper
open ProofSystems LK
variable {V W : Type} (P : Literal V → Line W)

/-- The inputs that take the place of `φ` in a disjunction (`true`), or in a conjunction (`false`). -/
def subst : (inOr : Bool) → (φ : Formula V) → Line W
  | true, .lit ℓ => P ℓ
  | false, .lit ℓ => (P (negate ℓ)).map Formula.neg
  | _, .or Θ => [.or (Θ.map (subst true)).flatten]
  | _, .and Θ => [.and (Θ.map (subst false)).flatten]

variable {P}

@[simp] theorem subst_true_lit (ℓ) : subst P true (.lit ℓ) = P ℓ := by simp [subst]
@[simp] theorem subst_false_lit (ℓ) : subst P false (.lit ℓ) = (P (negate ℓ)).map Formula.neg := by simp [subst]
@[simp] theorem subst_or (b Θ) : subst P b (.or Θ) = [.or (Θ.flatMap (subst P true))] := by simp [subst, List.flatMap_def]
@[simp] theorem subst_and (b Θ) : subst P b (.and Θ) = [.and (Θ.flatMap (subst P false))] := by simp [subst, List.flatMap_def]

theorem subst_neg (b : Bool) (φ : Formula V) : subst P b φ.neg = (subst P (!b) φ).map Formula.neg := by
  induction φ generalizing b with
  | lit ℓ => cases b <;> simp
  | or Θ ih => simpa [List.flatMap_map, List.map_flatMap] using List.flatMap_congr fun θ hθ => ih θ hθ false
  | and Θ ih => simpa [List.flatMap_map, List.map_flatMap] using List.flatMap_congr fun θ hθ => ih θ hθ true

/-- The substitution adds only the levels of the formulas in `P`. -/
theorem depth_subst {d k} (hP : ∀ ℓ, ∀ t ∈ P ℓ, DepthFanIn 0 k t) {φ} (h : Depth d φ) (b) : ∀ ψ ∈ subst P b φ, DepthFanIn d k ψ := by
  induction h generalizing b with
  | lit ℓ =>
    cases b
    · simpa using fun t ht => (hP (negate ℓ) t ht).neg.mono (Nat.zero_le _) le_rfl
    · simpa using fun t ht => (hP ℓ t ht).mono (Nat.zero_le _) le_rfl
  | or _ ih => simpa using DepthFanIn.or (List.forall_mem_flatMap.2 fun θ hθ => ih θ hθ true)
  | and _ ih => simpa using DepthFanIn.and (List.forall_mem_flatMap.2 fun θ hθ => ih θ hθ false)

theorem size_subst {z : ℕ} (hz : 0 < z) (hP : ∀ ℓ, ((P ℓ).map Formula.size).sum ≤ z) (b) (φ : Formula V) :
    ((subst P b φ).map Formula.size).sum ≤ z * φ.size := by
  induction φ generalizing b with
  | lit ℓ => cases b <;> simpa [Function.comp_def] using hP _
  | or Θ ih | and Θ ih =>
    simp only [subst_or, subst_and, List.map_singleton, List.sum_singleton, Formula.size_or, Formula.size_and]
    rw [Complexity.sum_map_flatMap, mul_add_one, ← List.sum_map_mul_left]
    exact add_le_add (List.sum_le_sum fun θ hθ => ih θ hθ _) hz

/-- The system `S'` has short arguments that the lines `P ℓ` behave like the literals of a solution of the clauses of `S`. -/
structure Reads (S : System V) (S' : System W) (P : Literal V → Line W) (e : ℕ) : Prop where
  length : ∀ ℓ, (P ℓ).length ≤ S'.breadth
  allowed : ∀ φ, S.Allowed φ → ∀ b, ∀ ψ ∈ subst P b φ, S'.Allowed ψ
  has_value : ∀ {H Γ} y, (∀ b, P (y, b) ⊆ Γ) → Short S' H Γ e
  satisfies : ∀ {H Γ}, ∀ C ∈ S.clauses, (∀ j, P (C j) ⊆ Γ) → Short S' H Γ e
  one_value : ∀ {H Γ} ℓ, ∀ t ∈ P ℓ, ∀ t' ∈ P (negate ℓ), Short S' H (t.neg :: t'.neg :: Γ) e

namespace Reads
variable {S : System V} {S' : System W} {e : ℕ} (R : Reads S S' P e)
include R

theorem length_subst (b φ) : (subst P b φ).length ≤ S'.breadth := by
  have := Nat.le_of_succ_le S'.two_le
  cases φ <;> cases b <;> simp [R.length, this]

theorem length_line (b) (Δ : Line V) : (Δ.flatMap (subst P b)).length ≤ Δ.length * S'.breadth :=
  Complexity.length_flatMap_le fun φ _ => R.length_subst b φ

theorem fits {φ} (h : S.Allowed φ) (b) : Fits S' (subst P b φ) := ⟨R.length_subst b φ, R.allowed φ h b⟩

/-- Equation (13.3). The disjunctive form implies each part of the conjunctive form. -/
theorem dual {φ ψ H Γ} (allowed : S.Allowed φ) (h : subst P true φ ∈ H) (hψ : ψ ∈ subst P false φ) :
    Short S' H (ψ :: Γ) (e + 2) := by
  cases φ with
  | lit ℓ =>
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 (subst_false_lit ℓ ▸ hψ)
    exact .cutAll (R.fits allowed true) (.earlier h) fun t ht => R.one_value ℓ t (by simpa using ht) t' ht'
  | or Θ | and Θ => exact .earlier (Δ := [ψ]) (by simp_all)

/-- Every inference becomes a short argument, so the cost grows by a factor that does not depend on the outline. -/
theorem translate {H Γ n} (h : Proves S H Γ n) {H' : Set (Line W)}
    (lemmas : ∀ Δ ∈ H, (∀ φ ∈ Δ, S.Allowed φ) ∧ Δ.flatMap (subst P true) ∈ H') :
    Proves S' H' (Γ.flatMap (subst P true)) (n * S'.budget (e + 4)) := by
  have short : ∀ {H' Γ n}, 0 < n → Short S' H' Γ (e + 4) → Proves S' H' Γ (n * S'.budget (e + 4)) :=
    fun pos h => h.proves.mono (Nat.le_mul_of_pos_left _ pos)
  have mem : ∀ {φ} {Γ : Line V}, φ ∈ Γ → subst P true φ ⊆ Γ.flatMap (subst P true) := fun h _ => List.mem_flatMap_of_mem h
  have large : 1 + S'.breadth * (S'.budget (e + 3) + 2) ≤ S'.budget (e + 4) :=
    le_trans (Nat.add_le_add_right (S'.budget_pos _) _) (S'.budget_step _ le_rfl S'.two_le)
  induction h generalizing H' with
  | @share H Γ a b n Δ allowed _ _ cost ih₁ ih₂ =>
    refine .share (Δ.flatMap (subst P true)) (List.forall_mem_flatMap.2 fun φ hφ => R.allowed φ (allowed φ hφ) true)
      (List.flatMap_append ▸ ih₁ lemmas) (ih₂ fun E hE => ?_) ?_
    · obtain rfl | hE := Set.mem_insert_iff.1 hE
      · exact ⟨allowed, Set.mem_insert _ _⟩
      · exact ⟨(lemmas E hE).1, Set.mem_insert_of_mem _ (lemmas E hE).2⟩
    · have : S'.breadth ≤ S'.budget (e + 4) := by rw [Nat.mul_add] at large; omega
      linarith [R.length_line true Δ, Nat.mul_le_mul_left Δ.length this, Nat.mul_le_mul_right (S'.budget (e + 4)) cost]
  | earlier h sub pos =>
    exact short pos ((Short.earlier (Γ := []) (lemmas _ h).2).weaken
      (List.append_subset.2 ⟨List.forall_mem_flatMap.2 fun φ hφ => mem (sub hφ), by simp⟩))
  | clause h sub pos => exact short pos (R.satisfies _ h fun j => by simpa using mem (sub j)).succ.succ.succ.succ
  | excludedMiddle y sub pos => exact short pos (R.has_value y fun b => by simpa using mem (sub b)).succ.succ.succ.succ
  | cut φ h₁ h₂ pos =>
    obtain ⟨allowed, h₁⟩ : S.Allowed φ ∧ subst P true φ ∈ H' := by simpa using lemmas _ h₁
    refine short pos (.cutAll (R.fits (S.allowed_neg allowed) true) (.earlier (by simpa using (lemmas _ h₂).2)) ?_)
    rw [subst_neg]
    exact List.forall_mem_map.2 fun ψ hψ => by rw [Formula.neg_neg]; exact R.dual allowed h₁ hψ
  | @or H Γ n θ Θ h hθ premise pos =>
    obtain ⟨allowed, premise⟩ : S.Allowed θ ∧ subst P true θ ∈ H' := by simpa using lemmas _ premise
    exact short pos (.orRule (mem h (by simp)) (mem hθ) (R.fits allowed true) (.earlier premise))
  | @and H Γ n Θ h premises cost =>
    have premises : ∀ θ ∈ Θ, S.Allowed θ ∧ subst P true θ ∈ H' := fun θ hθ => by simpa using lemmas _ (premises θ hθ)
    refine (Proves.andRule (Θ := Θ.flatMap (subst P false)) (mem h (by simp))
      (List.forall_mem_flatMap.2 fun θ hθ => R.allowed θ (premises θ hθ).1 false)
      (List.forall_mem_flatMap.2 fun θ hθ ψ hψ => (R.dual (premises θ hθ).1 (premises θ hθ).2 hψ).succ.proves)).mono ?_
    linarith [Nat.mul_le_mul_right (S'.budget (e + 3) + 2) (R.length_line false Θ), Nat.mul_le_mul_left Θ.length large,
      Nat.mul_le_mul_right (S'.budget (e + 4)) (show Θ.length + 1 ≤ n from cost), S'.budget_pos (e + 4), Nat.zero_le Θ.length]

end Reads
end DepthHierarchy.Upper
