import Majority.DecisionLists.Basic
import Majority.Slack

/-!
# A decision list of narrow tests has small Φ

Step 1 of Lemma 12.3. If every test has at most ν relevant variables, then Φ of the list is O(ν²), however long the list
is. Let σ(x) be the position of the first test that fires at x. A flip can raise σ only if it is relevant for that test.
So a face on which the list has a second difference can be reached from one of its corners by two such flips, and there
are only O(ν²) ways to make them.
-/

namespace Majority
open Finset

namespace NarrowTests

/-! ## One face

The first firing tests at the corners x, x^i, x^j and x^ij are number `s`, `t`, `u` and `r`. The predicates `I` and `J`
say for which tests i and j are relevant, and `v` gives the outputs. -/

/-- What the corner with the test `s` contributes towards the second difference. -/
def charge (I J : ℕ → Bool) (s t u : ℕ) : ℕ := 2 * (I s && J s).toNat + (I s && J t).toNat + (J s && I u).toNat

/-- Along an edge in a direction, the earlier of the two tests depends on that direction. -/
def Edge (I : ℕ → Bool) (s t : ℕ) : Prop := (s < t → I s) ∧ (t < s → I t)

theorem face_le_of_least (I J v : ℕ → Bool) {s t u r : ℕ} (h₁ : Edge I s t) (h₂ : Edge I u r) (h₃ : Edge J s u)
    (h₄ : Edge J t r) (least : s ≤ t ∧ s ≤ u ∧ s ≤ r) :
    Int.natAbs ((v s).toNat - (v t).toNat - (v u).toNat + (v r).toNat) ≤
      charge I J s t u + charge I J t s r + charge I J u r s := by
  have := (v s).toNat_le; have := (v t).toNat_le; have := (v u).toNat_le; have := (v r).toNat_le
  unfold Edge at *
  cases hI : I s <;> cases hJ : J s
  · obtain ⟨rfl, rfl, rfl⟩ : s = t ∧ s = u ∧ s = r := by grind
    simp
  · obtain rfl : s = t := by grind
    obtain rfl | h | h : u = r ∨ I u ∨ I r := by grind
    · simp
    all_goals simp [charge, hI, hJ, h]; omega
  · obtain rfl : s = u := by grind
    obtain rfl | h | h : t = r ∨ J t ∨ J r := by grind
    · omega
    all_goals simp [charge, hI, hJ, h]; omega
  · simp [charge, hI, hJ]; omega

theorem face_le (I J v : ℕ → Bool) {s t u r : ℕ} (h₁ : Edge I s t) (h₂ : Edge I u r) (h₃ : Edge J s u) (h₄ : Edge J t r) :
    Int.natAbs ((v s).toNat - (v t).toNat - (v u).toNat + (v r).toNat) ≤
      charge I J s t u + charge I J t s r + charge I J u r s + charge I J r u t := by
  have := face_le_of_least I J v h₁ h₂ h₃ h₄
  have := face_le_of_least I J v h₁.symm h₂.symm h₄ h₃
  have := face_le_of_least I J v h₂ h₁ h₃.symm h₄.symm
  have := face_le_of_least I J v h₂.symm h₁.symm h₄.symm h₃.symm
  omega

/-! ## All faces -/

variable {ι α : Type} [Fintype ι] [DecidableEq ι] {ν : ℝ}

/-- There are at most ν² ways to choose one of ν directions twice. -/
theorem sum_two_steps_le {S : Finset ι} {T : ι → Finset ι} (hS : #S ≤ ν) (hT : ∀ i, #(T i) ≤ ν) :
    ∑ i, ∑ j, ((decide (i ∈ S) && decide (j ∈ T i)).toNat : ℝ) ≤ ν ^ 2 := by
  have hν : 0 ≤ ν := (Nat.cast_nonneg _).trans hS
  calc _ ≤ ∑ i, if i ∈ S then ν else 0 := sum_le_sum fun i _ => by
          by_cases h : i ∈ S
          · simpa [h, Bool.toNat, Bool.cond_decide] using hT i
          · simp [h]
    _ = #S * ν := by simp
    _ ≤ ν ^ 2 := by nlinarith

theorem Φ_comp_le {σ : (ι → Bool) → ℕ} {R : ℕ → Finset ι} (v : ℕ → Bool) (narrow : ∀ k, #(R k) ≤ ν)
    (rises : ∀ x i, σ x < σ (flipAt i x) → i ∈ R (σ x)) : Φ (fun x => v (σ x)) ≤ 8 * ν ^ 2 := by
  let q (i j : ι) (x : ι → Bool) : ℝ := charge (i ∈ R ·) (j ∈ R ·) (σ x) (σ (flipAt i x)) (σ (flipAt j x))
  have edge (x) (i) : Edge (i ∈ R ·) (σ x) (σ (flipAt i x)) :=
    ⟨by simpa using rises x i, by simpa using rises (flipAt i x) i⟩
  have face (i j x) : (secondDifference (fun x => v (σ x)) i j x : ℝ) ≤
      q i j x + q i j (flipAt i x) + q i j (flipAt j x) + q i j (flipAt j (flipAt i x)) := by
    have h := face_le _ _ v (edge x i) (flipAt_comm i j x ▸ edge (flipAt j x) i) (edge x j) (edge (flipAt i x) j)
    simp only [q, flipAt_flipAt, flipAt_comm i j, ← Nat.cast_add, Nat.cast_le]
    exact h
  have corner (x) : ∑ i, ∑ j, q i j x ≤ 4 * ν ^ 2 := by
    have both := sum_two_steps_le (narrow (σ x)) fun _ => narrow (σ x)
    have one := sum_two_steps_le (narrow (σ x)) fun i => narrow (σ (flipAt i x))
    have other := sum_comm.trans_le one
    simp only [q, charge, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sum_add_distrib, ← mul_sum]
    linarith
  have mean (i j) : ((unif (ι → Bool)).ex fun x => secondDifference (fun x => v (σ x)) i j x) ≤
      4 * (unif (ι → Bool)).ex (q i j) := by
    refine (Law.ex_mono _ (face i j)).trans ?_
    rw [Law.ex_add, Law.ex_add, Law.ex_add, ex_flipAt i fun x => q i j (flipAt j x), ex_flipAt i (q i j), ex_flipAt j (q i j)]
    linarith
  have total := (unif (ι → Bool)).ex_le_const corner
  have faces := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) => mean i j
  simp only [Φ, Law.ex_sum, ← mul_sum] at total faces ⊢
  linarith

end NarrowTests

theorem Φ_decisionList_le_of_narrow {ι α : Type} [Fintype ι] [DecidableEq ι] {t : α → BoolFn ι} (c : α → Bool) (b : Bool)
    {ν : ℝ} (hν : 0 ≤ ν) {l : List α} (narrow : ∀ a ∈ l, #(relevant (t a)) ≤ ν) :
    Φ (decisionList t c l fun _ => b) ≤ 8 * ν ^ 2 := by
  rw [decisionList_eq_findIdx]
  refine NarrowTests.Φ_comp_le (σ := fun x => l.findIdx (t · x)) (R := fun k => l[k]?.elim ∅ fun a => relevant (t a))
    (fun k => l[k]?.elim b c) (fun k => ?_) fun x i rises => ?_
  · cases h : l[k]? with
    | none => simpa using hν
    | some a => exact narrow a (List.mem_of_getElem? h)
  · have fires := rises.trans_le List.findIdx_le_length
    rw [List.getElem?_eq_getElem fires]
    exact mem_relevant.2 ⟨x, by simp [List.not_of_lt_findIdx rises, List.findIdx_getElem (w := fires)]⟩

end Majority
