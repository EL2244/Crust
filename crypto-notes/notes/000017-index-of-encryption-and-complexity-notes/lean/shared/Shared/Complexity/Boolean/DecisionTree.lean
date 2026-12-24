import Mathlib
import Shared.Complexity.Definitions.DecisionTree

/-! # Basic facts about decision trees and restrictions -/

noncomputable section

namespace Complexity

open Function

variable {ι κ β γ : Type}

namespace DecisionTree

theorem size_le_two_pow_depth (T : DecisionTree ι β) : T.size ≤ 2 ^ T.depth := by
  induction T with
  | leaf => exact le_rfl
  | query _ next ih =>
    have := (ih false).trans (Nat.pow_le_pow_right Nat.two_pos (le_max_left _ (next true).depth))
    have := (ih true).trans (Nat.pow_le_pow_right Nat.two_pos (le_max_right (next false).depth _))
    simp only [size, depth, Nat.pow_succ]
    omega

theorem depth_next_lt (i : ι) (next : Bool → DecisionTree ι β) (b : Bool) : (next b).depth < (query i next).depth := by
  cases b <;> simp only [depth] <;> omega

end DecisionTree

namespace HasDecisionTree

variable {f g : (ι → Bool) → β} {d e : ℕ}

theorem mono (h : HasDecisionTree f d) (le : d ≤ e) : HasDecisionTree f e := h.imp fun _ h => h.imp_left (·.trans le)
theorem congr (h : HasDecisionTree f d) (eq : ∀ x, g x = f x) : HasDecisionTree g d := (funext eq : g = f) ▸ h
theorem const (b : β) : HasDecisionTree (fun _ : ι → Bool => b) d := ⟨.leaf b, Nat.zero_le _, rfl⟩

theorem query (i : ι) {f : Bool → (ι → Bool) → β} (h : ∀ b, HasDecisionTree (f b) d) :
    HasDecisionTree (fun x => f (x i) x) (d + 1) := by
  choose T depth eval using h
  exact ⟨.query i T, Nat.succ_le_succ (max_le (depth _) (depth _)), funext fun x => congrFun (eval _) x⟩

theorem input (i : ι) : HasDecisionTree (fun x => x i) 1 := query i (f := fun b _ => b) const

/-- Induction on the depth. -/
theorem induction (h : HasDecisionTree f d) {P : ℕ → ((ι → Bool) → β) → Prop} (leaf : ∀ d b, P d fun _ => b)
    (query : ∀ d i (f : Bool → (ι → Bool) → β), (∀ b, P d (f b)) → P (d + 1) fun x => f (x i) x) : P d f := by
  obtain ⟨T, depth, rfl⟩ := h
  induction T generalizing d with
  | leaf b => exact leaf d b
  | query i next ih =>
    have lt (b) := (DecisionTree.depth_next_lt i next b).trans_le depth
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by have := lt true; omega⟩
    exact query d i (fun b => (next b).eval) fun b => ih b (Nat.le_of_lt_succ (lt b))

/-- One tree is followed by another, which may depend on the result of the first. -/
theorem bind (h : HasDecisionTree f d) {g : β → (ι → Bool) → γ} (hg : ∀ b, HasDecisionTree (g b) e) :
    HasDecisionTree (fun x => g (f x) x) (d + e) :=
  h.induction (P := fun d f => HasDecisionTree (fun x => g (f x) x) (d + e)) (fun _ b => (hg b).mono (by omega))
    fun _ i _ ih => (query i ih).mono (by omega)

theorem map (h : HasDecisionTree f d) (φ : β → γ) : HasDecisionTree (fun x => φ (f x)) d :=
  h.bind (e := 0) fun b => const (φ b)

/-- Under composition depths multiply. -/
theorem comp (h : HasDecisionTree f d) {G : (κ → Bool) → ι → Bool} (hG : ∀ i, HasDecisionTree (fun x => G x i) e) :
    HasDecisionTree (fun x => f (G x)) (d * e) :=
  h.induction (P := fun d f => HasDecisionTree (fun x => f (G x)) (d * e)) (fun _ => const)
    fun _ i _ ih => ((hG i).bind ih).mono (le_of_eq (by ring))

theorem restrict (h : HasDecisionTree f d) (ρ : Restriction ι) : HasDecisionTree (fun x => f (ρ.fill x)) d := by
  refine (h.comp (e := 1) fun i => ?_).mono (by omega)
  unfold Restriction.fill
  cases ρ i
  exacts [input i, const _]

/-- A function of the variables in `S` is computed by reading them all. -/
theorem of_dependsOn (S : Finset ι) (h : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) : HasDecisionTree f S.card := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => exact (const (f fun _ => false)).congr fun x => h _ _ (by simp)
  | insert i S new ih =>
    rw [Finset.card_insert_of_notMem new]
    refine (query i (f := fun b x => f (update x i b)) fun b => ih fun x y same => h _ _ fun j hj => ?_).congr (by simp)
    by_cases e : j = i <;> simp_all

/-- Every input has a certificate of at most `d` bits. -/
theorem exists_certificate (h : HasDecisionTree f d) (x : ι → Bool) :
    ∃ S : Finset ι, S.card ≤ d ∧ ∀ y, (∀ i ∈ S, y i = x i) → f y = f x := by
  classical
  refine h.induction (P := fun d f => ∃ S : Finset ι, S.card ≤ d ∧ ∀ y, (∀ i ∈ S, y i = x i) → f y = f x)
    (fun _ _ => ⟨∅, by simp⟩) fun d i f ih => ?_
  obtain ⟨S, card, hS⟩ := ih (x i)
  refine ⟨insert i S, (Finset.card_insert_le _ _).trans (by omega), fun y same => ?_⟩
  rw [Finset.forall_mem_insert] at same
  simpa only [same.1] using hS y same.2

/-- The accepting paths form a DNF of width `d` with at most `2 ^ d` terms. -/
theorem exists_dnf {f : (ι → Bool) → Bool} (h : HasDecisionTree f d) :
    ∃ F : DNF ι, F.WidthAtMost d ∧ F.length ≤ 2 ^ d ∧ ∀ x, F.eval x = f x := by
  refine h.induction (P := fun d f => ∃ F : DNF ι, F.WidthAtMost d ∧ F.length ≤ 2 ^ d ∧ ∀ x, F.eval x = f x) ?_ fun d i f ih => ?_
  · rintro d (_ | _)
    exacts [⟨[], nofun, Nat.zero_le _, fun _ => rfl⟩, ⟨[[]], by simp [DNF.WidthAtMost], Nat.one_le_two_pow, fun _ => rfl⟩]
  choose F width length eval using ih
  refine ⟨(F false).map ((i, false) :: ·) ++ (F true).map ((i, true) :: ·), fun T hT => ?_, ?_, fun x => ?_⟩
  · rcases List.mem_append.1 hT with hT | hT <;> obtain ⟨T, mem, rfl⟩ := List.mem_map.1 hT <;>
      exact Nat.succ_le_succ (width _ T mem)
  · have := length true
    have := length false
    simp only [List.length_append, List.length_map]
    omega
  · cases e : x i <;> simp [← eval, DNF.eval, comp_def, e]

end HasDecisionTree

namespace Restriction

/-- First `ρ`, and then `σ` on the variables that are still free. -/
def andThen (ρ σ : Restriction ι) : Restriction ι := fun i => (ρ i).or (σ i)

@[simp] theorem fill_andThen (ρ σ : Restriction ι) (x : ι → Bool) : (ρ.andThen σ).fill x = ρ.fill (σ.fill x) :=
  funext fun i => by simp only [fill, andThen]; cases ρ i <;> rfl

theorem fill_of_some {ρ : Restriction ι} {i : ι} {b : Bool} (h : ρ i = some b) (x : ι → Bool) : ρ.fill x i = b := by
  simp [fill, h]

theorem fill_of_none {ρ : Restriction ι} {i : ι} (h : ρ i = none) (x : ι → Bool) : ρ.fill x i = x i := by simp [fill, h]

theorem fill_update [DecidableEq ι] {ρ : Restriction ι} {i : ι} (h : ρ i = none) (x : ι → Bool) :
    fill (update ρ i (some (x i))) x = ρ.fill x :=
  funext fun j => by by_cases e : j = i <;> simp [fill, e, h]

end Restriction

end Complexity
