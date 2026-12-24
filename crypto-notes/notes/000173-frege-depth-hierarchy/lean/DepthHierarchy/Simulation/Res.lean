import DepthHierarchy.Definitions.OtherSystems
import DepthHierarchy.Sequents
import DepthHierarchy.UpperBound.Derivations
import Shared.Complexity.Math.ListSum
/-!
# Res(k) simulates LK_{0,k} (Section 11.1)

A line of `LK_{0,k}` becomes a `k`-DNF when each disjunction in it is replaced by its literals. The ∨-rule is then a weakening, and the
∧-rule adds one literal at a time.
-/
namespace DepthHierarchy
open ProofSystems LK

namespace ToRes
open Complexity Upper
variable {Φ : CNF ℕ} {k w : ℕ} {φ : Formula ℕ} {Γ : Line ℕ} {F : DNF ℕ} {given : List (DNF ℕ)}

/-- The literals among the inputs of a gate. -/
def literals (Θ : List (Formula ℕ)) : List (Literal ℕ) := Θ.filterMap fun | .lit l => some l | _ => none

@[simp] theorem literals_map (ls : List (Literal ℕ)) : literals (ls.map .lit) = ls := by simp [literals]

def terms : Formula ℕ → DNF ℕ
  | .lit l => [[l]]
  | .or Θ => (literals Θ).map fun l => [l]
  | .and Θ => [literals Θ]

/-- The size of a line of Res(k). -/
def weight (F : DNF ℕ) : ℕ := (F.map fun t => t.length + 1).sum + 1

theorem size_literals (ls : List (Literal ℕ)) : ((ls.map Formula.lit).map Formula.size).sum = ls.length := by
  simp [Function.comp_def]

theorem small_terms (hk : 1 ≤ k) (h : DepthFanIn 0 k φ) : (terms φ).WidthAtMost k ∧ weight (terms φ) ≤ 2 * φ.size + 1 := by
  cases h with
  | lit l => simp [terms, weight, DNF.WidthAtMost, hk]
  | @bottomOr _ _ ls =>
    rw [terms, literals_map, Formula.size_or, size_literals, weight]
    exact ⟨List.forall_mem_map.2 fun _ _ => hk, by simp [Function.comp_def]; omega⟩
  | bottomAnd h =>
    rw [terms, literals_map, Formula.size_and, size_literals]
    exact ⟨by simpa [DNF.WidthAtMost] using h, by simp [weight]⟩

/-- A `k`-DNF of size at most `w`. -/
def Small (k w : ℕ) (F : DNF ℕ) : Prop := F.WidthAtMost k ∧ weight F ≤ w

theorem small_line (hk : 1 ≤ k) (h : ∀ φ ∈ Γ, DepthFanIn 0 k φ) : Small k (2 * Line.size Γ) (Γ.flatMap terms) := by
  induction Γ with
  | nil => simp [Small, weight, DNF.WidthAtMost]
  | cons φ Γ ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨narrow, light⟩ := small_terms hk h.1
    obtain ⟨narrow', light'⟩ := ih h.2
    refine ⟨List.forall_mem_append.2 ⟨narrow, narrow'⟩, ?_⟩
    simp only [weight, List.flatMap_cons, List.map_append, List.sum_append, Line.size_cons] at *; omega

def Step (Φ : CNF ℕ) (k w : ℕ) (ps : List (DNF ℕ)) (F : DNF ℕ) : Prop := Res.Infers Φ ps F ∧ Small k w F

/-- The empty term is true. It follows from either half of an axiom. -/
theorem empty_term (hk : 1 ≤ k) (hw : 5 ≤ w) (small : Small k w ([] :: F)) :
    DerivableAtCost (Step Φ k w) (fun _ => 1) given ([] :: F) 5 := by
  have drop : ∀ {t F n}, Small k w ([] :: F) → DerivableAtCost (Step Φ k w) (fun _ => 1) given (t :: F) n →
      DerivableAtCost (Step Φ k w) (fun _ => 1) given ([] :: F) (n + 1) := fun {t F _} small h =>
    h.cut (.infer (ps := [t :: F, t :: F]) ⟨.and F (by simp), small⟩ (by simp))
  refine .infer₁ (p := [[], []]) (a := 4) ⟨.weaken (by simp), small⟩ <| drop (t := [(0, false)]) (n := 3) ?_ <|
    .infer₁ (p := [[], [(0, false)]]) (a := 2) ⟨.weaken (by simp), ?_⟩ <| drop (n := 1) ?_ <| .infer₀ ⟨.excludedMiddle 0, ?_⟩
  all_goals simp [Small, weight, DNF.WidthAtMost, hk]; omega

/-- A term is put together from its literals. -/
theorem and_rule (hk : 1 ≤ k) (hw : 5 ≤ w) {t : List (Literal ℕ)} (small : Small k w (t :: F))
    (premises : ∀ l ∈ t, ([l] :: F) ∈ given) : DerivableAtCost (Step Φ k w) (fun _ => 1) given (t :: F) (t.length + 5) := by
  induction t with
  | nil => exact empty_term hk hw small
  | cons l t ih =>
    rw [List.forall_mem_cons] at premises
    obtain ⟨short, narrow⟩ := List.forall_mem_cons.1 small.1
    have smaller : Small k w (t :: F) :=
      ⟨List.forall_mem_cons.2 ⟨Nat.le_of_succ_le short, narrow⟩, le_trans (by simp [weight]) small.2⟩
    exact (ih smaller premises.2).cut (b := 1) (.infer (ps := [[l] :: F, t :: F]) ⟨.and F (by simp), small⟩ (by simp [premises.1]))

theorem imitate (hk : 1 ≤ k) (hw : 5 ≤ w) {ps} (rule : Infers Φ ps Γ) (allowed : ∀ Δ ∈ Γ :: ps, ∀ φ ∈ Δ, DepthFanIn 0 k φ)
    (small : Small k w (Γ.flatMap terms)) :
    DerivableAtCost (Step Φ k w) (fun _ => 1) (ps.map (·.flatMap terms)) (Γ.flatMap terms) (Line.size Γ + 5) := by
  have oneStep : ∀ qs, Res.Infers Φ qs (Γ.flatMap terms) → qs ⊆ ps.map (·.flatMap terms) →
      DerivableAtCost (Step Φ k w) (fun _ => 1) (ps.map (·.flatMap terms)) (Γ.flatMap terms) (Line.size Γ + 5) :=
    fun qs rule sub => (DerivableAtCost.infer (R := Step Φ k w) ⟨rule, small⟩ sub).mono (by omega)
  cases rule with
  | @clause C h =>
    have : (C.map Formula.lit).flatMap terms = C.map fun l => [l] := by rw [List.flatMap_map, List.map_eq_flatMap]; rfl
    exact oneStep [] (this ▸ .clause h) (by simp)
  | excludedMiddle y => exact oneStep [] (.excludedMiddle y) (by simp)
  | @weaken Δ _ sub =>
    exact oneStep [Δ.flatMap terms] (.weaken (List.forall_mem_flatMap.2 fun φ hφ _ => List.mem_flatMap_of_mem (sub hφ))) (by simp)
  | cut φ =>
    cases allowed (φ :: Γ) (by simp) φ (.head _) with
    | lit l => exact oneStep _ (.cut [l] _) (by simp [terms])
    | @bottomOr _ _ ls =>
      refine oneStep _ (.cut (ls.map negate) _) ?_
      simp only [Formula.neg_or, map_neg_map_lit, List.map_cons, List.flatMap_cons, terms, literals_map]
      simp [Function.comp_def]
    | @bottomAnd _ _ ls =>
      refine oneStep _ (.cut ls _) ?_
      simp only [Formula.neg_and, map_neg_map_lit, List.map_cons, List.flatMap_cons, terms, literals_map]
      simp [Function.comp_def]
  | @or θ Θ Γ hθ =>
    cases allowed _ (.head _) _ (.head _) with
    | bottomOr =>
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hθ
      exact oneStep [[l] :: Γ.flatMap terms] (.weaken (by simp [terms, hl])) (by simp [terms])
  | and Θ Γ =>
    cases allowed _ (.head _) _ (.head _) with
    | @bottomAnd _ _ ls =>
      rw [List.flatMap_cons, terms, literals_map] at small ⊢
      refine (and_rule hk hw small fun l hl => ?_).mono (by rw [Line.size_cons, Formula.size_and, size_literals]; omega)
      exact List.mem_map.2 ⟨.lit l :: Γ, List.mem_map_of_mem (f := (· :: Γ)) (List.mem_map_of_mem hl), rfl⟩

end ToRes

open ToRes in
theorem res_simulates : ∃ c : ℕ, ∀ (k : ℕ) (Φ : CNF ℕ) lines, 1 ≤ k → LK.Refutation (DepthFanIn 0 k) Φ lines →
    ∃ lines', Res.Refutation k Φ lines' ∧ Res.size lines' ≤ (LK.size lines + 1) ^ c := by
  refine ⟨7, fun k Φ lines hk h => ?_⟩
  have le : ∀ Γ ∈ lines, Line.size Γ ≤ LK.size lines := fun _ => size_le_of_mem
  have pos : 1 ≤ LK.size lines := le [] h.empty
  have few := length_le_size lines
  generalize LK.size lines = N at *
  obtain ⟨new, derivation, sub, count⟩ := (Upper.derivation_within h.derivation (List.Subset.refl _)).simulate_cost
    (R := Step Φ k (2 * N + 5)) (weight := fun _ => 1) (c := 2 * N + 5) (·.flatMap terms) (by
      rintro ps Γ ⟨rule, hΓ, hps⟩
      have := le Γ hΓ
      obtain ⟨narrow, light⟩ := small_line hk (h.allowed Γ hΓ)
      exact (imitate hk (by omega) rule (fun Δ hΔ => h.allowed Δ (List.cons_subset.2 ⟨hΓ, hps⟩ hΔ))
        ⟨narrow, by omega⟩).mono (by omega))
  have small := derivation.forall_mem (P := Small k (2 * N + 5)) fun _ _ step _ => step.2
  refine ⟨new, ⟨derivation.mono fun _ _ step => step.1, sub (List.mem_map.2 ⟨[], h.empty, rfl⟩), fun F hF => (small F hF).1⟩, ?_⟩
  rw [sum_map_one] at count
  have cube : 2 * N + 5 ≤ (N + 1) ^ 3 :=
    le_trans (by omega) (Nat.mul_le_mul_right (N + 1) (Nat.pow_le_pow_left (show 2 ≤ N + 1 by omega) 2))
  calc Res.size new ≤ new.length * (2 * N + 5) := Complexity.sum_map_le_length_mul fun F hF => (small F hF).2
    _ ≤ (N + 1) ^ 3 * (N + 1) * (N + 1) ^ 3 := Nat.mul_le_mul (count.trans (Nat.mul_le_mul cube (by omega))) cube
    _ = (N + 1) ^ 7 := by ring

end DepthHierarchy
