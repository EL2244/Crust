import AnyHardCode.Definitions.Advice
import Shared.Complexity.PermGroups

/-! # Few generators

The transporter wants `log |G|` generators. We choose them one by one, each outside the group of the earlier ones, which it
therefore at least doubles. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Equiv PermGroups

section
variable {V : Type} [Fintype V] [DecidableEq V] [Coded V] (R K : Subgroup (Perm V))

open Classical in
/-- An element of `R` outside `K`, if there is any. -/
private def missing : Perm V := ((sorted (generators (R : Set (Perm V)))).find? (· ∉ K)).getD 1

/-- The group of the first `j` generators. -/
private def reached (j : ℕ) : Subgroup (Perm V) := (fun K => K ⊔ .closure {missing R K})^[j] ⊥

/-- Generator number `j` of `R`. -/
def nthGenerator (j : ℕ) : Perm V := missing R (reached R j)

private theorem missing_spec : missing R K ∈ R ∧ (missing R K ∈ K → R ≤ K) := by
  unfold missing
  cases found : List.find? .. with
  | none =>
    have le : Subgroup.closure (generators (R : Set (Perm V))) ≤ K := (Subgroup.closure_le K).2 fun g mem => by simp_all
    exact ⟨R.one_mem, fun _ => by rwa [closure_generators, Subgroup.closure_eq] at le⟩
  | some g =>
    exact ⟨mem_of_mem_generators (mem_sorted.1 (List.mem_of_find?_eq_some found)),
      fun mem => absurd mem (by simpa using List.find?_some found)⟩

private theorem reached_succ (j : ℕ) : reached R (j + 1) = reached R j ⊔ .closure {nthGenerator R j} :=
  Function.iterate_succ_apply' ..

private theorem generated_eq_reached (k : ℕ) : (generated fun j : Fin k => nthGenerator R j) = reached R k := by
  induction k with
  | zero => simp [reached]
  | succ k ih =>
    rw [reached_succ, ← ih, ← Subgroup.closure_union]
    exact congrArg Subgroup.closure (Set.ext fun g => by simp [Fin.exists_fin_succ', eq_comm, or_comm])

theorem generated_nthGenerator {k : ℕ} (enough : Nat.log 2 (Nat.card R) ≤ k) :
    (generated fun j : Fin k => nthGenerator R j) = R := by
  have le (j) : reached R j ≤ R :=
    generated_eq_reached R j ▸ (Subgroup.closure_le R).2 (Set.range_subset_iff.2 fun _ => (missing_spec ..).1)
  have doubles (j) (proper : ¬R ≤ reached R j) : 2 * Nat.card (reached R j) ≤ Nat.card (reached R (j + 1)) := by
    obtain ⟨old, new⟩ := sup_le_iff.1 (reached_succ R j).ge
    by_contra! small
    have same := Nat.eq_of_dvd_of_lt_two_mul Nat.card_pos.ne' (Subgroup.card_dvd_of_le old) small
    rw [← Subgroup.eq_of_le_of_card_ge old same.le] at new
    exact proper ((missing_spec ..).2 (new (Subgroup.mem_closure_singleton_self _)))
  have large (j) (proper : ¬R ≤ reached R j) : 2 ^ j ≤ Nat.card (reached R j) := by
    induction j with
    | zero => exact Nat.card_pos
    | succ j ih =>
      replace proper : ¬R ≤ reached R j := fun h => proper (reached_succ R j ▸ le_sup_of_le_left h)
      grw [pow_succ', ih proper, doubles j proper]
  rw [generated_eq_reached]
  refine (le k).antisymm (by_contra fun proper => (Nat.lt_pow_succ_log_self one_lt_two (Nat.card R)).not_ge ?_)
  calc 2 ^ (Nat.log 2 (Nat.card R) + 1) ≤ 2 * 2 ^ k := by rw [pow_succ']; gcongr
    _ ≤ Nat.card R := by grw [large k proper, doubles k proper, Subgroup.card_le_of_le (le _)]

end

@[ptime] theorem ptime_nthGenerator {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
    [∀ a, DecidableEq (V a)] {R : ∀ a, Subgroup (Perm (V a))} {j : α → ℕ} (hR : PTime e R) (hj : PTime e j) :
    PTime e fun a => nthGenerator (R a) (j a) := by
  have points := hR.coeSubgroup.points
  polytime

attribute [irreducible] nthGenerator

end AnyHardCode.Advice
