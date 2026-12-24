import Shared.Complexity.Definitions.Encoding
import Shared.Complexity.PermGroups.Cosets

/-!
# Canonical generators of a coset

Go through a list of wishes "`v` is sent to `w`", and grant each one that is compatible with those granted before. If
the list contains all pairs, a single permutation is left. The permutations that are left when one wish is allowed to
jump the queue generate the coset, and they depend on nothing but the coset.
-/

noncomputable section

namespace PermGroups

open Complexity Equiv

variable {V : Type} {C D : Set (Perm V)} {l l' : List (V × V)} {p : V × V}

open Classical in
/-- Keep the elements of `C` that send `p.1` to `p.2`, if there are any. -/
def grant (C : Set (Perm V)) (p : V × V) : Set (Perm V) :=
  if (sending C p.1 p.2).Nonempty then sending C p.1 p.2 else C

theorem grant_subset : grant C p ⊆ C := by
  unfold grant
  split
  exacts [fun _ h => h.1, fun _ h => h]

theorem foldl_grant_subset : l.foldl grant C ⊆ C := by
  induction l generalizing C with
  | nil => exact fun _ h => h
  | cons p l ih => exact fun _ h => grant_subset (ih h)

theorem foldl_grant_nonempty (h : C.Nonempty) : (l.foldl grant C).Nonempty := by
  induction l generalizing C with
  | nil => exact h
  | cons p l ih => exact ih (by unfold grant; split <;> assumption)

theorem grant_eq {g : Perm V} (hg : g ∈ C) (v : V) : grant C (v, g v) = sending C v (g v) :=
  ite_eq_left (show (sending C v (g v)).Nonempty from ⟨g, hg, rfl⟩)

/-- After all wishes, at most one permutation is left. -/
theorem foldl_grant_subsingleton (all : ∀ p, p ∈ l) : (l.foldl grant C).Subsingleton := fun g hg h hh =>
  Equiv.ext fun v => by
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (all (v, h v))
    rw [List.foldl_append] at hg hh
    have hg : g ∈ grant (l₁.foldl grant C) (v, h v) := foldl_grant_subset (l := l₂) hg
    rw [grant_eq (foldl_grant_subset hh)] at hg
    exact hg.2

/-- **Sims's criterion.** A coset `D` contains `C` if it contains the end of a chain of granted wishes, and meets every
alternative at every link of the chain. -/
theorem IsCoset.subset_of_grant (hC : IsCoset C) (hD : IsCoset D) (last : l.foldl grant C ⊆ D)
    (meets : ∀ i ≤ l.length, ∀ p, ∃ d ∈ D, d ∈ grant ((l.take i).foldl grant C) p) : C ⊆ D := by
  induction l generalizing C with
  | nil => exact last
  | cons q l ih =>
    have next : grant C q ⊆ D := ih (by unfold grant; split; exacts [hC.sending _ _, hC]) last
      fun i hi => meets (i + 1) (Nat.succ_le_succ hi)
    unfold grant at next
    split at next
    case isFalse => exact next
    case isTrue ne =>
      obtain ⟨c, hc⟩ := ne
      intro g hg
      obtain ⟨d, hd, (same : d ∈ grant C (q.1, g q.1))⟩ := meets 0 (Nat.zero_le _) (q.1, g q.1)
      rw [grant_eq hg] at same
      have rest : c * d⁻¹ * g ∈ D := next ⟨hC hc.1 same.1 hg, smul_eq_of_smul_eq hc.2 same.2⟩
      simpa [mul_assoc] using hD hd (next hc) rest

variable [Coded V] [Fintype V]

/-- All wishes in their standard order, with `p` put in after the first `i`. -/
def wishes (i : ℕ) (p : V × V) : List (V × V) := (allOf (V × V)).take i ++ p :: allOf (V × V)

variable [DecidableEq V]

open Classical in
/-- The canonical generators of a coset. For any other set, these are all its elements. -/
def generators (C : Set (Perm V)) : Finset (Perm V) :=
  if IsCoset C then
    Finset.univ.filter fun g =>
      g ∈ (allOf (V × V)).foldl grant C ∨ ∃ i ≤ (allOf (V × V)).length, ∃ p, g ∈ (wishes i p).foldl grant C
  else Finset.univ.filter (· ∈ C)

theorem IsCoset.mem_generators {g : Perm V} (h : IsCoset C) : g ∈ generators C ↔
    g ∈ (allOf (V × V)).foldl grant C ∨ ∃ i ≤ (allOf (V × V)).length, ∃ p, g ∈ (wishes i p).foldl grant C := by
  simp only [generators, h, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]

theorem coe_generators_of_not_isCoset (h : ¬IsCoset C) : (generators C : Set (Perm V)) = C := by
  ext g
  simp [generators, h]

theorem mem_of_mem_generators {g : Perm V} (hg : g ∈ generators C) : g ∈ C := by
  by_cases h : IsCoset C
  · obtain hg | ⟨_, _, _, hg⟩ := h.mem_generators.1 hg <;> exact foldl_grant_subset hg
  · rwa [← Finset.mem_coe, coe_generators_of_not_isCoset h] at hg

theorem hull_generators (C : Set (Perm V)) : hull (generators C : Set (Perm V)) = hull C := by
  by_cases h : IsCoset C
  case neg => rw [coe_generators_of_not_isCoset h]
  refine hull_eq_hull (fun g hg => subset_hull (mem_of_mem_generators hg)) fun g hg => ?_
  refine h.subset_of_grant (l := allOf (V × V)) isCoset_hull
    (fun d hd => subset_hull (Finset.mem_coe.2 (h.mem_generators.2 (.inl hd)))) (fun i hi p => ?_) hg
  obtain ⟨d, hd⟩ := foldl_grant_nonempty (l := wishes i p) ⟨g, hg⟩
  refine ⟨d, subset_hull (Finset.mem_coe.2 (h.mem_generators.2 (.inr ⟨i, hi, p, hd⟩))), ?_⟩
  rw [wishes, List.foldl_append, List.foldl_cons] at hd
  exact foldl_grant_subset hd

theorem subset_hull_generators : C ⊆ hull (generators C : Set (Perm V)) := by
  rw [hull_generators]
  exact subset_hull

theorem generators_nonempty : (generators C).Nonempty ↔ C.Nonempty := by
  rw [← Finset.coe_nonempty, ← hull_nonempty, hull_generators, hull_nonempty]

theorem closure_generators (C : Set (Perm V)) :
    Subgroup.closure (generators C : Set (Perm V)) = Subgroup.closure C := by
  rw [← closure_hull, hull_generators, closure_hull]

/-- An element of `C`, or the identity if there is none. -/
def pick (C : Set (Perm V)) : Perm V := (sorted (generators C)).headD 1

theorem pick_mem (h : C.Nonempty) : pick C ∈ C := by
  obtain ⟨g, hg⟩ := generators_nonempty.2 h
  obtain ⟨c, l, eq⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem (mem_sorted.2 hg))
  exact mem_of_mem_generators (mem_sorted.1 (by rw [pick, eq]; exact List.mem_cons_self))

end PermGroups
