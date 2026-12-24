import Foundations.Bits.Strings

/-! # Differences along a diagonal of the grid

A shift of the grid by γ is composed of one hop for each direction. The differences along these hops commute and square to zero, like
the derivatives of a multilinear polynomial. -/

noncomputable section
namespace CircuitMinimization.Identity
open Pke Finset

/-- The grid has Q directions and 2^J cells on a side. -/
abbrev Cell (Q J : ℕ) : Type := Fin Q → V J

variable {Q J : ℕ} (γ : Cell Q J)

/-- The part of γ that lies in the directions T. -/
def hop (T : Finset (Fin Q)) : Cell Q J := fun q => if q ∈ T then γ q else 0

@[simp] theorem hop_empty : hop γ ∅ = 0 := funext fun q => ite_eq_right (by simp)

theorem hop_univ : hop γ univ = γ := funext fun q => ite_eq_left (mem_univ q)

theorem hop_insert {q : Fin Q} {T : Finset (Fin Q)} (new : q ∉ T) : hop γ (insert q T) = hop γ {q} + hop γ T := by
  funext q'
  by_cases same : q' = q
  · simp [hop, same, new]
  · simp [hop, same]

/-- The iterated difference of u in the directions R. -/
def diff (R : Finset (Fin Q)) (u : Cell Q J → F2) (c : Cell Q J) : F2 := ∑ T ∈ R.powerset, u (c + hop γ T)

variable {q : Fin Q} {R S : Finset (Fin Q)} (u : Cell Q J → F2) (c : Cell Q J)

@[simp] theorem diff_empty : diff γ ∅ u c = u c := by simp [diff]

theorem diff_insert (new : q ∉ R) : diff γ (insert q R) u c = diff γ R u c + diff γ R u (c + hop γ {q}) := by
  unfold diff
  rw [sum_powerset_insert new]
  refine congrArg _ (sum_congr rfl fun T sub => ?_)
  rw [hop_insert γ fun mem => new (mem_powerset.1 sub mem), add_assoc]

theorem diff_erase (mem : q ∈ R) : diff γ R u c = diff γ (R.erase q) u c + diff γ (R.erase q) u (c + hop γ {q}) := by
  rw [← diff_insert γ u c (notMem_erase q R), insert_erase mem]

theorem diff_sum {ι : Type} (s : Finset ι) (u : ι → Cell Q J → F2) :
    diff γ R (fun c => ∑ i ∈ s, u i c) c = ∑ i ∈ s, diff γ R (u i) c := sum_comm

/-- Taylor's formula. -/
theorem sum_diff (S : Finset (Fin Q)) : ∑ R ∈ S.powerset, diff γ R u c = u (c + hop γ S) := by
  induction S using Finset.induction_on generalizing c with
  | empty => simp
  | insert q S new ih =>
    rw [sum_powerset_insert new,
      sum_congr rfl fun R sub => diff_insert γ u c (q := q) (R := R) fun mem => new (mem_powerset.1 sub mem),
      sum_add_distrib, LinearBits.add_add_cancel_left, ih, hop_insert γ new, add_assoc]

theorem diff_diff (apart : ∀ q ∈ S, q ∉ R) : diff γ S (diff γ R u) c = diff γ (S ∪ R) u c := by
  induction S using Finset.induction_on generalizing c with
  | empty => simp
  | insert q S new ih =>
    have ih := fun c => ih c fun q' mem => apart q' (mem_insert_of_mem mem)
    rw [diff_insert γ _ c new, ih, ih, insert_union,
      diff_insert γ u c fun mem => (mem_union.1 mem).elim new (apart q (mem_insert_self q S))]

/-- A difference does not change along its own directions. -/
theorem diff_add_hop (sub : S ⊆ R) : diff γ R u (c + hop γ S) = diff γ R u c := by
  induction S using Finset.induction_on generalizing c with
  | empty => simp
  | insert q S new ih =>
    have mem : q ∈ R := sub (mem_insert_self q S)
    rw [hop_insert γ new, ← add_assoc, ih _ ((subset_insert q S).trans sub), diff_erase γ u _ mem, diff_erase γ u c mem,
      LinearBits.add_add_cancel_right, add_comm]

theorem diff_eq_zero (mem : q ∈ S) (constant : ∀ c, u (c + hop γ {q}) = u c) : diff γ S u c = 0 := by
  rw [diff_erase γ u c mem, LinearBits.add_eq_zero]
  exact sum_congr rfl fun T _ => by rw [add_right_comm, constant]

theorem diff_diff_eq_zero (memS : q ∈ S) (memR : q ∈ R) : diff γ S (diff γ R u) c = 0 :=
  diff_eq_zero γ _ c memS fun c => diff_add_hop γ u c (singleton_subset_iff.2 memR)

theorem diff_eq_zero_of_still (mem : q ∈ R) (still : γ q = 0) : diff γ R u c = 0 := by
  have : hop γ {q} = 0 := funext fun q' => by by_cases same : q' = q <;> simp [hop, same, still]
  exact diff_eq_zero γ u c mem fun c => by rw [this, add_zero]

end CircuitMinimization.Identity
