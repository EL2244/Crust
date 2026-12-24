import FunctionInversion.Admissible

/-!
# Truncating the runs

The run for a point `x` is stopped as soon as `x` has `κL` hosts. Since it had fewer just before, the truncated run
makes few triangles.
-/

noncomputable section
namespace FunctionInversion
open Finset

variable [Parameters] [Setting] {f : U → Y} {x : U}

open Classical in
/-- For each admissible function we fix one set `W` as in Definition 5.1. -/
def W (f : U → Y) : Finset U := if h : Admissible f then h.choose else ∅

theorem Admissible.with_W (h : Admissible f) : AdmissibleWith f (W f) := by rw [W, dite_eq_left h]; exact h.choose_spec

theorem admissible_of_mem_W (hx : x ∈ W f) : Admissible f := by
  by_contra h
  simp [W, h] at hx

/-- The lengths `κL, 2 κL, …, L` at which a run may be stopped. -/
def lengths : Finset ℕ := (range (P ^ 4)).image fun j => (j + 1) * κL

theorem card_lengths : #lengths = P ^ 4 := by
  rw [lengths, card_image_of_injective _ fun i j h => Nat.succ_injective (Nat.eq_of_mul_eq_mul_right (NeZero.pos κL) h),
    card_range]

theorem pos_and_le_of_mem_lengths {l : ℕ} (h : l ∈ lengths) : 0 < l ∧ l ≤ L := by
  obtain ⟨j, hj, rfl⟩ := mem_image.1 h
  exact ⟨Nat.mul_pos j.succ_pos (NeZero.pos κL), (Nat.mul_le_mul_right κL (mem_range.1 hj)).trans_eq pow_mul_κL⟩

/-- After `l` steps of the run for `x`, the point `x` has `κL` hosts. -/
def HostedAfter (f : U → Y) (x : U) (l : ℕ) : Prop := κL ≤ #(hosts f x ((tree (f x)).first l f))

/-- The length of the truncated run: the least allowed length after which `x` has `κL` hosts. -/
def ℓ (f : U → Y) (x : U) : ℕ := sInf {l | l ∈ lengths ∧ HostedAfter f x l}

/-- The truncated run of `x`. -/
def Q (f : U → Y) (x : U) : Finset U := (tree (f x)).first (ℓ f x) f

open Classical in
/-- Exactly `κL` of the hosts of `x`. This is the paper's `Y(x)`. -/
def chosenHosts (f : U → Y) (x : U) : Finset Y :=
  if h : HostedAfter f x (ℓ f x) then (exists_subset_card_eq h).choose else ∅

/-- By admissibility, the whole run is long enough. -/
private theorem exists_length (hx : x ∈ W f) : Set.Nonempty {l | l ∈ lengths ∧ HostedAfter f x l} := by
  have pos : 0 < P ^ 4 := pow_pos (NeZero.pos P) 4
  refine ⟨L, mem_image.2 ⟨P ^ 4 - 1, mem_range.2 (by omega), ?_⟩, (admissible_of_mem_W hx).with_W.hosted x hx⟩
  rw [Nat.sub_add_cancel pos, pow_mul_κL]

theorem ℓ_mem_lengths (hx : x ∈ W f) : ℓ f x ∈ lengths := (Nat.sInf_mem (exists_length hx)).1
theorem hostedAfter_ℓ (hx : x ∈ W f) : HostedAfter f x (ℓ f x) := (Nat.sInf_mem (exists_length hx)).2

/-- There were too few hosts `κL` steps before the stop. -/
theorem not_hosted_before (hx : x ∈ W f) : ∃ l, ℓ f x = l + κL ∧ ¬HostedAfter f x l := by
  obtain ⟨j, hj, length⟩ := mem_image.1 (ℓ_mem_lengths hx)
  rw [Nat.succ_mul] at length
  refine ⟨j * κL, length.symm, fun hosted => ?_⟩
  cases j with
  | zero => simp [HostedAfter, hosts, NeZero.ne κL] at hosted
  | succ j =>
    exact Nat.notMem_of_lt_sInf ((Nat.lt_add_of_pos_right (NeZero.pos κL)).trans_eq length)
      ⟨mem_image.2 ⟨j, mem_range.2 (Nat.lt_of_succ_lt (mem_range.1 hj)), rfl⟩, hosted⟩

theorem chosenHosts_subset (f : U → Y) (x : U) : chosenHosts f x ⊆ hosts f x (Q f x) := by
  unfold chosenHosts
  split_ifs with h
  exacts [(exists_subset_card_eq h).choose_spec.1, empty_subset _]

theorem card_chosenHosts (hx : x ∈ W f) : #(chosenHosts f x) = κL := by
  rw [chosenHosts, dite_eq_left (hostedAfter_ℓ hx)]
  exact (exists_subset_card_eq (hostedAfter_ℓ hx)).choose_spec.2

theorem Q_subset_run (f : U → Y) (x : U) : Q f x ⊆ run (f x) f := first_subset_run _ _ f
theorem card_Q (f : U → Y) (x : U) : #(Q f x) ≤ L := (card_le_card (Q_subset_run f x)).trans (card_run _ f)

/-! ## Triangles -/

/-- The number of runs through both `x` and `z`. If the run for `x` reads `z`, then each of them makes a *triangle*. -/
def codegree (f : U → Y) (x z : U) : ℕ := #{y | x ∈ run y f ∧ z ∈ run y f}

/-- The points of `W` have distinct values, so their truncated runs are parts of distinct runs. -/
theorem card_truncated_le_codegree (h : Admissible f) (u v : U) :
    #{w ∈ W f | u ∈ Q f w ∧ v ∈ Q f w} ≤ codegree f u v := by
  refine card_le_card_of_injOn f (fun w hw => ?_) (h.with_W.injective.mono (coe_subset.2 (filter_subset _ _)))
  obtain ⟨-, hu, hv⟩ := mem_filter.1 hw
  exact mem_filter.2 ⟨mem_univ _, Q_subset_run f w hu, Q_subset_run f w hv⟩

/-- A run through `x` makes one triangle for each point that it shares with `A`. -/
theorem sum_codegree (f : U → Y) (x : U) (A : Finset U) :
    ∑ z ∈ A, codegree f x z = ∑ y with x ∈ run y f, #(run y f ∩ A) := by
  simpa only [codegree, bipartiteAbove, bipartiteBelow, filter_filter, filter_mem_eq_inter, inter_comm A] using
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := {y | x ∈ run y f}) (· ∈ run · f)

private theorem card_inter_first_add (T : Tree U Y) (A : Finset U) (l d : ℕ) (f : U → Y) :
    #(A ∩ T.first (l + d) f) ≤ #(A ∩ T.first l f) + d := by
  have sub : A ∩ T.first (l + d) f ⊆ A ∩ T.first l f ∪ T.first (l + d) f \ T.first l f := fun z => by
    simp only [mem_inter, mem_union, mem_sdiff]
    tauto
  grw [card_le_card sub, card_union_le, T.card_first_sdiff]

/-- **Lemma 6.2.** A truncated run makes few triangles. -/
theorem few_triangles (hx : x ∈ W f) : ∑ z ∈ Q f x, (codegree f x z : ℝ) ≤ 3 * κL * (L / η) := by
  obtain ⟨l, length, few⟩ := not_hosted_before hx
  let early := hosts f x ((tree (f x)).first l f)
  -- An early host shares at most `L` points with the truncated run, and any other run through `x` at most `2 κL`.
  have shared (y : Y) (through : x ∈ run y f) : #(run y f ∩ Q f x) ≤ (if y ∈ early then L else 0) + 2 * κL := by
    split_ifs with host
    · exact ((card_le_card inter_subset_left).trans (card_run y f)).trans (Nat.le_add_right _ _)
    · have before : ¬κL ≤ #(run y f ∩ (tree (f x)).first l f) := fun h => host (mem_filter.2 ⟨mem_univ _, through, h⟩)
      have after := card_inter_first_add (tree (f x)) (run y f) l κL f
      rw [Q, length]
      omega
  have count : ∑ z ∈ Q f x, codegree f x z ≤ κL * L + degree f x * (2 * κL) := by
    rw [sum_codegree]
    refine (sum_le_sum fun y hy => shared y (mem_filter.1 hy).2).trans ?_
    rw [sum_add_distrib, sum_ite_mem, sum_const, sum_const]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right L ((card_le_card inter_subset_right).trans (not_le.1 few).le)) _
  calc ∑ z ∈ Q f x, (codegree f x z : ℝ) ≤ κL * L + degree f x * (2 * κL) := by exact_mod_cast count
    _ ≤ κL * (L / η) + L / η * (2 * κL) := by
      gcongr
      exacts [le_div_self L_pos.le η_pos η_le_one, (admissible_of_mem_W hx).with_W.ordinary x hx]
    _ = 3 * κL * (L / η) := by ring

end FunctionInversion
