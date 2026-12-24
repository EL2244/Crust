import MatchingSDP.Polytopes.Tours
import MatchingSDP.UpperBounds.DynamicPrograms

/-!
# A formulation of size `2^n n²` for the traveling salesman

This is the dynamic program of Held and Karp. To go from home through a set of cities to a given city, choose the city
that comes just before it.
-/

namespace MatchingSDP

open Finset Function

section
variable {V : Type} [DecidableEq V]

/-- The number of times that each edge is used in the first `k` steps of the route `p`. -/
noncomputable def steps (p : ℕ → V) (k : ℕ) : Sym2 V → ℝ := ∑ i ∈ range k, incidence {s(p i, p (i + 1))}

/-- The state `(S, u)` asks for a route that starts at `home`, leaves each city of `S` once, and ends at `u`. -/
noncomputable def heldKarp (home : V) :
    DynamicProgram (Finset V × V) {a : Finset V × V × V // a.2.1 ∉ a.1} (Sym2 V → ℝ) where
  solutions := fun (S, u) => {x | ∃ p, p 0 = home ∧ (range #S).image p = S ∧ p #S = u ∧ steps p #S = x}
  final := (∅, home)
  source := fun ⟨(S, v, u), _⟩ => (insert v S, u)
  target := fun ⟨(S, v, _), _⟩ => (S, v)
  gain := fun ⟨(_, v, u), _⟩ => incidence {s(v, u)}
  rank q := #q.1
  rank_final := rfl
  rank_lt a := card_lt_card (ssubset_insert a.2)
  zero_mem := ⟨fun _ => home, rfl, rfl, rfl, rfl⟩
  add_mem := by
    rintro ⟨⟨S, v, u⟩, new⟩ _ ⟨p, starts, visits, rfl, rfl⟩
    have same {i} (h : i ≤ #S) : update p (#S + 1) u i = p i := update_of_ne (by omega) ..
    refine ⟨update p (#S + 1) u, (same (Nat.zero_le _)).trans starts, ?_⟩
    rw [card_insert_of_notMem new, steps, sum_range_succ_comm, range_add_one, image_insert, same le_rfl, update_self,
      image_congr fun i hi => same (mem_range.1 hi).le, visits]
    exact ⟨rfl, rfl, congrArg _ (sum_congr rfl fun i hi => by rw [same (mem_range.1 hi).le, same (mem_range.1 hi)])⟩
  split := by
    rintro ⟨S, _⟩ _ ⟨p, starts, visits, rfl, rfl⟩
    rcases size : #S with _ | k
    · exact .inl ⟨by rw [card_eq_zero.1 size, starts], rfl⟩
    rw [size, range_add_one, image_insert] at visits
    obtain ⟨new, fewer⟩ : p k ∉ (range k).image p ∧ #((range k).image p) = k := by
      have := card_image_le.trans_eq (card_range k) (a := #((range k).image p))
      rw [← visits, card_insert_eq_ite] at size
      split_ifs at size with mem
      exacts [by omega, ⟨mem, by omega⟩]
    exact .inr ⟨⟨((range k).image p, p k, p (k + 1)), new⟩, Prod.ext visits rfl, steps p k,
      ⟨p, starts, by simp only [fewer, and_self]⟩, by simp only [steps, sum_range_succ_comm]⟩

end

variable {n r : ℕ} [NeZero n]

/-- A route that follows a tour of at least three cities uses each of its edges once. -/
theorem steps_eq_incidence_tour (hn : 3 ≤ n) {σ : ZMod n ≃ Fin n} {p : ℕ → Fin n} (follows : ∀ i ≤ n, p i = σ i) :
    steps p n = incidence (tour σ) := by
  have distinct {i j : ZMod n} : s(σ i, σ (i + 1)) = s(σ j, σ (j + 1)) ↔ i = j := by
    have : ((2 : ℕ) : ZMod n) ≠ 0 := mt (ZMod.natCast_eq_zero_iff ..).1 (Nat.not_dvd_of_pos_of_lt two_pos hn)
    simp only [Sym2.eq_iff, σ.injective.eq_iff]
    refine ⟨fun h => h.elim And.left fun h => absurd ?_ this, by simp +contextual⟩
    push_cast
    linear_combination h.2 - h.1
  have : steps p n = ∑ i : ZMod n, incidence {s(σ i, σ (i + 1))} :=
    sum_nbij' Nat.cast ZMod.val (by simp) (by simp [ZMod.val_lt]) (fun i hi => ZMod.val_cast_of_lt (mem_range.1 hi))
      (by simp) fun i hi => by rw [follows i (mem_range.1 hi).le, follows (i + 1) (mem_range.1 hi), Nat.cast_succ]
  ext e
  rw [this, Finset.sum_apply]
  by_cases mem : e ∈ tour σ
  · rw [incidence, Set.indicator_of_mem mem]
    obtain ⟨i, rfl⟩ := mem
    simp [incidence_apply, distinct, -Sym2.eq]
  · rw [incidence, Set.indicator_of_notMem mem]
    exact sum_eq_zero fun i _ => Set.indicator_of_notMem (by exact fun eq => mem ⟨i, Eq.symm eq⟩) _

/-- The routes that leave every city once and return home are the tours. -/
theorem solutions_heldKarp (hn : 3 ≤ n) (home : Fin n) :
    (heldKarp home).solutions (univ, home) = incidence '' {T | ∃ σ, T = tour σ} := by
  ext x
  simp only [heldKarp, card_univ, Fintype.card_fin]
  constructor
  · rintro ⟨p, starts, visits, returns, rfl⟩
    obtain ⟨σ, follows⟩ := exists_order (returns.trans starts.symm) fun v => by simpa using visits.ge (mem_univ v)
    exact ⟨_, ⟨σ, rfl⟩, (steps_eq_incidence_tour hn follows).symm⟩
  · rintro ⟨_, ⟨σ₀, rfl⟩, rfl⟩
    -- Rotate the tour so that it starts at home.
    obtain ⟨σ, starts, same⟩ : ∃ σ : ZMod n ≃ Fin n, σ 0 = home ∧ tour σ₀ = tour σ := by
      refine ⟨(Equiv.addLeft (σ₀.symm home)).trans σ₀, by simp, ?_⟩
      rw [tour, ← (Equiv.addLeft (σ₀.symm home)).surjective.range_comp]
      simp [tour, comp_def, add_assoc]
    refine ⟨fun i => σ i, by simpa, eq_univ_of_forall fun v => ?_, by simpa, ?_⟩
    · exact mem_image.2 ⟨(σ.symm v).val, mem_range.2 (ZMod.val_lt _), by simp⟩
    · rw [same, steps_eq_incidence_tour hn fun _ _ => rfl]

theorem hasLinearFormulation_travelingSalesmanPolytope (hn : 3 ≤ n) (size : 2 ^ n * (n * n) ≤ r) :
    HasLinearFormulation (travelingSalesmanPolytope n) r := by
  have := (heldKarp (0 : Fin n)).hasLinearFormulation (r := r) (univ, 0)
    ((Fintype.card_subtype_le _).trans (by simpa))
  rwa [solutions_heldKarp hn, ← polytope, ← travelingSalesmanPolytope_eq hn] at this

end MatchingSDP
