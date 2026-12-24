import Shared.Probability.Basic
import Shared.Probability.Birthday

/-!
# Partial permutations

A permutation is identified with its set of entries `(u, π u)`. This file gives the probability that a uniform permutation
contains given entries.
-/

noncomputable section
namespace OneKey
open Equiv Finset

variable {X : Type}

/-- No two entries share an input or an output. -/
def IsPartialPerm (G : Finset (X × X)) : Prop := ∀ e ∈ G, ∀ e' ∈ G, e.1 = e'.1 ↔ e.2 = e'.2

/-- Every pair in `G` is an entry of `π`. -/
def Contains (π : Perm X) (G : Finset (X × X)) : Prop := ∀ e ∈ G, π e.1 = e.2

variable {G G' : Finset (X × X)} {π : Perm X} {u v : X}

theorem Contains.isPartialPerm (h : Contains π G) : IsPartialPerm G := fun e he e' he' => by
  rw [← h e he, ← h e' he', π.injective.eq_iff]

theorem Contains.mono (h : Contains π G) (sub : G' ⊆ G) : Contains π G' := fun e he => h e (sub he)

theorem IsPartialPerm.mono (h : IsPartialPerm G) (sub : G' ⊆ G) : IsPartialPerm G' :=
  fun e he e' he' => h e (sub he) e' (sub he')

theorem IsPartialPerm.output_eq (h : IsPartialPerm G) {v' : X} (a : (u, v) ∈ G) (b : (u, v') ∈ G) : v = v' :=
  (h _ a _ b).1 rfl

theorem IsPartialPerm.input_eq (h : IsPartialPerm G) {u' : X} (a : (u, v) ∈ G) (b : (u', v) ∈ G) : u = u' :=
  (h _ a _ b).2 rfl

theorem IsPartialPerm.injOn_fst (h : IsPartialPerm G) : Set.InjOn Prod.fst (G : Set (X × X)) :=
  fun e he e' he' eq => Prod.ext eq ((h e he e' he').1 eq)

theorem IsPartialPerm.injOn_snd (h : IsPartialPerm G) : Set.InjOn Prod.snd (G : Set (X × X)) :=
  fun e he e' he' eq => Prod.ext ((h e he e' he').2 eq) eq

variable [DecidableEq X]

/-- The inputs of the entries. -/
def inputs (G : Finset (X × X)) : Finset X := G.image Prod.fst

/-- The outputs of the entries. -/
def outputs (G : Finset (X × X)) : Finset X := G.image Prod.snd

theorem mem_inputs : u ∈ inputs G ↔ ∃ v, (u, v) ∈ G := by simp [inputs]

theorem mem_outputs : v ∈ outputs G ↔ ∃ u, (u, v) ∈ G := by simp [outputs]

theorem IsPartialPerm.card_inputs (h : IsPartialPerm G) : #(inputs G) = #G := card_image_of_injOn h.injOn_fst

theorem IsPartialPerm.card_outputs (h : IsPartialPerm G) : #(outputs G) = #G := card_image_of_injOn h.injOn_snd

theorem contains_insert : Contains π (insert (u, v) G) ↔ Contains π G ∧ π u = v := by
  simp only [Contains, forall_mem_insert, and_comm]

theorem contains_union : Contains π (G ∪ G') ↔ Contains π G ∧ Contains π G' := forall_mem_union

theorem IsPartialPerm.insert (h : IsPartialPerm G) (hu : u ∉ inputs G) (hv : v ∉ outputs G) :
    IsPartialPerm (insert (u, v) G) := by
  have new : ∀ e ∈ G, u = e.1 ↔ v = e.2 := fun e he =>
    iff_of_false (fun eq => hu (mem_image.2 ⟨e, he, eq.symm⟩)) fun eq => hv (mem_image.2 ⟨e, he, eq.symm⟩)
  simp only [IsPartialPerm, forall_mem_insert, true_and]
  exact ⟨new, fun e he => ⟨by simpa only [eq_comm] using new e he, h e he⟩⟩

theorem Contains.apply_mem_outputs (h : Contains π G) : π u ∈ outputs G ↔ u ∈ inputs G := by
  simp only [inputs, outputs, mem_image]
  exact exists_congr fun e => and_congr_right fun he => by rw [← h e he, π.injective.eq_iff]

theorem Contains.mem_of_mem_inputs (h : Contains π G) (hu : u ∈ inputs G) : (u, π u) ∈ G := by
  obtain ⟨v, hv⟩ := mem_inputs.1 hu
  rwa [h _ hv]

/-- Exchanging two unknown outputs does not disturb the known entries. -/
theorem contains_swap_mul {v' : X} (hv : v ∉ outputs G) (hv' : v' ∉ outputs G) :
    Contains (swap v v' * π) G ↔ Contains π G :=
  forall₂_congr fun e he => by
    have fixed : swap v v' e.2 = e.2 :=
      swap_apply_of_ne_of_ne (fun eq => hv (mem_image.2 ⟨e, he, eq⟩)) fun eq => hv' (mem_image.2 ⟨e, he, eq⟩)
    rw [Perm.mul_apply, ← (swap v v').injective.eq_iff (a := π e.1), fixed]

variable [Fintype X]

/-- The probability that a uniform permutation sends `u` to `v`, given that it contains `G`. -/
def chance (G : Finset (X × X)) (u v : X) : ℝ :=
  if (u, v) ∈ G then 1 else if u ∉ inputs G ∧ v ∉ outputs G then 1 / (Fintype.card X - #G) else 0

theorem IsPartialPerm.card_le (h : IsPartialPerm G) : #G ≤ Fintype.card X := h.card_inputs ▸ card_le_univ _

theorem IsPartialPerm.card_compl_outputs (h : IsPartialPerm G) : (#(outputs G)ᶜ : ℝ) = Fintype.card X - #G := by
  rw [card_compl, h.card_outputs, Nat.cast_sub h.card_le]

theorem IsPartialPerm.chance_nonneg (h : IsPartialPerm G) (u v : X) : 0 ≤ chance G u v := by
  rw [chance, ← h.card_compl_outputs]
  split_ifs <;> positivity

theorem IsPartialPerm.chance_of_mem (h : IsPartialPerm G) (mem : (u, v) ∈ G) (u' : X) :
    chance G u' v = if u' = u then 1 else 0 := by
  have : (u', v) ∈ G ↔ u' = u := ⟨fun a => h.input_eq a mem, fun eq => eq ▸ mem⟩
  simp only [chance, this, mem_outputs.2 ⟨u, mem⟩, not_true_eq_false, and_false, ite_false]

theorem IsPartialPerm.chance_of_mem' (h : IsPartialPerm G) (mem : (u, v) ∈ G) (v' : X) :
    chance G u v' = if v' = v then 1 else 0 := by
  have : (u, v') ∈ G ↔ v' = v := ⟨fun a => h.output_eq a mem, fun eq => eq ▸ mem⟩
  simp only [chance, this, mem_inputs.2 ⟨v, mem⟩, not_true_eq_false, false_and, ite_false]

theorem chance_of_notMem_outputs (hv : v ∉ outputs G) (u : X) :
    chance G u v = if u ∈ (inputs G)ᶜ then 1 / (Fintype.card X - #G : ℝ) else 0 := by
  simp only [chance, ite_eq_right fun a => hv (mem_outputs.2 ⟨u, a⟩), hv, not_false_eq_true, and_true, mem_compl]

theorem pr_contains (h : IsPartialPerm G) : (unif (Perm X)).pr (Contains · G) = 1 / (Fintype.card X).descFactorial #G :=
  pr_perm_forall_mem_eq G h.injOn_fst h.injOn_snd

/-- All unknown outputs are equally likely. -/
theorem pr_contains_and_new (h : IsPartialPerm G) (hu : u ∉ inputs G) (hv : v ∉ outputs G) :
    ((unif (Perm X)).pr fun π => Contains π G ∧ π u = v) = (unif (Perm X)).pr (Contains · G) / (Fintype.card X - #G) := by
  simp only [← contains_insert]
  rw [pr_contains (h.insert hu hv), pr_contains h, card_insert_of_notMem fun mem => hu (mem_inputs.2 ⟨v, mem⟩),
    Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h.card_le, div_div, mul_comm]

theorem pr_contains_and (h : IsPartialPerm G) (u v : X) :
    ((unif (Perm X)).pr fun π => Contains π G ∧ π u = v) = (unif (Perm X)).pr (Contains · G) * chance G u v := by
  unfold chance
  split_ifs with mem new
  · rw [mul_one]
    exact Law.pr_congr _ fun π => and_iff_left_of_imp fun c => c _ mem
  · rw [pr_contains_and_new h new.1 new.2, mul_one_div]
  · rw [mul_zero]
    refine Law.pr_eq_zero _ ?_
    rintro π ⟨c, rfl⟩
    have hu := mt c.mem_of_mem_inputs mem
    exact new ⟨hu, mt c.apply_mem_outputs.1 hu⟩

theorem pr_contains_pos (h : IsPartialPerm G) : 0 < (unif (Perm X)).pr (Contains · G) := by
  rw [pr_contains h]
  exact one_div_pos.2 (Nat.cast_pos.2 (Nat.descFactorial_pos.2 h.card_le))

theorem IsPartialPerm.sum_chance (h : IsPartialPerm G) (u : X) : ∑ v, chance G u v = 1 := by
  refine mul_left_cancel₀ (pr_contains_pos h).ne' ?_
  simp only [mul_sum, ← pr_contains_and h, mul_one]
  simpa only [and_comm] using ((unif (Perm X)).pr_eq_sum_fiber (Contains · G) fun π => π u).symm

end OneKey
