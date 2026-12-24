import SumOfPermutations.Real.View
import SumOfPermutations.Real.Placements

/-!
# Given the view, the hidden edges are a uniform placement (Section 10.1)

Deleting `k` disjoint edges leaves a regular graph whose degree depends only on `k`. So any `k` disjoint edges have
equally many extensions to a perfect matching, and the probability of a view is proportional to its number of legal
placements.
-/

noncomputable section
namespace SumOfPermutations
open Finset
variable {Γ : Graph}

namespace Placement
variable {k : ℕ} {C : Finset Γ.V} {T : Table Γ} {R : Finset (Γ.X × Γ.Z)} {x : Γ.X}

/-! ## Deleting disjoint edges -/

/-- `d_k`: the degree that is left when `k` disjoint edges are deleted (8.3). -/
def degree (Γ : Graph) (k : ℕ) : ℝ := Γ.t * (Γ.L - k - 1) + 1

/-- `C` has the size of `k` disjoint edges, and takes as many neighbors from each vertex as they would. -/
structure Balanced (k : ℕ) (C : Finset Γ.V) : Prop where
  card : C.card = 2 * k
  neighbors : ∀ v, ∑ z, outside (Γ.mate v z) C = Γ.t * (Γ.L - k) - (Γ.t - 1) * outside v C

theorem Balanced.add (h : Balanced k C) {u : Γ.V} {z : Γ.Z} (apart : ∀ y ∈ Γ.edge u z, y ∉ C) :
    Balanced (k + 1) (Γ.edge u z ∪ C) := by
  refine ⟨by rw [card_union_of_disjoint (disjoint_left.2 fun y => apart y), Γ.card_edge, h.card]; ring, fun v => ?_⟩
  have less (y : Γ.V) : outside y (Γ.edge u z ∪ C) = outside y C - if y ∈ Γ.edge u z then 1 else 0 := by
    simp only [outside, mem_union]
    grind
  simp only [less, sum_sub_distrib, h.neighbors, sum_boole, Γ.card_neighbors]
  split_ifs <;> push_cast <;> ring

theorem Balanced.sum_vacant (h : Balanced k C) (v : Γ.V) : ∑ z, vacant v z C = degree Γ k * outside v C := by
  simp only [vacant, ← mul_sum, h.neighbors]
  unfold outside degree
  split_ifs <;> ring

theorem Balanced.sum_outside (h : Balanced k C) : ∑ v, outside v C = 2 * (Γ.L - k) := by
  rw [Placement.sum_outside, h.card]
  push_cast
  ring

theorem Balanced.covered {f : Γ.X × Γ.Z → Γ.V} (h : Balanced k C) (legal : Legal C R f) :
    Balanced (k + R.card) (covered C R f) := by
  induction R using Finset.induction_on generalizing k C with
  | empty => simpa [Placement.covered] using h
  | insert p R new ih =>
    rw [← Function.update_eq_self p f] at legal ⊢
    rw [legal_update (mem_insert_self p R), erase_insert new] at legal
    rw [covered_update (mem_insert_self p R), erase_insert new, card_insert_of_notMem new, ← add_assoc, add_right_comm]
    exact ih (h.add legal.1) legal.2

theorem used_insert (e : Entry Γ) (T : Table Γ) : Table.used (insert e T) = Γ.edge e.vertex e.color ∪ T.used := biUnion_insert

theorem balanced_used (hT : T.Valid) : Balanced T.card T.used := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨by simp [Table.used], fun v => ?_⟩
    simp only [outside, Table.used, biUnion_empty, notMem_empty, ite_false, Γ.sum_Z, Fintype.expect_const, Γ.d_eq,
      card_empty, Nat.cast_zero]
    ring
  | insert e T new ih =>
    rw [used_insert, card_insert_of_notMem new]
    refine (ih fun a ha b hb => hT a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)).add fun y hy used => ?_
    obtain ⟨e', he', hy'⟩ := Table.mem_used.1 used
    exact new (hT e (mem_insert_self _ _) e' (mem_insert_of_mem he') (.inverse y) hy hy' ▸ he')

/-! ## The probability of a view -/

/-- The probability that a uniform matching has the entries `T` and the colors `R`. -/
def fitProb (T : Table Γ) (R : Finset (Γ.X × Γ.Z)) : ℝ := (unif _).pr (View.Fits ⟨T, R⟩)

theorem card_insert_entry (hx : x ∉ T.inputs) (v : Γ.V) (z : Γ.Z) : (insert ⟨x, v, z⟩ T).card = T.card + 1 :=
  card_insert_of_notMem fun h => hx (Table.mem_inputs.2 ⟨_, h, rfl⟩)

/-- A new entry keeps the table valid if its edge is vacant, and otherwise makes it impossible. -/
theorem fitProb_insert_eq (hT : T.Valid) (hx : x ∉ T.inputs) (v : Γ.V) (z : Γ.Z) {a : ℝ}
    (h : Table.Valid (insert ⟨x, v, z⟩ T) → fitProb (insert ⟨x, v, z⟩ T) R = a) :
    fitProb (insert ⟨x, v, z⟩ T) R = vacant v z T.used * a := by
  rw [vacant_eq]
  split_ifs with apart
  · have alone (e) (he : e ∈ T) : ∀ a, Entry.Answers ⟨x, v, z⟩ a → ¬e.Answers a
      | .forward _, new, old => hx (Table.mem_inputs.2 ⟨e, he, old.trans new.symm⟩)
      | .inverse y, new, old => apart y new (Table.mem_used.2 ⟨e, he, old⟩)
    refine (h fun e he e' he' a ha ha' => ?_).trans (one_mul _).symm
    rcases mem_insert.1 he with rfl | old <;> rcases mem_insert.1 he' with rfl | old'
    exacts [rfl, (alone _ old' a ha ha').elim, (alone _ old a ha' ha).elim, hT e old e' old' a ha ha']
  · refine (Law.pr_eq_zero _ fun π fits => apart fun y hy used => ?_).trans (zero_mul _).symm
    obtain ⟨e, he, hy'⟩ := Table.mem_used.1 used
    have old := fits.answer_eq (a := .inverse y) (mem_insert_of_mem he) hy'
    have new := fits.answer_eq (a := .inverse y) (mem_insert_self _ _) hy
    exact hx (Table.mem_inputs.2 ⟨e, he, congrArg Entry.input (old.symm.trans new)⟩)

/-- Split on the edge of a hidden input. -/
theorem fitProb_hidden (T : Table Γ) (R : Finset (Γ.X × Γ.Z)) (p : Γ.X × Γ.Z) :
    fitProb T (insert p R) = ∑ v, fitProb (insert ⟨p.1, v, p.2⟩ T) R := by
  rw [fitProb, Law.pr_eq_sum_fiber _ _ fun π : Matching Γ => π.vertex p.1]
  refine sum_congr rfl fun v _ => Law.pr_congr _ fun π => ?_
  simp only [View.Fits, forall_mem_insert, Entry.mk.injEq, true_and]
  tauto

/-- Split on the color of an input. -/
theorem fitProb_eq_sum (T : Table Γ) (R : Finset (Γ.X × Γ.Z)) (x : Γ.X) : fitProb T R = ∑ z, fitProb T (insert (x, z) R) := by
  rw [fitProb, Law.pr_eq_sum_fiber _ _ fun π : Matching Γ => π.color x]
  refine sum_congr rfl fun z _ => Law.pr_congr _ fun π => ?_
  simp only [View.Fits, forall_mem_insert]
  tauto

/-- A full table is a matching. -/
theorem fitProb_full (hT : T.Valid) (full : ∀ x, x ∈ T.inputs) : fitProb T ∅ = 1 / Nat.card (Matching Γ) := by
  choose e mem input using fun x => Table.mem_inputs.1 (full x)
  let π₀ : Matching Γ := ⟨fun x => (e x).vertex, fun x => (e x).color, fun x x' y h h' => by
    rw [← input x, hT _ (mem x) _ (mem x') (.inverse y) h h', input]⟩
  refine (Law.pr_congr _ fun π => ⟨fun fits => ?_, ?_⟩).trans (mass_unif' π₀)
  · have entry (x) : π.entry x = e x := by simpa only [input] using fits.1 _ (mem x)
    exact Matching.ext (funext fun x => congrArg Entry.vertex (entry x)) (funext fun x => congrArg Entry.color (entry x))
  · rintro rfl
    refine ⟨fun e' he' => ?_, by simp⟩
    exact Eq.trans (Entry.ext (input _).symm rfl rfl) (hT _ (mem e'.input) _ he' (.forward e'.input) (input _) rfl)

/-- All valid tables that leave out `j` inputs have equally many extensions. -/
theorem exists_fitProb_table (Γ : Graph) (j : ℕ) :
    ∃ c, ∀ T : Table Γ, T.Valid → T.card + j = Fintype.card Γ.X → fitProb T ∅ = c := by
  have inputs {T : Table Γ} (hT : T.Valid) : T.inputs.card = T.card :=
    card_image_of_injOn fun e he e' he' same => hT e he e' he' (.forward e'.input) same rfl
  induction j with
  | zero => exact ⟨_, fun T hT size => fitProb_full hT (eq_univ_iff_forall.1 (eq_univ_of_card _ ((inputs hT).trans size)))⟩
  | succ j ih =>
    obtain ⟨c, ih⟩ := ih
    obtain ⟨k, hk⟩ : ∃ k, k = Fintype.card Γ.X - (j + 1) := ⟨_, rfl⟩
    refine ⟨degree Γ k * (2 * (Γ.L - k)) * c, fun T hT size => ?_⟩
    obtain ⟨x, hx⟩ : ∃ x, x ∉ T.inputs := not_forall.1 fun all => by
      have := inputs hT
      rw [eq_univ_iff_forall.2 all, card_univ] at this
      omega
    have balanced : Balanced k T.used := (by omega : T.card = k) ▸ balanced_used hT
    have extend (v z) := fitProb_insert_eq hT hx v z fun valid => ih _ valid (by rw [card_insert_entry hx]; omega)
    rw [fitProb_eq_sum T ∅ x]
    simp only [fitProb_hidden, extend]
    rw [sum_comm]
    simp only [← sum_mul, balanced.sum_vacant, ← mul_sum, balanced.sum_outside]

/-- Among views of the same shape, the probability is proportional to the number of legal placements. -/
theorem exists_fitProb_eq (Γ : Graph) (j r : ℕ) : ∃ c, ∀ (T : Table Γ) (R : Finset (Γ.X × Γ.Z)), T.Valid →
    (∀ p ∈ R, p.1 ∉ T.inputs ∧ ∀ p' ∈ R, p'.1 = p.1 → p' = p) → R.card = r → T.card + r + j = Fintype.card Γ.X →
      fitProb T R = c * room T.used R := by
  induction r with
  | zero =>
    refine (exists_fitProb_table Γ j).imp fun c h T R hT _ none size => ?_
    rw [card_eq_zero.1 none, room_empty, mul_one, h T hT size]
  | succ r ih =>
    obtain ⟨c, ih⟩ := ih
    refine ⟨c * (2 * Γ.L), fun T R hT apart card size => ?_⟩
    obtain ⟨p, hp⟩ := card_pos.1 (by omega : 0 < R.card)
    have rest (v : Γ.V) (p') (hp' : p' ∈ R.erase p) :
        p'.1 ∉ Table.inputs (insert ⟨p.1, v, p.2⟩ T) ∧ ∀ p'' ∈ R.erase p, p''.1 = p'.1 → p'' = p' := by
      obtain ⟨ne, mem⟩ := mem_erase.1 hp'
      rw [Table.inputs, image_insert, mem_insert, not_or]
      exact ⟨⟨fun h => ne ((apart p hp).2 p' mem h), (apart p' mem).1⟩,
        fun p'' h => (apart p' mem).2 p'' (mem_of_mem_erase h)⟩
    have := card_erase_add_one hp
    have extend (v) := fitProb_insert_eq hT (apart p hp).1 v p.2 fun valid =>
      ih _ _ valid (rest v) (by omega) (by rw [card_insert_entry (apart p hp).1]; omega)
    rw [room_eq_expect hp, mul_assoc, ← Γ.sum_V, mul_sum]
    conv_lhs => rw [← insert_erase hp, fitProb_hidden]
    exact sum_congr rfl fun v _ => by rw [extend, used_insert, mul_left_comm]

end Placement

/-! ## The posterior -/

namespace View
open Placement
variable {s : View Γ} {P : Params Γ} {x : Γ.X}

/-- The mean of `Φ(C)`, where `C` consists of the vertices of the inputs that are not fresh. -/
abbrev meanCovered (s : View Γ) (Φ : Finset Γ.V → ℝ) : ℝ := mean s.table.used s.hidden Φ

theorem Valid.card_covered (hs : s.Valid) : s.table.used.card + 2 * s.hidden.card = 2 * s.size := by
  rw [hs.table.card_used, size, mul_add]

theorem Early.few (hs : s.Early P) : s.table.used.card + 2 * s.hidden.card < 2 * P.q := by
  have := hs.size_lt
  rw [hs.card_covered]
  omega

theorem Early.balanced (hs : s.Early P) {f : Γ.X × Γ.Z → Γ.V} (hf : f ∈ (uniform s.table.used s.hidden).support) :
    Balanced s.size (covered s.table.used s.hidden f) :=
  (balanced_used hs.table).covered ((Law.mem_support_cond (room_pos hs.few.le)).1 hf).2

/-- An input takes an edge in proportion to the probability that the other hidden inputs `R` leave it vacant. -/
theorem Early.exists_entryProb_eq (hs : s.Early P) (hx : x ∉ s.table.inputs) (R : Finset (Γ.X × Γ.Z)) :
    ∃ c, ∀ v z, s.hidden.erase (x, z) = R → s.entryProb ⟨x, v, z⟩ = c * mean s.table.used R (vacant v z) := by
  obtain ⟨π, fits⟩ := hs.possible
  by_cases clash : ∃ p ∈ R, p.1 = x
  · obtain ⟨p, hp, rfl⟩ := clash
    refine ⟨0, fun v z eq => (Law.pr_eq_zero_iff.2 fun π' h entry => ?_).trans (zero_mul _).symm⟩
    obtain ⟨ne, hp⟩ := mem_erase.1 (eq ▸ hp)
    exact ne (Prod.ext rfl (((hs.mem_support.1 h).2 p hp).symm.trans (congrArg Entry.color entry)))
  obtain ⟨c, h⟩ := exists_fitProb_eq Γ (Fintype.card Γ.X - (s.table.card + 1 + R.card)) R.card
  refine ⟨c * room s.table.used R / (unif _).pr s.Fits, ?_⟩
  rintro v z rfl
  have joint : ((unif _).pr fun π : Matching Γ => s.Fits π ∧ π.entry x = ⟨x, v, z⟩) =
      fitProb (insert ⟨x, v, z⟩ s.table) (s.hidden.erase (x, z)) := Law.pr_congr _ fun π => by
    simp only [Fits, forall_mem_insert, Entry.mk.injEq, true_and, mem_erase]
    grind
  have size : s.table.card + s.hidden.card < Fintype.card Γ.X :=
    hs.size_lt.trans_le (Nat.cast_le (α := ℝ).1 (show (P.q : ℝ) ≤ Γ.L by linarith [P.q_le, Γ.L_pos]))
  have := card_le_card (erase_subset (x, z) s.hidden)
  have extend := fitProb_insert_eq (R := s.hidden.erase (x, z)) hs.table hx v z fun valid => h _ _ valid (fun p hp => by
    have mem := mem_of_mem_erase hp
    rw [Table.inputs, image_insert, mem_insert, not_or]
    exact ⟨⟨fun same => clash ⟨p, hp, same⟩, hs.apart p mem⟩, fun p' hp' same =>
      Prod.ext same (by rw [← fits.2 p mem, ← fits.2 p' (mem_of_mem_erase hp'), same])⟩) rfl
    (by rw [card_insert_entry hx]; omega)
  rw [entryProb, posterior, Law.pr_cond (pr_unif_pos ⟨π, fits⟩), joint, extend, used_insert, mul_left_comm, vacant_mul_room]
  ring

end View

end SumOfPermutations
