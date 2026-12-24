import SumOfPermutations.Table

/-!
# What the distinguisher knows (Section 10.1)

A transcript matters only through the table and the colors of the *hidden* inputs, which are those that have had a
construction query and no primitive query. All probabilities in this file are those of the real world, given that
knowledge.
-/

noncomputable section
namespace SumOfPermutations
open Finset
open scoped BigOperators

@[ext] structure View (Γ : Graph) where
  table : Table Γ
  /-- The set `R`, with its colors. -/
  hidden : Finset (Γ.X × Γ.Z)

namespace View
variable {Γ : Graph} (s : View Γ)

def empty : View Γ := ⟨∅, ∅⟩

/-- The number `k` of inputs of which something is known. -/
def size : ℕ := s.table.card + s.hidden.card

/-- The inputs of which nothing is known. -/
def fresh : Finset Γ.X := univ.filter fun x => x ∉ s.table.inputs ∧ ∀ z, (x, z) ∉ s.hidden

/-- How often the color `z` has been seen. -/
def count (z : Γ.Z) : ℕ := (s.table.filter (·.color = z)).card + (s.hidden.filter (·.2 = z)).card

def CollisionFree (μ : ℕ) : Prop := ∀ z, s.count z < μ

def Fits (π : Matching Γ) : Prop := (∀ e ∈ s.table, π.entry e.input = e) ∧ ∀ p ∈ s.hidden, π.color p.1 = p.2

/-- The view can occur in the real world. -/
structure Valid : Prop where
  possible : ∃ π, s.Fits π
  apart : ∀ p ∈ s.hidden, p.1 ∉ s.table.inputs

/-- The view can occur before one of the first `q` queries. -/
structure Early (P : Params Γ) : Prop extends s.Valid where
  size_lt : s.size < P.q

/-- The view after `π` has answered one more query. -/
def after (π : Matching Γ) : Query Γ → View Γ
  | .inl x => ⟨s.table, if x ∈ s.fresh then insert (x, π.color x) s.hidden else s.hidden⟩
  | .inr a => ⟨insert (π.answer a) s.table, s.hidden.erase ((π.answer a).input, (π.answer a).color)⟩

/-- The law of the matching, given the view. -/
def posterior : Law (Matching Γ) := (unif _).cond s.Fits

/-- `w_x(z)`: the probability that `x` has the color `z`. -/
def colorProb (x : Γ.X) (z : Γ.Z) : ℝ := s.posterior.pr (·.color x = z)

/-- The probability that the matching has the entry `e`. -/
def entryProb (e : Entry Γ) : ℝ := s.posterior.pr (·.entry e.input = e)

/-- The distribution of the color of a fresh input. -/
def w (z : Γ.Z) : ℝ := 𝔼 x ∈ s.fresh, s.colorProb x z

/-- The real-world weight of a vertex: the rescaled probability that it is free, which means that it belongs to a fresh
input. -/
def β (v : Γ.V) : ℝ :=
  (Γ.L - s.table.card) / (Γ.L - s.size) * s.posterior.pr fun π => (π.answer (.inverse v)).input ∈ s.fresh

/-- The real-world weight of a color. -/
def g (z : Γ.Z) : ℝ := 1 / Γ.conv s.β s.β z

variable {s} {π π' : Matching Γ} {P : Params Γ}

theorem valid_empty : (empty : View Γ).Valid := ⟨⟨Classical.arbitrary _, by simp [Fits, empty]⟩, by simp [empty]⟩

theorem posterior_empty : (empty : View Γ).posterior = unif _ := Law.cond_eq_self fun _ _ => by simp [Fits, empty]

theorem mem_fresh {x : Γ.X} : x ∈ s.fresh ↔ x ∉ s.table.inputs ∧ ∀ z, (x, z) ∉ s.hidden := by simp [fresh]

theorem Fits.answer_eq (h : s.Fits π) {a : Ask Γ} {e : Entry Γ} (he : e ∈ s.table) (old : e.Answers a) : π.answer a = e :=
  Matching.answer_eq_iff.2 ⟨old, h.1 e he⟩

theorem Fits.mem_support (h : s.Fits π) : π' ∈ s.posterior.support ↔ s.Fits π' := by
  rw [posterior, Law.mem_support_cond (pr_unif_pos ⟨π, h⟩)]
  simp

theorem Valid.table (hs : s.Valid) : s.table.Valid := by
  obtain ⟨π, h⟩ := hs.possible
  exact fun e he e' he' a old old' => (h.answer_eq he old).symm.trans (h.answer_eq he' old')

theorem Valid.mem_support (hs : s.Valid) : π ∈ s.posterior.support ↔ s.Fits π := hs.possible.choose_spec.mem_support

/-- Every input is in the table, hidden or fresh. -/
theorem Valid.sum_inputs (hs : s.Valid) (f : Γ.X → ℝ) :
    ∑ x, f x = ∑ e ∈ s.table, f e.input + ∑ p ∈ s.hidden, f p.1 + ∑ x ∈ s.fresh, f x := by
  obtain ⟨π, h⟩ := hs.possible
  have table : ∑ x ∈ s.table.inputs, f x = ∑ e ∈ s.table, f e.input :=
    sum_image fun e he e' he' same => hs.table e he e' he' (.forward e'.input) same rfl
  have hidden : ∑ x ∈ s.hidden.image Prod.fst, f x = ∑ p ∈ s.hidden, f p.1 :=
    sum_image fun p hp p' hp' same => Prod.ext same (by rw [← h.2 p hp, ← h.2 p' hp', same])
  have known : s.freshᶜ = s.table.inputs ∪ s.hidden.image Prod.fst := by
    ext x
    by_cases hx : x ∈ s.table.inputs <;> simp [mem_fresh, hx]
  have apart : Disjoint s.table.inputs (s.hidden.image Prod.fst) := disjoint_right.2 fun x hx => by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    exact hs.apart p hp
  rw [← table, ← hidden, ← sum_union apart, ← known, sum_compl_add_sum]

theorem Valid.card_fresh (hs : s.Valid) : (s.fresh.card : ℝ) = Γ.L - s.size := by
  have := hs.sum_inputs fun _ => 1
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at this
  rw [Graph.L, this, size]
  push_cast
  ring

theorem Fits.color_eq (h : s.Fits π) (h' : s.Fits π') {x : Γ.X} (hx : x ∉ s.fresh) : π.color x = π'.color x := by
  by_contra differ
  refine hx (mem_fresh.2 ⟨fun known => ?_, fun z hz => differ ((h.2 _ hz).trans (h'.2 _ hz).symm)⟩)
  obtain ⟨e, he, rfl⟩ := Table.mem_inputs.1 known
  exact differ (congrArg Entry.color ((h.1 e he).trans (h'.1 e he).symm))

theorem Fits.colorProb_eq (h : s.Fits π) {x : Γ.X} (hx : x ∉ s.fresh) (z : Γ.Z) :
    s.colorProb x z = if π.color x = z then 1 else 0 := by
  rw [colorProb, Law.pr_eq, ← s.posterior.ex_const (if π.color x = z then 1 else 0)]
  exact Law.ex_congr_support _ fun π' h' => by rw [h.color_eq (h.mem_support.1 h') hx]

theorem Valid.count_eq (hs : s.Valid) (h : s.Fits π) (z : Γ.Z) :
    (s.count z : ℝ) = ∑ x, (if π.color x = z then 1 else 0) - ∑ x ∈ s.fresh, if π.color x = z then 1 else 0 := by
  rw [hs.sum_inputs, add_sub_cancel_right, count, card_filter, card_filter]
  push_cast
  congr 1
  · exact sum_congr rfl fun e he => by rw [show π.color e.input = e.color from congrArg Entry.color (h.1 e he)]
  · exact sum_congr rfl fun p hp => by rw [h.2 p hp]

/-- The expected histogram (11.1). -/
theorem Valid.sum_colorProb (hs : s.Valid) (z : Γ.Z) : ∑ x, s.colorProb x z = s.count z + s.fresh.card * s.w z := by
  obtain ⟨π, h⟩ := hs.possible
  have known : ∑ x ∈ s.fresh, (s.colorProb x z - if π.color x = z then 1 else 0) =
      ∑ x, (s.colorProb x z - if π.color x = z then 1 else 0) :=
    sum_subset (subset_univ _) fun x _ hx => by rw [h.colorProb_eq hx, sub_self]
  have fresh : s.fresh.card * s.w z = ∑ x ∈ s.fresh, s.colorProb x z := card_mul_expect _ _
  rw [sum_sub_distrib, sum_sub_distrib] at known
  linarith [hs.count_eq h z]

theorem Early.θ_le (hs : s.Early P) : s.table.θ ≤ P.σ :=
  div_le_div_of_nonneg_right (Nat.cast_le.2 ((Nat.le_add_right _ _).trans hs.size_lt.le)) Γ.L_pos.le

theorem Early.pr_used_neighbor_le (hs : s.Early P) (v : Γ.V) : (unif Γ.Z).pr (Γ.mate v · ∈ s.table.used) ≤ P.σ :=
  Table.pr_used_neighbor_le ((Nat.le_add_right _ _).trans_lt hs.size_lt) (by linarith [P.q_le, Γ.L_pos]) v

/-! ## One more query -/

theorem Fits.after_iff (h : s.Fits π) (c : Query Γ) : (s.after π c).Fits π' ↔ s.Fits π' ∧ π'.reply c = π.reply c := by
  rcases c with x | a
  · have reply : π'.reply (.inl x) = π.reply (.inl x) ↔ π'.color x = π.color x :=
      Sum.inl_injective.eq_iff.trans (Function.LeftInverse.injective Γ.color_value).eq_iff
    rw [reply, after]
    split_ifs with hx
    · simp only [Fits, forall_mem_insert]
      tauto
    · exact ⟨fun h' : s.Fits π' => ⟨h', h'.color_eq h hx⟩, And.left⟩
  · have reply : π'.reply (.inr a) = π.reply (.inr a) ↔ π'.entry (π.answer a).input = π.answer a :=
      Sum.inr_injective.eq_iff.trans (Matching.answer_eq_iff.trans (and_iff_right (Matching.answer_eq_iff.1 rfl).1))
    rw [reply, after]
    generalize π.answer a = e
    simp only [Fits, forall_mem_insert]
    refine ⟨fun ⟨⟨new, table⟩, hidden⟩ => ⟨⟨table, fun p hp => ?_⟩, new⟩,
      fun ⟨⟨table, hidden⟩, new⟩ => ⟨⟨new, table⟩, fun p hp => hidden p (mem_of_mem_erase hp)⟩⟩
    by_cases same : p = (e.input, e.color)
    · exact same ▸ congrArg Entry.color new
    · exact hidden p (mem_erase.2 ⟨same, hp⟩)

theorem Fits.after (h : s.Fits π) (c : Query Γ) : (s.after π c).Fits π := (h.after_iff c).2 ⟨h, rfl⟩

theorem Valid.after (hs : s.Valid) (h : s.Fits π) (c : Query Γ) : (s.after π c).Valid := by
  refine ⟨⟨π, h.after c⟩, fun p hp => ?_⟩
  rcases c with x | a
  · simp only [View.after] at hp ⊢
    split_ifs at hp with hx
    · rcases mem_insert.1 hp with rfl | hp
      exacts [(mem_fresh.1 hx).1, hs.apart p hp]
    · exact hs.apart p hp
  · obtain ⟨other, hp⟩ := mem_erase.1 hp
    intro known
    obtain ⟨e, he, same⟩ := Table.mem_inputs.1 known
    rcases mem_insert.1 he with rfl | he
    · exact other (Prod.ext same.symm ((h.2 p hp).symm.trans (congrArg π.color same.symm)))
    · exact hs.apart p hp (Table.mem_inputs.2 ⟨e, he, same⟩)

/-- A query that the table answers changes nothing. -/
theorem Valid.after_old (hs : s.Valid) (h : s.Fits π) {a : Ask Γ} {e : Entry Γ} (he : e ∈ s.table) (old : e.Answers a) :
    π.answer a = e ∧ s.after π (.inr a) = s := by
  refine ⟨h.answer_eq he old, ?_⟩
  rw [View.after, h.answer_eq he old, insert_eq_of_mem he,
    erase_eq_of_notMem fun hp => hs.apart _ hp (Table.mem_inputs.2 ⟨e, he, rfl⟩)]

/-- The input that a query is about. -/
def _root_.SumOfPermutations.Matching.subject (π : Matching Γ) : Query Γ → Γ.X
  | .inl x => x
  | .inr a => (π.answer a).input

theorem fresh_after (s : View Γ) (π : Matching Γ) (c : Query Γ) : (s.after π c).fresh = s.fresh.erase (π.subject c) := by
  ext y
  rcases c with x | a
  · by_cases hx : x ∈ s.fresh
    · simp only [after, Matching.subject, ite_eq_left hx]
      simp only [mem_fresh, mem_erase, mem_insert, Prod.mk.injEq]
      exact ⟨fun h => ⟨fun same => h.2 (π.color x) (.inl ⟨same, rfl⟩), h.1, fun z hz => h.2 z (.inr hz)⟩, by grind⟩
    · simp only [after, Matching.subject, ite_eq_right hx, erase_eq_of_notMem hx]
  · simp only [after, Matching.subject, mem_fresh, mem_erase, Table.inputs, image_insert, mem_insert]
    grind

theorem Valid.count_after (hs : s.Valid) (h : s.Fits π) (c : Query Γ) (z : Γ.Z) :
    (s.after π c).count z = s.count z + if π.subject c ∈ s.fresh ∧ π.color (π.subject c) = z then 1 else 0 := by
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_add, (hs.after h c).count_eq (h.after c), hs.count_eq h, fresh_after]
  by_cases hx : π.subject c ∈ s.fresh
  · rw [← add_sum_erase _ _ hx]
    simp only [hx, true_and]
    push_cast
    ring
  · simp only [erase_eq_of_notMem hx, hx, false_and, ite_false, Nat.cast_zero, add_zero]

theorem size_after_le (s : View Γ) (π : Matching Γ) (c : Query Γ) : (s.after π c).size ≤ s.size + 1 := by
  rcases c with x | a <;> simp only [after, size]
  · have := card_insert_le (x, π.color x) s.hidden
    split_ifs <;> omega
  · have := card_insert_le (π.answer a) s.table
    have := card_le_card (erase_subset ((π.answer a).input, (π.answer a).color) s.hidden)
    omega

/-- Given the answer, the matching has the posterior of the new view. -/
theorem Valid.ex_after (hs : s.Valid) (c : Query Γ) (f : Answer Γ → Matching Γ → ℝ) :
    (s.posterior.ex fun π => (s.after π c).posterior.ex (f (π.reply c))) = s.posterior.ex fun π => f (π.reply c) π := by
  rw [← s.posterior.ex_ex_cond (·.reply c) f, Law.ex_map]
  refine Law.ex_congr_support _ fun π hπ => ?_
  have h := hs.mem_support.1 hπ
  rw [posterior, posterior, Law.cond_cond, funext fun π' => propext (h.after_iff (π' := π') c)]
  exact pr_unif_pos ⟨π, h, rfl⟩

end View

end SumOfPermutations
