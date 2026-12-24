import ConstantNoise.Definitions.Code

/-!
# Rank bounds

Every symbol that precedes the true one reaches its level. So the three ranks of the true symbol are bounded in terms
of the numbers of wrong symbols that reach this level in its cell, in its coset and in the whole block.
-/

namespace ConstantNoise.Failure
open Finset

/-- The three nested sets of symbols around the true one. -/
inductive Region | cell | coset | block

/-- The bits that all symbols of a region share. -/
def Region.shares : Region → Fin 30 → Bool
  | cell, i => i.val < 14 ∨ 20 ≤ i.val
  | coset, i => 20 ≤ i.val
  | block, _ => false

def Region.size : Region → ℕ
  | cell => 2 ^ 6
  | coset => 2 ^ 20
  | block => 2 ^ 30

inductive RankKind | deep | coset | global

/-- A rank as a number, with 2^17 for ∞. This number has the class 32, and the finite ranks have lower classes. -/
noncomputable def RankKind.rank (levels : Symbol → ℕ) (v : Symbol) : RankKind → ℕ
  | deep => (deepRank levels v).getD (2 ^ 17)
  | coset => (cosetRank levels v).getD (2 ^ 17)
  | global => (globalRank levels v).getD (2 ^ 17)

/-- The region in which a rank is counted. -/
def RankKind.region : RankKind → Region
  | global => .block
  | _ => .coset

/-- A rank is finite if the counts stay below these limits. -/
def RankKind.limits : RankKind → List (Region × ℕ)
  | deep => [(.coset, 2 ^ 16)]
  | coset => [(.coset, 2 ^ 10), (.cell, 4)]
  | global => [(.block, 2 ^ 12), (.coset, 64), (.cell, 4)]

/-- The paper's table of rank bounds. -/
def RankKind.bound (kind : RankKind) (count : Region → ℕ) : ℕ :=
  if ∀ limit ∈ kind.limits, count limit.1 < limit.2 then count kind.region + 1 else 2 ^ 17

/-- In each region of `v`, at most `count` other symbols reach its level. -/
def FewAhead (levels : Symbol → ℕ) (v : Symbol) (count : Region → ℕ) : Prop :=
  ∀ R : Region, ∃ ahead : Finset Symbol, #ahead ≤ count R ∧
    ∀ u ≠ v, (∀ i, R.shares i → u i = v i) → levels v ≤ levels u → u ∈ ahead

variable {levels : Symbol → ℕ} {v : Symbol} {count : Region → ℕ}

theorem card_subtype_bounds {α : Type} [Finite α] {p : α → Prop} {v : α} {s : Finset α} (hv : p v)
    (h : ∀ u ≠ v, p u → u ∈ s) : 1 ≤ Nat.card {u // p u} ∧ Nat.card {u // p u} ≤ #s + 1 := by
  classical
  rw [Nat.subtype_card ((insert v s).filter p) fun u => by have := h u; simp only [mem_filter, mem_insert]; tauto]
  exact ⟨card_pos.2 ⟨v, by simp [hv]⟩, (card_filter_le _ _).trans (card_insert_le _ _)⟩

theorem FewAhead.rankIn (h : FewAhead levels v count) (R : Region) {S : Symbol → Prop} {limit : ℕ} (hv : S v)
    (inside : ∀ u, S u → ∀ i, R.shares i → u i = v i) (few : count R < limit) :
    ∃ t, rankIn levels S limit v = some t ∧ 1 ≤ t ∧ t ≤ count R + 1 := by
  obtain ⟨ahead, size, covers⟩ := h R
  obtain ⟨lower, upper⟩ := card_subtype_bounds (v := v) (s := ahead)
    (p := fun u => S u ∧ (levels v < levels u ∨ levels u = levels v ∧ num v ≤ num u)) ⟨hv, .inr ⟨rfl, le_rfl⟩⟩
    fun u ne hu => covers u ne (inside u hu.1) (hu.2.elim le_of_lt fun h => h.1.ge)
  replace upper := upper.trans (Nat.succ_le_succ size)
  exact ⟨_, ite_eq_left ⟨hv, upper.trans few⟩, lower, upper⟩

theorem FewAhead.cosetRank (h : FewAhead levels v count) (coset : count .coset < 2 ^ 10) (cell : count .cell < 4) :
    ∃ t, cosetRank levels v = some t ∧ 1 ≤ t ∧ t ≤ count .coset + 1 := by
  obtain ⟨t, kept, -⟩ := h.rankIn .cell (S := SameCell v) (fun _ _ => rfl) (fun u hu i hi => hu i (of_decide_eq_true hi)) cell
  exact h.rankIn .coset ⟨fun _ _ => rfl, by rw [Kept, kept]; simp⟩ (fun u hu i hi => hu.1 i (of_decide_eq_true hi)) coset

theorem FewAhead.rank (h : FewAhead levels v count) (kind : RankKind) (few : ∀ limit ∈ kind.limits, count limit.1 < limit.2) :
    1 ≤ kind.rank levels v ∧ kind.rank levels v ≤ count kind.region + 1 := by
  cases kind <;> simp only [RankKind.limits, List.forall_mem_cons] at few <;> rw [RankKind.rank]
  · obtain ⟨t, e, bounds⟩ :=
      h.rankIn .coset (S := SameCoset v) (fun _ _ => rfl) (fun u hu i hi => hu i (of_decide_eq_true hi)) few.1
    rw [deepRank, e]; exact bounds
  · obtain ⟨t, e, bounds⟩ := h.cosetRank few.1 few.2.1
    rw [e]; exact bounds
  · obtain ⟨s, inCoset, -, small⟩ := h.cosetRank (few.2.1.trans (by norm_num)) few.2.2.1
    obtain ⟨t, e, bounds⟩ := h.rankIn .block (S := fun u => ∃ t ≤ 64, ConstantNoise.cosetRank levels u = some t)
      ⟨s, small.trans few.2.1, inCoset⟩ (fun _ _ _ hi => by cases hi) few.1
    rw [globalRank, e]; exact bounds

theorem rankIn_le (S : Symbol → Prop) {limit : ℕ} (h : limit ≤ 2 ^ 17) : (rankIn levels S limit v).getD (2 ^ 17) ≤ 2 ^ 17 := by
  simp only [rankIn]
  split_ifs with finite
  exacts [finite.2.trans h, le_rfl]

/-- The rank bounds do bound the ranks. -/
theorem FewAhead.rank_le_bound (h : FewAhead levels v count) (kind : RankKind) : kind.rank levels v ≤ kind.bound count := by
  unfold RankKind.bound
  split_ifs with few
  · exact (h.rank kind few).2
  · cases kind <;> simp only [RankKind.rank, deepRank, ConstantNoise.cosetRank, globalRank] <;> exact rankIn_le _ (by norm_num)

/-- A symbol whose level no other one reaches has global rank 1. -/
theorem rank_eq_one (h : ∀ u ≠ v, levels u < levels v) : RankKind.global.rank levels v = 1 :=
  have none : FewAhead levels v 0 := fun _ => ⟨∅, le_rfl, fun u ne _ le => absurd le (h u ne).not_ge⟩
  have bounds := none.rank .global (by decide)
  le_antisymm bounds.2 bounds.1

/-! ## Classes -/

theorem classOf_mono : Monotone classOf := fun _ _ le =>
  List.countP_mono_left fun _ _ h => decide_eq_true ((of_decide_eq_true h).trans_le le)

theorem classOf_lt (t : ℕ) : classOf t < 33 := Nat.lt_succ_of_le (List.countP_le_length.trans_eq List.length_range)

/-- If a rank bound has a class above `c`, then one of these counts has reached its limit. -/
def RankKind.excesses (kind : RankKind) (c : ℕ) : List (Region × ℕ) := (kind.region, classEnd c) :: kind.limits

theorem RankKind.exists_excess {kind : RankKind} {c : ℕ} (h : c < classOf (kind.bound count)) :
    ∃ limit ∈ kind.excesses c, limit.2 ≤ count limit.1 := by
  by_contra! few
  rw [excesses, List.forall_mem_cons] at few
  rw [bound, ite_eq_left few.2] at h
  have ends : ∀ c < 32, classOf (classEnd c) ≤ c := by decide +kernel
  have := (classOf_mono (Nat.succ_le_of_lt few.1)).trans (ends c (by have := classOf_lt (count kind.region + 1); omega))
  exact this.not_gt h

end ConstantNoise.Failure
