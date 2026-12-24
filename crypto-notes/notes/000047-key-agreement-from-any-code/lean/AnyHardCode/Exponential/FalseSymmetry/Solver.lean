import AnyHardCode.Exponential.FalseSymmetry.Domains
import AnyHardCode.Exponential.Search.Main

/-! # The solver

Given the table of local symmetries for a masked copy, the solver refines it and then tries each of its scripts. A script
ends with small classes, within which the two codes are matched piece by piece. The solver returns the first mask that
works. -/

noncomputable section
namespace AnyHardCode
open Complexity Equiv Finset MulAction

section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}

/-- The color of a column of the copy is the set of columns of the code that may go there. -/
def tableColors (T : Finset (FewPairs (Point F n) k)) : Coloring n := fun j => {i | ∃ q ∈ imagesIn T ∅ (i, 1), q.1 = j}

theorem mem_tableColors {L : LocalMaps (Point F n)} (pos : 0 < k) {ρ : Perm (Point F n)} {i j : Fin n} :
    i ∈ tableColors (L.table k ρ) j ↔ ∃ q ∈ L.classOf (i, 1), (ρ q).1 = j := by
  have mem {q} : q ∈ imagesIn (L.table k ρ) ∅ (i, 1) ↔ _ := LocalMaps.mem_imagesIn_table (F := ∅) (σ := 1) pos
  rw [tableColors, mem_filter]
  constructor
  · rintro ⟨-, q, hq, rfl⟩
    obtain ⟨τ, holds, -, rfl⟩ := mem.1 hq
    exact ⟨_, holds.mem_classOf (mem_insert_self _ _), rfl⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨τ, holds, rfl⟩ := LocalMaps.mem_classOf.1 hq
    exact ⟨mem_univ _, _, mem.2 ⟨τ, holds, by simp, rfl⟩, rfl⟩

/-- If the classes of points are small, then so are those of the columns. -/
theorem card_tableColors_le {L : LocalMaps (Point F n)} {m : ℕ} (pos : 0 < k) (small : ∀ p, #(L.classOf p) ≤ m)
    (a : Finset (Fin n)) : #{i | tableColors (L.table k 1) i = a} ≤ m := by
  obtain empty | ⟨i, hi⟩ := eq_empty_or_nonempty {i | tableColors (L.table k 1) i = a}
  · simp [empty]
  grw [← small (i, 1), ← card_image_le (f := Prod.fst)]
  refine card_le_card fun j hj => mem_image.2 ((mem_tableColors pos (ρ := 1)).1 ?_)
  rw [(mem_filter.1 hj).2, ← (mem_filter.1 hi).2]
  exact (mem_tableColors pos).2 ⟨_, L.self_mem_classOf _, rfl⟩

variable [Coded F]

/-- The output of the solver on the copy `x'` with the table `T`. -/
def trySorting (x : Code F n) (plan : Plan F n) (scripts : List (List (MarkingMove (Point F n)))) (x' : Code F n)
    (T : Finset (FewPairs (Point F n) k)) : Mask F n :=
  firstThatWorks x x' (scripts.map fun s => search plan (tableColors (s.foldl playMove (stabilize T))) x')

/-- If the local symmetries can be sorted, the solver unmasks every copy. -/
theorem exists_advice {m count length : ℕ} {x : Code F n} {L₀ L : LocalMaps (Point F n)} (pos : 0 < k)
    (refined : ∀ ρ, stabilize (L₀.table k ρ) = L.table k ρ) (sorts : L.Sorts (pointSymmetries x) k m count length) :
    ∃ plan scripts, Plan.Short (planSize F n m) plan ∧ scripts.length ≤ count ∧ (∀ s ∈ scripts, s.length ≤ length) ∧
      ∀ h : Mask F n, trySorting x plan scripts (h • x) (L₀.table k (toPerm h)) • x = h • x := by
  obtain ⟨last, scripts, -, -, small, few, short, works⟩ := sorts
  obtain ⟨plan, size, finds⟩ := exists_plan x (card_tableColors_le pos small)
  refine ⟨plan, scripts.toList, size, by simpa using few, by simpa using short, fun h => ?_⟩
  obtain ⟨s, hs, _, ⟨g, (fixes : g • x = x), rfl⟩, result⟩ := works (toPerm h)
  have found := finds (tableColors (s.foldl playMove (stabilize (L₀.table k (toPerm h))))) (h * g) <| by
    ext j i
    rw [Function.comp_apply, refined, result, mem_tableColors pos, mem_tableColors pos]
    exact exists_congr fun q => and_congr_right' (h * g).perm.injective.eq_iff
  rw [mul_smul, fixes] at found
  exact firstThatWorks_smul (List.mem_map.2 ⟨s, mem_toList.2 hs, rfl⟩) found

end

/-! ## Polynomial time

The time is polynomial in the number of partial maps. -/

variable {α : Type} {e : α → Tree} {k : α → ℕ}

section
variable {Ω : α → Type} [∀ a, Fintype (Ω a)] [∀ a, DecidableEq (Ω a)] [∀ a, Coded (Ω a)]
  {T : ∀ a, Finset (FewPairs (Ω a) (k a))}

@[ptime] theorem ptime_imagesIn {R : ∀ a, Finset (Ω a × Ω a)} {p : ∀ a, Ω a} (hΩ : Listed e Ω) (hT : PTime e T)
    (hR : PTime e R) (hp : PTime e p) : PTime e fun a => imagesIn (T a) (R a) (p a) := by
  unfold imagesIn
  ptime [PDec.bex]

@[ptime] theorem ptime_prune (hΩ : Listed e Ω) (hk : PTime e k) (hT : PTime e T) : PTime e fun a => prune (T a) := by
  unfold prune
  ptime

variable (hΩ : Listed e Ω) (hk : PTime e k) (maps : Listed e fun a => FewPairs (Ω a) (k a))
include hΩ hk maps

@[ptime] theorem ptime_stabilize (hT : PTime e T) : PTime e fun a => stabilize (T a) := by
  unfold stabilize
  ptime

@[ptime] theorem ptime_markTable {χ χ' : ∀ a, Marks (Ω a)} (hT : PTime e T) (hχ : PTime e χ) (hχ' : PTime e χ') :
    PTime e fun a => markTable (T a) (χ a) (χ' a) := by
  unfold markTable
  ptime

@[ptime] theorem ptime_playMove {move : ∀ a, MarkingMove (Ω a)} (hT : PTime e T) (hmove : PTime e move) :
    PTime e fun a => playMove (T a) (move a) := by
  unfold playMove pointMark
  ptime

end

variable {F : α → Type} [∀ a, Field (F a)] [∀ a, Fintype (F a)] [∀ a, DecidableEq (F a)] [∀ a, Coded (F a)] {n : α → ℕ}

@[ptime] theorem ptime_trySorting {x x' : ∀ a, Code (F a) (n a)} {plan : ∀ a, Plan (F a) (n a)}
    {scripts : ∀ a, List (List (MarkingMove (Point (F a) (n a))))} {T : ∀ a, Finset (FewPairs (Point (F a) (n a)) (k a))}
    (hF : PRing e F) (hn : PTime e n) (hk : PTime e k) (maps : Listed e fun a => FewPairs (Point (F a) (n a)) (k a))
    (hx : PTime e x) (hplan : PTime e plan) (hscripts : PTime e scripts) (hx' : PTime e x') (hT : PTime e T) :
    PTime e fun a => trySorting (x a) (plan a) (scripts a) (x' a) (T a) := by
  have points : Listed e fun a => Point (F a) (n a) := by ptime
  unfold trySorting tableColors
  ptime

end AnyHardCode
