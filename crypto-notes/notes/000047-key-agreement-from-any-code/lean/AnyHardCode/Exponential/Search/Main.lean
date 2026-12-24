import AnyHardCode.Exponential.ColumnsTime
import AnyHardCode.Exponential.Search.Matching
import AnyHardCode.Exponential.Search.Order

/-! # Unmasking within small color classes (Theorem 15.1)

If a mask is known to take each color class to a given set, and the classes have at most `m` columns, then the code can be
unmasked in time `2^O(m) poly(n)`. This is the only case of the theorem that we need. The solver is given a plan that
depends on the code and its coloring, and not on the copy. -/

noncomputable section
namespace AnyHardCode
open Complexity Finset Sieve

section
variable {F : Type} [Field F] {n m : ℕ}

open Classical in
/-- The first mask of a list that takes `x` to `x'`. -/
def firstThatWorks (x x' : Code F n) (l : List (Mask F n)) : Mask F n := (l.find? fun g => g • x = x').getD 1

theorem firstThatWorks_smul {x x' : Code F n} {l : List (Mask F n)} {g : Mask F n} (mem : g ∈ l) (works : g • x = x') :
    firstThatWorks x x' l • x = x' := by
  unfold firstThatWorks
  induction l <;> grind

/-- The code, its coloring, and the stages of the search. -/
abbrev Plan (F : Type) [Field F] (n : ℕ) : Type := Code F n × Coloring n × List (Stage F n)

/-- The plan has at most `M` stages, each with at most `M` corrections and `M` images. -/
def Plan.Short (M : ℕ) (plan : Plan F n) : Prop := plan.2.2.length ≤ M ∧ ∀ s ∈ plan.2.2, s.2.1.length ≤ M ∧ s.2.2.length ≤ M

/-- Match the colors, run the search, and return a candidate that works. -/
def search (plan : Plan F n) (c' : Coloring n) (x' : Code F n) : Mask F n :=
  let (x, c, stages) := plan
  let h₀ : Mask F n := ⟨matching c c', fun _ => 1⟩
  h₀ * firstThatWorks x (h₀⁻¹ • x') (run x (h₀⁻¹ • x') stages)

/-- One bound for the number of the stages and for their size. -/
abbrev planSize (F : Type) [Fintype F] (n m : ℕ) : ℕ := n * (n + 2) + stageSize F m

/-- **Theorem 15.1**, for classes of at most `m` columns. -/
theorem exists_plan [Fintype F] (x : Code F n) {c : Coloring n} (small : ∀ a, #{i | c i = a} ≤ m) :
    ∃ plan : Plan F n, plan.Short (planSize F n m) ∧
      ∀ (c' : Coloring n) (h : Mask F n), c' ∘ h.perm = c → search plan c' (h • x) • x = h • x := by
  obtain ⟨U₀, stages, length, size, correct⟩ := reaches_all small x
  refine ⟨(x, c, stages), by grind [Plan.Short], fun c' h colors => ?_⟩
  let h₀ : Mask F n := ⟨matching c c', fun _ => 1⟩
  obtain ⟨-, r, hr, agrees⟩ := correct (h₀⁻¹ * h) fun i => by simpa [h₀, ← matching_correct colors] using congrFun colors i
  have works : r • x = (h₀⁻¹ * h) • x := by simpa [view, minor_univ_empty] using congrArg Prod.snd agrees
  simpa only [search, mul_smul, eq_inv_smul_iff] using firstThatWorks_smul hr works

end

/-! ## Polynomial time -/

variable {α : Type} {e : α → Tree} {F : α → Type} [∀ a, Field (F a)] [∀ a, Finite (F a)] [∀ a, Coded (F a)] {n : α → ℕ}
  {x x' : ∀ a, Code (F a) (n a)} {l : ∀ a, List (Mask (F a) (n a))} (hF : PRing e F) (hn : PTime e n)
include hF hn

@[ptime] theorem ptime_minor {U V : ∀ a, Finset (Fin (n a))} (hx : PTime e x) (hU : PTime e U) (hV : PTime e V) :
    PTime e fun a => minor (x a) (U a) (V a) := by
  unfold minor
  polytime

@[ptime] theorem ptime_sift {s : ∀ a, Stage (F a) (n a)} (hx : PTime e x) (hx' : PTime e x') (hs : PTime e s) (hl : PTime e l) :
    PTime e fun a => sift (x a) (x' a) (s a) (l a) := by
  dsimp only [sift, view, Prod.smul_mk]
  polytime

@[ptime] theorem ptime_run {stages : ∀ a, List (Stage (F a) (n a))} (hx : PTime e x) (hx' : PTime e x') (hs : PTime e stages) :
    PTime e fun a => run (x a) (x' a) (stages a) := by
  -- There are no more candidates than the stages list images.
  have images : PTime e fun a => ((stages a).map (·.2.2.length)).sum + 1 := by polytime
  refine PTime.listRecursion (σ := fun a => run (x a) (x' a)) (fun a s _ => sift (x a) (x' a) s) (fun _ _ _ => rfl)
    (.length_le images.pbound (Mask.bounded hF hn)) ?_ hs (by simp only [run]; polytime) (by polytime)
  rintro a (_ | ⟨s, _⟩) suffix
  · simp [run]
  · exact (List.length_filterMap_le ..).trans <| Nat.le_succ_of_le <|
      List.le_sum_of_mem (List.mem_map.2 ⟨s, suffix.subset List.mem_cons_self, rfl⟩)

@[ptime] theorem ptime_firstThatWorks (hx : PTime e x) (hx' : PTime e x') (hl : PTime e l) :
    PTime e fun a => firstThatWorks (x a) (x' a) (l a) := by
  unfold firstThatWorks
  polytime

@[ptime] theorem ptime_search {plan : ∀ a, Plan (F a) (n a)} {c' : ∀ a, Coloring (n a)} (hplan : PTime e plan)
    (hc' : PTime e c') (hx' : PTime e x') : PTime e fun a => search (plan a) (c' a) (x' a) := by
  dsimp only [search]
  polytime

/-- A short plan takes polynomially many bits to write down. -/
theorem Plan.smallIf {M : α → ℕ} (hM : PBound e M) : SmallIf e fun a (plan : Plan (F a) (n a)) => plan.Short (M a) := by
  have any {β : α → Type} [∀ a, Coded (β a)] (h : Bounded e β) : SmallIf e fun a (_ : β a) => True := .of_bounded h
  have frames : Bounded e fun a => Frame (n a) := by polytime
  have colorings : Bounded e fun a => Coloring (n a) := by polytime
  have stages := SmallIf.list hM ((any frames).prod ((SmallIf.length_le hM (Mask.bounded hF hn)).prod (.length_le hM frames)))
  exact ((any (bounded_subspace hF (.fin hn))).prod ((any colorings).prod stages)).mono fun _ _ h => by
    simpa only [Short, true_and] using h

end AnyHardCode
