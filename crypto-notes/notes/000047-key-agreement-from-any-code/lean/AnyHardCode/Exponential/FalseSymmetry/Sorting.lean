import AnyHardCode.Exponential.FalseSymmetry.Refinement
import Shared.Complexity.Definitions.Encoding

/-! # Making the classes small

The solver marks points on both sides and refines, again and again, until its classes are small. In a class whose points
are permuted by true symmetries it may mark any point. Otherwise it has to guess where the marks go, but each guess splits
a large class, so there are few of them. This is Proposition 14.8 of the note `key-agreement-from-symmetric-actions`. -/

noncomputable section
namespace AnyHardCode
open Complexity Equiv Finset

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Coded Ω] {k b m N : ℕ}

/-- Marks on some of the points. Each mark is named after a point. -/
abbrev Marks (Ω : Type) : Type := Ω → Option Ω

/-- The ways in which a mask can place the marks on the copy. -/
def placements (χ : Marks Ω) : Finset (Marks Ω) := univ.image fun ρ : Perm Ω => χ ∘ ρ.symm

omit [Coded Ω] in
/-- To place marks it is enough to guess a key that determines their places. -/
theorem card_placements_le {κ : Type} [Fintype κ] {χ : Marks Ω} (key : Perm Ω → κ)
    (determines : (fun ρ : Perm Ω => χ ∘ ρ.symm).FactorsThrough key) : #(placements χ) ≤ Fintype.card κ := by
  classical
  obtain ⟨place, eq⟩ := (Function.factorsThrough_iff _).1 determines
  grw [placements, eq, ← image_image, card_image_le, card_le_univ]

/-- A move is a point to be marked without a guess, or marks for the code together with a guess for the copy. -/
abbrev MarkingMove (Ω : Type) : Type := Ω ⊕ Marks Ω × Marks Ω

/-- The point `v` has the mark `u`, and no other point is marked. -/
def pointMark (u v : Ω) : Marks Ω := fun p => if p = v then some u else none

/-- Keeps the maps that take the marks `χ` to the marks `χ'`, and refines. -/
def markTable (T : Finset (FewPairs Ω k)) (χ χ' : Marks Ω) : Finset (FewPairs Ω k) :=
  stabilize {R ∈ T | ∀ r ∈ R.1, χ' r.2 = χ r.1}

/-- The table after a move. -/
def playMove (T : Finset (FewPairs Ω k)) (move : MarkingMove Ω) : Finset (FewPairs Ω k) :=
  Sum.elim (fun u => markTable T (pointMark u u) (pointMark u ((sorted (imagesIn T ∅ u)).head?.getD u)))
    (fun χ => markTable T χ.1 χ.2) move

namespace LocalMaps
variable {L : LocalMaps Ω} {K : Subgroup (Perm Ω)}

/-- `σ` fixes each point whose class has at most `b` points. All the marked points are of this kind. -/
def FixesSmall (L : LocalMaps Ω) (b : ℕ) (σ : Perm Ω) : Prop := ∀ p, #(L.classOf p) ≤ b → σ p = p

/-- The true symmetries that fix the small classes are among the local ones. -/
def Keeps (L : LocalMaps Ω) (K : Subgroup (Perm Ω)) (b : ℕ) : Prop := ∀ σ ∈ K, L.FixesSmall b σ → L.Contains σ

/-- True symmetries that fix the small classes take `u` to every point of its class. -/
def IsFree (L : LocalMaps Ω) (K : Subgroup (Perm Ω)) (b : ℕ) (u : Ω) : Prop :=
  ∀ v ∈ L.classOf u, ∃ σ ∈ K, σ u = v ∧ L.FixesSmall b σ

/-- Marks on at most `b` points, which can be placed in at most `N` ways, cut the class of `u` into pieces of at most three
quarters of its size. -/
def Splits (L : LocalMaps Ω) (k b N : ℕ) (u : Ω) : Prop :=
  ∃ χ : Marks Ω, #{p | χ p ≠ none} ≤ b ∧ #(placements χ) ≤ N ∧
    ∀ L' ≤ L.mark χ, L'.Stable k → ∀ p ∈ L.classOf u, 4 * #(L'.classOf p) ≤ 3 * #(L.classOf u)

/-- Whatever the mask, one of `count` scripts of at most `length` moves brings all classes down to `m` points. On the way,
the mask may be replaced by another that gives the same copy. -/
def Sorts (L : LocalMaps Ω) (K : Subgroup (Perm Ω)) (k m count length : ℕ) : Prop :=
  ∃ (L' : LocalMaps Ω) (scripts : Finset (List (MarkingMove Ω))), L' ≤ L ∧ L'.Stable k ∧ (∀ p, #(L'.classOf p) ≤ m) ∧
    #scripts ≤ count ∧ (∀ s ∈ scripts, s.length ≤ length) ∧
    ∀ ρ, ∃ s ∈ scripts, ∃ σ ∈ K, s.foldl playMove (L.table k ρ) = L'.table k (ρ * σ)

/-- The number of pairs of points that share a class. Every move lowers it. -/
def confusion (L : LocalMaps Ω) : ℕ := ∑ p, #(L.classOf p)

omit [Coded Ω] in
theorem table_mul {σ : Perm Ω} (h : L.Contains σ) (ρ : Perm Ω) : L.table k (ρ * σ) = L.table k ρ := by
  ext R
  rw [mem_table, mem_table]
  refine ⟨fun ⟨F, τ, hτ, eq⟩ => ⟨F, σ * τ, hτ.comp (h univ) fun _ _ => mem_univ _, eq⟩, fun ⟨F, τ, hτ, eq⟩ => ?_⟩
  exact ⟨F, σ⁻¹ * τ, hτ.comp ((h univ).inv (F' := univ) fun _ _ => mem_univ _) fun _ _ => mem_univ _,
    eq.trans (graphOn_eq.2 ⟨rfl, fun p _ => congrArg ρ (σ.apply_symm_apply _).symm⟩)⟩

omit [Coded Ω] in
/-- Marking and refining, with the right guess. -/
theorem Keeps.exists_marked (keeps : L.Keeps K b) (k : ℕ) (χ : Marks Ω) (few : #{p | χ p ≠ none} ≤ b) :
    ∃ L' ≤ L.mark χ, L'.Stable k ∧ L'.Keeps K b ∧
      ∀ ρ : Perm Ω, markTable (L.table k ρ) χ (χ ∘ ρ.symm) = L'.table k ρ := by
  obtain ⟨L', le, stable, contains, eq⟩ := (L.mark χ).exists_stable k
  refine ⟨L', le, stable, fun σ hσ fixes => contains σ fun F => ⟨keeps σ hσ (fun p small => ?_) F, fun p _ => ?_⟩, fun ρ => ?_⟩
  · exact fixes p ((card_le_card (classOf_mono (le.trans (L.mark_le χ)) p)).trans small)
  · have marked (q) (hq : χ q ≠ none) : σ q = q := fixes q <|
      (card_le_card fun r hr => by simpa [mark_eq_of_mem_classOf le hr] using hq).trans few
    by_cases hp : χ p = none
    · by_contra differs
      exact differs (congrArg χ (σ.injective (marked (σ p) (hp ▸ differs))))
    · rw [marked p hp]
  · rw [← eq, markTable]
    refine congrArg _ (Finset.ext fun R => ?_)
    simp only [mem_filter, mem_table]
    constructor
    · rintro ⟨⟨F, σ, h, eq⟩, same⟩
      exact ⟨F, σ, ⟨h, fun p hp => by simpa using same (p, ρ (σ p)) (by simp [eq, hp])⟩, eq⟩
    · rintro ⟨F, σ, h, eq⟩
      refine ⟨⟨F, σ, h.1, eq⟩, fun r hr => ?_⟩
      rw [eq, mem_graphOn] at hr
      simp [← hr.2, h.2 _ hr.1]

/-- A point that is free costs one move and no guess. -/
theorem Sorts.of_free {L' : LocalMaps Ω} {u : Ω} {count length : ℕ} (sorts : L'.Sorts K k m count length) (le : L' ≤ L)
    (pos : 0 < k) (keeps : L.Keeps K b) (free : L.IsFree K b u)
    (marks : ∀ ρ : Perm Ω, markTable (L.table k ρ) (pointMark u u) (pointMark u u ∘ ρ.symm) = L'.table k ρ) :
    L.Sorts K k m count (length + 1) := by
  obtain ⟨last, scripts, le', stable, small, few, short, works⟩ := sorts
  refine ⟨last, scripts.image (.inl u :: ·), le'.trans le, stable, small, card_image_le.trans few, by simpa using short,
    fun ρ => ?_⟩
  have mem {q} := mem_imagesIn_table (L := L) (F := ∅) (ρ := ρ) (σ := 1) (p := u) (q := q) pos
  have chosen : (sorted (imagesIn (L.table k ρ) ∅ u)).head?.getD u ∈ imagesIn (L.table k ρ) ∅ u := by
    have some : ρ u ∈ sorted (imagesIn (L.table k ρ) ∅ u) := mem_sorted.2 (mem.2 ⟨1, L.one _, fun _ _ => rfl, rfl⟩)
    rw [← mem_sorted]
    generalize sorted (imagesIn (L.table k ρ) ∅ u) = l at some
    cases l <;> simp_all
  obtain ⟨τ, hτ, -, eq⟩ := mem.1 chosen
  obtain ⟨σ, hσ, moves, fixes⟩ := free _ (hτ.mem_classOf (mem_insert_self _ _))
  obtain ⟨s, hs, σ', hσ', result⟩ := works (ρ * σ)
  refine ⟨_, mem_image_of_mem _ hs, σ * σ', K.mul_mem hσ hσ', ?_⟩
  have guess : pointMark u u ∘ (ρ * σ).symm = pointMark u (ρ (σ u)) := funext fun p => if_congr (ρ * σ).symm_apply_eq rfl rfl
  rw [← mul_assoc, ← result, ← marks, table_mul (keeps σ hσ fixes), guess, moves, eq]
  rfl

/-- A guess costs one move, and multiplies the number of scripts. -/
theorem Sorts.of_guess {L' : LocalMaps Ω} {χ : Marks Ω} {count length : ℕ} (sorts : L'.Sorts K k m count length) (le : L' ≤ L)
    (number : #(placements χ) ≤ N) (marks : ∀ ρ : Perm Ω, markTable (L.table k ρ) χ (χ ∘ ρ.symm) = L'.table k ρ) :
    L.Sorts K k m (count * N) (length + 1) := by
  obtain ⟨last, scripts, le', stable, small, few, short, works⟩ := sorts
  refine ⟨last, (scripts ×ˢ placements χ).image fun s => .inr (χ, s.2) :: s.1, le'.trans le, stable, small,
    by grw [card_image_le, card_product, few, number], fun s hs => ?_, fun ρ => ?_⟩
  · obtain ⟨s, mem, rfl⟩ := mem_image.1 hs
    exact Nat.succ_le_succ (short _ (mem_product.1 mem).1)
  · obtain ⟨s, hs, σ, hσ, result⟩ := works ρ
    refine ⟨_, mem_image.2 ⟨(s, _), mem_product.2 ⟨hs, mem_image_of_mem _ (mem_univ ρ)⟩, rfl⟩, σ, hσ, ?_⟩
    rw [← result, ← marks]
    rfl

/-- **Sorting.** If every large class that can arise is free or splits, then the classes can be made small with `R`
guesses, where `R` is about `4 (ν / m)²`. -/
theorem sorts_of_free_or_splits {L₀ : LocalMaps Ω} (hk : 0 < k) (hb : 0 < b) (hm : 0 < m) (hN : 0 < N)
    (choice : ∀ L ≤ L₀, L.Stable k → ∀ u, m < #(L.classOf u) → L.IsFree K b u ∨ L.Splits k b N u) (length : ℕ) :
    ∀ R, ∀ L ≤ L₀, L.Stable k → L.Keeps K b → L.confusion < length → 4 * L.confusion < (R + 1) * (m + 1) ^ 2 →
      L.Sorts K k m (N ^ R) length := by
  induction length with
  | zero => exact fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ length ih =>
    intro R L below stable keeps short few
    by_cases! small : ∀ p, #(L.classOf p) ≤ m
    · exact ⟨L, {[]}, le_rfl, stable, small, Nat.pow_pos hN, by simp, fun ρ => ⟨[], by simp, 1, by simp⟩⟩
    obtain ⟨u, large⟩ := small
    rcases choice L below stable u large with free | ⟨χ, marked, number, cuts⟩
    · obtain ⟨L', le, stable', keeps', marks⟩ := keeps.exists_marked k (pointMark u u)
        ((card_le_card (t := {u}) fun p => by simp [pointMark]).trans hb)
      have le' := le.trans (L.mark_le _)
      have alone : #(L'.classOf u) ≤ 1 :=
        card_le_card (t := {u}) fun p hp => by simpa [pointMark] using mark_eq_of_mem_classOf le hp
      have less : L'.confusion < L.confusion :=
        sum_lt_sum (fun p _ => card_le_card (classOf_mono le' p)) ⟨u, mem_univ u, by omega⟩
      exact (ih R L' (le'.trans below) stable' keeps' (by omega) (by omega)).of_free le' hk keeps free marks
    · obtain ⟨L', le, stable', keeps', marks⟩ := keeps.exists_marked k χ marked
      have le' := le.trans (L.mark_le _)
      have less : 4 * L'.confusion + (m + 1) ^ 2 ≤ 4 * L.confusion := calc
        _ ≤ 4 * L'.confusion + #(L.classOf u) * #(L.classOf u) := by nlinarith
        _ = ∑ p, (4 * #(L'.classOf p) + if p ∈ L.classOf u then #(L.classOf u) else 0) := by
          simp [confusion, sum_add_distrib, mul_sum]
        _ ≤ ∑ p, 4 * #(L.classOf p) := sum_le_sum fun p _ => by
          have := card_le_card (classOf_mono le' p)
          split_ifs with hp
          · have := cuts L' le stable' p hp
            rw [classOf_eq hp]
            omega
          · omega
        _ = _ := (mul_sum ..).symm
      have pos : 0 < (m + 1) ^ 2 := by positivity
      rw [Nat.succ_mul R] at few
      obtain _ | R := R
      · omega
      · exact (ih R L' (le'.trans below) stable' keeps' (by omega) (by omega)).of_guess le' number marks

end LocalMaps
end AnyHardCode
