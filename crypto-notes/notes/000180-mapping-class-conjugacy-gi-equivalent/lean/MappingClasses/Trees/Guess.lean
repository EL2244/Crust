import MappingClasses.Trees.Outward
import MappingClasses.Trees.Search

/-!
# Guessing an isomorphism of the cores

An isomorphism of the cores is determined by what it does to the ends at their branch points, or, if there are none, by
the image of one end. A *guess* is a list of such ends with their images. For each guess we give the guessed pairs
colours of their own, and refine. The classes match if and only if some guess survives.

The paper compares the trees first and tries the isomorphisms of the cores afterwards. By guessing first, we need no
algorithm that follows the paths of the core.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv Finset

namespace Diagram

variable (Δ : Diagram)

open Classical in
/-- The colouring from which refinement starts. Two ends get the same colour if they have the same period and, step by
step, their orbits show the same labels and meet the same guessed pairs. -/
def guessed (guess : List (Fin Δ.size × Fin Δ.size)) : Finset (Fin Δ.size × Fin Δ.size) :=
  univ.filter fun p => ∀ q, Relation.ReflTransGen (fun p q => q = (Δ.act p.1, Δ.act p.2)) p q →
    Δ.Alike q.1 q.2 ∧ (q.1 = p.1 ↔ q.2 = p.2) ∧ ∀ g ∈ guess, (q.1 = g.1 ∨ q.1 = g.2 ↔ q.2 = g.1 ∨ q.2 = g.2)

/-- The ends at the branch points of one core, in order. -/
def branchList (first : Bool) : List (Fin Δ.size) := (List.finRange Δ.size).filter (· ∈ Δ.branches first)

/-- The colouring gives a partner to the end `a`, and leaves no choice there or at the branch points. -/
def Settles (E : Finset (Fin Δ.size × Fin Δ.size)) (a : Fin Δ.size) : Prop :=
  (∃ y, Δ.Partner E a y) ∧ Δ.Forced E a ∧ ∀ x ∈ Δ.branches true, Δ.Forced E x

/-- The guess number `j` succeeds. It pairs the ends at the branch points of the first core with the `j`-th arrangement
of those of the second. We ask that it extend to every further end `a` in turn, which saves finding one in the core. -/
def Accepts (j : ℕ) : Prop :=
  #(univ.filter fun x => Δ.first x = true) = #(univ.filter fun x => Δ.first x = false) ∧
    ∀ a, Δ.first a → ∃ a',
      Δ.Settles (Δ.refined (Δ.guessed ((a, a') :: (Δ.branchList true).zip (arrangement j (Δ.branchList false))))) a

section Time

variable {A : Type} {e : A → Tree} {Δ : A → Diagram}

@[ptime] theorem ptime_branches {first : A → Bool} (hΔ : PTime e Δ) (hfirst : PTime e first) :
    PTime e fun a => (Δ a).branches (first a) := by
  unfold branches
  polytime

@[ptime] theorem ptime_guessed {guess : ∀ a, List (Fin (Δ a).size × Fin (Δ a).size)} (hΔ : PTime e Δ)
    (hguess : PTime e guess) : PTime e fun a => (Δ a).guessed (guess a) := by
  unfold guessed Alike
  polytime

@[ptime] theorem pdec_settles {E : ∀ a, Finset (Fin (Δ a).size × Fin (Δ a).size)} {x : ∀ a, Fin (Δ a).size}
    (hΔ : PTime e Δ) (hE : PTime e E) (hx : PTime e x) : PDec e fun a => (Δ a).Settles (E a) (x a) := by
  unfold Settles Forced Partner
  polytime

@[ptime] theorem pdec_accepts {j : A → ℕ} (hΔ : PTime e Δ) (hj : BTime e j) : PDec e fun a => (Δ a).Accepts (j a) := by
  unfold Accepts branchList
  polytime

end Time

variable {Δ} {guess : List (Fin Δ.size × Fin Δ.size)} {x y : Fin Δ.size} {η : Perm (Fin Δ.size)}

theorem mem_guessed : (x, y) ∈ Δ.guessed guess ↔ ∀ n : ℕ,
    Δ.Alike ((Δ.act ^ n) x) ((Δ.act ^ n) y) ∧ ((Δ.act ^ n) x = x ↔ (Δ.act ^ n) y = y) ∧
      ∀ g ∈ guess, ((Δ.act ^ n) x = g.1 ∨ (Δ.act ^ n) x = g.2 ↔ (Δ.act ^ n) y = g.1 ∨ (Δ.act ^ n) y = g.2) := by
  have orbit (q) : Relation.ReflTransGen (fun p q => q = (Δ.act p.1, Δ.act p.2)) (x, y) q ↔
      ∃ n : ℕ, ((Δ.act ^ n) x, (Δ.act ^ n) y) = q := by
    refine ⟨fun path => ?_, ?_⟩
    · induction path with
      | refl => exact ⟨0, rfl⟩
      | tail _ step ih => obtain ⟨n, rfl⟩ := ih; exact ⟨n + 1, by rw [step, pow_succ']; rfl⟩
    · rintro ⟨n, rfl⟩
      induction n with
      | zero => exact .refl
      | succ n ih => exact ih.tail (by rw [pow_succ']; rfl)
  simp only [guessed, mem_filter, mem_univ, true_and, orbit, forall_exists_index, forall_apply_eq_imp_iff]

theorem isPartition_guessed : Δ.IsPartition (Δ.guessed guess) := by
  refine ⟨⟨⟨fun x => ?_, fun a => ?_, fun a b => ?_⟩, fun a => ?_⟩, fun mem => (mem_guessed.1 mem 0).1,
    fun n mem => (mem_guessed.1 mem n).2.1.1⟩ <;> refine mem_guessed.2 fun n => ?_
  · simp [Alike]
  · obtain ⟨alike, period, marks⟩ := mem_guessed.1 a n
    exact ⟨by simp only [Alike] at alike; simp [Alike, alike], period.symm, fun g hg => (marks g hg).symm⟩
  · obtain ⟨alike, period, marks⟩ := mem_guessed.1 a n
    obtain ⟨alike', period', marks'⟩ := mem_guessed.1 b n
    exact ⟨by simp only [Alike] at alike alike'; simp [Alike, alike, alike'], period.trans period',
      fun g hg => (marks g hg).trans (marks' g hg)⟩
  · obtain ⟨alike, -, marks⟩ := pow_succ Δ.act n ▸ mem_guessed.1 a (n + 1)
    have commutes (x) : (Δ.act ^ n) (Δ.act x) = Δ.act ((Δ.act ^ n) x) := Function.Commute.iterate_self Δ.act n x
    exact ⟨alike, by simpa [commutes] using (mem_guessed.1 a n).2.1, marks⟩

@[simp] theorem mem_branchList {first : Bool} : x ∈ Δ.branchList first ↔ x ∈ Δ.branches first := by simp [branchList]

theorem nodup_branchList (first : Bool) : (Δ.branchList first).Nodup := (List.nodup_finRange _).filter _

theorem isSymmetry_of_fits (fits : ∀ x, Δ.Fits η x) : Δ.IsSymmetry η :=
  ⟨fun x => (fits x).opp.symm, fun _ y =>
    ⟨fun same => ((fits y).iso.bijOn.surjOn same).elim fun _ k => η.injective k.2 ▸ k.1, ((fits y).iso.bijOn.mapsTo ·)⟩⟩

namespace Valid

variable (h : Δ.Valid)
include h

/-- If some guess succeeds, then the two classes match. -/
theorem matches_of_accepts {j : ℕ} (accepts : Δ.Accepts j) : Δ.Matches := by
  obtain ⟨count, settles⟩ := accepts
  by_cases core : ∃ a, Δ.IsCore a ∧ Δ.first a
  · obtain ⟨a, core, first⟩ := core
    obtain ⟨_, ⟨_, partner⟩, forced, branches⟩ := settles a first
    exact h.matches_of_forced (h.isStable_refined isPartition_guessed) first partner
      (fun _ => h.forced_of_isCore (h.isStable_refined isPartition_guessed) branches core first forced) count
  by_cases some : ∃ a, Δ.first a
  · obtain ⟨a, first⟩ := some
    obtain ⟨_, ⟨_, partner⟩, -⟩ := settles a first
    exact h.matches_of_forced (h.isStable_refined isPartition_guessed) first partner
      (fun x hx first => (core ⟨x, hx, first⟩).elim) count
  · have empty : 0 = Δ.size := by simp_all
    exact h.matches_iff.2 ⟨1, fun x => (x.pos.ne empty).elim⟩

/-- Guesses that a matching confirms are not refuted by refinement, and leave no choice at the guessed ends. -/
theorem settles_of_fits (good : ∀ x, Δ.first (η x) = (!Δ.first x) ∧ Δ.Fits η x) {a : Fin Δ.size} (first : Δ.first a) :
    Δ.Settles (Δ.refined (Δ.guessed ((a :: Δ.branchList true).map fun x => (x, η x)))) a := by
  obtain ⟨swaps, fits⟩ := forall_and.1 good
  have symmetry := isSymmetry_of_fits fits
  have commutes (n : ℕ) (x) : (Δ.act ^ n) (η x) = η ((Δ.act ^ n) x) :=
    (Function.Semiconj.iterate_right (fun x => (fits x).act) n x).symm
  have alike (x) : Δ.Alike x (η x) := ⟨(fits x).iso.type x rfl,
    (h.isLeast_period _).unique (by simpa only [commutes, symmetry.piece] using h.isLeast_period x), (fits x).screw,
    by simp [symmetry.opp], symmetry.endless⟩
  have listed : ∀ x ∈ a :: Δ.branchList true, Δ.first x :=
    List.forall_mem_cons.2 ⟨first, fun x mem => (mem_filter.1 (mem_branchList.1 mem)).2.1⟩
  have apart {x z} (hx : Δ.first x) (hz : Δ.first z) : x ≠ η z := fun eq => by simp [eq, swaps, hz] at hx
  have forced (x) (mem : x ∈ a :: Δ.branchList true) (y)
      (partner : Δ.Partner (Δ.refined (Δ.guessed ((a :: Δ.branchList true).map fun x => (x, η x)))) x y) : y = η x :=
    (((mem_guessed.1 (refined_subset partner.1) 0).2.2 _ (List.mem_map_of_mem mem)).1 (.inl rfl)).resolve_left
      fun eq : y = x => by simpa [eq, listed x mem] using partner.2
  refine ⟨⟨η a, h.mem_refined isPartition_guessed fits (fun x first => mem_guessed.2 fun n => ?_) a first,
    by simp [swaps, first]⟩, fun y z hy hz => ?_, fun x mem y z hy hz => ?_⟩
  · have first : Δ.first ((Δ.act ^ n) x) :=
      Set.MapsTo.perm_pow (s := {x | Δ.first x}) (fun x => (h.first_act x).trans) n first
    rw [commutes, List.forall_mem_map]
    exact ⟨alike _, by simp, fun z hz => by simp [apart first (listed z hz), (apart (listed z hz) first).symm]⟩
  · rw [forced a (by simp) y hy, forced a (by simp) z hz]
  · rw [forced x (by simp [mem]) y hy, forced x (by simp [mem]) z hz]

/-- **The algorithm of Proposition 7.8 is right.** The two classes match if and only if one of `(6b)!` guesses
succeeds. -/
theorem matches_iff_accepts {b : ℕ} (betti : Δ.BettiLE b) : Δ.Matches ↔ ∃ j < (6 * b).factorial, Δ.Accepts j := by
  refine ⟨fun matching => ?_, fun ⟨_, _, accepts⟩ => h.matches_of_accepts accepts⟩
  obtain ⟨η, good⟩ := h.matches_iff.1 matching
  have perm : ((Δ.branchList true).map η).Perm (Δ.branchList false) :=
    (List.perm_ext_iff_of_nodup ((nodup_branchList _).map η.injective) (nodup_branchList _)).2 <|
      η.surjective.forall.2 fun x => by simp [(isSymmetry_of_fits fun x => (good x).2).branches (good x).1]
  have few : (Δ.branchList false).length ≤ 6 * b := by
    rw [← perm.length_eq, List.length_map, ← List.toFinset_card_of_nodup (nodup_branchList _)]
    exact (card_le_card fun x => by simp).trans (h.card_branches_le betti)
  obtain ⟨j, lt, eq⟩ := exists_arrangement perm
  refine ⟨j, lt.trans_le (Nat.factorial_le few), card_equiv η fun x => by simp [(good x).1], fun a first => ⟨η a, ?_⟩⟩
  rw [eq, ← List.map_prod_left_eq_zip]
  exact h.settles_of_fits good first

end Valid

end Diagram

end MappingClasses
