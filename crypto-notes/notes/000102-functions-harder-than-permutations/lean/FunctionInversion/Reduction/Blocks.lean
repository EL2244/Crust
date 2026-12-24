import FunctionInversion.Reduction.ShallowSearch
import FunctionInversion.Trees

/-!
# Runs with large intersections

Step 2 of Lemma 5.3. A scattered run might end before its point has enough hosts. So the points are partitioned into
blocks, and a search that has found a point goes on to query its whole block. The runs for the found points of one block
are then hosts of all those points.
-/

noncomputable section
namespace FunctionInversion
open Finset Cryptography

/-- Query the points of a list, whatever the answers are. -/
def askAll {X V : Type} : List X → QueryAlg X V Unit
  | [] => .ret ()
  | x :: l => .ask x fun _ => askAll l

theorem asked_askAll {X V : Type} (l : List X) (f : X → V) : (askAll l).asked f = l := by
  induction l <;> simp [askAll, *]

theorem atMost_askAll {X V : Type} (l : List X) : (askAll l : QueryAlg X V Unit).AtMost l.length := by
  induction l <;> simp [askAll, *]

namespace ShallowSearch
variable [Parameters] (A : ShallowSearch)

/-! ## Blocks -/

/-- The points are put in some order and cut into blocks of `⌊L / 2⌋`. This is the number of the block of `x`. -/
def block (x : A.U) : ℕ := Fintype.equivFin A.U x / (L / 2)

theorem card_block (b : ℕ) : #{z | A.block z = b} ≤ L / 2 := by
  refine (card_le_card_of_injOn (fun z => (Fintype.equivFin A.U z : ℕ) % (L / 2)) ?_ ?_).trans_eq (card_range _)
  · exact fun z _ => mem_range.2 (Nat.mod_lt _ (by have := hundred_le_L; omega))
  · intro x hx z hz same
    exact (Fintype.equivFin A.U).injective <| Fin.ext <|
      Nat.ext_div_mod ((mem_filter.1 hx).2.trans (mem_filter.1 hz).2.symm) same

/-- There are at most `5 n / L` blocks. -/
theorem card_blocks (s : Finset A.U) : (#(s.image A.block) : ℝ) * L ≤ 5 * A.n := by
  have count : #(s.image A.block) ≤ 2 * A.n / (L / 2) + 1 := (card_le_card <| image_subset_iff.2 fun x _ =>
    mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (Fin.is_le'.trans A.few_points)))).trans_eq (card_range _)
  have large := hundred_le_L
  have values : 100 * L ≤ A.n := (Nat.mul_le_mul_right L large).trans <|
    (sq L).ge.trans ((Nat.pow_le_pow_right (NeZero.pos L) (by norm_num)).trans A.many_values)
  have : #(s.image A.block) * L ≤ 5 * A.n := by
    linarith only [Nat.mul_le_mul_right L count, Nat.div_mul_le_self (2 * A.n) (L / 2), values, Nat.zero_le L,
      Nat.mul_le_mul_left (2 * A.n / (L / 2)) (by omega : 4 * L ≤ 9 * (L / 2))]
  exact_mod_cast this

/-- The points of `s` whose block has at least `κL` points of `s`. -/
def crowded (s : Finset A.U) : Finset A.U := {x ∈ s | κL ≤ #{z ∈ s | A.block z = A.block x}}

theorem crowded_subset (s : Finset A.U) : A.crowded s ⊆ s := filter_subset _ _

/-- The other blocks hold few points in all. -/
theorem card_crowded (s : Finset A.U) : #s ≤ #(A.crowded s) + η * A.n / 2 := by
  have lonely : #(s \ A.crowded s) ≤ κL * #((s \ A.crowded s).image A.block) := by
    refine card_le_mul_card_image _ _ fun b hb => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
    obtain ⟨mem, few⟩ := mem_sdiff.1 hx
    exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans
      (le_of_not_ge fun h => few (mem_filter.2 ⟨mem, h⟩))
  have narrow : 10 * (κL : ℝ) ≤ η * L := by
    have h : (P : ℝ) * κL ≤ L := by
      rw [cast_κL, cast_L, ← pow_succ']; exact pow_le_pow_right₀ one_le_P (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left h η_pos.le, mul_le_mul_of_nonneg_right η_mul_P_large κL_pos.le, κL_pos]
  have total : (#s : ℝ) ≤ κL * #((s \ A.crowded s).image A.block) + #(A.crowded s) := by
    exact_mod_cast (card_sdiff_add_card_eq_card (A.crowded_subset s)).ge.trans (Nat.add_le_add_right lonely _)
  linarith only [total, mul_le_mul_of_nonneg_left (A.card_blocks (s \ A.crowded s)) η_pos.le,
    mul_le_mul_of_nonneg_right narrow (Nat.cast_nonneg #((s \ A.crowded s).image A.block))]

/-! ## The extended trees -/

/-- The search for `y`, followed by the block of its output. -/
def extended (y : A.Y) : QueryAlg A.U A.Y Unit := (A.search y).bind fun
  | some x => askAll (univ.filter fun z => A.block z = A.block x).toList
  | none => .ret ()

theorem atMost_extended (y : A.Y) : (A.extended y).AtMost L := by
  refine ((A.depth y).bind (n := L / 2) fun output => ?_).mono (by omega)
  cases output with
  | none => exact QueryAlg.atMost_ret ()
  | some x => exact (atMost_askAll _).mono ((length_toList _).trans_le (A.card_block _))

/-- The run of the extended tree. -/
def run (y : A.Y) (f : A.U → A.Y) : Finset A.U := (Tree.ofAlg (A.extended y)).first L f

/-- The run for a found point contains the block of that point. -/
theorem mem_run {f : A.U → A.Y} {x z : A.U} (found : x ∈ A.found f) (same : A.block z = A.block x) :
    z ∈ A.run (f x) f := by
  rw [run, Tree.first_ofAlg (A.atMost_extended _)]
  simp [extended, A.mem_found.1 found, asked_askAll, same]

/-- The number of extended runs through `x`. -/
def degree (f : A.U → A.Y) (x : A.U) : ℕ := #{y | x ∈ A.run y f}

open Classical in
/-- The points of degree above `d`. -/
def popular (d : ℝ) (f : A.U → A.Y) : Finset A.U := {x | d < A.degree f x}

theorem mem_popular {d : ℝ} {f : A.U → A.Y} {x : A.U} : x ∈ A.popular d f ↔ d < A.degree f x := by simp [popular]

/-- Few points are popular, since the degrees sum to at most `n L`. -/
theorem card_popular (d : ℝ) (f : A.U → A.Y) : #(A.popular d f) * d ≤ A.n * L := by
  simpa [n] using card_nsmul_le_card_nsmul (fun x y => x ∈ A.run y f) (s := A.popular d f) (t := univ)
    (fun x hx => (A.mem_popular.1 hx).le) fun y _ =>
      Nat.cast_le.2 ((card_le_card fun x hx => (mem_filter.1 hx).2).trans (Tree.card_first _ L f))

/-- The found points of degree at most `L / η`. This is the paper's `W'`. -/
def ordinary (f : A.U → A.Y) : Finset A.U := A.found f \ A.popular (L / η) f

/-- **Step 2.** If `2 η n` points are found, then `η n / 2` of them are ordinary and lie in crowded blocks. -/
theorem le_card_crowded {f : A.U → A.Y} (many : A.FindsMany f) : η * A.n / 2 ≤ #(A.crowded (A.ordinary f)) := by
  have few : #(A.popular (L / η) f) ≤ η * A.n := le_of_mul_le_mul_right
    ((A.card_popular (L / η) f).trans_eq (by field_simp)) (div_pos L_pos η_pos)
  have split : (#(A.found f) : ℝ) ≤ #(A.ordinary f) + #(A.popular (L / η) f) := by
    exact_mod_cast card_le_card_sdiff_add_card
  linarith only [show 2 * η * A.n ≤ #(A.found f) from many, few, split, A.card_crowded (A.ordinary f)]

end ShallowSearch
end FunctionInversion
