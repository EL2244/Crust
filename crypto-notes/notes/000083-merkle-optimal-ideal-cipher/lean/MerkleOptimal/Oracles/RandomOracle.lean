import MerkleOptimal.Background.Relabeling
import MerkleOptimal.Views.Entries

/-!
# A random oracle

The entry `(x, y)` records that `H x = y`, and answers the query `x`. Entries for different queries are independent, so
only a common entry counts as overlap, `J = β = 1`, and Eve asks nothing but her heavy queries.
-/

noncomputable section
namespace MerkleOptimal
open Finset

/-- An oracle in which each entry answers one query, and only a common entry counts as overlap. -/
def Oracle.simple {Q E : Type} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] (query : E → Q)
    (law : Law (Table fun f => {query f})) (cl : Finset Q → Finset Q) (subset_cl : ∀ X, X ⊆ cl X)
    (cl_mono : Monotone cl) : Oracle Q E where
  answers f := {query f}
  law := law
  J := 1
  card_answers_le _ := le_rfl
  cl := cl
  subset_cl := subset_cl
  cl_mono := cl_mono
  χ f g := 𝟙[f = g]
  χ_nonneg _ _ := ind_nonneg _
  χ_self _ := ind_of rfl
  χ_comm f g := by rw [@eq_comm _ f]
  ω q x := 𝟙[x = q]
  ω_nonneg _ _ := ind_nonneg _
  one_le_ω_self _ := (ind_of rfl).ge
  χ_le_ω f g ne q _ := by simp [ne, ind_nonneg]
  β := 1
  sum_ω_le q := by simpa using (sum_ind_mem {q}).le
  J_pos := one_pos
  J_le_β := le_rfl

open scoped Classical
variable {X Y : Type} [Fintype X] (answer : X → Law Y)

/-! ## Independence -/

/-- The probability that the random oracle has the entries `F`. -/
def prHash (F : Finset (X × Y)) : ℝ := (Law.pi answer).pr fun H => ∀ f ∈ F, H f.1 = f.2

/-- The same, given that it has the entries `P`. -/
def prHashGiven (P F : Finset (X × Y)) : ℝ := prHash answer (P ∪ F) / prHash answer P

theorem prHashGiven_nonneg (P F : Finset (X × Y)) : 0 ≤ prHashGiven answer P F :=
  div_nonneg (Law.pr_nonneg _ _) (Law.pr_nonneg _ _)

positivity_lemma prHashGiven_nonneg

theorem prHash_eq_prod (F : Finset (X × Y)) :
    prHash answer F = ∏ x, (answer x).pr fun y => ∀ y', (x, y') ∈ F → y = y' := by
  rw [← Law.pr_pi_forall]
  exact Law.pr_congr _ fun H => Prod.forall

/-- Entries for different points are independent, whatever else is known. -/
theorem prHashGiven_union (P : Finset (X × Y)) {F G : Finset (X × Y)} (apart : ∀ f ∈ F, ∀ g ∈ G, f.1 ≠ g.1) :
    prHashGiven answer P (F ∪ G) = prHashGiven answer P F * prHashGiven answer P G := by
  simp only [prHashGiven, prHash_eq_prod, ← prod_div_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  have cancel (a b : ℝ) : a / b * (b / b) = a / b := by by_cases h : b = 0 <;> simp [h]
  obtain untouched | untouched : (∀ y, (x, y) ∉ F) ∨ ∀ y, (x, y) ∉ G := by grind
  · rw [mul_comm]
    simp only [mem_union, untouched, false_or, or_false, cancel]
  · simp only [mem_union, untouched, or_false, cancel]

theorem prHash_mul_prHashGiven (P : Finset (X × Y)) {F G : Finset (X × Y)} (apart : ∀ f ∈ F, ∀ g ∈ G, f.1 ≠ g.1) :
    prHash answer (P ∪ F) * prHashGiven answer P G = prHash answer (P ∪ F ∪ G) := by
  have chain F : prHash answer P * prHashGiven answer P F = prHash answer (P ∪ F) :=
    mul_div_cancel_of_le (Law.pr_nonneg _ _) (Law.pr_mono _ fun _ has f hf => has f (mem_union_left _ hf))
  rw [union_assoc, ← chain, ← chain, prHashGiven_union answer P apart, mul_assoc]

/-- Disjoint sets of entries are at most as likely as under independence, since two different entries for one point are
impossible. -/
theorem prHashGiven_union_le (P : Finset (X × Y)) {F G : Finset (X × Y)} (different : Disjoint F G) :
    prHashGiven answer P (F ∪ G) ≤ prHashGiven answer P F * prHashGiven answer P G := by
  by_cases apart : ∀ f ∈ F, ∀ g ∈ G, f.1 ≠ g.1
  · exact (prHashGiven_union answer P apart).le
  have impossible : prHash answer (P ∪ (F ∪ G)) = 0 := Law.pr_eq_zero _ fun H has => apart fun f hf g hg same =>
    disjoint_iff_ne.1 different f hf g hg (Prod.ext same (by rw [← has f (by simp [hf]), ← has g (by simp [hg]), same]))
  rw [prHashGiven, impossible, zero_div]
  positivity

/-! ## The oracle -/

/-- The table of the function `H`. -/
def hashTable (H : X → Y) : Table fun f : X × Y => {f.1} := ⟨fun x => (x, H x), by simp, by simp⟩

variable [Fintype Y]

/-- A random oracle, as a table of entries. -/
def hashOracle : Oracle X (X × Y) := .simple Prod.fst ((Law.pi answer).map hashTable) id subset_refl monotone_id

namespace hashOracle

@[simp] theorem J_eq : (hashOracle answer).J = 1 := rfl
@[simp] theorem β_eq : (hashOracle answer).β = 1 := rfl

theorem relabeling : Relabeling (Law.pi answer) (hashOracle answer).world :=
  ⟨_, Law.pi answer, id, fun H x => (x, H x), rfl, rfl, fun x => ⟨x, fun _ _ => by simp⟩,
    fun x => ⟨x, fun _ _ => by simp⟩⟩

theorem prGiven_eq : (hashOracle answer).prGiven = prHashGiven answer := by
  have pr F : (hashOracle answer).pr F = prHash answer F :=
    (Law.pi answer).pr_congr (E := fun H => F ⊆ (hashTable H).entries) fun H => by
      simp [subset_iff, Table.mem_entries, hashTable]
  ext P F
  rw [Oracle.prGiven, pr, pr, prHashGiven]

theorem atLeastIndependent : (hashOracle answer).AtLeastIndependent := fun P F G free => by
  rw [prGiven_eq, prHashGiven_union answer P fun f hf g hg => disjoint_iff_ne.1 free _
    (mem_biUnion.2 ⟨f, hf, mem_singleton_self _⟩) _ (mem_biUnion.2 ⟨g, hg, mem_singleton_self _⟩)]

theorem overlapBoundsCorrelation : (hashOracle answer).OverlapBoundsCorrelation := fun F G different _ _ P _ _ => by
  rw [prGiven_eq]
  exact (mul_le_of_le_one_left (prHashGiven_nonneg _ _ _) (sub_le_self _ (Oracle.overlap_nonneg _ _ _))).trans
    (prHashGiven_union_le answer P different)

theorem card_cl_le (Z : Finset X) : #((hashOracle answer).cl Z) ≤ 1 * #Z := (one_mul _).ge

theorem card_read_le (Z : Finset X) (h) : #((hashOracle answer).read Z h) ≤ 1 * #Z :=
  card_image_le.trans (card_cl_le answer Z)

end hashOracle
end MerkleOptimal
