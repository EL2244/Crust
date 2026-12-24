import MerkleOptimal.Background.Sums

/-!
# Oracles as tables of entries

In the proofs a query returns an *entry* of the oracle's table (Section 8). An entry of a random oracle answers one
query, and an entry of a cipher answers two, a forward and an inverse one. The structure `Oracle` holds all that the
attacks know about an oracle. Its three instances are in the folders `Oracles` and `Forward`. A `Table` is the whole
oracle, and the table of one key, as in Section 3, is a part of it.
-/

noncomputable section
namespace MerkleOptimal
open Finset

variable {Q E : Type}

/-- An oracle table, for queries `Q` and entries `E`. Every query is answered by exactly one of its entries. -/
@[ext] structure Table (answers : E → Finset Q) where
  /-- The entry that a query returns. -/
  entry : Q → E
  mem_answers : ∀ q, q ∈ answers (entry q)
  entry_eq : ∀ q, ∀ x ∈ answers (entry q), entry x = entry q

namespace Table
variable [Fintype Q] [DecidableEq E] {answers : E → Finset Q} (h : Table answers)

instance [Finite E] : Fintype (Table answers) :=
  have := Finite.of_injective (entry (answers := answers)) fun _ _ => Table.ext
  Fintype.ofFinite _

/-- All the entries of the table. -/
def entries : Finset E := univ.image h.entry

theorem mem_entries {f : E} : f ∈ h.entries ↔ ∃ q, h.entry q = f := by simp [entries]
theorem entry_mem (q : Q) : h.entry q ∈ h.entries := h.mem_entries.2 ⟨q, rfl⟩
theorem image_subset (X : Finset Q) : X.image h.entry ⊆ h.entries := image_subset_image (subset_univ X)

theorem mem_answers_iff {f : E} (hf : f ∈ h.entries) {q : Q} : q ∈ answers f ↔ h.entry q = f := by
  obtain ⟨x, rfl⟩ := h.mem_entries.1 hf
  exact ⟨h.entry_eq x q, fun same => same ▸ h.mem_answers q⟩

/-- A table that contains the entries which another returns on `X` returns them itself. -/
theorem image_eq_of_subset {h h' : Table answers} {X : Finset Q} (sub : X.image h'.entry ⊆ h.entries) :
    X.image h.entry = X.image h'.entry :=
  image_congr fun q hq => (h.mem_answers_iff (sub (mem_image_of_mem _ hq))).1 (h'.mem_answers q)

end Table

/-- A random table, with the quantities `J`, `cl`, `χ`, `ω` and `β` of Section 8. -/
structure Oracle (Q E : Type) [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] where
  /-- The queries that an entry answers. -/
  answers : E → Finset Q
  /-- The law of the table. -/
  law : Law (Table answers)
  /-- An entry answers at most `J` queries. -/
  J : ℕ
  card_answers_le : ∀ f, #(answers f) ≤ J
  /-- When Eve wants the queries `X`, she asks `cl X`. This is how she finishes a permutation that she has half read. -/
  cl : Finset Q → Finset Q
  subset_cl : ∀ X, X ⊆ cl X
  cl_mono : Monotone cl
  /-- The *overlap* of two entries: the fraction of a common query for which the pair is counted. -/
  χ : E → E → ℝ
  χ_nonneg : ∀ f g, 0 ≤ χ f g
  χ_self : ∀ f, χ f f = 1
  χ_comm : ∀ f g, χ f g = χ g f
  /-- `ω q` is a measure on queries. It gives `q` a mass of at least 1, and it gives the queries of any other entry at
  least twice that entry's overlap with the entry of `q`. The 2 comes from the slope of `survival`, in
  `Views.Failure`. -/
  ω : Q → Q → ℝ
  ω_nonneg : ∀ q x, 0 ≤ ω q x
  one_le_ω_self : ∀ q, 1 ≤ ω q q
  χ_le_ω : ∀ f g, f ≠ g → ∀ q ∈ answers g, 2 * χ f g ≤ ∑ x ∈ answers f, ω q x
  /-- The total mass of `ω q` is at most `β`. For a cipher, this is where the size of a key's table cancels. -/
  β : ℕ
  sum_ω_le : ∀ q, ∑ x, ω q x ≤ β
  J_pos : 0 < J
  J_le_β : J ≤ β

namespace Oracle
variable [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] (O : Oracle Q E)

/-- The oracle, as a protocol sees it. -/
def world : Law (Q → E) := O.law.map Table.entry

/-- `𝒩(F)`, the queries that the entries `F` answer. -/
def answered (F : Finset E) : Finset Q := F.biUnion O.answers

/-- What Eve knows of the table `h` once she has asked `cl X`. -/
def read (X : Finset Q) (h : Table O.answers) : Finset E := (O.cl X).image h.entry

/-- `Pr[H ⊇ F]`. -/
def pr (F : Finset E) : ℝ := O.law.pr fun h => F ⊆ h.entries

/-- `Pr[H ⊇ F | H ⊇ P]`, or 0 if `P` is impossible. -/
def prGiven (P F : Finset E) : ℝ := O.pr (P ∪ F) / O.pr P

/-- The total overlap of two sets of entries. -/
def overlap (F G : Finset E) : ℝ := ∑ f ∈ F, ∑ g ∈ G, O.χ f g

/-! ## How far the entries are from independent

These are the two facts of Section 3.2. -/

/-- Two sets of entries that answer no common query are at least as likely as they would be under independence. -/
def AtLeastIndependent : Prop :=
  ∀ P F G, Disjoint (O.answered F) (O.answered G) → O.prGiven P F * O.prGiven P G ≤ O.prGiven P (F ∪ G)

/-- Whenever the entries `F` and `G` are new to Eve, they are at most `1 / z` times as likely as under independence. -/
def NearlyIndependent (F G : Finset E) (z : ℝ) : Prop :=
  ∀ X h P, P = O.read X h → F ∪ G ⊆ h.entries \ P → z * O.prGiven P (F ∪ G) ≤ O.prGiven P F * O.prGiven P G

/-- Two sets of entries with overlap `y` are at most `1 / (1 - y)` times as likely as they would be under
independence. -/
def OverlapBoundsCorrelation : Prop := ∀ F G, Disjoint F G → O.NearlyIndependent F G (1 - O.overlap F G)

/-! ## Simple properties -/

variable {F G F' G' P : Finset E} {X X' : Finset Q} {q : Q}

theorem β_pos : 0 < O.β := O.J_pos.trans_le O.J_le_β

positivity_lemma χ_nonneg ω_nonneg J_pos β_pos

theorem mem_answered : q ∈ O.answered F ↔ ∃ f ∈ F, q ∈ O.answers f := mem_biUnion

theorem mem_answered_iff {h : Table O.answers} (sub : F ⊆ h.entries) : q ∈ O.answered F ↔ h.entry q ∈ F :=
  O.mem_answered.trans
    ⟨fun ⟨_, hf, hq⟩ => (h.mem_answers_iff (sub hf)).1 hq ▸ hf, fun hq => ⟨_, hq, h.mem_answers q⟩⟩

theorem answered_mono (sub : F ⊆ G) : O.answered F ⊆ O.answered G := biUnion_subset_biUnion_of_subset_left _ sub

theorem card_answered_le (F : Finset E) : #(O.answered F) ≤ O.J * #F :=
  (card_biUnion_le_card_mul _ _ _ fun f _ => O.card_answers_le f).trans_eq (mul_comm _ _)

theorem read_subset (X : Finset Q) (h : Table O.answers) : O.read X h ⊆ h.entries := h.image_subset _

theorem read_mono (sub : X ⊆ X') (h : Table O.answers) : O.read X h ⊆ O.read X' h := image_subset_image (O.cl_mono sub)

theorem entry_mem_read (hq : q ∈ X) (h : Table O.answers) : h.entry q ∈ O.read X h :=
  mem_image_of_mem _ (O.subset_cl X hq)

theorem pr_nonneg (F : Finset E) : 0 ≤ O.pr F := O.law.pr_nonneg _

theorem prGiven_nonneg (P F : Finset E) : 0 ≤ O.prGiven P F := div_nonneg (O.pr_nonneg _) (O.pr_nonneg _)

theorem pr_mul_prGiven (P F : Finset E) : O.pr P * O.prGiven P F = O.pr (P ∪ F) :=
  mul_div_cancel_of_le (O.pr_nonneg _) (O.law.pr_mono fun _ => subset_union_left.trans)

theorem NearlyIndependent.mono {O : Oracle Q E} {z z' : ℝ} (nearly : O.NearlyIndependent F G z) (le : z' ≤ z) :
    O.NearlyIndependent F G z' := fun X h P read new =>
  (mul_le_mul_of_nonneg_right le (O.prGiven_nonneg _ _)).trans (nearly X h P read new)

theorem overlap_nonneg (F G : Finset E) : 0 ≤ O.overlap F G := by unfold overlap; positivity

positivity_lemma pr_nonneg prGiven_nonneg overlap_nonneg

theorem overlap_comm (F G : Finset E) : O.overlap F G = O.overlap G F :=
  sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => O.χ_comm _ _)

@[gcongr] theorem overlap_mono (hF : F ⊆ F') (hG : G ⊆ G') : O.overlap F G ≤ O.overlap F' G' :=
  (sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg hG fun _ _ _ => by positivity).trans
    (sum_le_sum_of_subset_of_nonneg hF fun _ _ _ => by positivity)

/-- A common entry has overlap 1. -/
theorem one_le_overlap (common : ¬Disjoint F G) : 1 ≤ O.overlap F G := by
  obtain ⟨f, hF, hG⟩ := not_disjoint_iff.1 common
  simpa [overlap, O.χ_self] using O.overlap_mono (singleton_subset_iff.2 hF) (singleton_subset_iff.2 hG)

/-- The measure `ω q` bounds the overlap that the query `q` adds, unless it is a common query. -/
theorem two_mul_overlap_le {h : Table O.answers} (sub : F ⊆ h.entries) (new : h.entry q ∉ F) :
    2 * O.overlap F {h.entry q} ≤ ∑ x ∈ O.answered F, O.ω q x := by
  have disjoint : Set.PairwiseDisjoint ↑F O.answers := fun f hf g hg ne => disjoint_left.2 fun x xf xg =>
    ne (((h.mem_answers_iff (sub hf)).1 xf).symm.trans ((h.mem_answers_iff (sub hg)).1 xg))
  rw [answered, sum_biUnion disjoint, overlap, mul_sum]
  refine sum_le_sum fun f hf => ?_
  rw [sum_singleton]
  exact O.χ_le_ω f (h.entry q) (fun same => new (same ▸ hf)) q (h.mem_answers q)

end Oracle
end MerkleOptimal
