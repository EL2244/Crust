import MerkleOptimal.Oracles.Finishing

/-!
# An ideal cipher, together with a random oracle

This file has the idea of Section 3. An entry `π κ x = y` answers two queries. Two different entries of one key count as
`2 / N_κ` of a common query. The key has `N_κ` entries, so these fractions add up to at most 2, whatever its size.

The chance of a failure is at most twice the overlap. So `ω q` gives each entry of its key the mass `4 / N_κ`, and
`β = 1 + 4`. The paper puts this mass on the entry's forward query, and we split it between its two queries. If no
likelihood is above `ε / n`, a query then causes a failure with probability at most about `β ε / n`
(`sum_ω_likelihood_le` in `Sequential.Moves`).
-/

noncomputable section
namespace MerkleOptimal
open Finset Cryptography
open scoped Classical

variable {X Y Key : Type} {Block : Key → Type}

/-! ## Entries -/

/-- The queries that an entry answers. -/
@[simp] def cipherAnswers : Entry X Y Block → Finset (X ⊕ Σ κ, Bool × Block κ)
  | .inl (x, _) => {.inl x}
  | .inr ⟨κ, x, y⟩ => {.inr ⟨κ, true, x⟩, .inr ⟨κ, false, y⟩}

theorem cipher_respectsKeys : RespectsKeys (fun _ x => (true, x)) (cipherAnswers (X := X) (Y := Y) (Block := Block)) :=
  ⟨by rintro (⟨x, y⟩ | ⟨κ, x, y⟩) <;> simp, by simp⟩

/-- The table of a function and a cipher. -/
def cipherTable (s : Sample X Y Block) : Table (cipherAnswers (X := X) (Y := Y) (Block := Block)) where
  entry
    | .inl x => .inl (x, s.1 x)
    | .inr ⟨κ, true, x⟩ => .inr ⟨κ, x, s.2 κ x⟩
    | .inr ⟨κ, false, y⟩ => .inr ⟨κ, (s.2 κ).symm y, y⟩
  mem_answers := by rintro (x | ⟨κ, _ | _, x⟩) <;> simp
  entry_eq := by rintro (x | ⟨κ, _ | _, x⟩) <;> simp

/-! ## A fraction of a common query -/

variable [∀ κ, Fintype (Block κ)]

variable (Block) in
/-- The fraction of a common query for which two different entries count, given their keys. -/
def fraction : Option Key → Option Key → ℝ
  | some κ, some κ' => if κ = κ' then 2 / Fintype.card (Block κ) else 0
  | _, _ => 0

/-- The overlap `χ(f, g)`. -/
def cipherOverlap (f g : Entry X Y Block) : ℝ := if f = g then 1 else fraction Block (keyOf f) (keyOf g)

/-- The measure `ω_q(x)`. -/
def cipherMeasure (q x : X ⊕ Σ κ, Bool × Block κ) : ℝ := 𝟙[x = q] + fraction Block (keyOf q) (keyOf x)

variable [Fintype Key]

theorem fraction_eq_sum (key key' : Option Key) :
    fraction Block key key' = ∑ κ, 𝟙[key = some κ] * 𝟙[key' = some κ] * (2 / Fintype.card (Block κ)) := by
  cases key <;> cases key' <;> simp +contextual [fraction, ind]

theorem fraction_nonneg (key key' : Option Key) : 0 ≤ fraction Block key key' := by
  rw [fraction_eq_sum]
  positivity

theorem fraction_comm (key key' : Option Key) : fraction Block key key' = fraction Block key' key := by
  simp only [fraction_eq_sum, mul_comm 𝟙[key = _]]

/-- Each of the two queries of an entry carries that entry's overlap. -/
theorem cipherOverlap_le (f g : Entry X Y Block) (ne : f ≠ g) (q) (hq : q ∈ cipherAnswers g) :
    2 * cipherOverlap f g ≤ ∑ x ∈ cipherAnswers f, cipherMeasure q x := by
  rw [cipherOverlap, ite_eq_right ne, cipher_respectsKeys.keyOf_eq g q hq, fraction_comm]
  refine le_trans ?_ (sum_le_sum fun x _ => le_add_of_nonneg_left (ind_nonneg (x = q)))
  generalize keyOf q = key
  obtain ⟨x, y⟩ | ⟨κ, x, y⟩ := f
  · simp [fraction_eq_sum]
  · simp [two_mul]

variable [Fintype X]

/-- **The size of the table cancels.** A key has `2 N_κ` queries, and each counts `2 / N_κ`. -/
theorem sum_fraction_le (key : Option Key) : ∑ x : X ⊕ Σ κ, Bool × Block κ, fraction Block key (keyOf x) ≤ 4 :=
  calc _ = ∑ κ, 𝟙[key = some κ] * (2 * Fintype.card (Block κ)) * (2 / Fintype.card (Block κ)) := by
        simp only [fraction_eq_sum]
        refine sum_comm.trans (sum_congr rfl fun κ _ => ?_)
        rw [← sum_mul, ← mul_sum, sum_ind_keyOf]
        simp [keyPart]
    _ ≤ ∑ κ, 4 * 𝟙[key = some κ] := sum_le_sum fun κ _ => le_of_eq_of_le (by ring)
        (mul_le_of_le_one_right (by positivity) (div_self_le_one (Fintype.card (Block κ) : ℝ)))
    _ ≤ 4 := by cases key <;> simp [ind]

theorem sum_cipherMeasure_le (q : X ⊕ Σ κ, Bool × Block κ) : ∑ x, cipherMeasure q x ≤ 5 := by
  have self : ∑ x, 𝟙[x = q] = 1 := by simpa only [mem_singleton, card_singleton, Nat.cast_one] using sum_ind_mem {q}
  simp only [cipherMeasure, sum_add_distrib]
  linarith [sum_fraction_le (X := X) (Block := Block) (keyOf q)]

/-! ## The oracle -/

variable [Fintype Y] (answer : X → Law Y) (Block)

/-- A random oracle and an independent ideal cipher, as a table of entries. -/
def cipherOracle : Oracle (X ⊕ Σ κ, Bool × Block κ) (Entry X Y Block) where
  answers := cipherAnswers
  law := (samples Block answer).map cipherTable
  J := 2
  cl := finish (fun _ x => (true, x)) ∅
  χ := cipherOverlap
  ω := cipherMeasure
  β := 5
  card_answers_le := by rintro (⟨x, y⟩ | ⟨κ, x, y⟩) <;> simp
  subset_cl := subset_finish
  cl_mono := finish_mono
  χ_nonneg _ _ := ite_nonneg zero_le_one (fraction_nonneg _ _)
  χ_self _ := ite_eq_left rfl
  χ_comm _ _ := if_congr eq_comm rfl (fraction_comm _ _)
  ω_nonneg _ _ := add_nonneg (ind_nonneg _) (fraction_nonneg _ _)
  one_le_ω_self q := (ind_of (Eq.refl q)).ge.trans (le_add_of_nonneg_right (fraction_nonneg _ _))
  χ_le_ω := cipherOverlap_le
  sum_ω_le q := mod_cast sum_cipherMeasure_le q
  J_pos := two_pos
  J_le_β := by norm_num

namespace cipherOracle

@[simp] theorem J_eq : (cipherOracle Block answer).J = 2 := rfl
@[simp] theorem β_eq : (cipherOracle Block answer).β = 5 := rfl

/-- This is the oracle of Theorem 1.1, with each answer written as an entry. -/
theorem relabeling : Relabeling (together (Law.pi answer) (cipher Block)) (cipherOracle Block answer).world := by
  refine ⟨_, samples Block answer, fun s => Sum.map s.1 fun ⟨κ, q⟩ => ⟨κ, bothWays (s.2 κ) q⟩,
    fun s => (cipherTable s).entry, rfl, rfl, fun q => ⟨q, fun _ _ => ?_⟩, fun q => ⟨q, fun _ _ => ?_⟩⟩ <;>
  obtain x | ⟨κ, _ | _, x⟩ := q <;> simp [cipherTable, bothWays]

theorem prGiven_eq : (cipherOracle Block answer).prGiven = prEntriesGiven answer := by
  have holds (s : Sample X Y Block) f : f ∈ (cipherTable s).entries ↔ Holds s f := by
    rw [Table.mem_entries]
    constructor
    · rintro ⟨x | ⟨κ, _ | _, x⟩, rfl⟩ <;> simp [cipherTable]
    · obtain ⟨x, y⟩ | ⟨κ, x, y⟩ := f <;> rintro (rfl : _ = y)
      exacts [⟨.inl x, rfl⟩, ⟨.inr ⟨κ, true, x⟩, rfl⟩]
  have pr F : (cipherOracle Block answer).pr F = prEntries answer F :=
    (samples Block answer).pr_congr (E := fun s => F ⊆ (cipherTable s).entries) fun s =>
      forall₂_congr fun f _ => holds s f
  ext P F
  rw [Oracle.prGiven, pr, pr, prEntriesGiven]

/-- Two views with no common query always fit into one cipher, and are at least as likely as under independence. -/
theorem atLeastIndependent : (cipherOracle Block answer).AtLeastIndependent := fun P F G free => by
  have apart {f g} (hf : f ∈ F) (hg : g ∈ G) : ∀ q ∈ cipherAnswers f, q ∉ cipherAnswers g :=
    disjoint_left.1 (free.mono (subset_biUnion_of_mem _ hf) (subset_biUnion_of_mem _ hg))
  rw [prGiven_eq]
  exact le_prEntriesGiven_union answer P (fun f hf g hg => by simpa using apart (mem_toLeft.1 hf) (mem_toLeft.1 hg))
    fun κ f hf g hg => by simpa using apart (mem_keyPart.1 hf) (mem_keyPart.1 hg)

/-- If their overlap is `y`, they are at most `1 / (1 - y)` times as likely. -/
theorem overlapBoundsCorrelation : (cipherOracle Block answer).OverlapBoundsCorrelation := by
  rintro F G different Z h _ rfl new
  have overlap : (cipherOracle Block answer).overlap F G =
      ∑ κ, #(keyPart κ F) * #(keyPart κ G) * (2 / Fintype.card (Block κ) : ℝ) :=
    calc _ = ∑ f ∈ F, ∑ g ∈ G, fraction Block (keyOf f) (keyOf g) :=
          sum_congr rfl fun f hf => sum_congr rfl fun g hg => ite_eq_right (disjoint_iff_ne.1 different f hf g hg)
      _ = _ := by
          simp only [fraction_eq_sum]
          refine ((sum_congr rfl fun _ _ => sum_comm).trans sum_comm).trans (sum_congr rfl fun κ _ => ?_)
          simp only [← sum_mul, ← mul_sum, sum_ind_keyOf]
  rw [prGiven_eq, overlap]
  exact prEntriesGiven_union_le answer different fun κ nonempty =>
    (cipher_respectsKeys.less_than_half h (subset_union_left.trans new) nonempty).2

/-- Finishing the tables at most doubles the entries that Eve reads. -/
theorem card_read_le (Z h) : #((cipherOracle Block answer).read Z h) ≤ 2 * #Z :=
  (cipher_respectsKeys.card_image_finish_le (small := ∅) h Z).trans_eq (zero_add _)

/-- It at most triples a set of queries. The attack in batches pays this factor, because it asks all of `cl Z`, even two
queries that return one entry. -/
theorem card_cl_le (Z) : #((cipherOracle Block answer).cl Z) ≤ 3 * #Z := card_finish_le Z

end cipherOracle
end MerkleOptimal
