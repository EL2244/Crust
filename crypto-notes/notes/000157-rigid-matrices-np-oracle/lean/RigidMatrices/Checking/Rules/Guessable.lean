import RigidMatrices.Checking.Rules.Quantifiers

/-!
# What can be guessed

Bounded numbers and letters can be guessed, and so can tuples, alternatives and arrays of things that can. A guessed
table is never tested as a whole. A word that makes no sense is replaced by a default when it is read.
-/

noncomputable section

namespace RigidMatrices

open Pairing Data

variable {Γ : Type} [Context Γ] {m : Slack} {T n : Γ → ℕ} {D E ι : Γ → Type} [∀ γ, Data (D γ)] [∀ γ, Data (E γ)]
  [∀ γ, Data (ι γ)] {t : Γ → Table}

/-! ## Parts of a table -/

/-- The table of the first member of a pair. -/
def Table.lefts (t : Table) : Table := ⟨fun k => left (t.get k)⟩

/-- The table of the second member. -/
def Table.rights (t : Table) : Table := ⟨fun k => right (t.get k)⟩

/-- The table of the entry of an array whose index has the key `i`. -/
def Table.entry (t : Table) (i : ℕ) : Table := ⟨fun k => t.get (pair i k)⟩

@[checkable] theorem Reads.lefts (ht : Reads m T t) : Reads m T fun γ => (t γ).lefts :=
  .wordwise (fun a _ => left a) (fun h _ => h.left) ht ht fun _ _ => rfl

@[checkable] theorem Reads.rights (ht : Reads m T t) : Reads m T fun γ => (t γ).rights :=
  .wordwise (fun a _ => right a) (fun h _ => h.right) ht ht fun _ _ => rfl

@[checkable] theorem Reads.entry (ht : Reads m T t) (hn : Reads m T n) : Reads m T fun γ => (t γ).entry (n γ) :=
  .of_words (ht.short.of_le fun γ k => ⟨pair (n γ) k, le_rfl⟩)
    (show Reads m _ fun x : Γ × ℕ => (t x.1).get (pair (n x.1) x.2) by checkable)

namespace Guessable

/-- A type of single words. -/
theorem of_word [∀ γ, Word (D γ)] (valid : Γ → ℕ → Prop) (default : ℕ) (same : ∀ γ k, valid γ k ↔ ∃ x : D γ, key x = k)
    (hdefault : ∀ γ, Nonempty (D γ) → valid γ default) (yes : Checks m (fun _ => 0) fun x : Γ × ℕ => valid x.1 x.2)
    (no : Checks m (fun _ => 0) fun x : Γ × ℕ => ¬ valid x.1 x.2) (hn : Short n) (le : ∀ γ (x : D γ), key x ≤ n γ) :
    Guessable m D := by
  classical
  have nonempty (γ : Γ) : Nonempty (D γ) ↔ valid γ default :=
    ⟨hdefault γ, fun h => ((same _ _).1 h).elim fun x _ => ⟨x⟩⟩
  refine ⟨hn.imp fun b h => ⟨h.1, fun γ B fits x k => (Word.read_eq x k).trans_le ((le γ x).trans (h.2 γ B fits 0))⟩,
    by simp only [nonempty]; checkable, by simp only [nonempty]; checkable,
    fun γ t _ => if valid γ (t 0) then t 0 else default, by checkable, fun γ x => ?_, fun γ t some => ?_⟩
  · exact funext fun k => (ite_eq_left ((same _ _).2 ⟨x, rfl⟩)).trans (Word.read_eq x k).symm
  · have : valid γ (if valid γ (t 0) then t 0 else default) := by split_ifs; exacts [‹_›, hdefault γ some]
    exact ((same _ _).1 this).imp fun x eq => funext fun k => ((Word.read_eq x k).trans eq).symm

@[checkable] theorem fin (hn : Reads m (fun _ => 0) n) : Guessable m fun γ => Fin (n γ) :=
  of_word (fun γ k => k < n γ) 0 (fun _ k => ⟨fun h => ⟨⟨k, h⟩, rfl⟩, fun ⟨x, eq⟩ => eq ▸ x.2⟩) (fun _ ⟨x⟩ => x.pos)
    (by checkable) (by checkable) hn.short fun _ x => x.2.le

/-- A fixed finite type. -/
theorem const {α : Type} [Data α] [Word α] [Finite α] : Guessable m fun _ : Γ => α := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨default, hdefault⟩ : ∃ k, Nonempty α → k ∈ Finset.univ.image (key : α → ℕ) := by
    by_cases h : Nonempty α
    exacts [h.elim fun x => ⟨key x, by simp⟩, ⟨0, fun some => (h some).elim⟩]
  have member (s : Finset ℕ) : (Checks m (fun _ => 0) fun x : Γ × ℕ => x.2 ∈ s) ∧
      Checks m (fun _ => 0) fun x : Γ × ℕ => x.2 ∉ s := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty]; exact ⟨.const, .const⟩
    | insert k s _ ih =>
      simp only [Finset.mem_insert, not_or]
      exact ⟨.or (by checkable) ih.1, .and (by checkable) ih.2⟩
  exact of_word (fun _ k => k ∈ Finset.univ.image (key : α → ℕ)) default (by simp) (fun _ => hdefault)
    (member _).1 (member _).2
    (n := fun _ => ∑ x : α, key x) ⟨_, .const _, fun _ _ _ _ => le_rfl⟩
    fun _ x => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)

/-- A structure is guessed as the tuple of its fields. -/
theorem comap {S : Γ → Type} (φ : ∀ γ, S γ → D γ) (onto : ∀ γ, Function.Surjective (φ γ)) (h : Guessable m D) :
    @Guessable Γ _ m S fun γ => .comap (φ γ) := by
  have nonempty (γ : Γ) : Nonempty (S γ) ↔ Nonempty (D γ) := ⟨.map (φ γ), fun ⟨x⟩ => (onto γ x).elim fun s _ => ⟨s⟩⟩
  obtain ⟨⟨b, hb, le⟩, yes, no, fix, hfix, keeps, valid⟩ := h
  refine @Guessable.mk Γ _ m S (fun γ => .comap (φ γ)) ⟨b, hb, fun γ B fits s => le γ B fits (φ γ s)⟩
    (yes.congr nonempty) (no.congr fun γ => (nonempty γ).not)
    ⟨fix, hfix, fun γ s => keeps γ (φ γ s), fun γ t some => ?_⟩
  obtain ⟨x, eq⟩ := valid γ t ((nonempty γ).1 some)
  obtain ⟨s, rfl⟩ := onto γ x
  exact ⟨s, eq⟩

@[checkable] theorem prod (hD : Guessable m D) (hE : Guessable m E) : Guessable m fun γ => D γ × E γ := by
  obtain ⟨⟨b, hb, le⟩, yes, no, fix, hfix, keeps, valid⟩ := hD
  obtain ⟨⟨b', hb', le'⟩, yes', no', fix', hfix', keeps', valid'⟩ := hE
  refine ⟨⟨_, hb.pairBound hb', fun γ B fits x => (le γ B fits x.1).prod (le' γ B fits x.2)⟩,
    (yes.and yes').congr fun _ => nonempty_prod, (no.or no').congr fun _ => nonempty_prod.not.trans not_and_or,
    fun γ t k => pair (fix γ (Table.lefts ⟨t⟩).get k) (fix' γ (Table.rights ⟨t⟩).get k), ?_, fun γ x => ?_,
    fun γ t ⟨x⟩ => ?_⟩
  · show Reads m _ fun x : (Γ × Table) × ℕ => pair (fix x.1.1 x.1.2.lefts.get x.2) (fix' x.1.1 x.1.2.rights.get x.2)
    checkable
  · simp only [Table.lefts, Table.rights, read_prod x, left_pair, right_pair, keeps, keeps']
  · obtain ⟨⟨y, eq⟩, z, eq'⟩ := And.intro (valid γ (Table.lefts ⟨t⟩).get ⟨x.1⟩) (valid' γ (Table.rights ⟨t⟩).get ⟨x.2⟩)
    exact ⟨(y, z), by simp only [eq, eq', read_prod]⟩

@[checkable] theorem sum (hD : Guessable m D) (hE : Guessable m E) : Guessable m fun γ => D γ ⊕ E γ := by
  classical
  obtain ⟨⟨b, hb, le⟩, yes, no, fix, hfix, keeps, valid⟩ := hD
  obtain ⟨⟨b', hb', le'⟩, yes', no', fix', hfix', keeps', valid'⟩ := hE
  have read_inl {γ : Γ} (x : D γ) : Data.read (Sum.inl x : D γ ⊕ E γ) = fun k => pair 0 (Data.read x k) := rfl
  have read_inr {γ : Γ} (x : E γ) : Data.read (Sum.inr x : D γ ⊕ E γ) = fun k => pair 1 (Data.read x k) := rfl
  let repair (γ : Γ) (t : Table) (k : ℕ) := if left (t.get 0) = 0 ∧ Nonempty (D γ) ∨ ¬ Nonempty (E γ)
    then pair 0 (fix γ t.rights.get k) else pair 1 (fix' γ t.rights.get k)
  refine ⟨⟨_, (Tame.const 1).pairBound (hb.add hb'), ?_⟩, (yes.or yes').congr fun _ => nonempty_sum,
    (no.and no').congr fun _ => nonempty_sum.not.trans not_or, fun γ t => repair γ ⟨t⟩, ?_, ?_, fun γ t some => ?_⟩
  · rintro γ B fits (x | x) k
    exacts [pair_le_pairBound (Nat.zero_le 1) ((le γ B fits x k).trans (Nat.le_add_right _ _)),
      pair_le_pairBound le_rfl ((le' γ B fits x k).trans (Nat.le_add_left _ _))]
  · show Reads m _ fun x : (Γ × Table) × ℕ => repair x.1.1 x.1.2 x.2
    checkable
  · rintro γ (x | x) <;> have some := Nonempty.intro x <;>
      simp only [repair, Table.rights, read_inl, read_inr, left_pair, right_pair, keeps, keeps', some] <;> simp
  · rw [nonempty_sum] at some
    simp only [repair]
    split_ifs with first
    · exact (valid γ (Table.rights ⟨t⟩).get (by tauto)).elim fun x eq => ⟨.inl x, by rw [eq, read_inl]⟩
    · exact (valid' γ (Table.rights ⟨t⟩).get (by tauto)).elim fun x eq => ⟨.inr x, by rw [eq, read_inr]⟩

/-- An array is repaired entry by entry. Here `fix` repairs the entry with a given key. -/
theorem array [∀ γ, Word (ι γ)] {A : ∀ γ, ι γ → Type} [∀ γ i, Data (A γ i)] {b : ℕ → ℕ → ℕ} (hb : Tame b)
    (le : ∀ γ B, Below B γ → ∀ i (x : A γ i), Below (b (logOrder γ) B) x)
    (yes : Checks m (fun _ => 0) fun γ => ∀ i, Nonempty (A γ i))
    (no : Checks m (fun _ => 0) fun γ => ¬ ∀ i, Nonempty (A γ i))
    (fix : ∀ γ, ι γ → (ℕ → ℕ) → ℕ → ℕ) (keeps : ∀ γ i (x : A γ i), fix γ i (Data.read x) = Data.read x)
    (valid : ∀ γ i t, Nonempty (A γ i) → ∃ x : A γ i, fix γ i t = Data.read x)
    (hfix : Reads m (fun _ => 0) fun x : (Γ × Table) × ℕ =>
      Data.read (fun i => fix x.1.1 i (x.1.2.entry (key i)).get (right x.2)) x.2) :
    Guessable m fun γ => ∀ i, A γ i := by
  have words {γ : Γ} (f : ∀ i, A γ i) (k : ℕ) : Data.read (fun i => Data.read (f i) (right k)) k = Data.read f k := rfl
  refine ⟨⟨b, hb, fun γ B fits f k => ?_⟩, yes.congr fun _ => Classical.nonempty_pi,
    no.congr fun _ => Classical.nonempty_pi.not,
    fun γ t k => Data.read (fun i => fix γ i (Table.entry ⟨t⟩ (key i)).get (right k)) k, hfix, fun γ f => ?_,
    fun γ t ⟨f⟩ => ?_⟩
  · by_cases found : ∃ i : ι γ, key i = left k
    · exact found.elim fun i eq => (read_pi f eq).trans_le (le γ B fits i _ _)
    · exact (read_pi_of_invalid f found).trans_le (Nat.zero_le _)
  · simp only [Table.entry, fun (i : ι γ) k => read_pi f (left_pair (key i) k).symm, right_pair, keeps, words]
  · choose g eq using fun i => valid γ i (Table.entry ⟨t⟩ (key i)).get ⟨f i⟩
    exact ⟨g, by simp only [eq, words]⟩

/-- A short array whose entries have different types. -/
@[checkable] theorem dependent_pi [∀ γ, Word (ι γ)] {A : ∀ γ, ι γ → Type} [∀ γ i, Data (A γ i)] (hι : Guessable m ι)
    (list : Enumerated m n ι) (few : AtMost m (fun _ => 0) n) (hA : Guessable m fun x : Σ γ, ι γ => A x.1 x.2) :
    Guessable m fun γ => ∀ i, A γ i := by
  obtain ⟨⟨b, hb, le⟩, yes, no, fix, hfix, keeps, valid⟩ := hA
  obtain ⟨a, ha, le'⟩ := hι.short
  exact array (hb.comp (Tame.input.pairBound ha)) (fun γ B fits i => le ⟨γ, i⟩ _ (fits.prod (le' γ B fits i)))
    (.forall_few list few yes) ((Checks.exists hι no).congr fun _ => not_forall) (fun γ i => fix ⟨γ, i⟩)
    (fun γ i => keeps ⟨γ, i⟩) (fun γ i => valid ⟨γ, i⟩) (by checkable)

@[checkable] theorem pi [∀ γ, Word (ι γ)] (hι : Guessable m ι) (hD : Guessable m D) :
    Guessable m fun γ => ι γ → D γ := by
  obtain ⟨⟨b, hb, le⟩, yes, no, fix, hfix, keeps, valid⟩ := hD
  exact array hb (fun γ B fits _ => le γ B fits) ((hι.empty.imp yes).congr fun _ => Nonempty.imp.symm)
    ((hι.nonempty.and no).congr fun _ => Nonempty.imp.symm.not.trans Classical.not_imp) (fun γ _ => fix γ)
    (fun γ _ => keeps γ) (fun γ _ => valid γ) (by checkable)

@[checkable] theorem pi_nat (hD : Guessable m D) : Guessable m fun γ => ℕ → D γ := by
  obtain ⟨⟨b, hb, le⟩, yes, no, fix, hfix, keeps, valid⟩ := hD
  refine array (ι := fun _ => ℕ) hb (fun γ B fits _ => le γ B fits) (yes.congr fun _ => forall_const _)
    (no.congr fun _ => (forall_const _).not) (fun γ _ => fix γ) (fun γ _ => keeps γ) (fun γ _ => valid γ) ?_
  exact Reads.congr (f := fun x : (Γ × Table) × ℕ => fix x.1.1 (x.1.2.entry (left x.2)).get (right x.2)) (by checkable)
    fun x => read_pi _ (i := left x.2) rfl

@[checkable] theorem matrix [∀ γ, Word (ι γ)] [∀ γ, Word (E γ)] (hι : Guessable m ι) (hE : Guessable m E)
    (hD : Guessable m D) : Guessable m fun γ => Matrix (ι γ) (E γ) (D γ) := hι.pi (hE.pi hD)

@[checkable] theorem matrix_nat (hD : Guessable m D) : Guessable m fun γ => Matrix ℕ ℕ (D γ) := hD.pi_nat.pi_nat

end Guessable

end RigidMatrices
