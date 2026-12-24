import OneKey.Game.PartialPerm
import Shared.Cryptography.Definitions.Queries

/-!
# What a distinguisher has seen

A world is a family of permutations. The history of a distinguisher lists its queries with their answers, the newest first,
and leaves out those whose answer it already had. The paper's sets `Q(σ)` and `Q⁺(σ)` are read off the history.
-/

namespace OneKey
open Cryptography Equiv Finset

/-- The permutations that the distinguisher can query. In the ideal world they are uniform and independent. -/
abbrev World (ι X : Type) := ι → Perm X

/-- A letter names one of the permutations (`true`) or its inverse (`false`). -/
abbrev Letter (ι : Type) := ι × Bool

/-- One query, with its answer. -/
@[ext] structure Step (ι X : Type) where
  letter : Letter ι
  query : X
  answer : X
  deriving DecidableEq

/-- Queries with their answers, the newest first. -/
abbrev History (ι X : Type) := List (Step ι X)

variable {ι X α : Type}

/-- The letter of the inverse permutation. -/
def Letter.inv (σ : Letter ι) : Letter ι := (σ.1, !σ.2)

@[simp] theorem Letter.inv_inv (σ : Letter ι) : σ.inv.inv = σ := by simp [Letter.inv]

@[simp] theorem Letter.inv_fst (σ : Letter ι) : σ.inv.1 = σ.1 := rfl

theorem Letter.inv_ne (σ : Letter ι) : σ.inv ≠ σ := fun h => by simpa [Letter.inv] using congrArg Prod.snd h

theorem Letter.fst_eq_iff {σ τ : Letter ι} : τ.1 = σ.1 ↔ τ = σ ∨ τ = σ.inv := by
  obtain ⟨i, _ | _⟩ := σ <;> obtain ⟨j, _ | _⟩ := τ <;> simp [Letter.inv]

/-- The permutation that a letter denotes. -/
def World.perm (ω : World ι X) (σ : Letter ι) : Perm X := if σ.2 then ω σ.1 else (ω σ.1).symm

@[simp] theorem World.perm_inv (ω : World ι X) (σ : Letter ι) : ω.perm σ.inv = (ω.perm σ).symm := by
  obtain ⟨i, _ | _⟩ := σ <;> simp [World.perm, Letter.inv]

/-- A world as an oracle. -/
def World.answers (ω : World ι X) (q : ι × Bool × X) : X := ω.perm (q.1, q.2.1) q.2.2

/-- The sum over a history of a function of each step and of the steps before it. -/
noncomputable def sumAlong {M : Type} [AddCommMonoid M] (F : History ι X → Step ι X → M) : History ι X → M
  | [] => 0
  | s :: past => F past s + sumAlong F past

variable [DecidableEq ι] [DecidableEq X]

/-- `D` makes at most `budget i` queries to permutation `i` and its inverse together. -/
def Within (D : QueryAlg (ι × Bool × X) X α) (budget : ι → ℕ) : Prop :=
  ∀ i, D.CostsAtMost (fun q => if q.1 = i then 1 else 0) (budget i)

/-- `Q⁺(σ)`: the entries of `σ` that were obtained by sending their input to `σ`. -/
def forward (h : History ι X) (σ : Letter ι) : Finset (X × X) :=
  {s ∈ h.toFinset | s.letter = σ}.image fun s => (s.query, s.answer)

/-- `Q(σ)`: all the known entries of `σ`. -/
def table (h : History ι X) (σ : Letter ι) : Finset (X × X) := forward h σ ∪ (forward h σ.inv).image Prod.swap

/-- The possible answers to a new query to `σ`. -/
def free [Fintype X] (h : History ι X) (σ : Letter ι) : Finset X := (outputs (table h σ))ᶜ

/-- Run `D` in the world `ω`, and add to the history the queries that tell it something new. -/
def extend (ω : World ι X) : QueryAlg (ι × Bool × X) X α → History ι X → History ι X
  | .ret _, h => h
  | .ask (i, d, x) next, h =>
    extend ω (next (ω.perm (i, d) x)) (if x ∈ inputs (table h (i, d)) then h else ⟨(i, d), x, ω.perm (i, d) x⟩ :: h)

/-- The history of `D` in the world `ω`. -/
def history (D : QueryAlg (ι × Bool × X) X α) (ω : World ι X) : History ι X := extend ω D []

/-- The answers in `h` are those of `ω`. -/
def Consistent (ω : World ι X) (h : History ι X) : Prop := ∀ s ∈ h, ω.perm s.letter s.query = s.answer

/-- No query in the history asks for an entry that was already known. -/
def Irredundant : History ι X → Prop
  | [] => True
  | s :: past => s.query ∉ inputs (table past s.letter) ∧ Irredundant past

/-- The number of queries to permutation `i` and its inverse. -/
def used (h : History ι X) (i : ι) : ℕ := h.countP fun s => s.letter.1 = i

variable {h past : History ι X} {σ : Letter ι} {e : X × X} {ω : World ι X} {s : Step ι X}

theorem mem_forward : e ∈ forward h σ ↔ ⟨σ, e.1, e.2⟩ ∈ h := by
  simp only [forward, mem_image, mem_filter, List.mem_toFinset]
  exact ⟨by rintro ⟨s, ⟨hs, rfl⟩, rfl⟩; exact hs, fun hs => ⟨_, ⟨hs, rfl⟩, rfl⟩⟩

theorem mem_table_iff_forward : e ∈ table h σ ↔ e ∈ forward h σ ∨ e.swap ∈ forward h σ.inv := by
  rw [table, mem_union, mem_image]
  exact or_congr_right ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun ha => ⟨_, ha, rfl⟩⟩

theorem mem_table : e ∈ table h σ ↔ ⟨σ, e.1, e.2⟩ ∈ h ∨ ⟨σ.inv, e.2, e.1⟩ ∈ h := by
  rw [mem_table_iff_forward, mem_forward, mem_forward]
  rfl

theorem mem_table_inv : e ∈ table h σ.inv ↔ e.swap ∈ table h σ := by
  rw [mem_table, mem_table, Letter.inv_inv]
  exact or_comm

theorem table_mono (sub : past ⊆ h) : table past σ ⊆ table h σ := fun _ he =>
  mem_table.2 ((mem_table.1 he).imp (@sub _) (@sub _))

@[simp] theorem table_nil : table ([] : History ι X) σ = ∅ := by
  ext e
  simp [mem_table]

theorem used_cons (i : ι) : used (s :: h) i = used h i + if s.letter.1 = i then 1 else 0 := by
  simp [used, List.countP_cons]

theorem card_table_le_used (h : History ι X) (σ : Letter ι) : #(table h σ) ≤ used h σ.1 := by
  let l := (h.filter fun s => s.letter.1 = σ.1).map fun s =>
    if s.letter = σ then (s.query, s.answer) else (s.answer, s.query)
  have : table h σ ⊆ l.toFinset := fun e he => by
    rw [List.mem_toFinset, List.mem_map]
    rcases mem_table.1 he with hs | hs <;> exact ⟨_, List.mem_filter.2 ⟨hs, by simp⟩, by simp [σ.inv_ne]⟩
  exact (card_le_card this).trans ((List.toFinset_card_le l).trans (by simp [l, used, List.countP_eq_length_filter]))

theorem Consistent.contains (c : Consistent ω h) (σ : Letter ι) : Contains (ω.perm σ) (table h σ) := fun e he => by
  rcases mem_table.1 he with hs | hs
  · exact c _ hs
  · have := c _ hs
    rw [World.perm_inv, symm_apply_eq] at this
    exact this.symm

theorem Consistent.extend (c : Consistent ω h) (D : QueryAlg (ι × Bool × X) X α) : Consistent ω (extend ω D h) := by
  induction D generalizing h with
  | ret => exact c
  | ask q next ih =>
    refine ih _ ?_
    split_ifs
    exacts [c, List.forall_mem_cons.2 ⟨rfl, c⟩]

theorem Irredundant.extend (c : Irredundant h) (ω : World ι X) (D : QueryAlg (ι × Bool × X) X α) :
    Irredundant (extend ω D h) := by
  induction D generalizing h with
  | ret => exact c
  | ask q next ih =>
    refine ih _ ?_
    split_ifs with new
    exacts [c, ⟨new, c⟩]

theorem subset_extend (ω : World ι X) (D : QueryAlg (ι × Bool × X) X α) (h : History ι X) : h ⊆ extend ω D h := by
  induction D generalizing h with
  | ret => exact List.Subset.refl h
  | ask q next ih =>
    refine List.Subset.trans ?_ (ih _ _)
    split_ifs <;> simp

/-- The history loses nothing by leaving out the redundant queries. -/
theorem Consistent.mem_table_extend (c : Consistent ω h) {D : QueryAlg (ι × Bool × X) X α} {i : ι} {d : Bool} {x : X}
    (asked : (i, d, x) ∈ D.asked ω.answers) : (x, ω.perm (i, d) x) ∈ table (OneKey.extend ω D h) (i, d) := by
  induction D generalizing h with
  | ret => cases asked
  | ask q next ih =>
    obtain rfl | later := List.mem_cons.1 asked
    · rw [OneKey.extend]
      refine table_mono (subset_extend _ _ _) ?_
      split_ifs with old
      exacts [(c.contains _).mem_of_mem_inputs old, mem_table.2 (.inl List.mem_cons_self)]
    · refine ih _ ?_ later
      split_ifs
      exacts [c, List.forall_mem_cons.2 ⟨rfl, c⟩]

theorem used_extend_le {D : QueryAlg (ι × Bool × X) X α} {i : ι} {m : ℕ}
    (hD : D.CostsAtMost (fun q => if q.1 = i then 1 else 0) m) : used (extend ω D h) i ≤ used h i + m := by
  induction D generalizing h m with
  | ret => exact Nat.le_add_right _ _
  | ask q next ih =>
    have paid := hD.1
    refine (ih _ (hD.2 _)).trans ?_
    split
    · omega
    · simp only [used_cons] at paid ⊢
      omega

variable {D : QueryAlg (ι × Bool × X) X α} {budget : ι → ℕ}

theorem consistent_history (D : QueryAlg (ι × Bool × X) X α) (ω : World ι X) : Consistent ω (history D ω) :=
  Consistent.extend (h := []) (by simp [Consistent]) D

theorem irredundant_history (D : QueryAlg (ι × Bool × X) X α) (ω : World ι X) : Irredundant (history D ω) :=
  Irredundant.extend (h := []) trivial ω D

theorem Within.used_le (hD : Within D budget) (ω : World ι X) (i : ι) : used (history D ω) i ≤ budget i :=
  (used_extend_le (hD i)).trans_eq (Nat.zero_add _)

theorem Within.card_table_le (hD : Within D budget) (ω : World ι X) (σ : Letter ι) :
    #(table (history D ω) σ) ≤ budget σ.1 :=
  (card_table_le_used _ σ).trans (hD.used_le ω σ.1)

end OneKey
