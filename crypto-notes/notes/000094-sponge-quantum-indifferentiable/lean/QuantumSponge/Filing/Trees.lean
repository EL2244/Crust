import QuantumSponge.Iteration
import Shared.Quantum.Permutation.Databases

/-! # The tree in a database (Definition 9.1 and Lemma 9.2) -/

noncomputable section
namespace QuantumSponge.Setting
open Finset Shared.Quantum
variable {Φ Z M Ω X G : Type} (S : Setting Φ Z M Ω X G)

/-- With the entries of `I`, the path `p` leads to the state `s`. -/
inductive Reaches (I : Finset (Ω × X)) : List M → X → Prop
  | nil : Reaches I [] S.iv
  | snoc {p s m w} : Reaches I p s → p ++ [m] ∈ S.paths → (S.input s m, w) ∈ I → Reaches I (p ++ [m]) w

/-- `x` is the input that extends the path `p` by the block `m`. -/
def Leads (I : Finset (Ω × X)) (p : List M) (m : M) (x : Ω) : Prop :=
  p ++ [m] ∈ S.paths ∧ ∃ s, S.Reaches I p s ∧ S.input s m = x

/-- The set X(I) of the paper. -/
def OnTree (I : Finset (Ω × X)) (x : Ω) : Prop := ∃ p m, S.Leads I p m x

/-- A database without an inner collision. -/
structure Good (I : Finset (Ω × X)) : Prop where
  isDatabase : S.prim.IsDatabase I
  distinct : ∀ {p s p' s'}, S.Reaches I p s → S.Reaches I p' s' → ¬S.Terminal p → ¬S.Terminal p' → S.inner s = S.inner s' → p = p'

variable {S} {I J : Finset (Ω × X)} {p p' : List M} {m m' : M} {s s' w w' : X} {x x' : Ω}

theorem ne_nil_of_mem (h : p ∈ S.paths) : p ≠ [] := fun e => S.nil_notMem (e ▸ h)

theorem reaches_nil : S.Reaches I [] s ↔ s = S.iv := by
  refine ⟨fun h => ?_, fun e => e ▸ .nil⟩
  generalize e : ([] : List M) = p at h
  cases h
  exacts [rfl, by simp at e]

theorem reaches_snoc : S.Reaches I (p ++ [m]) w ↔ ∃ x, S.Leads I p m x ∧ (x, w) ∈ I := by
  refine ⟨fun h => ?_, fun ⟨_, ⟨hp, _, hs, e⟩, mem⟩ => .snoc hs hp (e ▸ mem)⟩
  generalize e : p ++ [m] = q at h
  cases h with
  | nil => simp at e
  | snoc hs hp mem =>
    obtain ⟨rfl, block⟩ := List.append_inj' e rfl
    cases block
    exact ⟨_, ⟨hp, _, hs, rfl⟩, mem⟩

theorem Reaches.mem (h : S.Reaches I p s) : p = [] ∨ p ∈ S.paths := by
  cases h with
  | nil => exact .inl rfl
  | snoc _ hp _ => exact .inr hp

/-- **Lemma 9.2(a).** Entries off the tree of `J` add nothing to it. -/
theorem Reaches.of_onTree (h : S.Reaches I p s) (old : ∀ e ∈ I, S.OnTree J e.1 → e ∈ J) : S.Reaches J p s := by
  induction h with
  | nil => exact .nil
  | snoc _ hp mem ih => exact .snoc ih hp (old _ mem ⟨_, _, hp, _, ih, rfl⟩)

theorem Reaches.mono (h : S.Reaches J p s) (sub : J ⊆ I) : S.Reaches I p s := h.of_onTree fun _ he _ => sub he

theorem Leads.mono (h : S.Leads J p m x) (sub : J ⊆ I) : S.Leads I p m x := ⟨h.1, h.2.imp fun _ h => ⟨h.1.mono sub, h.2⟩⟩

theorem OnTree.mono (h : S.OnTree J x) (sub : J ⊆ I) : S.OnTree I x := h.imp fun _ h => h.imp fun _ h => h.mono sub

theorem Good.mono (h : S.Good I) (sub : J ⊆ I) : S.Good J :=
  ⟨h.isDatabase.mono sub, fun hs hs' => h.distinct (hs.mono sub) (hs'.mono sub)⟩

theorem output_unique (hI : S.prim.IsDatabase I) (h : (x, w) ∈ I) (h' : (x, w') ∈ I) : w = w' := by
  rw [← S.prim.entry_forward (S.prim.point_forward x)] at h h'
  exact hI.answer_unique h h'

theorem Reaches.unique (hI : S.prim.IsDatabase I) (h : S.Reaches I p s) (h' : S.Reaches I p s') : s = s' := by
  induction h generalizing s' with
  | nil => exact (reaches_nil.1 h').symm
  | snoc _ _ mem ih =>
    obtain ⟨_, ⟨-, _, hs, rfl⟩, mem'⟩ := reaches_snoc.1 h'
    exact output_unique hI mem (ih hs ▸ mem')

theorem Leads.input_unique (hI : S.prim.IsDatabase I) (h : S.Leads I p m x) (h' : S.Leads I p m x') : x = x' := by
  obtain ⟨-, _, hs, rfl⟩ := h
  obtain ⟨-, _, hs', rfl⟩ := h'
  rw [hs.unique hI hs']

/-- An input determines its path through its inner part, and then its block. -/
theorem Good.edge_unique (hI : S.Good I) (h : S.Leads I p m x) (h' : S.Leads I p' m' x) : p = p' ∧ m = m' := by
  obtain ⟨hp, s, hs, rfl⟩ := h
  obtain ⟨hp', s', hs', e⟩ := h'
  obtain rfl := hI.distinct hs hs' (S.parent_not_terminal hp) (S.parent_not_terminal hp')
    (by rw [← S.innerOfInput_input s m, ← e, S.innerOfInput_input])
  obtain rfl := hs.unique hI.isDatabase hs'
  exact ⟨rfl, (S.input_injective s e).symm⟩

variable [DecidableEq Ω] [DecidableEq X]

/-- **Lemma 9.2(b).** A new entry on the tree that leads no further adds one path. -/
theorem Good.reaches_insert (hJ : S.Good J) (hx : S.Leads J p m x)
    (stops : ∀ m' w', p ++ [m] ++ [m'] ∈ S.paths → (S.input w m', w') ∉ insert (x, w) J)
    (h : S.Reaches (insert (x, w) J) p' s') : S.Reaches J p' s' ∨ p' = p ++ [m] ∧ s' = w := by
  induction h with
  | nil => exact .inl .nil
  | snoc _ hp mem ih =>
    rcases ih with old | ⟨rfl, rfl⟩
    · rcases mem_insert.1 mem with e | mem
      · obtain ⟨rfl, rfl⟩ := hJ.edge_unique hx ⟨hp, _, old, congrArg Prod.fst e⟩
        exact .inr ⟨rfl, congrArg Prod.snd e⟩
      · exact .inl (.snoc old hp mem)
    · exact (stops _ _ hp mem).elim

variable (S) in
open Classical in
/-- The inner parts of the states of the tree, and of the inputs of the other entries. -/
def innerParts (J : Finset (Ω × X)) : Finset G :=
  insert (S.inner S.iv) (J.image fun e => if S.OnTree J e.1 then S.inner e.2 else S.innerOfInput e.1)

omit [DecidableEq Ω] [DecidableEq X] in
theorem card_innerParts_le : #(S.innerParts J) ≤ #J + 1 := by
  classical
  exact (card_insert_le _ _).trans (Nat.succ_le_succ card_image_le)

omit [DecidableEq Ω] [DecidableEq X] in
theorem Reaches.inner_mem (h : S.Reaches J p s) : S.inner s ∈ S.innerParts J := by
  classical
  cases h with
  | nil => exact mem_insert_self _ _
  | snoc hs hp mem => exact mem_insert_of_mem (mem_image.2 ⟨_, mem, ite_eq_left ⟨_, _, hp, _, hs, rfl⟩⟩)

/-- **Lemma 9.2(c).** An answer with a new inner part leads no further, and keeps the database good. -/
theorem Good.insert_fresh (hJ : S.Good J) (hx : S.Leads J p m x) (hI : S.prim.IsDatabase (insert (x, w) J))
    (fresh : S.inner w ∉ S.innerParts J) :
    S.Good (insert (x, w) J) ∧ ∀ m' w', ¬S.Reaches (insert (x, w) J) (p ++ [m] ++ [m']) w' := by
  classical
  have onTree {y} (h : S.OnTree J y) : S.innerOfInput y ∈ S.innerParts J := by
    obtain ⟨_, _, -, _, hs, rfl⟩ := h
    rw [S.innerOfInput_input]
    exact hs.inner_mem
  have inputs (e) (he : e ∈ insert (x, w) J) : S.innerOfInput e.1 ∈ S.innerParts J := by
    by_cases on : S.OnTree J e.1
    · exact onTree on
    · have old : e ∈ J := (mem_insert.1 he).resolve_left fun new => on (new ▸ ⟨p, m, hx⟩)
      exact mem_insert_of_mem (mem_image.2 ⟨e, old, ite_eq_right on⟩)
  have stops (m' w') : (S.input w m', w') ∉ insert (x, w) J := fun mem => fresh (S.innerOfInput_input w m' ▸ inputs _ mem)
  refine ⟨⟨hI, fun h h' ht ht' e => ?_⟩, fun m' w' h => ?_⟩
  · rcases hJ.reaches_insert hx (fun _ _ _ => stops _ _) h with old | ⟨hp, hs⟩ <;>
      rcases hJ.reaches_insert hx (fun _ _ _ => stops _ _) h' with old' | ⟨hp', hs'⟩
    · exact hJ.distinct old old' ht ht' e
    · exact (fresh (by rw [← hs', ← e]; exact old.inner_mem)).elim
    · exact (fresh (by rw [← hs, e]; exact old'.inner_mem)).elim
    · rw [hp, hp']
  · obtain ⟨_, ⟨-, s, hs, rfl⟩, mem⟩ := reaches_snoc.1 h
    obtain rfl := hs.unique hI (reaches_snoc.2 ⟨x, hx.mono (subset_insert _ _), mem_insert_self _ _⟩)
    exact stops _ _ mem

end QuantumSponge.Setting
