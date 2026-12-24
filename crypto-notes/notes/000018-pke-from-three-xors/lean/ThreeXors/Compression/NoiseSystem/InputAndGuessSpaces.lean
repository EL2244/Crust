import ThreeXors.Compression.Encoding.NoiseSystemRequirements
import ThreeXors.Compression.NoiseSpaces.FeasibilityOfParts
import ThreeXors.ThinTables.Tables.SubspacesAndPublicSeeds

/-! # The spaces of the inputs and the guesses

Steps 1 and 2 in the proof of Theorem 28.1. The spaces of the encoding are spanned by families of sets of atoms: Σ by
single output grids, Γ by two output grids, and V by input terms. A product of such spaces is spanned by unions of these
sets, so (Cofactors) and (Range) come down to counting output grids (`mul_onPart_le`, `mul_le_U`). The same families
give the base data of the two noises. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Noise

open Finset Keys BiasedNoise

variable {Nd : Type} {C : Codes} {X A : Type} [Fintype X] [DecidableEq X] [DecidableEq A]

namespace Ground
variable (w : Ground Nd C X A)

/-- The space Sp S: the sum of the spaces of tables that are blind to the set of a member of `S`. -/
def spanOf (S : Set (Finset A)) : Keys.Sub X := ⨆ θ ∈ S, Bl (w.meet θ)

/-- The source has neither a color nor a flag. -/
def NeutralSource (v : Src C) : Prop := (∀ c, ¬w.Chain c v) ∧ w.codes.own v = none

variable {w} {S S' S'' : Set (Finset A)}

omit [DecidableEq A] in
/-- The literals of such a source are neutral. -/
theorem NeutralSource.neutral {v : Src C} (h : w.NeutralSource v) {l : Lit Nd C} (e : source l = some v) :
    w.Neutral l := fun c =>
  ⟨fun ⟨_, e', h'⟩ => h.1 c (Option.some.inj (e'.symm.trans e) ▸ h'), by simp [HasFlag, flagOf, e, h.2]⟩

omit [DecidableEq A] in
/-- A table lies in Sp S if it is blind to a window that contains the set of a member of `S`. -/
theorem le_spanOf {θ : Finset A} (h : θ ∈ S) {W : Finset X} (hW : w.meet θ ⊆ W) : Bl W ≤ w.spanOf S :=
  le_iSup₂_of_le θ h (Bl_antitone hW)

omit [DecidableEq A] in
theorem spanOf_mono (h : S ⊆ S') : w.spanOf S ≤ w.spanOf S' := biSup_mono h

/-- A product of two such spaces is spanned by the unions of their members, because a product is blind to the
intersection of two windows. -/
theorem spanOf_mul_le (h : ∀ θ ∈ S, ∀ θ' ∈ S', θ ∪ θ' ∈ S'') : w.spanOf S * w.spanOf S' ≤ w.spanOf S'' := by
  simp only [spanOf, Submodule.iSup_mul, Submodule.mul_iSup]
  exact iSup₂_le fun θ' h' => iSup₂_le fun θ hθ => Bl_mul_le.trans (le_spanOf (h θ hθ θ' h') meet_union.subset)

omit [DecidableEq A] in
/-- These spaces are closed under fixing coordinates, as (Closure) asks. -/
theorem comp_piecewise_mem_spanOf {f : Table X} (hf : f ∈ w.spanOf S) (D : Finset X) (y : X → F2) :
    (fun x => f (D.piecewise y x)) ∈ w.spanOf S :=
  (show w.spanOf S ≤ (w.spanOf S).comap (LinearMap.funLeft F2 F2 fun x => D.piecewise y x) from
    iSup₂_le fun _ hθ _ hg => le_spanOf hθ subset_union_right (Bl.comp_piecewise hg D y)) hf

end Ground

/-- The neutral sources that a noise system needs besides its configuration: the bipartitions r and q for its two cuts,
and the sources from which the windows of the coins are made. -/
structure Extras (w : Ground Nd C X A) : Type where
  /-- The bipartition r, which defines H, and the bipartition q, which defines C₁. -/
  (row fst : C.Plain)
  row_ne : row ≠ fst
  free_row : w.NeutralSource (.inr (.inl row))
  free_fst : w.NeutralSource (.inr (.inl fst))
  /-- The sources of the coins. -/
  Co : Src C → Prop
  free_co : ∀ v, Co v → w.NeutralSource v
  not_co_row : ¬Co (.inr (.inl row))
  not_co_fst : ¬Co (.inr (.inl fst))
  /-- A base datum has room for a term of the coins and a literal of each bipartition. -/
  le_nP : w.n₀ + 2 ≤ w.nP

namespace Extras
variable {w : Ground Nd C X A} (t : Extras w)

/-- The set H of the coordinates that give the row of a cell program. -/
noncomputable def rows : Finset X := w.sys.real (.plain true t.row)

/-- The first part C₁ of the cut in the hybrid argument. -/
noncomputable def part : Finset X := w.sys.real (.plain true t.fst)

/-- The literal q_j, for which D_j is the space of the tables blind to its set. -/
def blindLit (j : Fin 2) : Lit Nd C := .plain (j = 1) t.fst

/-- A consistent term of at most n₀ nodes and literals of the sources of the coins. -/
def IsCoinTerm (T : Finset (Lit Nd C)) : Prop := Fresh (fun l => ∃ v, source l = some v ∧ t.Co v) w.n₀ T

/-- An input term is empty, or is the literal of H, or is the literal of the complement of H together with a term of the
coins. -/
def IsInputTerm (L : Finset (Lit Nd C)) : Prop :=
  L = ∅ ∨ L = {.plain true t.row} ∨ ∃ T, t.IsCoinTerm T ∧ L = insert (.plain false t.row) T

/-- The family 𝔚_r of the unions of an input term with at most `r` output grids of the sheet 1. The space V of the
inputs is spanned by 𝔚₀. -/
def words (r : ℕ) : Set (Finset A) := {θ | ∃ F L, w.Terminals true r F ∧ t.IsInputTerm L ∧ θ = F ∪ L.image w.lit}

/-- The family 𝔓_j, which spans the space Π_j of the cofactors that the noise `j` absorbs. -/
def cofs (j : Fin 2) : Set (Finset A) := (· ∪ {w.lit (t.blindLit j)}) '' t.words 5

variable {t} {r r' : ℕ} {θ : Finset A} {j : Fin 2} {L : Finset (Lit Nd C)}

/-- An input term together with q_j is a consistent term of at most n_P neutral literals. -/
theorem IsInputTerm.neutral_term (h : t.IsInputTerm L) (j : Fin 2) :
    w.Term w.Neutral w.nP (L.image w.lit ∪ {w.lit (t.blindLit j)}) := by
  have ne := t.row_ne
  have row (s) : w.Neutral (.plain s t.row) := t.free_row.neutral rfl
  have fst : w.Neutral (t.blindLit j) := t.free_fst.neutral rfl
  -- Go through the three kinds of input terms. The two bipartitions and the coins have different sources, so their
  -- literals do not conflict.
  have spec : (∀ l ∈ insert (t.blindLit j) L, w.Neutral l) ∧ NoClash (insert (t.blindLit j) L) ∧ #L ≤ w.n₀ + 1 := by
    rcases h with rfl | rfl | ⟨T, hT, rfl⟩
    · simp [fst]
    · exact ⟨by simp [row, fst], noClash_pair.2 fun c => ne c.1.symm, by simp⟩
    · have free {s y} (hy : ¬t.Co (.inr (.inl y))) (l) (hl : l ∈ T) : ¬(Lit.plain s y).Clash l := fun c => by
        rcases hT.mem l hl with ⟨_, rfl⟩ | ⟨v, e, hv⟩
        exacts [c, hy (Option.some.inj (e.symm.trans (source_eq_of_clash c).symm) ▸ hv)]
      refine ⟨forall_mem_insert .. |>.2 ⟨fst, forall_mem_insert .. |>.2 ⟨row _, fun l hl => ?_⟩⟩, ?_,
        (card_insert_le _ _).trans (Nat.succ_le_succ hT.card_le)⟩
      · rcases hT.mem l hl with ⟨ν, rfl⟩ | ⟨v, e, hv⟩
        exacts [Ground.neutral_node ν, (t.free_co v hv).neutral e]
      · exact noClash_insert.2 ⟨noClash_insert.2 ⟨hT.noClash, free t.not_co_row⟩,
          forall_mem_insert .. |>.2 ⟨fun c => ne c.1.symm, free t.not_co_fst⟩⟩
  -- Regard the literals as atoms.
  rw [union_comm, ← insert_eq, ← image_insert]
  refine ⟨fun a ha => ?_, fun l l' hl hl' => spec.2.1 l ?_ l' ?_,
    card_image_le.trans ((card_insert_le _ _).trans ((Nat.succ_le_succ spec.2.2).trans t.le_nP))⟩
  · obtain ⟨l, hl, rfl⟩ := mem_image.1 ha
    exact ⟨l, rfl, spec.1 l hl⟩
  exacts [w.lit_inj.mem_finset_image.1 hl, w.lit_inj.mem_finset_image.1 hl']

/-- The members of 𝔚_r are feasible for r ≤ 16, so their sets are large. -/
theorem feasible_of_word (h : θ ∈ t.words r) (hr : r ≤ 16) : w.Feasible θ := by
  obtain ⟨F, L, hF, hL, rfl⟩ := h
  refine ⟨L.image w.lit, fun c => bif c then F else ∅, by simp [union_comm], (hL.neutral_term 0).mono subset_union_left
    (fun l hl c => (hl c).1) (by simp only [Ground.κ₀]; omega), ?_⟩
  rintro (_ | _)
  exacts [Ground.real_empty, w.real_terminal _ _ (hF.card_le.trans hr) hF.of]

theorem mem_words_of_isInputTerm (h : t.IsInputTerm L) : L.image w.lit ∈ t.words r :=
  ⟨∅, L, .empty, h, (empty_union _).symm⟩

theorem empty_mem_words : ∅ ∈ t.words r :=
  ⟨∅, ∅, .empty, .inl rfl, by simp⟩

/-- A set of at most `r` output grids lies in 𝔚_r, with the empty input term. -/
theorem mem_words_of_terminals (h : w.Terminals true r θ) (hr : r ≤ r') : θ ∈ t.words r' :=
  ⟨θ, ∅, ⟨h.of, h.card_le.trans hr⟩, .inl rfl, by simp⟩

theorem words_mono (h : r ≤ r') : t.words r ⊆ t.words r' := fun _ ⟨F, L, hF, hL⟩ =>
  ⟨F, L, ⟨hF.of, hF.card_le.trans h⟩, hL⟩

variable (t)

/-- The base datum (0, {{q_j}}, 𝔓_j) of the first specification of the noise `j`. -/
def baseA (j : Fin 2) : Base w where
  me := false
  KK := {{w.lit (t.blindLit j)}}
  PP := t.cofs j
  cover P hP K₁ h₁ K₂ h₂ K₃ h₃ := by
    obtain ⟨_, ⟨F, L, hF, hL, rfl⟩, sub⟩ : ∃ θ ∈ t.words 5, P ⊆ θ ∪ {w.lit (t.blindLit j)} :=
      hP.elim (fun e => ⟨∅, empty_mem_words, e.subset.trans (empty_subset _)⟩) fun ⟨θ, hθ, e⟩ => ⟨θ, hθ, e.superset⟩
    have key (K) (h : K ∈ insert ∅ ({{w.lit (t.blindLit j)}} : Set (Finset A))) : K ⊆ {w.lit (t.blindLit j)} := by
      rcases h with rfl | rfl <;> simp
    refine ⟨F, _, ?_, ⟨hF.of, hF.card_le.trans (by omega)⟩, hL.neutral_term j⟩
    rw [← union_assoc]
    exact union_subset (union_subset (union_subset sub ((key _ h₁).trans subset_union_right))
      ((key _ h₂).trans subset_union_right)) ((key _ h₃).trans subset_union_right)

/-- The base datum (1, ∅, {{q_j}}) of the second specification of the noise `j`. -/
def baseB (j : Fin 2) : Base w where
  me := true
  KK := ∅
  PP := {{w.lit (t.blindLit j)}}
  cover P hP K₁ h₁ K₂ h₂ K₃ h₃ := by
    refine ⟨∅, _, ?_, .empty, IsInputTerm.neutral_term (t := t) (.inl rfl) j⟩
    rcases hP with rfl | rfl <;> simp_all

omit [DecidableEq A] in
/-- D_j is the space of the tables that are blind to the set of q_j. -/
theorem onPart_eq (j : Fin 2) : W.onPart t.part j = Bl (w.meet {w.lit (t.blindLit j)}) := by
  fin_cases j <;> simp [W.onPart, blindLit, part, w.set_lit, System.compl_real_plain]

end Extras

namespace Ground
variable (w : Ground Nd C X A)

/-- The space Sp 𝔐_r, spanned by the sets of at most `r` output grids of the sheet 1. It contains Σ for r = 1, and is Γ
for r = 2. -/
def gridSpan (r : ℕ) : Keys.Sub X := w.spanOf {θ | w.Terminals true r θ}

variable {w} {r r' : ℕ}

theorem gridSpan_mul : w.gridSpan r * w.gridSpan r' ≤ w.gridSpan (r + r') :=
  spanOf_mul_le fun _ h _ h' => Terminals.union h h'

omit [DecidableEq A] in
theorem one_mem_gridSpan : 1 ∈ w.gridSpan r := le_spanOf (θ := ∅) Terminals.empty Subset.rfl one_mem_Bl

end Ground

namespace Extras
variable {w : Ground Nd C X A} {t : Extras w} {r r' : ℕ}
open Ground

theorem gridSpan_le_words (hr : r ≤ r') : w.gridSpan r ≤ w.spanOf (t.words r') :=
  spanOf_mono fun _ h => mem_words_of_terminals h hr

theorem gridSpan_mul_words : w.gridSpan r * w.spanOf (t.words r') ≤ w.spanOf (t.words (r + r')) :=
  spanOf_mul_le fun θ h _ ⟨F, L, hF, hL, e⟩ => ⟨θ ∪ F, L, Terminals.union h hF, hL, by rw [e, union_assoc]⟩

theorem one_mem_words : 1 ∈ w.spanOf (t.words r) := le_spanOf empty_mem_words Subset.rfl one_mem_Bl

/-- (Cofactors): the product ΣΓ(V + Γ) involves at most five output grids and one input term. -/
theorem mul_onPart_le (j : Fin 2) :
    w.gridSpan 1 * w.gridSpan 2 * (w.spanOf (t.words 0) ⊔ w.gridSpan 2) * W.onPart t.part j ≤ w.spanOf (t.cofs j) := by
  have five : w.gridSpan 1 * w.gridSpan 2 * (w.spanOf (t.words 0) ⊔ w.gridSpan 2) ≤ w.spanOf (t.words 5) :=
    (mul_le_mul' gridSpan_mul
      (sup_le (spanOf_mono (words_mono (Nat.zero_le 2))) (gridSpan_le_words le_rfl))).trans gridSpan_mul_words
  refine (mul_le_mul' five
    ((t.onPart_eq j).trans_le (le_spanOf (S := {{w.lit (t.blindLit j)}}) rfl Subset.rfl))).trans ?_
  exact spanOf_mul_le fun θ h _ h' => ⟨θ, h, h' ▸ rfl⟩

/-- (Range): the product Γ(V + ΓΓ) involves at most six output grids and one input term, so its windows are thick. -/
theorem mul_le_U : w.gridSpan 2 * (w.spanOf (t.words 0) ⊔ w.gridSpan 2 * w.gridSpan 2) ≤ w.U :=
  (mul_le_mul_right
    (sup_le (spanOf_mono (words_mono (Nat.zero_le 4))) (gridSpan_mul.trans (gridSpan_le_words le_rfl))) _).trans <|
    gridSpan_mul_words.trans (iSup₂_le fun _ h => (feasible_of_word h (by omega)).thick_meet.Bl_le)

end Extras

end Pke.IndependentFactors.Noise
