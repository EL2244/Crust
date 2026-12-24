import ThreeXors.IndependentFactors.Shifts.Hybrids.ShownTablesLookUniform
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.CountingAndNaming
import ThreeXors.IndependentFactors.Shifts.Reduction.NamesFromNumberings

/-! # The number of aggregates, and (Size bounds)

Each aggregate halves the set of common zeros, so they need a sharp bound: their number is linear in the number of
levels times the number of reference labels (`card_first_aggregates_le`, a form of Lemma 27.18(e)). For the other index
sets, a constant power of 2^u is enough (`Whole.few`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Setting

/-- The constant factor in the bound on the number of aggregates is 2 to this power. -/
def expAggregate (c : ℕ) : ℕ := expFormat c + 3 * c + unit c

namespace Engine

section
variable (S : Engine)

/-- The aggregates of one batch, as a sum type that can be counted. -/
abbrev BatchAggregate (u : S.Us) : Type := S.Pos u × Bool × Bool × S.Ty ⊕ Choice (S.Pos u) S.Ty ⊕
  {_x : S.Ty × (Option (Fin 3) ⊕ Fin 3 × F2) // u.1.chain = .inp} ⊕ S.Ty × F2 × Bool

/-- Lists the aggregates of the first component: those of the batches, and the copies of the tables m_g. -/
def letterOf : (Σ u, S.BatchAggregate u) ⊕ {h : Fam S.R // h ≠ .item} × {g : Frame // g ≠ none} → S.Letter
  | .inl ⟨u, .inl x⟩ => .ren u x.1 x.2
  | .inl ⟨u, .inr (.inl τ)⟩ => .nrm u τ
  | .inl ⟨u, .inr (.inr (.inl x))⟩ => x.1.2.elim (.shr ⟨u, x.2⟩ x.1.1) (.cp ⟨u, x.2⟩ x.1.1)
  | .inl ⟨u, .inr (.inr (.inr x))⟩ => .key u x.1 x.2.1 x.2.2
  | .inr x => .copy x.1 x.2

theorem letterOf_surjective : S.letterOf.Surjective := by
  rintro (⟨u, j, l⟩ | ⟨u, τ⟩ | ⟨u, ty, l⟩ | ⟨u, ty, l⟩ | ⟨u, ty, e, a⟩ | ⟨h, g⟩)
  exacts [⟨.inl ⟨u, .inl (j, l)⟩, rfl⟩, ⟨.inl ⟨u, .inr (.inl τ)⟩, rfl⟩,
    ⟨.inl ⟨u.1, .inr (.inr (.inl ⟨(ty, .inl l), u.2⟩))⟩, rfl⟩,
    ⟨.inl ⟨u.1, .inr (.inr (.inl ⟨(ty, .inr l), u.2⟩))⟩, rfl⟩,
    ⟨.inl ⟨u, .inr (.inr (.inr (ty, e, a)))⟩, rfl⟩, ⟨.inr (h, g), rfl⟩]

end

variable {S : Engine} {k u a b c : ℕ}

section Letters

variable (h : S.Bounded k c)
include h

omit h in
private theorem small {α : Type} [Fintype α] (e : Fintype.card α ≤ 2 ^ 12 := by decide) : CardLe 2 α 12 :=
  .of_le_two_pow le_rfl e

private theorem cardLe_tracks : CardLe 2 (Fam S.R) c :=
  .of_le_exp le_rfl ((card_fam_le _).trans (by have := h.depth_lt; simp only [Setting.depth] at this; omega))

/-- There are a constant number of batches for each level and reference label. -/
theorem card_batches_le : Nat.card S.Us ≤ 2 ^ (expFormat c + 3 * c) * ((S.L₀ + 1) * S.L.nI) := by
  have lt : S.R < c := by have := h.depth_lt; simp only [Setting.depth] at this; omega
  have shape := (cardLe_tracks h).prod ((CardLe.le_exp le_rfl lt).prod
    ((small (α := Slot) (card_slot.trans_le (by decide))).prod h.cardLe_formats))
  have := shape.finite
  refine (Nat.card_le_card_of_injective (β := _ × Fin (S.L₀ + 1) × Fin S.L.nI) (fun x =>
    ((x.1.chain, (⟨_, x.2.pass⟩ : {i // i ≤ S.R}), x.1.slot, (⟨_, (x.2.rough h).kind⟩ : {y // RoughFormat c y})),
      ⟨_, Nat.lt_succ_of_le x.2.stage.le⟩, ⟨_, x.2.id⟩)) ?_).trans ?_
  · rintro ⟨⟨⟩, _⟩ ⟨⟨⟩, _⟩ ⟨⟩
    rfl
  · rw [Nat.card_prod, Nat.card_prod (Fin _), Nat.card_fin, Nat.card_fin]
    exact Nat.mul_le_mul_right _ (shape.mono (by have := h.le; omega)).le

/-- A batch has a constant number of aggregates. -/
theorem cardLe_batchAggregate (x : S.Us) : CardLe 2 (S.BatchAggregate x) (unit c - 1) := by
  have := h.le
  have len : Fintype.card (S.Pos x) ≤ c := (Fintype.card_fin _).trans_le (x.2.rough h).kind.TN.1
  have ty := CardLe.of_le_exp le_rfl h.ty
  have choices := ((ty.option.fun (ι := S.Pos x)).mono (Nat.mul_le_mul_right _ len)).subtype (· ≠ fun _ => none)
  have bool := CardLe.bool le_rfl
  refine (((CardLe.of_le_exp le_rfl len).prod (bool.prod (bool.prod ty))).sum (choices.sum
    (((ty.prod (small (α := Option (Fin 3) ⊕ Fin 3 × F2))).subtype _).sum
       (ty.prod (small (α := F2 × Bool)))))).mono ?_
  have := Nat.mul_le_mul_left c this
  rw [unit, Nat.mul_succ, add_mul]
  omega

/-- The first component has a constant number of aggregates for each level and reference label. -/
theorem card_first_aggregates_le : Fintype.card S.Letter ≤ 2 ^ expAggregate c * ((S.L₀ + 1) * S.L.nI + 1) := by
  have := h.le
  have pos : 64 * c ≤ unit c := Nat.mul_le_mul_right _ (by omega)
  -- There are a constant number of copies of the tables m_g, and a constant number of aggregates for each batch.
  have copies := ((cardLe_tracks h).subtype (· ≠ .item)).prod
    ((small (α := Frame) (card_frame.trans_le (by decide))).subtype (· ≠ none))
  have own : Nat.card (Σ x, S.BatchAggregate x) ≤ Nat.card S.Us * 2 ^ unit c := by
    rw [Nat.card_sigma, Nat.card_eq_fintype_card (α := S.Us)]
    exact Finset.sum_le_card_nsmul _ _ _ fun x _ => (cardLe_batchAggregate h x).mono.le
  rw [← Nat.card_eq_fintype_card, mul_add_one]
  refine (Nat.card_le_card_of_surjective _ S.letterOf_surjective).trans (Nat.card_sum.trans_le (add_le_add
    (own.trans ((Nat.mul_le_mul_right _ (card_batches_le h)).trans_eq ?_))
      (copies.mono (by unfold expAggregate; omega)).le))
  rw [expAggregate, pow_add 2 _ (unit c), mul_right_comm]

end Letters

variable (h : S.Small k u a b c)
include h

theorem cardLe_records : CardLe (2 ^ u) S.Ent (expDebt c a b S.R + 1) :=
  ((Ledger.cardLe_allUnknownTerms h).sum (Ledger.cardLe_terminals h)).mono (by unfold expDebt expTermOver; omega)

theorem cardLe_ciphertexts : CardLe (2 ^ u) S.Tri (2 * unit c + a + 1) :=
  ((Ledger.cardLe_leaves h).prod h.vecs).of_range (fun x => (x.1.1, x.2)) fun q hq => ⟨(⟨_, hq.1⟩, q.2), rfl⟩

theorem cardLe_binsOfBatch (x : S.Us) : CardLe (2 ^ u) (S.Tgs x) (7 * unit c) :=
  (Ledger.cardLe_allBins h).of_imp fun _ hy => ⟨_, x.2, hy⟩

theorem cardLe_plantings : CardLe (2 ^ u) S.Pl (8 * unit c) :=
  ((Ledger.cardLe_batches h).sigma fun x => h.productTypes.sigma fun _ => (cardLe_binsOfBatch h x).sigma fun _ =>
    h.A.bool.sigma fun _ => h.cores.of_imp fun _ hK => Fresh.card_le hK.core).mono
    (by have := h.le; have := h.le_unit; omega)

theorem cardLe_shares : CardLe (2 ^ u) (Σ x : S.In, S.Ty × S.Tgs x.1 × S.Out x.1) (8 * unit c) :=
  (((Ledger.cardLe_batches h).subtype _).sigma fun x => h.productTypes.prod
    ((cardLe_binsOfBatch h x.1).prod (h.outs x.1.2.pass))).mono (by have := h.le; have := h.le_unit; omega)

theorem cardLe_firstAggregates : CardLe (2 ^ u) S.Letter (2 * unit c) :=
  ((((Ledger.cardLe_batches h).sigma fun x => ((cardLe_batchAggregate h.toBounded x).two_pow h.pos
    (Nat.le_mul_of_pos_right _ h.pos))).sum ((h.A.tracks.subtype _).prod (h.A.frames.subtype _))).of_surjective
      S.letterOf_surjective).mono (by have := h.le; have := h.le_unit; omega)

/-- The index sets of the factor data are small. The bound does not involve the number of helper names, which will be
chosen large enough to number them. -/
theorem few_laneData (Γ : S.Circ) (inp : S.Inp) (pa : S.ProgramEdge → ℕ) {r e : ℕ}
    (base : 2 ^ u ≤ Fintype.card S.C.Chunk ^ r) (he : r * (7 * unit c + a) ≤ e)
    (depth : (2 * (2 ^ S.t * ((S.E + 1) * Fintype.card S.DecWire) + 1) + 2) ^ (S.E + 3) ≤ Fintype.card S.C.Chunk ^ e) :
    (S.laneData Γ inp pa).Few e := by
  have := h.le
  have := h.le_unit
  have := h.Q
  have two : 2 ≤ Fintype.card S.C.Chunk :=
    Fintype.card_bool ▸ Fintype.card_le_of_embedding (S.stair 0).tag
  have key {α : Type} {n : ℕ} (hα : CardLe (2 ^ u) α n) (hn : n ≤ 7 * unit c + a := by omega) :
      CardLe (Fintype.card S.C.Chunk) α e := ((hα.mono hn).of_le_pow two base).mono he
  exact .of_small h.B h.nLegB base ((Nat.mul_le_mul_left _ (by omega)).trans he)
    (key ((Ledger.cardLe_terminals h).subtype _)) (key (h.of_card h.V)) (key h.edges.option)
    (key (h.A.allNodes.prod (h.of_card h.J))) depth

end Engine

namespace Whole
variable (S : Whole)

/-- Lists the root bundles of the hybrids (Table 3 of the paper), so that they can be counted. -/
def entryOf : (Σ (u : S.Us) (j : S.Pos u), S.Cells u j × Step (S.m u.1.pass) × S.Ty) ⊕
    (Σ u : S.Us, S.Dbt u × Choice (S.Pos u) S.Ty) ⊕ (Σ u : S.In, S.Ty × S.Tgs u.1 × S.Out u.1) ⊕
    (Σ u : S.Us, {x : S.Ty × F2 × Bool × S.Tgs u // x.2.1 = 0 ∨ u.1.chain = .inp}) ⊕
    Option {h : Fam S.R // h ≠ .item} × {g : Frame // g ≠ none} ⊕ Option (S.A.chart.Lane × Noise.Sym) → S.Entry :=
  Sum.elim (fun x => .ren x.1 x.2.1 x.2.2) <| Sum.elim (fun x => .nrm x.1 x.2) <|
    Sum.elim (fun x => .cp x.1 x.2.1 x.2.2) <|
    Sum.elim (fun x => .key x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2 x.2.2) <|
    Sum.elim (fun x => x.1.elim (.real x.2) (.copy · x.2)) fun x => x.elim .shift fun x => .cell x.1 x.2

theorem entryOf_surjective : S.entryOf.Surjective := by
  rintro (⟨u, j, o⟩ | ⟨u, o⟩ | ⟨u, ty, o⟩ | ⟨u, ty, e, a, y, h⟩ | ⟨h, g⟩ | g | ⟨l, V⟩ | _)
  exacts [⟨.inl ⟨u, j, o⟩, rfl⟩, ⟨.inr (.inl ⟨u, o⟩), rfl⟩, ⟨.inr (.inr (.inl ⟨u, ty, o⟩)), rfl⟩,
    ⟨.inr (.inr (.inr (.inl ⟨u, (ty, e, a, y), h⟩))), rfl⟩, ⟨.inr (.inr (.inr (.inr (.inl (some h, g))))), rfl⟩,
    ⟨.inr (.inr (.inr (.inr (.inl (none, g))))), rfl⟩, ⟨.inr (.inr (.inr (.inr (.inr (some (l, V)))))), rfl⟩,
    ⟨.inr (.inr (.inr (.inr (.inr none)))), rfl⟩]

end Whole

/-- The exponent of the root bundles. -/
theorem Whole.cardLe_entries {S : Whole} {k u a b c : ℕ} (h : S.Small k u a b c) :
    CardLe (2 ^ u) S.Entry (4 * expDebt c a b S.R) := by
  have := h.le
  have := h.le_unit
  have := add_le_expTermOver (c := c) (by omega) (expRoot c a b S.R)
  -- Bound the parts that describe a bundle.
  have uses := Ledger.cardLe_batches h
  have len (x : S.Us) : Fintype.card (S.Pos x) ≤ c := (Fintype.card_fin _).trans_le (x.2.rough h.toBounded).kind.TN.1
  have debts (x : S.Us) : CardLe (2 ^ u) (S.Dbt x) _ := (Ledger.cardLe_allUnknownTerms h).of_imp fun _ => And.left
  have cells (x : S.Us) (j) : CardLe (2 ^ u) (S.Cells x j) _ :=
    (debts x).of_range (fun d => d.1.2[j.1]?.getD (.shift (.set ∅), [])) fun _ ⟨d, e⟩ => ⟨d, by simp [e]⟩
  have steps (x : S.Us) : CardLe (2 ^ u) (Step (S.m x.1.pass)) _ :=
    (h.allWords.of_imp fun _ e => ⟨_, x.2.pass, e.le⟩).prod h.A.bool
  have choices (x : S.Us) := ((h.productTypes.option.fun (ι := S.Pos x)).mono (Nat.mul_le_mul_right _ (len x))).subtype
    (· ≠ fun _ => none)
  -- Add up over the kinds of bundles.
  exact (((uses.sigma fun x => (h.of_card ((len x).trans h.le_pow)).sigma fun j =>
    (cells x j).prod ((steps x).prod h.productTypes)).sum ((uses.sigma fun x => (debts x).prod (choices x)).sum
    ((Engine.cardLe_shares h).sum ((uses.sigma fun x =>
      (h.productTypes.prod (h.bits.prod (h.A.bool.prod (Engine.cardLe_binsOfBatch h x)))).subtype _).sum
    (((h.A.tracks.subtype _).option.prod (h.A.frames.subtype _)).sum
      (h.A.lanes.prod (h.A.const (α := Noise.Sym))).option))))).of_surjective S.entryOf_surjective).mono
    (by unfold expDebt; omega)

/-- In a small setting, a constant power of 2^u bounds all index sets of the hybrids, if one bounds those of the noise
factors. -/
theorem Whole.few {S : Whole} {k u a b c l Z : ℕ} (h : S.Small k u a b c) (lanes : S.lanes.count ≤ (2 ^ u) ^ l)
    (hZ : (2 ^ u) ^ (expAll c a b S.R + l) ≤ Z) : S.Few Z := by
  have := h.le
  have := h.le_unit
  have := add_le_expTermOver (c := c) (by omega) (expRoot c a b S.R)
  have : 10 * unit c + a + b ≤ expRoot c a b S.R := expRoot_mono (by omega) a b S.R.zero_le
  have all : expAll c a b S.R = expRoot c a b (S.R + 1) + 8 * expTermOver c (expRoot c a b S.R) := two_mul _
  -- It is enough to show that each index set has an exponent below the common one.
  have le {n e : ℕ} (hn : n ≤ (2 ^ u) ^ e) (he : e ≤ expAll c a b S.R + l := by omega) : n ≤ Z :=
    (hn.trans (Nat.pow_le_pow_right (Nat.two_pow_pos u) he)).trans hZ
  -- The revealed tables of the noise factors are bounded by hypothesis.
  have shown : CardLe (2 ^ u) S.lanes.Shown l :=
    .of_card_le h.two_le (le_trans (by unfold Lane.Setting.count; omega) lanes)
  have letters : CardLe (2 ^ u) S.lanes.Letter l := shown.of_injective Sum.inl_injective
  have A := h.A.lanes
  have B := h.B.lanes
  have pub : Fintype.card S.Pb + S.t * S.π + 1 ≤ (2 ^ u) ^ (2 + 2) :=
    add_succ_le_pow h.two_le (h.Pb.trans (Nat.le_self_pow two_ne_zero _))
      (sq (2 ^ u) ▸ Nat.mul_le_mul (h.t.trans h.le_pow) h.π)
  -- In order: roots, records, public tables, plantings, revealed tables, shares, noise factors, and bundles.
  exact ⟨le (Ledger.cardLe_roots h).card_le, le (Engine.cardLe_records h).card_le (by unfold expDebt; omega),
    le (mul_le_pow_add (Engine.cardLe_ciphertexts h).card_le pub), le (Engine.cardLe_plantings h).card_le,
    le (((Engine.cardLe_firstAggregates h).sum letters).sum ((h.A.frames.sum (A.sum ((A.prod h.A.bool).sum B))).sum
      (B.option.sum (h.A.frames.sum ((B.prod h.A.bool).sum A))))).card_le,
    le (Engine.cardLe_shares h).card_le, le lanes, le ((cardLe_entries h).sum
      (((((Ledger.cardLe_batches h).subtype _).prod h.productTypes).prod h.A.const).sum shown)).card_le
        (by unfold expDebt; omega)⟩

end Pke.IndependentFactors.Shift
