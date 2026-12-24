import EKEM.Costs.Encodings
import EKEM.Straight.Options
import EKEM.Scheme.Regular

/-! # The cost of an encryption (Section 13, Step 6)

There are four large eliminations, one for each half of each code, and three small ones that match the first blocks. -/

noncomputable section
namespace EKEM
open Complexity Finset Module
set_option synthInstance.maxSize 2048

variable {α : Type} [Bits α] {s t : ℕ}

namespace Encryption

/-! ## Keeping a half -/

abbrev Half : Type := {A : Finset (Fin n) // #A = half}

def other (A : Half) : Half := ⟨A.1ᶜ, card_compl_half A.2⟩

/-- The two blocks and the pad of a codeword. -/
abbrev Tail : Type := Block × Block × F

/-- A codeword, as its entries outside `A` and its tail. -/
def split (A : Half) : Word × F →ₗ[F] (Fin half → F) × Tail where
  toFun c := (fun j => positions c.1 (A.1ᶜ.orderEmbOfFin (card_compl_half A.2) j), block₁ c.1, block₂ c.1, c.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The zeros outside `A` are independent conditions on `C`. -/
def Onto (C : Padded) (A : Half) : Prop := ∀ y : Fin n → F, ∃ c ∈ C, ∀ i ∉ A.1, positions c.1 i = y i

/-- The tails of the codewords that vanish outside `A`. -/
def tails (C : Padded) (A : Half) : Submodule F Tail := (C.map (split A)).comap (.inr F _ _)

theorem forall_outside {A : Half} {p : Fin n → Prop} :
    (∀ j, p (A.1ᶜ.orderEmbOfFin (card_compl_half A.2) j)) ↔ ∀ i ∉ A.1, p i := by
  rw [← Set.forall_mem_range, range_orderEmbOfFin]
  simp

theorem mem_tails {C : Padded} {A : Half} {v : Tail} :
    v ∈ tails C A ↔ ∃ c ∈ C, c.1 ∈ vanishing A.1ᶜ ∧ (block₁ c.1, block₂ c.1, c.2) = v :=
  exists_congr fun c => and_congr_right' <| Prod.ext_iff.trans <| and_congr_left' <|
    funext_iff.trans ((forall_outside (p := (positions c.1 · = 0))).trans (by simp [mem_vanishing]))

theorem onto_iff {C : Padded} {A : Half} : (C.map (split A)).map (.fst F _ _) = ⊤ ↔ Onto C A := by
  rw [← Submodule.map_comp, Submodule.eq_top_iff',
    (A.1ᶜ.orderEmbOfFin (card_compl_half A.2)).injective.surjective_comp_right.forall]
  exact forall_congr' fun y => exists_congr fun c => and_congr_right' <|
    funext_iff.trans (forall_outside (p := fun i => positions c.1 i = y i))

theorem finrank_tails {C : Padded} {A : Half} (hC : IsSelfDual C) (h : Onto C A) : finrank F (tails C A) ≤ G := by
  have sum := (C.map (split A)).finrank_map_add_finrank_inf_ker (.fst F _ _)
  have le := C.finrank_map_le (split A)
  rw [onto_iff.2 h, finrank_top, finrank_fin_fun, LinearMap.ker_fst, inf_comm, ← Submodule.map_comap_eq,
    ← (Submodule.equivMapOfInjective _ LinearMap.inr_injective _).finrank_eq] at sum
  rw [hC.finrank_eq, ← sum, R, add_assoc] at le
  exact Nat.le_of_add_le_add_left le

theorem straight_tails {g : α → Rows} {A : α → Half} (hg : Straight g s) (hA : Straight A t) :
    Straight (fun x => (tails (rowSpan (g x)) (A x), Onto (rowSpan (g x)) (A x))) (2 * s + t + 41 * 9514 ^ 3) := by
  have columns := (hA.then_free (·.1)).compl.along (hg.then_free fun g (i : Fin n) (r : Fin R) => (g r).1.1 i)
    fun x => card_compl_half (A x).2
  have all : Straight (fun x => (rowSpan (g x)).map (split (A x))) _ :=
    ((columns.pair hg).then_free fun p (r : Fin R) =>
      (fun j => p.1 j r, (p.2 r).1.2.1, (p.2 r).1.2.2, (p.2 r).2)).span.congr fun x => by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
  have X := Straight.free fun X : Submodule F ((Fin half → F) × Tail) => X
  exact (((X.comap_inr.pair (X.map_fst.eq (.const ⊤))).comp all).congr fun x => by rw [onto_iff]; rfl).mono (by add_up)

/-! ## Matching the first blocks -/

/-- For each pair of tails, the difference of the first blocks, and what Bob shows. -/
def compare (X X' : Submodule F Tail) : Submodule F (Block × (Block × Block) × F) :=
  X.map (LinearMap.id.prodMap ((LinearMap.inl F _ _).prodMap .id)) ⊔
    X'.map ((-LinearMap.id : Block →ₗ[F] Block).prodMap ((LinearMap.inr F _ _).prodMap (-.id)))

variable {C C' : Padded} {A A' : Half}

theorem mem_compare {v} : v ∈ compare (tails C A) (tails C' A') ↔ ∃ c ∈ C, ∃ c' ∈ C', c.1 ∈ vanishing A.1ᶜ ∧
    c'.1 ∈ vanishing A'.1ᶜ ∧ (block₁ c.1 - block₁ c'.1, (block₂ c.1, block₂ c'.1), c.2 - c'.2) = v := by
  simp only [compare, Submodule.mem_sup, Submodule.mem_map, mem_tails]
  constructor
  · rintro ⟨_, ⟨_, ⟨c, hc, zero, rfl⟩, rfl⟩, _, ⟨_, ⟨c', hc', zero', rfl⟩, rfl⟩, rfl⟩
    exact ⟨c, hc, c', hc', zero, zero', by simp [sub_eq_add_neg]⟩
  · rintro ⟨c, hc, c', hc', zero, zero', rfl⟩
    exact ⟨_, ⟨_, ⟨c, hc, zero, rfl⟩, rfl⟩, _, ⟨_, ⟨c', hc', zero', rfl⟩, rfl⟩, by simp [sub_eq_add_neg]⟩

theorem join_eq : (compare (tails C A) (tails C' A')).comap (.inr F _ _) = join C A C' A' := by
  ext v
  simp only [Submodule.mem_comap, mem_compare, join, mem_image isLinear_shown, mem_pairs, LinearMap.inr_apply]
  constructor
  · rintro ⟨c, hc, c', hc', zero, zero', eq⟩
    exact ⟨(c, c'), ⟨hc, hc', zero, zero', sub_eq_zero.1 (congrArg Prod.fst eq)⟩, congrArg Prod.snd eq⟩
  · rintro ⟨p, ⟨hc, hc', zero, zero', same⟩, rfl⟩
    exact ⟨_, hc, _, hc', zero, zero', by rw [same, sub_self]⟩

theorem independent_iff : Independent C A C' A' ↔
    (Onto C A ∧ Onto C' A') ∧ (compare (tails C A) (tails C' A')).map (.fst F _ _) = ⊤ := by
  simp only [Submodule.eq_top_iff', Submodule.mem_map, mem_compare]
  refine ⟨fun h => ⟨⟨h.left, h.right⟩, fun b => ?_⟩, fun h => ⟨h.1.1, h.1.2, fun b => ?_⟩⟩
  · obtain ⟨c, hc, c', hc', zero, zero', eq⟩ := h.block b
    exact ⟨_, ⟨c, hc, c', hc', zero, zero', rfl⟩, eq⟩
  · obtain ⟨_, ⟨c, hc, c', hc', zero, zero', rfl⟩, eq⟩ := h.2 b
    exact ⟨c, hc, c', hc', zero, zero', eq⟩

theorem straight_compare {X X' : α → Submodule F Tail} (hX : Straight X s) (hX' : Straight X' t)
    (small : ∀ x, finrank F (X x) ≤ G) (small' : ∀ x, finrank F (X' x) ≤ G) :
    Straight (fun x => compare (X x) (X' x)) (s + t + 26 * 9514 ^ 3) := by
  suffices ∀ f f' : Tail →ₗ[F] Block × (Block × Block) × F,
    Straight (fun x => (X x).map f ⊔ (X' x).map f') _ from this _ _
  intro f f'
  refine (((((Straight.const f).applyMany (hX.basisRows G)).pair
    ((Straight.const f').applyMany (hX'.basisRows G))).then_free fun r => Fin.append r.1 r.2).span.congr
      fun x => ?_).mono
    (by add_up)
  conv_rhs => rw [← span_basisRows (small x), ← span_basisRows (small' x), Submodule.map_span, Submodule.map_span,
    ← Submodule.span_union, ← Set.range_comp, ← Set.range_comp]
  exact congrArg _ (range_append _ _)

open Classical in
/-- The join, if its conditions are independent. -/
def tryJoin (C : Padded) (A : Half) (C' : Padded) (A' : Half) : Option Relation :=
  if Independent C A C' A' then some (join C A C' A') else none

theorem straight_tryJoin {C C' : α → Padded} {A A' : α → Half}
    (h : Straight (fun x => (tails (C x) (A x), Onto (C x) (A x))) 0)
    (h' : Straight (fun x => (tails (C' x) (A' x), Onto (C' x) (A' x))) 0) (hC : ∀ x, IsSelfDual (C x))
    (hC' : ∀ x, IsSelfDual (C' x)) : Straight (fun x => tryJoin (C x) (A x) (C' x) (A' x)) (27 * 9514 ^ 3) := by
  classical
  have X := Straight.free fun X : Submodule F (Block × (Block × Block) × F) => X
  have finish := (X.map_fst.eq (.const ⊤)).ite (X.comap_inr.then_free some) (.const none)
  have val := Straight.free fun x : {x // Onto (C x) (A x) ∧ Onto (C' x) (A' x)} => x.1
  have rest := finish.comp (straight_compare ((h.comp val).then_free (·.1)) ((h'.comp val).then_free (·.1))
    (fun x => finrank_tails (hC _) x.2.1) fun x => finrank_tails (hC' _) x.2.2)
  refine (((h.then_free (·.2)).and (h'.then_free (·.2))).guard (f := fun x => tryJoin (C x) (A x) (C' x) (A' x))
    (fun x no => ite_eq_right fun yes => no (independent_iff.1 yes).1) (rest.congr fun x => ?_)).mono (by add_up)
  exact if_congr (independent_iff.trans (and_iff_right x.2)).symm (congrArg some join_eq) rfl

end Encryption

open Encryption

/-- Two codes, two halves and a message. -/
abbrev EncryptionInput : Type :=
  {x : (Rows × Rows) × (Finset (Fin n) × Finset (Fin n)) × Message //
    IsSelfDual (rowSpan x.1.1) ∧ IsSelfDual (rowSpan x.1.2) ∧ #x.2.1.1 = half ∧ #x.2.1.2 = half}

theorem straight_withMessage : Straight (fun (p : Rows × Message) (r : Fin R) => messageMap p.2 (p.1 r)) (2 ^ 36) := by
  have g := Straight.free fun p : Rows × Message => p.1
  have e := (Straight.const (LinearMap.pi fun i => form (unit (V := Block) i) ∘ₗ isLinear_messageVector.mk' _)).apply
    (.free fun p : Rows × Message => p.2)
  have values := (Straight.linearMap (f := fun p : Rows × Message => form.flip (messageVector p.2)) e).applyMany
    (g.then_free fun g r => (g r).1.2.2)
  have pads := ((g.pair values).then_free fun p r => ((p.1 r).2, p.2 r)).map fun c => c.1 - c.2
  exact ((g.pair pads).then_free fun p r => ((p.1 r).1, p.2 r)).mono (by add_up)

theorem straight_makeSpaces :
    Straight (fun x : EncryptionInput => optionBits (8 * 10248668)
      ((makeSpaces (rowSpan x.1.1.1) (rowSpan x.1.1.2) x.1.2.1.1 x.1.2.1.2 x.1.2.2).map Spaces.encode))
      (280 * 9514 ^ 3) := by
  classical
  have input := Straight.free fun x : EncryptionInput => x.1
  have g₀ := straight_withMessage.comp (input.then_free fun x => (x.1.1, x.2.2))
  have g₁ := input.then_free (·.1.2)
  have J : Straight (β := Half) _ _ := (input.then_free (·.2.1.1)).subtype (·.2.2.2.1)
  have I : Straight (β := Half) _ _ := (input.then_free (·.2.1.2)).subtype (·.2.2.2.2)
  have flip : Straight Encryption.other _ := (Straight.free fun A : Half => A.1).compl.subtype fun A =>
      (Encryption.other A).2
  have message (g : Rows) (K) : rowSpan (fun r => messageMap K (g r)) = withMessage K (rowSpan g) := by
    rw [withMessage_eq_map, Submodule.map_span, ← Set.range_comp]; rfl
  have spaces : Straight (fun x : EncryptionInput =>
      makeSpaces (rowSpan x.1.1.1) (rowSpan x.1.1.2) x.1.2.1.1 x.1.2.1.2 x.1.2.2) (250 * 9514 ^ 3) := by
    refine ((((straight_tails g₁ J).pair (straight_tails g₁ (flip.comp J))).pair
      ((straight_tails g₀ I).pair (straight_tails g₀ (flip.comp I)))).stage (t := 82 * 9514 ^ 3) fun _ four => ?_).mono
      (by add_up)
    simp only [message] at four
    have h₀ (x : EncryptionInput) := x.2.1.withMessage x.1.2.2
    have h₁ (x : EncryptionInput) := x.2.2.1
    have joins := (straight_tryJoin (four.then_free (·.1.1)) (four.then_free (·.2.1)) h₁ h₀).pair
      ((straight_tryJoin (four.then_free (·.1.2)) (four.then_free (·.2.2)) h₁ h₀).pair
        (straight_tryJoin (four.then_free (·.1.1)) (four.then_free (·.1.2)) h₁ h₁)).optionPair
    have make : Straight (fun r : Relation × Relation × Relation => Spaces.mk r.1 r.2.1 r.2.2) 0 :=
      .free _ fun j => bit_mem_inputs (α := Relation × Relation × Relation) j
    refine ((joins.optionPair.optionApply make).congr fun x => ?_).mono (by add_up [len_spaces])
    obtain ⟨self₀, self₁, hJ, hI⟩ := x.2
    have swap {C A A'} (h : Independent C A C A') : Independent C A' C A := ⟨h.right, h.left, fun b =>
      let ⟨c, hc, c', hc', zero, zero', eq⟩ := h.block (-b)
      ⟨c', hc', c, hc, zero', zero, by rw [← neg_sub, eq, neg_neg]⟩⟩
    have regular := (regular_withMessage x.1.2.2).symm.trans (regular_iff_independent self₁ (h₀ x) hJ hI)
    have regular' := (regular_iff_independent self₁ self₁ hJ (card_compl_half hJ)).trans
      (and_iff_left_of_imp fun h => (compl_compl x.1.2.1.1).symm ▸ swap h)
    unfold Encryption.other
    simp only [makeSpaces, tryJoin, regular, regular']
    split_ifs <;> first | rfl | tauto
  refine ((spaces.optionMap (f := fun _ (S : Spaces) (i : Fin (8 * 10248668)) => padded S.encode i)
    (straight_encodeSpaces.comp (straight_result.subtype fun p =>
      valid_of_makeSpaces p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2.1 p.1.1.2.2.2.2 p.2)).bits).congr fun x =>
        ?_).mono (by add_up)
  simp only [optionBits, Option.map_map, Function.comp_def]

end EKEM
