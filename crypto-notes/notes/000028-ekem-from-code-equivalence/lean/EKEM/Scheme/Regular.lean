import EKEM.Scheme.Join
import EKEM.Scheme.FirstObject

/-! # The other halves give the orthogonal complement (Lemma 7.2)

Bob imposes `2 * R - G` linear conditions on two codewords. There are `G` dimensions of pairs exactly if these
conditions are independent. As the codes are self-dual, a dependence among them is a pair for the other two halves whose
second blocks vanish. -/

noncomputable section
namespace EKEM
open Module Finset

variable {C C' : Padded} {A A' : Finset (Fin n)}

/-- Bob's conditions are independent: the entries outside each half can be anything, and so can the difference of the
first blocks when those entries are zero. -/
structure Independent (C : Padded) (A : Finset (Fin n)) (C' : Padded) (A' : Finset (Fin n)) : Prop where
  left : ∀ y : Fin n → F, ∃ c ∈ C, ∀ i ∉ A, positions c.1 i = y i
  right : ∀ y : Fin n → F, ∃ c ∈ C', ∀ i ∉ A', positions c.1 i = y i
  block : ∀ b, ∃ c ∈ C, ∃ c' ∈ C', c.1 ∈ vanishing Aᶜ ∧ c'.1 ∈ vanishing A'ᶜ ∧ block₁ c.1 - block₁ c'.1 = b

/-- The second blocks determine the pair. -/
def Determined (C : Padded) (A : Finset (Fin n)) (C' : Padded) (A' : Finset (Fin n)) : Prop :=
  ∀ p ∈ pairs C A C' A', block₂ p.1.1 = 0 → block₂ p.2.1 = 0 → p = 0

/-- The entries of a word at the positions in `S`. -/
def entriesOn (S : Finset (Fin n)) : Word →ₗ[F] S → F := .funLeft F F Subtype.val ∘ₗ .fst F _ _

theorem entriesOn_eq_zero {S : Finset (Fin n)} {c : Word} : entriesOn S c = 0 ↔ c ∈ vanishing S :=
  funext_iff.trans Subtype.forall

theorem exists_entriesOn (S : Finset (Fin n)) (y : S → F) (β : Block × Block) :
    ∃ c ∈ vanishing Sᶜ, entriesOn S c = y ∧ c.2 = β :=
  ⟨(fun i => if h : i ∈ S then y ⟨i, h⟩ else 0, β), fun _ hi => dite_eq_right (mem_compl.1 hi),
    funext fun i => dite_eq_left i.2, rfl⟩

theorem form_of_vanishing {S : Finset (Fin n)} {v : Word} (hv : v ∈ vanishing Sᶜ) (c : Word) :
    form c v = form (entriesOn S c) (entriesOn S v) + (form (block₁ c) (block₁ v) + form (block₂ c) (block₂ v)) :=
  congrArg (· + _) <| .symm <| (sum_coe_sort S fun i => c.1 i * v.1 i).trans <|
    sum_subset (subset_univ S) fun i _ hi => mul_eq_zero_of_right _ (hv i (mem_compl.2 hi))

/-- Words on complementary sets of positions meet only in the blocks. -/
theorem form_of_disjoint {S : Finset (Fin n)} {c v : Word} (hc : c ∈ vanishing S) (hv : v ∈ vanishing Sᶜ) :
    form c v = form (block₁ c) (block₁ v) + form (block₂ c) (block₂ v) := by
  rw [form_of_vanishing hv, entriesOn_eq_zero.2 hc, map_zero, LinearMap.zero_apply, zero_add]

/-- What Bob requires to be zero. -/
def conditions (A A' : Finset (Fin n)) : (Word × F) × Word × F →ₗ[F] (↥Aᶜ → F) × (↥A'ᶜ → F) × Block where
  toFun p := (entriesOn Aᶜ p.1.1, -entriesOn A'ᶜ p.2.1, firstBlock p.1.1 - firstBlock p.2.1)
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk, neg_add, add_sub_add_comm]
  map_smul' _ _ := by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Prod.smul_mk, smul_neg, smul_sub]; rfl

theorem conditions_eq {p y} : conditions A A' p = y ↔
    entriesOn Aᶜ p.1.1 = y.1 ∧ entriesOn A'ᶜ p.2.1 = -y.2.1 ∧ block₁ p.1.1 - block₁ p.2.1 = y.2.2 :=
  Prod.ext_iff.trans (and_congr_right' (Prod.ext_iff.trans (and_congr_left' neg_eq_iff_eq_neg)))

theorem independent_iff_onto : Independent C A C' A' ↔ (C.prod C').map (conditions A A') = ⊤ := by
  rw [Submodule.eq_top_iff']
  refine ⟨fun h y => ?_, fun h => ⟨fun y => ?_, fun y => ?_, fun b => ?_⟩⟩
  · obtain ⟨v, -, hv, -⟩ := exists_entriesOn _ y.1 0
    obtain ⟨v', -, hv', -⟩ := exists_entriesOn _ (-y.2.1) 0
    obtain ⟨c, hc, same⟩ := h.left v.1
    obtain ⟨c', hc', same'⟩ := h.right v'.1
    obtain ⟨d, hd, d', hd', zero, zero', block⟩ := h.block (y.2.2 - (block₁ c.1 - block₁ c'.1))
    refine ⟨(d + c, d' + c'), ⟨C.add_mem hd hc, C'.add_mem hd' hc'⟩, conditions_eq.2 ⟨?_, ?_, ?_⟩⟩
    · rw [Prod.fst_add, map_add, entriesOn_eq_zero.2 zero, zero_add, ← hv]
      exact funext fun i => same i (mem_compl.1 i.2)
    · rw [Prod.fst_add, map_add, entriesOn_eq_zero.2 zero', zero_add, ← hv']
      exact funext fun i => same' i (mem_compl.1 i.2)
    · exact (add_sub_add_comm ..).trans (eq_sub_iff_add_eq.1 block)
  · obtain ⟨p, hp, eq⟩ := h (fun i => y i, 0)
    exact ⟨p.1, hp.1, fun i hi => congrFun (conditions_eq.1 eq).1 ⟨i, mem_compl.2 hi⟩⟩
  · obtain ⟨p, hp, eq⟩ := h (0, fun i => -y i, 0)
    exact ⟨p.2, hp.2, fun i hi => (congrFun (conditions_eq.1 eq).2.1 ⟨i, mem_compl.2 hi⟩).trans (neg_neg _)⟩
  · obtain ⟨p, hp, eq⟩ := h (0, 0, b)
    obtain ⟨zero, zero', block⟩ := conditions_eq.1 eq
    exact ⟨p.1, hp.1, p.2, hp.2, entriesOn_eq_zero.1 zero, entriesOn_eq_zero.1 (zero'.trans neg_zero), block⟩

theorem IsSelfDual.finrank_eq (h : IsSelfDual C) : finrank F C = R := by
  obtain ⟨C, θ, hC, rfl⟩ := h
  rw [withPad, Submodule.finrank_map_of_injective fun _ _ h => congrArg (·.1) h, finrank_of_selfDual hC]

theorem finrank_pairs_iff (hC : IsSelfDual C) (hC' : IsSelfDual C') (hA : #A = half) (hA' : #A' = half) :
    finrank F (pairs C A C' A') = G ↔ Independent C A C' A' := by
  have kernel : C.prod C' ⊓ LinearMap.ker (conditions A A') = pairs C A C' A' := Submodule.ext fun p => by
    simp only [mem_pairs, Submodule.mem_inf, Submodule.mem_prod, LinearMap.mem_ker, conditions_eq, Prod.fst_zero,
      Prod.snd_zero, neg_zero, entriesOn_eq_zero, sub_eq_zero, and_assoc]
  let both : C.prod C' ≃ₗ[F] C × C' := { Equiv.subtypeProdEquivProd with map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have count := (C.prod C').finrank_map_add_finrank_inf_ker (conditions A A')
  rw [kernel, both.finrank_eq, finrank_prod, hC.finrank_eq, hC'.finrank_eq] at count
  have all : finrank F ((↥Aᶜ → F) × (↥A'ᶜ → F) × Block) + G = R + R := by
    simp only [finrank_prod, finrank_fintype_fun_eq_card, Fintype.card_coe, card_compl, Fintype.card_fin,
      hA, hA', n, R, G]
    omega
  rw [independent_iff_onto]
  exact ⟨fun h => Submodule.eq_top_of_finrank_eq (by omega), fun h => by rw [h, finrank_top] at count; omega⟩

theorem independent_iff_determined (hC : IsSelfDual C) (hC' : IsSelfDual C') :
    Independent C A C' A' ↔ Determined C Aᶜ C' A'ᶜ := by
  obtain ⟨C, θ, hC, rfl⟩ := hC
  obtain ⟨C', θ', hC', rfl⟩ := hC'
  rw [independent_iff_onto]
  -- A combination of the conditions is the product with a pair of words on the other halves.
  have product {v v' : Word} (hv : v ∈ vanishing Aᶜᶜ) (hv' : v' ∈ vanishing A'ᶜᶜ) {b} (h : v.2 = (b, 0))
      (h' : v'.2 = (b, 0)) (p) :
      form (conditions A A' p) (entriesOn _ v, entriesOn _ v', b) = form p.1.1 v - form p.2.1 v' := by
    rw [form_of_vanishing hv, form_of_vanishing hv']
    change form (entriesOn Aᶜ p.1.1) _ + (form (-entriesOn A'ᶜ p.2.1) _ + form (block₁ p.1.1 - block₁ p.2.1) b) = _
    simp only [block₁, block₂, h, h', map_zero, map_neg, map_sub, LinearMap.neg_apply, LinearMap.sub_apply]
    ring
  refine ⟨fun onto p hp zero zero' => ?_, fun h => ?_⟩
  · obtain ⟨hc, hc', hv, hv', block⟩ := mem_pairs.1 hp
    rw [mem_withPad] at hc hc'
    have : (entriesOn Aᶜ p.1.1, entriesOn A'ᶜ p.2.1, block₁ p.2.1) = 0 := QuadraticSpace.nondegenerate _ fun y => by
      obtain ⟨q, hq, rfl⟩ := Submodule.eq_top_iff'.1 onto y
      rw [form_comm, product hv hv' (Prod.ext block zero) (Prod.ext rfl zero'),
        hC.form_eq_zero (mem_withPad.1 hq.1).1 hc.1, hC'.form_eq_zero (mem_withPad.1 hq.2).1 hc'.1, sub_self]
    simp only [Prod.mk_eq_zero, entriesOn_eq_zero] at this
    have word {S} {c : Word} (h : c ∈ vanishing S) (h' : c ∈ vanishing Sᶜ) (a : block₁ c = 0) (b : block₂ c = 0) :
        c = 0 :=
      Prod.ext (funext fun i => (em _).elim (h i) fun hi => h' i (mem_compl.2 hi)) (Prod.ext a b)
    have left := word this.1 hv (block.trans this.2.2) zero
    have right := word this.2.1 hv' this.2.2 zero'
    exact Prod.ext (Prod.ext left (by rw [hc.2, left]; exact map_zero _))
      (Prod.ext right (by rw [hc'.2, right]; exact map_zero _))
  · rw [← Submodule.ortho_ortho (Submodule.map ..), ← Submodule.ortho_bot]
    refine congrArg _ ((Submodule.eq_bot_iff _).2 fun ⟨y, y', b⟩ hy => ?_)
    obtain ⟨v, hv, rfl, blocks⟩ := exists_entriesOn _ y (b, 0)
    obtain ⟨v', hv', rfl, blocks'⟩ := exists_entriesOn _ y' (b, 0)
    have zero {c c'} (hc : c ∈ C) (hc' : c' ∈ C') : form c v - form c' v' = 0 :=
      (product hv hv' blocks blocks' ((c, _), c', _)).symm.trans (hy _ ⟨_, ⟨⟨c, hc, rfl⟩, c', hc', rfl⟩, rfl⟩)
    have mem : v ∈ C := hC.mem_iff.2 fun c hc => by
      simpa only [map_zero, LinearMap.zero_apply, sub_zero] using zero hc C'.zero_mem
    have mem' : v' ∈ C' := hC'.mem_iff.2 fun c hc => by
      simpa only [map_zero, LinearMap.zero_apply, zero_sub, neg_eq_zero] using zero C.zero_mem hc
    have := h ((v, _), v', _) (mem_pairs.2 ⟨⟨v, mem, rfl⟩, ⟨v', mem', rfl⟩, hv, hv',
      congrArg (·.1) (blocks.trans blocks'.symm)⟩) (congrArg (·.2) blocks) (congrArg (·.2) blocks')
    obtain rfl : v = 0 := congrArg (·.1.1) this
    obtain rfl : v' = 0 := congrArg (·.2.1) this
    exact Prod.ext rfl (Prod.ext rfl (congrArg (·.1) blocks).symm)

/-- **Lemma 7.2**, the criterion. -/
theorem regular_iff (hC : IsSelfDual C) (hC' : IsSelfDual C') (hA : #A = half) (hA' : #A' = half) :
    Regular C A C' A' ↔ Determined C Aᶜ C' A'ᶜ ∧ Determined C A C' A' :=
  and_congr_left' ((finrank_pairs_iff hC hC' hA hA').trans (independent_iff_determined hC hC'))

/-- The criterion that a program can test while it computes the spaces. -/
theorem regular_iff_independent (hC : IsSelfDual C) (hC' : IsSelfDual C') (hA : #A = half) (hA' : #A' = half) :
    Regular C A C' A' ↔ Independent C A C' A' ∧ Independent C Aᶜ C' A'ᶜ := by
  simp only [regular_iff hC hC' hA hA', independent_iff_determined hC hC', compl_compl]

theorem card_compl_half (hA : #A = half) : #Aᶜ = half := by simp [card_compl, hA, n]

theorem Regular.compl (h : Regular C A C' A') (hC : IsSelfDual C) (hC' : IsSelfDual C') (hA : #A = half)
    (hA' : #A' = half) : Regular C Aᶜ C' A'ᶜ := by
  rw [regular_iff hC hC' (card_compl_half hA) (card_compl_half hA'), compl_compl, compl_compl]
  exact ((regular_iff hC hC' hA hA').1 h).symm

theorem Regular.isGraph (h : Regular C A C' A') : (join C A C' A').IsGraph := by
  refine ⟨(finrank_image isLinear_shown fun p hp q hq eq => ?_).trans h.1, fun τ hτ => ?_⟩
  · exact sub_eq_zero.1 (h.2 _ (Submodule.sub_mem _ hp hq) (sub_eq_zero.2 (congrArg (·.1.1) eq))
      (sub_eq_zero.2 (congrArg (·.1.2) eq)))
  · obtain ⟨p, hp, zero, zero', rfl⟩ := (mem_join (y := 0) (y' := 0)).1 hτ
    exact h.2 p hp zero zero' ▸ sub_self 0

/-- **Lemma 7.2**, the orthogonality. -/
theorem join_orthogonal (hC : IsSelfDual C) (hC' : IsSelfDual C') {u v} (hu : u ∈ join C A C' A')
    (hv : v ∈ join C Aᶜ C' A'ᶜ) : pairDot u.1 v.1 = 0 := by
  obtain ⟨C, θ, hC, rfl⟩ := hC
  obtain ⟨C', θ', hC', rfl⟩ := hC'
  obtain ⟨p, hp, rfl⟩ := (mem_image isLinear_shown).1 hu
  obtain ⟨q, hq, rfl⟩ := (mem_image isLinear_shown).1 hv
  simp only [mem_pairs, mem_withPad] at hp hq
  have left := (form_of_disjoint hp.2.2.1 hq.2.2.1).symm.trans (hC.form_eq_zero hp.1.1 hq.1.1)
  have right := (form_of_disjoint hp.2.2.2.1 hq.2.2.2.1).symm.trans (hC'.form_eq_zero hp.2.1.1 hq.2.1.1)
  rw [hp.2.2.2.2, hq.2.2.2.2] at left
  exact sub_eq_zero.2 (add_left_cancel (left.trans right.symm))

theorem valid_of_makeSpaces {C₀ C₁ : Padded} {J I : Finset (Fin n)} {K : Message} {S : Spaces} (h₀ : IsSelfDual C₀)
    (h₁ : IsSelfDual C₁) (hJ : #J = half) (hI : #I = half) (h : makeSpaces C₀ C₁ J I K = some S) : S.Valid := by
  obtain ⟨⟨first, second⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
  have first := (regular_withMessage K).2 first
  refine ⟨?_, fun _ hu _ => join_orthogonal h₁ (h₀.withMessage K) hu, fun u hu ((y, y'), τ) hv => ?_⟩
  · simp only [List.forall_mem_cons]
    exact ⟨first.isGraph, (first.compl h₁ (h₀.withMessage K) hJ hI).isGraph, second.isGraph, nofun⟩
  · exact join_orthogonal (v := ((y', y), -τ)) h₁ h₁ hu (by rw [compl_compl]; exact swap_mem_join hv)

end EKEM
