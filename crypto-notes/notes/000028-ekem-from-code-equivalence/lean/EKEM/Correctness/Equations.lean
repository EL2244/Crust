import EKEM.Scheme.Regular

/-! # Why the equations of a quarter can be false, or too few (Step 2 of Proposition 10.3)

Here the two public codes are the same, and the mask and the secret map are the identity. An equation is false only if
it comes from a false pair, and the difference of that pair is a codeword with many zeros. The equations miss a message
only if, by duality, its vector is the second block of a codeword that vanishes on the quarter. -/

noncomputable section
namespace EKEM
open Module Finset

/-- The words that vanish on `A` and on the second block. -/
def halfSpace (A : Finset (Fin n)) : Submodule F Word := vanishing A ⊓ LinearMap.ker secondBlock

/-- A linear function that vanishes where `f` does is a function of `f`. -/
theorem exists_form_of_kernel {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [QuadraticSpace F W] [Module.Finite F W] (X : Submodule F V) (f : V →ₗ[F] W) (φ : V →ₗ[F] F)
    (h : ∀ x ∈ X, f x = 0 → φ x = 0) : ∃ y, ∀ x ∈ X, form (f x) y + φ x = 0 := by
  obtain ⟨l, one, zero⟩ := Submodule.exists_dual_eq_one_of_notMem (S := X.map (f.prod φ)) (v := (0, 1))
    fun ⟨x, hx, eq⟩ => one_ne_zero ((congrArg (·.2) eq).symm.trans (h x hx (congrArg (·.1) eq)))
  obtain ⟨y, hy⟩ := QuadraticSpace.exists_form_eq (l ∘ₗ .inl F W F)
  refine ⟨y, fun x hx => ?_⟩
  have split : f.prod φ x = (f x, 0) + φ x • (0, 1) := by simp
  rw [form_comm, hy, ← zero _ ⟨x, hx, rfl⟩, split, map_add, map_smul, one, smul_eq_mul, mul_one]
  rfl

variable {C : Submodule F Word} {θ : Word} {A A' : Finset (Fin n)} {K K' : Message}

/-- Blocks that are orthogonal to the codewords on `A` belong to a codeword that vanishes on `A`. -/
theorem exists_codeword (hC : C.SelfDual) (A : Finset (Fin n)) (b e : Block)
    (h : ∀ c ∈ C, c ∈ vanishing Aᶜ → form (block₁ c) b + form (block₂ c) e = 0) :
    ∃ v ∈ C, v ∈ vanishing A ∧ v.2 = (b, e) := by
  obtain ⟨y, hy⟩ := exists_form_of_kernel C (entriesOn Aᶜ) (form.flip b ∘ₗ firstBlock + form.flip e ∘ₗ secondBlock)
    fun c hc zero => h c hc (entriesOn_eq_zero.1 zero)
  obtain ⟨⟨v, _⟩, hv, rfl, rfl⟩ := exists_entriesOn _ y (b, e)
  exact ⟨_, hC.mem_iff.2 fun c hc => (form_of_vanishing hv c).trans (hy c hc), by rwa [compl_compl] at hv, rfl⟩

/-- A pair of codewords that Bob keeps. -/
structure IsPair (C : Submodule F Word) (A A' : Finset (Fin n)) (c c' : Word) : Prop where
  left : c ∈ C ⊓ vanishing Aᶜ
  right : c' ∈ C ⊓ vanishing A'ᶜ
  block : block₁ c = block₁ c'

theorem mem_join_withPad {θ' : Word} {y y' : Block} {τ : F} : ((y, y'), τ) ∈ join (withPad C θ) A (withPad C θ') A' ↔
    ∃ c c', IsPair C A A' c c' ∧ block₂ c = y ∧ block₂ c' = y' ∧ form θ c - form θ' c' = τ := by
  simp only [mem_join, mem_pairs, mem_withPad]
  exact ⟨fun ⟨p, ⟨h, h', a, a', b⟩, eq⟩ => ⟨_, _, ⟨⟨h.1, a⟩, ⟨h'.1, a'⟩, b⟩, by rwa [← h.2, ← h'.2]⟩,
    fun ⟨c, c', h, eq⟩ => ⟨((c, _), c', _), ⟨⟨h.left.1, rfl⟩, ⟨h.right.1, rfl⟩, h.left.2, h.right.2, h.block⟩, eq⟩⟩

variable (C θ A A' K) in
/-- The space that Bob sends for two halves. -/
def sent : Relation := join (withPad C θ) A (withMessage K (withPad C θ)) A'

theorem mem_sent {y y' : Block} {τ : F} : ((y, y'), τ) ∈ sent C θ A A' K ↔ ∃ c c', IsPair C A A' c c' ∧
    block₂ c = y ∧ block₂ c' = y' ∧ form θ (c - c') + form (block₂ c') (messageVector K) = τ := by
  have pad (c c' : Word) : form θ c - form (θ - (0, 0, messageVector K)) c' =
      form θ (c - c') + form (block₂ c') (messageVector K) := by
    rw [map_sub, map_sub, LinearMap.sub_apply, form_comm ((0, 0, _) : Word), form_prod c', form_prod c'.2, map_zero,
      map_zero]
    ring
  simp only [sent, withMessage_withPad, mem_join_withPad, pad]

theorem form_messageVector_sub {y : Block} {τ : F} (h : τ = blockDot y (messageVector K))
    (h' : τ = blockDot y (messageVector K')) : form y (messageVector (K' - K)) = 0 :=
  (map_sub (form y ∘ₗ isLinear_messageVector.mk' _) K' K).trans (sub_eq_zero.2 (h'.symm.trans h))

/-! ## The quarter that the two halves share -/

variable (C θ A A' K) in
def SolvesShared (K' : Message) : Prop := ∀ y τ, ((y, y), τ) ∈ sent C θ A A' K → τ = blockDot y (messageVector K')

theorem exists_of_false_shared (h : ¬ SolvesShared C θ A A' K K) :
    ∃ v ∈ C, v ∈ vanishing (A'ᶜ ∩ Aᶜ) ∧ v.2 = (0, 0) ∧ v ≠ 0 := by
  refine by_contra fun none => h fun y τ mem => ?_
  obtain ⟨c, c', pair, same, rfl, rfl⟩ := mem_sent.1 mem
  have : c - c' = 0 := by_contra fun ne => none ⟨_, C.sub_mem pair.left.1 pair.right.1,
    sub_mem (vanishing_anti inter_subset_right pair.left.2) (vanishing_anti inter_subset_left pair.right.2),
    Prod.ext (sub_eq_zero.2 pair.block) (sub_eq_zero.2 same), ne⟩
  rw [this, map_zero, zero_add, form_block]

theorem exists_of_ambiguous_shared (hC : C.SelfDual) (h : SolvesShared C θ A A' K K) (h' : SolvesShared C θ A A' K K') :
    ∃ v ∈ C, v ∈ vanishing (A' ∩ A) ∧ v.2 = (0, messageVector (K' - K)) := by
  refine exists_codeword hC _ _ _ fun c hc zero => ?_
  have mem := (mem_sent (θ := θ) (K := K)).2 ⟨c, c,
    ⟨⟨hc, vanishing_anti (compl_subset_compl.2 inter_subset_right) zero⟩,
    ⟨hc, vanishing_anti (compl_subset_compl.2 inter_subset_left) zero⟩, rfl⟩, rfl, rfl, rfl⟩
  rw [map_zero, zero_add, form_messageVector_sub (h _ _ mem) (h' _ _ mem)]

/-! ## The quarter that Alice reaches through `Γ` -/

variable (C θ A A' K) in
def SolvesMixed (K' : Message) : Prop :=
  ∀ y y' τ s, ((y, y'), τ) ∈ sent C θ A A' K → ((y, y'), s) ∈ join (withPad C θ) A (withPad C θ) Aᶜ →
    τ - s = blockDot y' (messageVector K')

theorem exists_of_false_mixed (h : ¬ SolvesMixed C θ A A' K K) :
    ∃ u ∈ C ⊓ halfSpace Aᶜ, ∃ v ∈ C, v ∈ vanishing (A'ᶜ ∩ A) ∧ v.2 = (block₁ u, 0) ∧ v ≠ u := by
  refine by_contra fun none => h fun y y' τ s mem mem' => ?_
  obtain ⟨c, c', pair, rfl, rfl, rfl⟩ := mem_sent.1 mem
  obtain ⟨d, d', pair', same, same', rfl⟩ := mem_join_withPad.1 mem'
  have : c' - d' = c - d := by_contra fun ne => none
    ⟨_, ⟨C.sub_mem pair.left.1 pair'.left.1, sub_mem pair.left.2 pair'.left.2, sub_eq_zero.2 same.symm⟩,
      _, C.sub_mem pair.right.1 pair'.right.1,
      sub_mem (vanishing_anti inter_subset_left pair.right.2) (vanishing_anti (by simp) pair'.right.2),
      Prod.ext (congrArg₂ (· - ·) pair.block pair'.block).symm (sub_eq_zero.2 same'.symm), ne⟩
  have pads := congrArg (form θ) this
  simp only [map_sub, ← form_block] at pads ⊢
  linear_combination -pads

theorem exists_of_ambiguous_mixed (hC : C.SelfDual) (h : SolvesMixed C θ A A' K K) (h' : SolvesMixed C θ A A' K K') :
    ∃ u ∈ C ⊓ halfSpace A, ∃ v ∈ C, v ∈ vanishing (A' ∩ Aᶜ) ∧ v.2 = (block₁ u, messageVector (K' - K)) := by
  obtain ⟨b, hb⟩ := exists_form_of_kernel ((C ⊓ vanishing Aᶜ).prod (C ⊓ vanishing (A' ∩ Aᶜ)ᶜ))
    (firstBlock ∘ₗ (.snd F _ _ - .fst F _ _)) (form.flip (messageVector (K' - K)) ∘ₗ secondBlock ∘ₗ .snd F _ _)
    fun (c, c') ⟨hc, hc', zero⟩ block => by
      have pair {S} (sub : A' ∩ Aᶜ ⊆ S) : IsPair C A S c c' :=
        ⟨hc, ⟨hc', vanishing_anti (compl_subset_compl.2 sub) zero⟩, (sub_eq_zero.1 block).symm⟩
      have mem := (mem_sent (θ := θ) (K := K)).2 ⟨c, c', pair inter_subset_left, rfl, rfl, rfl⟩
      have mem' := (mem_join_withPad (θ := θ) (θ' := θ)).2 ⟨c, c', pair inter_subset_right, rfl, rfl, rfl⟩
      exact form_messageVector_sub (h _ _ _ _ mem mem') (h' _ _ _ _ mem mem')
  have both {c c'} (hc) (hc') : form (firstBlock (c' - c)) b + form (secondBlock c') (messageVector (K' - K)) = 0 :=
    hb (c, c') ⟨hc, hc'⟩
  obtain ⟨⟨u, _⟩, hu, zero, rfl⟩ := exists_codeword hC A b 0 fun c hc zero => by
    simpa only [map_zero, LinearMap.zero_apply, add_zero, zero_sub, map_neg, LinearMap.neg_apply, neg_eq_zero,
      firstBlock_apply] using both (c := c) (c' := 0) ⟨hc, zero⟩ (zero_mem _)
  exact ⟨_, ⟨hu, zero, rfl⟩, exists_codeword hC _ _ _ fun c hc zero => by
    simpa only [sub_zero, firstBlock_apply, secondBlock_apply] using both (c := 0) (c' := c) (zero_mem _) ⟨hc, zero⟩⟩

end EKEM
