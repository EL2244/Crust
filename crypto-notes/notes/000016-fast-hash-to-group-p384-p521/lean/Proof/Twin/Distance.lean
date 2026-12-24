import Proof.Game.Sampler
import Proof.Statistics
import Spec.Distance

/-! # The notions of Spec/Distance as counts, and their transport along bijections -/
namespace HashToGroup
open Finset
open HashToGroup.Proof (fibre tv ExactOn)
open HashToGroup.Game (jointDist)
open scoped Classical

variable {α α' β β' Ω Ω' : Type}

theorem ncard_congr [Fintype α'] (e : α ≃ α') {P : α → Prop} {Q : α' → Prop} [DecidablePred Q]
    (h : ∀ a, P a ↔ Q (e a)) : {a | P a}.ncard = #{a | Q a} := by
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ e.injective]
  congr 1; ext x
  obtain ⟨a, rfl⟩ := e.surjective x
  simp [h]

theorem preimages_congr [Fintype α'] (e : α ≃ α') (d : β ≃ β') {f : α → β} {f' : α' → β'}
    (h : ∀ a, d (f a) = f' (e a)) (y : β) : preimages f y = fibre f' (d y) :=
  ncard_congr e fun a => by rw [← h, d.apply_eq_iff_eq]

theorem preimages_eq [Fintype α] (f : α → β) (y : β) : preimages f y = fibre f y :=
  ncard_congr (.refl α) fun _ => .rfl

theorem uniform_map [Fintype α] [Nonempty α] (f : α → β) (y : β) :
    ((uniform α).map f y).toReal = (preimages f y : ℝ) / Fintype.card α := by
  rw [preimages_eq, fibre, PMF.map_apply, tsum_fintype]
  simp [← Finset.sum_filter, eq_comm (a := y), div_eq_mul_inv]

theorem uniform_apply [Fintype α] [Nonempty α] (a : α) : (uniform α a).toReal = 1 / Fintype.card α := by simp

variable [Fintype α] [Nonempty α] [Fintype α'] [Fintype β] [Nonempty β] [Fintype β'] [Fintype Ω] [Nonempty Ω]
  [Fintype Ω']

theorem bias_congr (e : α ≃ α') (d : β ≃ β') {f : α → β} {f' : α' → β'} (h : ∀ a, d (f a) = f' (e a)) :
    bias f = tv f' := by
  simp only [bias, distance, tv, uniform_map, uniform_apply, preimages_congr e d h, Fintype.card_congr e,
    Fintype.card_congr d]
  rw [← d.sum_comp]; ring

omit [Fintype α] [Nonempty α] [Fintype α'] in
theorem success_congr (e : Ω ≃ Ω') {a : Ω → Option α} {a' : Ω' → Option α'}
    (h : ∀ ω, (a ω).isSome = (a' (e ω)).isSome) :
    success a = (#{ω | (a' ω).isSome} : ℝ) / Fintype.card Ω' := by
  rw [success, uniform_map, preimages, ncard_congr e (Q := fun ω => (a' ω).isSome) fun ω => by rw [h],
    Fintype.card_congr e]

omit [Fintype α] [Nonempty α] [Fintype α'] [Fintype β'] [Fintype Ω] [Nonempty Ω] [Fintype Ω'] in
theorem exact_congr (e : Ω ≃ Ω') (d : α ≃ α') {a : Ω → Option α} {a' : Ω' → Option α'}
    (h : ∀ ω, (a ω).map d = a' (e ω)) {S : Set α} {f : α' → β'} {S' : Set α'} {y : β'}
    (hS : ∀ x, x ∈ S ↔ d x ∈ S' ∧ f (d x) = y) : Exact a S ↔ ExactOn f S' y a' := by
  have key (ω x) : a' (e ω) = some (d x) ↔ a ω = some x := by
    rw [← h]; cases a ω <;> simp
  simp only [Exact, ExactOn, d.surjective.forall, hS, and_imp]
  refine and_congr (by simp only [e.surjective.forall, key]) (forall₃_congr fun x _ _ => ?_)
  exact e.existsUnique_congr fun ω => (key ω x).symm

/-- Failure is a further outcome. -/
theorem inverseBias_eq (invert : β → Ω → Option α) :
    inverseBias invert = (1 / 2) * (∑ a, |(#{c : β × Ω | invert c.1 c.2 = some a} : ℝ) / Fintype.card (β × Ω)
      - 1 / Fintype.card α| + (#{c : β × Ω | invert c.1 c.2 = none} : ℝ) / Fintype.card (β × Ω)) := by
  have h0 : preimages (some : α → Option α) none = 0 := by simp [preimages]
  have h1 (a : α) : preimages (some : α → Option α) (some a) = 1 := by simp [preimages]
  simp only [inverseBias, distance, Fintype.sum_option, uniform_map, h0, h1]
  simp only [preimages_eq, fibre, Nat.cast_zero, zero_div, sub_zero, Nat.cast_one]
  rw [abs_of_nonneg (by positivity)]; ring_nf

theorem inverseBias_congr [Nonempty α'] [Nonempty β'] [Nonempty Ω'] (e : α ≃ α') (d : β ≃ β') (c : Ω ≃ Ω')
    {i : β → Ω → Option α} {i' : β' → Ω' → Option α'} (h : ∀ y ω, (i y ω).map e = i' (d y) (c ω)) :
    inverseBias i = inverseBias i' := by
  have h0 (o) := preimages_congr (d.prodCongr c) e.optionCongr (f := fun x => i x.1 x.2) (f' := fun x => i' x.1 x.2)
    (fun x => h ..) o
  have h' (o) := preimages_congr e e.optionCongr (f := some) (f' := some) (fun _ => rfl) o
  simp only [inverseBias, distance, uniform_map, h0, h', Fintype.card_congr e, Fintype.card_congr (d.prodCongr c)]
  simp only [preimages_eq]
  rw [← e.optionCongr.sum_comp]

omit [Nonempty α] [Nonempty β] [Nonempty Ω] in
theorem jointDist_congr (e : α ≃ α') (d : β ≃ β') (c : Ω ≃ Ω') {f : α → β} {f' : α' → β'}
    {s : β → Ω → α} {s' : β' → Ω' → α'} (h : ∀ a, d (f a) = f' (e a)) (hs : ∀ y ω, e (s y ω) = s' (d y) (c ω)) :
    jointDist f s = jointDist f' s' := by
  simp only [jointDist, ← e.sum_comp, ← d.sum_comp, ← h, d.apply_eq_iff_eq, Fintype.card_congr e,
    Fintype.card_congr d, Fintype.card_congr c]
  congr! 6 with x _ y
  exact congrArg _ (Finset.card_equiv c fun ω => by simp [← hs])

end HashToGroup
