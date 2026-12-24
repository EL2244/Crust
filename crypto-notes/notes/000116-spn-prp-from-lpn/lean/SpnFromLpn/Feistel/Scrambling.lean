import SpnFromLpn.Feistel.Fresh
import SpnFromLpn.Keyed.Tables

/-!
# Scrambling one set of wires by another (Definition 9.5 and Lemma 8.15)

An ideal step of the Feistel network merely permutes the values of its control, and gives its target a fresh value
whenever the control is new. A truly random shuffle does this for one deck, and such steps can be combined.
-/

noncomputable section
namespace SpnFromLpn.Feistel
open Complexity Cryptography Equiv Set

variable {A Q V W : Type} {C T U : Set W} {α β μ ν : Law (Perm (W → F2))} {f : Perm (W → F2)} {δ δ' : ℝ}

/-- The operations with the control `C` and the target `T`. The new control depends only on the old one, the new target
on the old control and target, and any other wire on itself. So they permute the values of every set `K` of wires that is
closed under this dependence. -/
def operations (C T : Set W) : Submonoid (Perm (W → F2)) where
  carrier := {f | ∀ K : Set W, (∀ w ∈ K, w ∈ C → C ⊆ K) → (∀ w ∈ K, w ∈ T → C ∪ T ⊆ K) → Permutes K f}
  one_mem' _ _ _ _ _ same := same
  mul_mem' hf hg K hC hT _ _ same := hf K hC hT (hg K hC hT same)

theorem operations_mono (h : f ∈ operations C T) (sub : T ⊆ U) : f ∈ operations C U :=
  fun K hC hU => h K hC fun w hK hT _ hv => hU w hK (sub hT) (hv.imp_right (@sub _))

/-- Nothing outside the target depends on wires `U` that include the target and miss the control. -/
theorem permutes_compl (h : f ∈ operations C T) (sub : T ⊆ U) (apart : C ⊆ Uᶜ) : Permutes Uᶜ f :=
  h _ (fun _ _ _ => apart) fun _ hw hT => (hw (sub hT)).elim

theorem permutes_control (h : f ∈ operations C T) (apart : C ⊆ Tᶜ) : Permutes C f :=
  h _ (fun _ _ _ _ => id) fun _ hC hT => (apart hC hT).elim

theorem onWires_mem_operations {E : A ⊕ Q ↪ W} (hC : ∀ a, E (.inl a) ∈ C) (hT : ∀ q, E (.inr q) ∈ T)
    {μ : Law (Perm (A ⊕ Q → F2))} (h : ∀ f ∈ μ.support, f ∈ permutesAddress A Q) :
    μ.map (onWires E) ∈ valuesIn (operations C T) := by
  intro _ hg K closedC closedT x y same w hw
  obtain ⟨f, hf, rfl⟩ := Law.mem_support_map.1 hg
  by_cases inside : ∃ v, E v = w
  · obtain ⟨a | q, rfl⟩ := inside <;> rw [onWires_apply, onWires_apply]
    · obtain ⟨π, hπ⟩ := h f hf
      have address : (fun a => x (E (.inl a))) = fun a => y (E (.inl a)) := funext fun b => same (closedC _ hw (hC a) (hC b))
      exact congrFun ((hπ fun v => x (E v)).trans ((congrArg π address).trans (hπ fun v => y (E v)).symm)) a
    · have all : (fun v => x (E v)) = fun v => y (E v) :=
        funext fun v => same (closedT _ hw (hT q) (v.rec (fun a => .inl (hC a)) fun q => .inr (hT q)))
      rw [all]
  · have outside (v) : E v ≠ w := fun h => inside ⟨v, h⟩
    rw [onWires_of_ne outside, onWires_of_ne outside, same hw]

variable [Finite W]

/-- A random operation that refreshes its target. -/
structure Scrambles (C T : Set W) (δ : ℝ) (μ : Law (Perm (W → F2))) : Prop where
  apart : C ⊆ Tᶜ
  values : μ ∈ valuesIn (operations C T)
  refreshes : Refreshes C T δ μ

theorem Scrambles.one : Scrambles C ∅ 0 1 := ⟨fun _ _ => id, one_mem _, refreshes_empty⟩

/-- The target may be scrambled one part at a time. -/
theorem Scrambles.mul (hν : Scrambles C T δ' ν) (hμ : Scrambles C U δ μ) : Scrambles C (U ∪ T) (δ' + δ) (ν * μ) := by
  have apart : C ⊆ (U ∪ T)ᶜ := fun _ h => Or.rec (hμ.apart h) (hν.apart h)
  have new := hν.refreshes.mul_spreads (spreads_of_permutes fun f hf => permutes_control (hμ.values f hf) hμ.apart)
  rw [add_zero] at new
  refine ⟨apart, mul_mem ?_ ?_, hμ.refreshes.union new ?_ ?_⟩
  · exact fun f hf => operations_mono (hν.values f hf) fun _ => Or.inr
  · exact fun f hf => operations_mono (hμ.values f hf) fun _ => Or.inl
  · exact fun f hf => permutes_compl (hν.values f hf) (fun _ => id) hν.apart
  · exact fun f hf => permutes_compl (hν.values f hf) (fun _ => Or.inr) apart

/-- **One good operation among others is enough.** -/
theorem Scrambles.among (h : Scrambles C T δ μ) (hα : α ∈ valuesIn (operations C T)) (hβ : β ∈ valuesIn (operations C T)) :
    Scrambles C T δ (α * μ * β) := by
  refine ⟨h.apart, mul_mem (mul_mem hα h.values) hβ, ?_⟩
  exact ((h.refreshes.stays fun f hf => permutes_compl (hα f hf) (fun _ => id) h.apart).mul_spreads
    (spreads_of_permutes fun f hf => permutes_control (hβ f hf) h.apart)).mono (add_zero δ).le

/-- A difference in the target survives (Lemma 9.7): either the control differs too, or both values are permuted alike. -/
theorem Scrambles.spreads_target {p : ℝ} (h : Scrambles C T δ μ) (spreads : Spreads C T p μ) : Spreads T T p μ := by
  refine ⟨spreads.nonneg, fun x y differ => ?_⟩
  by_cases control : EqOn x y C
  · refine (Law.pr_eq_zero_iff.2 fun f hf same => differ fun w hw => ?_).trans_le spreads.nonneg
    have both : Permutes (C ∪ T) f := h.values f hf _ (fun _ _ _ _ => Or.inl) fun _ _ _ _ => id
    exact both.eqOn_of_apply ((permutes_control (h.values f hf) h.apart control).union same) (Or.inr hw)
  · exact spreads.le x y control

theorem inv_mem_operations (h : μ ∈ valuesIn (operations C T)) : μ.map (·⁻¹) ∈ valuesIn (operations C T) := by
  intro _ hg K hC hT x y same
  obtain ⟨f, hf, rfl⟩ := Law.mem_support_map.1 hg
  refine (h f hf K hC hT).eqOn_of_apply ?_
  rwa [show f (f⁻¹ x) = x from f.apply_symm_apply x, show f (f⁻¹ y) = y from f.apply_symm_apply y]

/-! ## A truly random shuffle -/

/-- A uniform shuffle sends a card to a uniform position. -/
theorem law_shuffle_apply (d : Str 4) : (law fun h : Shuffle => h.val d) = unif (Str 4) := by
  refine law_eq_unif_of_symm fun a b => ?_
  obtain ⟨g, rfl⟩ := (alternatingGroup.isPretransitive_of_three_le_card (Str 4) (by simp)).exists_smul_eq b a
  exact ⟨Equiv.mulLeft g, fun h => g.val.injective.eq_iff⟩

theorem randomShuffle_permutesAddress [Finite A] : ∀ f ∈ (randomShuffle A).support, f ∈ permutesAddress A (Fin 4) := by
  intro _ h
  obtain ⟨γ, rfl⟩ := mem_support_law.1 h
  exact ⟨1, fun _ => rfl⟩

/-- Queries with different addresses have their decks shuffled independently. -/
theorem randomShuffle_refreshes [Finite A] (E : A ⊕ Fin 4 ↪ W) :
    Refreshes (range fun a => E (.inl a)) (range (Function.Embedding.inr.trans E)) 0
      ((randomShuffle A).map (onWires E)) := by
  refine ⟨le_rfl, fun ι _ x distinct => .of_eq ?_ (by simp)⟩
  let deck : Fin 4 ↪ W := Function.Embedding.inr.trans E
  have injective : Function.Injective fun i a => x i (E (.inl a)) := fun i j same =>
    distinct i j fun _ ⟨a, ha⟩ => ha ▸ congrFun same a
  have cards := (law_comp (law_restrict injective) _).trans (law_pi_unif fun i => law_shuffle_apply fun j => x i (deck j))
  have exact : images ((randomShuffle A).map (onWires E)) x = (Law.pure x).bind (refresh (range deck)) := by
    rw [Law.pure_bind, refresh_range, ← law_comp cards]
    refine law_congr (X := fun γ i => onWires E (controlled γ) (x i)) fun γ => funext fun i =>
      funext_inside_outside deck (fun j => ?_) fun w hw => ?_
    · exact (onWires_apply E _ _ (.inr j)).trans (deck.injective.extend_apply ..).symm
    · refine .trans ?_ (Function.extend_apply' _ _ _ (not_exists.2 hw)).symm
      by_cases inside : ∃ a, E (.inl a) = w
      · obtain ⟨a, rfl⟩ := inside
        exact onWires_apply ..
      · exact onWires_of_ne (Sum.rec (fun a h => inside ⟨a, h⟩) hw) ..
  rw [exact, bind_refresh_refresh, union_self]

end SpnFromLpn.Feistel
