import Shared.Cryptography.Asymptotics
import Shared.Probability.Basic
import OTThreshold.Definitions.Predictors

/-! # Limits along a set of security parameters -/

namespace OTThreshold
open Asymptotics Filter
open Cryptography (Negligible)

variable {I J : Set ℕ} {P : ℕ → Prop} {x y : ℕ → ℝ} {a b δ : ℝ}

theorem eventually_along : (∀ᶠ κ in along I, P κ) ↔ ∀ᶠ κ in atTop, κ ∈ I → P κ := eventually_inf_principal

theorem along_le_atTop : along I ≤ atTop := inf_le_left

theorem along_mono (h : J ⊆ I) : along J ≤ along I := inf_le_inf_left _ (principal_mono.2 h)

theorem eventually_mem_along : ∀ᶠ κ in along I, κ ∈ I := mem_inf_of_right (mem_principal_self I)

theorem exists_of_eventually (hI : I.Infinite) (h : ∀ᶠ κ in along I, P κ) : ∃ κ ∈ I, P κ :=
  have : (along I).NeBot := frequently_mem_iff_neBot.1 (Nat.frequently_atTop_iff_infinite.2 hI)
  (eventually_mem_along.and h).exists

theorem Often.imp {P Q : Set ℕ → Prop} (h : Often P) (imp : ∀ J, P J → Q J) : Often Q := fun I hI =>
  let ⟨J, sub, hJ, h⟩ := h I hI
  ⟨J, sub, hJ, imp J h⟩

/-- **Remark 12.2.** One set serves for finitely many things, if each of them passes to subsets. -/
theorem Often.pi {ι : Type} [Finite ι] {F : ι → Set ℕ → Type} (h : ∀ i, Often fun J => Nonempty (F i J))
    (subset : ∀ {i I J}, F i I → J ⊆ I → F i J) : Often fun J => Nonempty (∀ i, F i J) := fun I hI => by
  have listed (l : List ι) : ∃ J ⊆ I, J.Infinite ∧ ∀ i ∈ l, Nonempty (F i J) := by
    induction l with
    | nil => exact ⟨I, subset_rfl, hI, nofun⟩
    | cons i l ih =>
      obtain ⟨I', sub', infinite', earlier⟩ := ih
      obtain ⟨J, sub, infinite, new⟩ := h i I' infinite'
      exact ⟨J, sub.trans sub', infinite, List.forall_mem_cons.2 ⟨new, fun j hj => (earlier j hj).map (subset · sub)⟩⟩
  have := Fintype.ofFinite ι
  obtain ⟨J, sub, infinite, all⟩ := listed Finset.univ.toList
  exact ⟨J, sub, infinite, ⟨fun i => (all i (by simp)).some⟩⟩

/-- If one of two things holds for every `κ`, then the same one holds infinitely often. -/
theorem often_or {Q : ℕ → Prop} (h : ∀ κ, P κ ∨ Q κ) : Often fun J => (∀ κ ∈ J, P κ) ∨ ∀ κ ∈ J, Q κ := fun I hI => by
  have cover : I ⊆ {κ | κ ∈ I ∧ P κ} ∪ {κ | κ ∈ I ∧ Q κ} := fun κ hκ => (h κ).imp (.intro hκ) (.intro hκ)
  rcases Set.infinite_union.1 (hI.mono cover) with hJ | hJ
  exacts [⟨_, fun _ => And.left, hJ, .inl fun _ => And.right⟩, ⟨_, fun _ => And.left, hJ, .inr fun _ => And.right⟩]

theorem eventually_div_le (c : ℝ) (hδ : 0 < δ) : ∀ᶠ κ : ℕ in along I, c / κ ≤ δ :=
  along_le_atTop ((tendsto_const_div_atTop_nhds_zero_nat c).eventually_le_const hδ)

/-! ## The limit superior -/

theorem limsupLE_iff : LimsupLE I x a ↔ ∀ δ : ℝ, 0 < δ → ∀ᶠ κ in along I, x κ ≤ a + δ := by
  rw [LimsupLE, limsup_le_iff']
  refine ⟨fun h δ hδ => mod_cast h (a + δ : ℝ) (mod_cast lt_add_of_pos_right a hδ), fun h c lt => ?_⟩
  obtain ⟨b, above, below⟩ := EReal.lt_iff_exists_real_btwn.1 lt
  filter_upwards [h (b - a) (sub_pos.2 (mod_cast above))] with κ le
  exact (EReal.coe_le_coe (by linarith)).trans below.le

namespace LimsupLE

theorem eventually_le_add (h : LimsupLE I x a) (hδ : 0 < δ) : ∀ᶠ κ in along I, x κ ≤ a + δ := limsupLE_iff.1 h δ hδ

theorem eventually_le (h : LimsupLE I x a) (lt : a < b) : ∀ᶠ κ in along I, x κ ≤ b := by
  simpa using h.eventually_le_add (sub_pos.2 lt)

theorem of_eventually (h : ∀ᶠ κ in along I, x κ ≤ a) : LimsupLE I x a :=
  limsup_le_of_le (h := h.mono fun _ => EReal.coe_le_coe)

theorem const (a : ℝ) : LimsupLE I (fun _ => a) a := of_eventually (.of_forall fun _ => le_rfl)

theorem mono (h : LimsupLE I x a) (hx : ∀ κ, y κ ≤ x κ) (ha : a ≤ b) : LimsupLE I y b :=
  (limsup_le_limsup (.of_forall fun κ => EReal.coe_le_coe (hx κ))).trans (le_trans h (EReal.coe_le_coe ha))

theorem subset (h : LimsupLE I x a) (sub : J ⊆ I) : LimsupLE J x a := (limsup_le_limsup_of_le (along_mono sub)).trans h

theorem add (hx : LimsupLE I x a) (hy : LimsupLE I y b) : LimsupLE I (fun κ => x κ + y κ) (a + b) :=
  (EReal.limsup_add_le (.inr (ne_top_of_le_ne_top (EReal.coe_ne_top b) hy))
    (.inl (ne_top_of_le_ne_top (EReal.coe_ne_top a) hx))).trans (add_le_add hx hy)

theorem const_mul (h : LimsupLE I x a) {c : ℝ} (hc : 0 ≤ c) : LimsupLE I (fun κ => c * x κ) (c * a) := by
  rcases (along I).eq_or_neBot with finite | _
  · simp [LimsupLE, finite]
  have hc : (0 : EReal) ≤ c := mod_cast hc
  exact (EReal.limsup_const_mul_of_nonneg_of_ne_top (u := fun κ => x κ) hc (EReal.coe_ne_top c)).trans_le
    (mul_le_mul_of_nonneg_left h hc)

theorem sum {ι : Type} (s : Finset ι) {x : ι → ℕ → ℝ} {a : ι → ℝ} (h : ∀ i, LimsupLE I (x i) (a i)) :
    LimsupLE I (fun κ => ∑ i ∈ s, x i κ) (∑ i ∈ s, a i) := by
  induction s using Finset.cons_induction with
  | empty => exact const 0
  | cons i s _ ih => simpa only [Finset.sum_cons] using (h i).add ih

theorem ex {Ω : Type} (μ : Law Ω) {x : Ω → ℕ → ℝ} {a : Ω → ℝ} (h : ∀ ω, LimsupLE I (x ω) (a ω)) :
    LimsupLE I (fun κ => μ.ex fun ω => x ω κ) (μ.ex a) := by
  simpa only [μ.ex_eq_sum_support] using sum μ.support fun ω => (h ω).const_mul (μ.mass_nonneg ω)

end LimsupLE

/-! ## Negligible functions -/

theorem negligibleOn_univ : NegligibleOn .univ x ↔ Negligible x := by simp [NegligibleOn, along, Negligible]

namespace NegligibleOn

theorem of_negligible (h : Negligible x) (I : Set ℕ) : NegligibleOn I x := fun c => (h c).mono_left along_le_atTop

theorem div_two_pow (C : ℝ) : NegligibleOn I fun κ => C / 2 ^ κ :=
  ((of_negligible .inv_two_pow I).const_mul C).congr fun _ => mul_one_div ..

/-- It is enough to fall below every inverse polynomial, up to a constant factor. -/
theorem of_factor (C : ℝ) (h : ∀ c : ℕ, ∀ᶠ κ in along I, |x κ| ≤ C * (1 / (κ : ℝ) ^ c)) : NegligibleOn I x := by
  refine (superpolynomialDecay_iff_abs_isBoundedUnder x (tendsto_natCast_atTop_atTop.mono_left along_le_atTop)).2 fun c =>
    isBoundedUnder_of_eventually_le (a := C) ?_
  filter_upwards [h c, along_le_atTop (eventually_gt_atTop 0)] with κ small (pos : 0 < κ)
  rwa [abs_mul, abs_of_pos (by positivity), ← le_div_iff₀' (by positivity), ← mul_one_div]

theorem eventually_le (h : NegligibleOn I x) (hδ : 0 < δ) : ∀ᶠ κ in along I, x κ ≤ δ := by
  simpa using (h 0).eventually_le_const hδ

theorem limsupLE (h : NegligibleOn I x) : LimsupLE I x 0 := limsupLE_iff.2 fun δ hδ => h.eventually_le (by linarith)

end NegligibleOn
end OTThreshold
