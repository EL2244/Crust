import Reproof.CompiledLeak
import Reproof.InstanceSoundness
/-! With distinct query points, the Ligero variant meets the hypothesis of the lower bound for unbounded adversaries (Theorem 5). -/
open Finset Classical Polynomial
noncomputable section
namespace Reproofs
open Law
namespace Inst
variable {F κ : Type} [Field F] [Fintype κ] (S : Inst F κ)

theorem view_inj (hL : Disjoint S.I S.L) {c₃ c₂ c₁ : S.Chal} (hc : Function.Injective c₂.2) {w r r'}
    (hr : r ∈ S.coinSet w) (hr' : r' ∈ S.coinSet w)
    (e : fed (S.msg r) [c₃, c₂, c₁] = fed (S.msg r') [c₃, c₂, c₁]) : r = r' := by
  simp only [fed, msg, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at e
  obtain ⟨e1, e2, e3⟩ := e
  have h1 : r.1 = r'.1 := funext fun i => sub_eq_zero.mp <|
    eq_zero_of_degree_lt_of_eval_finset_eq_zero (S.I ∪ univ.image fun q => (c₂.2 q).1)
      (dmono (dsub (hr.1 i).1 (hr'.1 i).1) (by
        rw [card_union_of_disjoint (hL.mono_right (image_subset_iff.mpr fun q _ => (c₂.2 q).2)),
          card_image_of_injective (f := fun q => (c₂.2 q).1) _ (Subtype.val_injective.comp hc)]
        simp [lam0])) fun a ha => by
      rcases mem_union.mp ha with h | h
      · simp [(hr.1 i).2 a h, (hr'.1 i).2 a h]
      · obtain ⟨q, -, rfl⟩ := mem_image.mp h
        have := congrFun e1 (c₂.2 q)
        simp only [Set.mem_range_self, ite_true] at this
        rw [eval_sub]; exact sub_eq_zero.mpr (congrFun (congrArg Prod.fst this) i)
  simp only [psi0, psi1, h1, add_left_inj] at e2 e3
  exact Prod.ext h1 (Prod.ext e2 e3)

theorem tight (hI : S.I.Nonempty) (hL : Disjoint S.I S.L) (c₃ c₂ c₁ : S.Chal)
    (hc : Function.Injective c₂.2) {x} {w : Bool → _} (hw : ∀ b, S.Rel x (w b))
    (hne : ∃ i, ∃ a ∈ S.I, w false i a ≠ w true i a) :
    ∃ (p : Fin (S.L.card + 1 - S.lam0) → S.L) (f : Bool → View S.Mes S.Chal → _ → Col F κ),
      Function.Injective p ∧ (∀ v j, f false v j ≠ f true v j) ∧ ∀ b r j, r ∈ S.coinSet (w b) →
        col r (p j) = f b (fed (S.msg r) [c₃, c₂, c₁], [c₃, c₂, c₁]) j := by
  obtain ⟨Δ, hd, hv, e⟩ := S.exists_delta hL c₃ c₂ c₁ (w false) (w true)
  obtain ⟨i, a, ha, hne⟩ := hne
  let B : Finset S.L := univ.filter fun ζ => (Δ i).eval ζ.1 ≠ 0
  have hB : S.L.card + 1 - S.lam0 ≤ B.card := by
    by_contra n
    have := S.vanish (hd i) B (by omega) fun ζ z => by simpa [B] using z
    exact hne (sub_eq_zero.mp (by rw [← hv i a ha, this, eval_zero])).symm
  let ρ : View S.Mes S.Chal → Coins F κ := fun v =>
    Classical.epsilon fun r => r ∈ S.coinSet (w false) ∧ fed (S.msg r) [c₃, c₂, c₁] = v.1
  have hρ : ∀ r ∈ S.coinSet (w false), ∀ c, ρ (fed (S.msg r) [c₃, c₂, c₁], c) = r := fun r hr c =>
    have := Classical.epsilon_spec (p := fun r' => r' ∈ S.coinSet (w false) ∧
      fed (S.msg r') [c₃, c₂, c₁] = fed (S.msg r) [c₃, c₂, c₁]) ⟨r, hr, rfl⟩
    S.view_inj hL hc this.1 hr this.2
  let p : Fin (S.L.card + 1 - S.lam0) → B := fun j => B.equivFin.symm (j.castLE hB)
  refine ⟨fun j => p j, fun b v j => col (if b then S.shift Δ c₁.1.1 c₁.1.2 (ρ v) else ρ v) (p j).1,
    Subtype.val_injective.comp (B.equivFin.symm.injective.comp (Fin.castLE_injective hB)),
    fun v j h => (mem_filter.mp (p j).2).2 ?_, fun b r j hr => ?_⟩
  · simpa [col, shift] using congrFun (congrArg Prod.fst h) i
  · cases b
    · simp only [hρ r hr, Bool.false_eq_true, ite_false]
    · have m := S.shift_mem hI (hw true) (hw false) (Δ := -Δ) (by simpa using hd)
        (fun i a ha => by simp [hv i a ha]) c₁.1.1 c₁.1.2 r hr
      have s : S.shift Δ c₁.1.1 c₁.1.2 (S.shift (-Δ) c₁.1.1 c₁.1.2 r) = r := by
        simpa using S.shift_neg (-Δ) c₁.1.1 c₁.1.2 r
      simp only [ite_true]
      conv_rhs => rw [← s, e, hρ _ m, s]
end Inst
end Reproofs
