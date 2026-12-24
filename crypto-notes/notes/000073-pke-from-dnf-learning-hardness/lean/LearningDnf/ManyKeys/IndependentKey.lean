import LearningDnf.ManyKeys.Garbling
import LearningDnf.ManyKeys.Masks

/-! # Second stage: a generator whose key is independent of its public data

The public data are the tables of the samples for the masks, and a uniform published function. A key consists of a garbling,
with its hidden point, and of uniform labels. This is the generator Φ of equation (10.7). -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace LearningDnf.ManyKeys
open Pke Finset

variable {T f μ ν C A L L' L'' ℓ : ℕ} {Piece κ M : Type} [Fintype Piece] [Fintype M] (Γ : Garbling T f ν (Blocks T f × M) A L')

/-- The new generator evaluates the published function at the hidden point, and removes the remainder of the garbled
circuit and the masks. -/
def output (key : Γ.Ω × (Fin ν → Labels T f μ C Piece (Slot T f ν Γ.View) M))
    (data : (Fin ν → Slot T f ν Γ.View × M → Blocks T f → Piece → V μ → F2) × Tables (Blocks T f × Blocks T f × M) Γ.Var)
    (α : Blocks T f × Blocks T f × M) : F2 :=
  data.2 α (Γ.point key.1) +
    (Γ.table key.1 α (Γ.point key.1) + ∑ k : Fin ν, mask Γ.view k (data.1 k) (key.2 k) α (Γ.point key.1))

theorem output_circuit (short : len (Fin ν → Slot T f ν Γ.View × M → Blocks T f → Piece → V μ → F2) + 2 ≤ 2 ^ ℓ)
    (key : Γ.Ω × (Fin ν → Labels T f μ C Piece (Slot T f ν Γ.View) M)) : LocalCirc (output Γ key) (2 ^ ℓ) := by
  refine .pi fun α => HasCirc.localCirc ?_
  have affine : IsAffine fun tables : Fin ν → Slot T f ν Γ.View × M → Blocks T f → Piece → V μ → F2 =>
      Γ.table key.1 α (Γ.point key.1) + ∑ k : Fin ν, mask Γ.view k (tables k) (key.2 k) α (Γ.point key.1) :=
    (IsAffine.const _).add <| .sum _ fun k => .sum _ fun v => .sum _ fun I => .add
      (.sum _ fun i => .sum _ fun q => .const_mul _ (IsProj.isAffine (by fun_prop))) (.const _)
  refine ((IsProj.hasCirc (s := 0) (by fun_prop)).add (affine.hasCirc.comp_proj IsProj.id.fst)).mono (le_trans ?_ short)
  rw [len_F2]
  omega

/-- **The second stage.** The outputs are pseudorandom given public data that were drawn independently of the key. -/
theorem independent_key [NeZero T] (G : SplitGenerator T f μ C Piece κ (Slot T f ν Γ.View × M) L'')
    (pads : len (Slot T f ν Γ.View × M → Blocks T f → F2) + 1 ≤ 2 ^ ℓ) (few : ν ≤ 2 ^ ℓ)
    (tables : len (Fin ν → Slot T f ν Γ.View × M → Blocks T f → Piece → V μ → F2) + 2 ≤ 2 ^ ℓ)
    (le : L + 2 ≤ L') (le' : L + 3 * ℓ + 6 ≤ L'') :
    RandomGiven L
      (fun p : (Γ.Ω × (Fin ν → Labels T f μ C Piece (Slot T f ν Γ.View) M)) × (Fin ν → G.Ω) × published Γ.view M =>
        (fun k => G.table (p.2.1 k), p.2.2.1))
      fun p => output Γ p.1 (fun k => G.table (p.2.1 k), p.2.2.1) := by
  obtain ⟨offset, hide⟩ := masks_hide (L := L + 2 + ℓ + 2) Γ.view G Γ.affine pads few (by omega)
  let Λ := Fin ν → Labels T f μ C Piece (Slot T f ν Γ.View) M
  let Low := low (Blocks T f × Blocks T f × M) Γ.Var T
  -- Anyone can add masks to the first stage, without knowing the hidden point.
  let masks (ω : Fin ν → G.Ω) (K : Λ) : Tables (Blocks T f × Blocks T f × M) Γ.Var :=
    ∑ k : Fin ν, fun α X => mask Γ.view k (G.table (ω k)) (K k + offset (ω k) X) α X
  have masked : RandomGiven (L + 2)
      (fun p : ((Fin ν → G.Ω) × Λ) × Γ.Ω × Low => (fun k => G.table (p.1.1 k), Γ.table p.2.1 + p.2.2.1 + masks p.1.1 p.1.2))
      fun p α => p.2.2.1 α (Γ.point p.2.1) := by
    rw [RandomGiven, ← law_equiv (Equiv.prodAssoc ((Fin ν → G.Ω) × Λ) (Γ.Ω × Low) (Blocks T f × Blocks T f × M → F2)).symm]
    exact Indist.law_prod fun ξ => Indist.map_shift (Alike.lower Γ.random le)
      (f := fun q => ((fun k => G.table (ξ.1 k), q.1 + masks ξ.1 ξ.2), q.2))
      (((IsShift.const _).prodMk (IsShift.id.fst.add_const _)).prodMk IsShift.id.snd)
  refine masked.transfer ?_
  -- Take the labels at the hidden point as coins in place of K. They are uniform and independent of the samples.
  let at_point (σ : Γ.Ω) (ω : Fin ν → G.Ω) : Λ := fun k => offset (ω k) (Γ.point σ)
  let coins : (Γ.Ω × Λ) × (Fin ν → G.Ω) × Low ≃ ((Fin ν → G.Ω) × Λ) × Γ.Ω × Low :=
    ⟨fun p => ((p.2.1, p.1.2 - at_point p.1.1 p.2.1), p.1.1, p.2.2), fun p =>
      ((p.2.1, p.1.2 + at_point p.2.1 p.1.1), p.1.1, p.2.2),
      fun p => by simp only [sub_add_cancel], fun p => by simp only [add_sub_cancel_right]⟩
  rw [← law_equiv coins]
  refine Indist.law_prod fun ⟨σ, U⟩ => ?_
  -- For a fixed key, the published function looks uniform, and the output is computed from it.
  obtain ⟨mem, alike⟩ := hide fun k ω => U k - offset ω (Γ.point σ)
  rw [blur_congr (W := published Γ.view M) (G := fun _ => -Γ.table σ) fun ω =>
    Submodule.sub_mem _ (mem ω) (Submodule.neg_mem _ (Submodule.mem_sup_right (Γ.mem σ)))] at alike
  have shifted : Alike (L + 2 + ℓ + 2) _ _ := Indist.map_shift alike (f := fun q => (q.1, Γ.table σ + q.2))
    (IsShift.id.fst.prodMk (.const_add _ IsShift.id.snd))
  have both := Alike.process shifted (IsProj.id.localCirc.prodMk (output_circuit Γ tables (σ, U))) le_rfl
  simp only [blur, law_map, add_neg_cancel_left] at both
  refine (law_congr fun p => ?_).subst (motive := fun μ => Alike _ μ _) both
  refine Prod.ext (congrArg (Prod.mk _) ((congrArg _ (add_comm ..)).trans (add_assoc ..).symm)) (funext fun α => ?_)
  simp only [output, Pi.add_apply, Finset.sum_apply, sub_add_cancel]
  exact (by decide : ∀ a b c : F2, a + (b + c) + (a + b) = c) _ _ _

end LearningDnf.ManyKeys
