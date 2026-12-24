import ThreeXors.AnyPredicate.NoisyParities.ClosurePropertiesOfHiding
import Foundations.Math.BinomialMod2

/-! # The sum of strings that are usually hidden

Suppose that a string agrees, with probability at least 3/4, with one that is pseudorandom with advantage δ given a
public part. Then the sum of t independent copies is pseudorandom with advantage 2δ + 2^-t given all the public parts,
against the same size (`hides_xor`).

This belongs to step 6 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace NoisyTools.DecP
open Pke Pke.Keys Finset

/-- Three independent coins may be drawn in another order and grouping. -/
theorem bind_law_regroup_coins {A B C α : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Finite C] [Nonempty C]
    (F : A → B → C → α) :
    ((unif A).bind fun a => law fun p : B × C => F a p.1 p.2) = law fun p : (A × C) × B => F p.1.1 p.2 p.1.2 :=
  (law_prod fun p : A × B × C => F p.1 p.2.1 p.2.2).symm.trans
    (law_equiv (⟨fun p => ((p.1, p.2.2), p.2.1), fun p => (p.1.1, p.2, p.1.2), fun _ => rfl,
      fun _ => rfl⟩ : A × B × C ≃ (A × C) × B) fun p => F p.1.1 p.2 p.1.2)

/-- A uniform string stays uniform, and independent of X, when a function of the coins of X is added to it. -/
theorem law_uniform_absorbs_offset {B U α : Type} [Finite B] [Nonempty B] [Finite U] [AddGroup U] (X : B → α)
    (c : B → U) : (law fun p : B × U => (X p.1, p.2 + c p.1)) = law fun p : B × U => (X p.1, p.2) :=
  law_comp_snd (e := fun b u => u + c b) (fun b => law_add_right (c b)) fun p => (X p.1, p.2)

/-- If π agrees with a hidden string ϱ with probability 3/4, then sums of copies of π are hidden. Each further copy
halves the advantage and adds δ: replacing its π by ϱ matters only when the two differ, and then the other copies hide
the change. -/
theorem xor_lemma_of_usually_hidden {Ω A U : Type} [Finite Ω] [Nonempty Ω] [Bits A] [Finite A] [Bits U] [AddCommGroup U]
    [LinearBits U] [Finite U] {P : Ω → A} {π ϱ : Ω → U} {s : ℕ} {δ : ℝ}
    (hide : (law fun ω => (P ω, ϱ ω)) ≈[s, δ] law fun p : Ω × U => (P p.1, p.2))
    (rare : ((unif Ω).pr fun ω => π ω ≠ ϱ ω) ≤ 1 / 4) (t : ℕ) :
    (law fun ω : Fin t → Ω => (fun h => P (ω h), ∑ h, π (ω h))) ≈[s, 2 * δ + 1 / 2 ^ t]
      law fun p : (Fin t → Ω) × U => (fun h => P (p.1 h), p.2) := by
  classical
  have h₀ := hide.nonneg
  induction t with
  | zero => exact (close_one _ _).indist.mono le_rfl (by simp; linarith)
  | succ t ih =>
    have E₀ := ih.nonneg
    generalize hE : 2 * δ + 1 / 2 ^ t = E at ih E₀
    -- Given the coins a of the new copy, `Y g` adds `g a` to the other copies, and Z has a uniform string.
    let Y (g : Ω → U) (a : Ω) : Law ((Fin (t + 1) → A) × U) :=
      law fun ρ : Fin t → Ω => ((Fin.cons (P a) (fun h => P (ρ h)) : Fin (t + 1) → A), g a + ∑ h, π (ρ h))
    let Z (a : Ω) : Law ((Fin (t + 1) → A) × U) :=
      law fun p : (Fin t → Ω) × U => ((Fin.cons (P a) (fun h => P (p.1 h)) : Fin (t + 1) → A), p.2)
    have cons (a : Ω) (ρ : Fin t → Ω) : (fun h => P ((Fin.cons a ρ : Fin (t + 1) → Ω) h)) =
        (Fin.cons (P a) (fun h => P (ρ h)) : Fin (t + 1) → A) := funext fun h => Fin.cases rfl (fun _ => rfl) h
    -- By induction the other copies hide any such summand, with advantage E.
    have one (g : Ω → U) (a : Ω) : Y g a ≈[s, E] Z a := by
      have := ih.map_shift (f := fun y : (Fin t → A) × U => ((Fin.cons (P a) y.1 : Fin (t + 1) → A), g a + y.2))
        (.prodMk (IsProj.cons (.const _) IsProj.id.fst).isShift (.const_add _ IsShift.id.snd))
      rw [law_map, law_map] at this
      exact indist_congr this rfl (law_comp_snd (Ξ := Fin t → Ω) (fun _ => law_add_left (g a))
        (fun p => ((Fin.cons (P a) (fun h => P (p.1 h)) : Fin (t + 1) → A), p.2)))
    -- Replacing π by ϱ in the new copy costs 2E when they differ, and so at most E/2 on average.
    have first : (unif Ω).bind (Y π) ≈[s, E / 2] (unif Ω).bind (Y ϱ) := by
      refine (Indist.bind_ex (unif Ω) (e := fun a => (2 * E) * if π a ≠ ϱ a then 1 else 0) fun a => ?_).mono le_rfl ?_
      · by_cases e : π a = ϱ a
        · have : Y π a = Y ϱ a := by simp only [Y, e]
          rw [this]
          simpa [e] using Indist.refl (s := s) (Y ϱ a)
        · simpa [e, two_mul] using (one π a).trans (one ϱ a).symm
      · rw [Law.ex_const_mul, ← Law.pr_eq]
        nlinarith
    -- Then ϱ hides the whole sum, which costs δ.
    have second : (unif Ω).bind (Y ϱ) ≈[s, δ] (unif Ω).bind Z := by
      have l : (unif Ω).bind (Y ϱ) = law fun p : Ω × (Fin t → Ω) =>
          ((Fin.cons (P p.1) (fun h => P (p.2 h)) : Fin (t + 1) → A), ϱ p.1 + ∑ h, π (p.2 h)) := by
        rw [law_prod]
      have r : (unif Ω).bind Z = law fun p : (Ω × U) × (Fin t → Ω) =>
          ((Fin.cons (P p.1.1) (fun h => P (p.2 h)) : Fin (t + 1) → A), p.1.2 + ∑ h, π (p.2 h)) := by
        have a₁ := bind_law_regroup_coins fun (a : Ω) (ρ : Fin t → Ω) (u : U) =>
          ((Fin.cons (P a) (fun h => P (ρ h)) : Fin (t + 1) → A), u + ∑ h, π (ρ h))
        have a₂ (a : Ω) := law_uniform_absorbs_offset (U := U)
          (fun ρ : Fin t → Ω => (Fin.cons (P a) (fun h => P (ρ h)) : Fin (t + 1) → A)) fun ρ => ∑ h, π (ρ h)
        rw [← a₁]
        exact Law.bind_congr _ fun a => (a₂ a).symm
      rw [l, r]
      refine Indist.law_prod' fun ρ => ?_
      have := hide.map_shift (f := fun y : A × U =>
        ((Fin.cons y.1 (fun h => P (ρ h)) : Fin (t + 1) → A), y.2 + ∑ h, π (ρ h)))
        (.prodMk (IsProj.cons IsProj.id.fst (.const _)).isShift (.add_const IsShift.id.snd _))
      rwa [law_map, law_map] at this
    -- These are the two distributions of the claim, and E/2 + δ is its bound.
    have l : (law fun ω : Fin (t + 1) → Ω => (fun h => P (ω h), ∑ h, π (ω h))) = (unif Ω).bind (Y π) := by
      rw [law_finCons]
      refine Law.bind_congr _ fun a => law_congr fun ρ => Prod.ext (cons a ρ) ?_
      exact Fin.sum_univ_succ _
    have r : (law fun p : (Fin (t + 1) → Ω) × U => (fun h => P (p.1 h), p.2)) = (unif Ω).bind Z := by
      rw [law_prod', funext fun u => law_finCons (fun ω : Fin (t + 1) → Ω => (fun h => P (ω h), u)), Law.bind_comm]
      refine Law.bind_congr _ fun a => Eq.trans ?_ (law_prod' _).symm
      exact Law.bind_congr _ fun u => law_congr fun p => Prod.ext (cons a p) rfl
    rw [l, r]
    refine (first.trans second).mono le_rfl (le_of_eq ?_)
    rw [← hE, pow_succ]
    field_simp
    ring

/-- The same lemma in terms of `Hides`. -/
theorem hides_xor {Ω α U : Type} [Finite Ω] [Nonempty Ω] [Bits α] [Finite α] [Bits U] [AddCommGroup U] [LinearBits U]
    [Finite U] {P : Ω → α} {π ϱ : Ω → U} {s : ℕ} {δ : ℝ} (hide : Hides s δ P ϱ)
    (rare : ((unif Ω).pr fun ω => π ω ≠ ϱ ω) ≤ 1 / 4) (t : ℕ) :
    Hides s (2 * δ + 1 / 2 ^ t) (fun (ω : Fin t → Ω) h => P (ω h)) fun ω => ∑ h, π (ω h) :=
  xor_lemma_of_usually_hidden hide rare t

end NoisyTools.DecP
