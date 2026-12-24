import AnyHardCode.Basic.Circuits
import AnyHardCode.Protocol.FairCoins

/-! # A simulator and a small eavesdropper make a small distinguisher -/

noncomputable section
namespace AnyHardCode
open Complexity Cryptography

variable {α : Type} {e : α → Tree} {X : α → Type} [∀ a, Coded (X a)]

/-- If two challenges look alike, Eve wins the two simulated games about equally often. -/
theorem Eve.success_sub_le_of_alike (sim : ∀ a, X a → Law (List Word × F2))
    (efficient_sim : PApprox (ext e X) fun p => sim p.1 p.2) (hX : Bounded e X) {t : α → ℕ} (ht : PTime e t) :
    ∃ s, PBound e s ∧ ∀ a {E : Eve} {S ε μ ν}, E.HasSize S → Alike (S + s a) ε μ ν →
      E.success (μ.bind (sim a)) - E.success (ν.bind (sim a)) ≤ ε + 2 * (1 / 2 ^ t a) := by
  obtain ⟨r, g, hr, hg, close⟩ := Conversation.exists_coins sim efficient_sim hX ht
  have coins : PSpace e fun a => Str (r a) := by ptime
  obtain ⟨s, m, hs, short, transcript⟩ := PTime.exists_codeCircuit₂ (f := fun a x ρ => (g a x ρ).1) hg.fst hX coins
  obtain ⟨s', m', hs', -, key⟩ := PTime.exists_codeCircuit₂ (f := fun a x ρ => (g a x ρ).2) hg.snd hX coins
  refine ⟨fun a => s a + s' a + 1, (hs.add hs').add (.const 1), ?_⟩
  rintro a E S ε μ ν ⟨k, C, ⟨r', -, guess, circuit, hC⟩, hE⟩ alike
  obtain ⟨T, hT, writes⟩ := transcript a k
  obtain ⟨K, hK, knows⟩ := key a 1
  -- With all coins fixed, the distinguisher simulates the game and compares Eve's guess with the key.
  let wins (ρ τ) (x : X a) : Prop := guess (codeBits k (g a x ρ).1, τ) = (g a x ρ).2
  have fixed (ρ τ) : μ.pr (wins ρ τ) - ν.pr (wins ρ τ) ≤ ε := by
    have first : HasCirc (fun w => guess (T (w, ρ), τ)) _ :=
      (circuit.comp_proj (IsProj.id.prodMk (.const τ))).comp (hT.comp_proj (IsProj.id.prodMk (.const ρ)))
    have second : HasCirc (fun w : Str (m a) => K (resize _ _ w, ρ) 0) _ :=
      (IsProj.apply (δ := fun _ : Fin 1 => F2) 0).comp_circ (hK.comp_proj (isProj_resize.prodMk (.const ρ)))
    have gap := alike (m a) _ ((HasCirc.op (fun u v => u + v + 1) first second).mono (by dsimp only; omega))
    have bit : ∀ u : F2, codeBits 1 u 0 = u := by decide
    simp only [Law.pr_map, resize_codeBits (short a _), writes, knows, bit, add_eq_right, CharTwo.add_eq_zero] at gap
    exact le_of_abs_le gap
  have mean (μ : Law (X a)) : E.success (μ.bind fun x => law (g a x)) =
      (unif (Str (r a))).ex fun ρ => (unif (Str r')).ex fun τ => μ.pr (wins ρ τ) := by
    simp only [Eve.success, Law.ex_bind, ex_law, hE, hC, pr_law]
    rw [Law.ex_comm]
    exact Law.ex_congr _ fun ρ => Law.ex_comm ..
  have fair : E.success (μ.bind fun x => law (g a x)) - E.success (ν.bind fun x => law (g a x)) ≤ ε := by
    simp only [mean, ← Law.ex_sub]
    exact Law.ex_le_const _ fun ρ => Law.ex_le_const _ (fixed ρ)
  have := E.success_sub_le_of_close (Close.bind μ (close a)).symm
  have := E.success_sub_le_of_close (Close.bind ν (close a))
  linarith

end AnyHardCode
