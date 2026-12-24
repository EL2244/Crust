import Shared.Probability.Basic

/-! # Independent draws may be made in any order -/

noncomputable section
namespace OTThreshold

variable {α β γ δ : Type} (μ : Law α)

theorem prod_shuffle (ν : Law β) (μ' : Law γ) (ν' : Law δ) :
    (μ.prod ν).prod (μ'.prod ν') = ((μ.prod μ').prod (ν.prod ν')).map fun w => ((w.1.1, w.2.1), w.1.2, w.2.2) :=
  Law.ext' fun φ => μ.ex_congr fun a => ν.ex_comm μ' fun b c => ν'.ex fun d => φ ((a, b), c, d)

theorem iid_unique {ι : Type} [Finite ι] [Subsingleton ι] (i : ι) : μ.iid ι = μ.map fun v _ => v :=
  Law.ext' fun φ => (Law.ex_congr _ fun _ => congrArg φ (funext fun _ => congrArg _ (Subsingleton.elim ..))).trans
    (Law.ex_pi_apply (fun _ => μ) i fun v => φ fun _ => v)

theorem iid_words (ι : Type) [Finite ι] (L : ℕ) :
    μ.iid (Fin (L + 1) → ι) = ((μ.iid ι).iid (Fin L → ι)).map fun v w => v (Fin.tail w) (w 0) := by
  have split : Function.Injective fun w : Fin (L + 1) → ι => (Fin.tail w, w 0) :=
    Prod.swap_injective.comp (Fin.consEquiv fun _ => ι).symm.injective
  rw [Law.iid, ← Law.pi_map_comp (fun _ => μ) split, Law.pi_uncurry]
  rfl

theorem iid_sigma {I : Type} [Finite I] (ι : I → Type) [∀ i, Finite (ι i)] :
    μ.iid (Σ i, ι i) = (Law.pi fun i => μ.iid (ι i)).map fun w p => w p.1 p.2 := by
  have := Fintype.ofFinite I
  have (i : I) := Fintype.ofFinite (ι i)
  refine Law.eq_map_of_mass_equiv (Equiv.piCurry fun i (_ : ι i) => α).symm fun w => ?_
  simp only [Law.iid, Law.mass_pi, Fintype.prod_sigma]
  rfl

/-- All the randomness of a protocol: samples of `μ` with the index set `ι`, and each party's private coins in `C`. -/
def draws (ι C : Type) [Finite ι] [Finite C] [Nonempty C] : Law ((ι → α) × C × C) := (μ.iid ι).prod ((unif C).prod (unif C))

theorem draws_sum (ι ι' C C' : Type) [Finite ι] [Finite ι'] [Finite C] [Finite C'] [Nonempty C] [Nonempty C'] :
    draws μ (ι ⊕ ι') (C × C') =
      ((draws μ ι C).prod (draws μ ι' C')).map fun (w, w') => (Sum.elim w.1 w'.1, (w.2.1, w'.2.1), w.2.2, w'.2.2) := by
  rw [draws, draws, draws, prod_shuffle (μ.iid ι), prod_shuffle (unif C), Law.iid, Law.pi_sumElim, ← unif_prod_unif]
  rfl

theorem draws_sigma {I : Type} [Finite I] (ι C : I → Type) [∀ i, Finite (ι i)] [∀ i, Finite (C i)] [∀ i, Nonempty (C i)] :
    draws μ (Σ i, ι i) (∀ i, C i) = (Law.pi fun i => draws μ (ι i) (C i)).map fun w =>
      (fun p => (w p.1).1 p.2, fun i => (w i).2.1, fun i => (w i).2.2) := by
  simp only [draws, iid_sigma, Law.pi_prod, unif_pi]
  rfl

end OTThreshold
