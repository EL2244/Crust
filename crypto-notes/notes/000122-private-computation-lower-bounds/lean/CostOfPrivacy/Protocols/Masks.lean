import CostOfPrivacy.Sampling.Paste

/-!
# Proving privacy by changing the masks

A protocol hides a secret by adding one of the dealer's bits to it. To show that two inputs give the same distribution
of views, we change the dealer's bits so as to cancel the change in the secret, and check that this leaves the
correlation as it was.
-/

namespace CostOfPrivacy.Masks

variable {k m : ℕ} {R Ω : Type} {D : Correlation k R}

/-- Uniform bits subject to an equation are unchanged by an involution that respects the equation. -/
theorem map_cond_unif [Finite Ω] [Nonempty Ω] {E : Ω → Prop} {g : Ω → Ω} (involutive : Function.Involutive g)
    (respects : ∀ ω, E ω → E (g ω)) : ((unif Ω).cond E).map g = (unif Ω).cond E := by
  have same : (fun ω => E (g ω)) = E :=
    funext fun ω => propext ⟨fun h => involutive ω ▸ respects _ h, respects ω⟩
  have := Law.cond_map (unif Ω) g E
  rw [same, unif_map, law_bijective involutive.bijective] at this
  exact this.symm

/-- Apply `g q` to the `q`th sample of a correlation. -/
def onEach (g : Fin m → (Fin k → R) → Fin k → R) (r : Fin k → Fin m → R) : Fin k → Fin m → R :=
  fun j q => g q (r · q) j

theorem map_onEach {g : Fin m → (Fin k → R) → Fin k → R} (h : ∀ q, D.map (g q) = D) :
    (copies m D).map (onEach g) = copies m D := by
  have := Law.pi_map (fun _ : Fin m => D) g
  simp only [h] at this
  exact congrArg (Law.map · fun sample j q => sample q j) this.symm

theorem sample_mem_support {r : Fin k → Fin m → R} (h : r ∈ (copies m D).support) (q : Fin m) :
    (r · q) ∈ D.support := by
  obtain ⟨sample, possible, rfl⟩ := Law.mem_support_map.1 h
  exact Law.mem_support_pi.1 possible q

end CostOfPrivacy.Masks
