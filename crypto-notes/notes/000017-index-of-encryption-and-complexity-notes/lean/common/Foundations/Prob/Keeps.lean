import Foundations.Prob.Hiding

/-! Random maps under which indistinguishability is preserved with a loss in circuit size: mixtures of circuits,
and compositions of these. -/

noncomputable section

namespace Pke

variable {α β γ Ξ : Type} [Bits α] [Bits β] [Bits γ] {s t t' : ℕ} {ε : ℝ}

/-- Indistinguishability survives post-processing by `F` when the size of the tests is reduced by `t`. -/
def Keeps (F : α → Law β) (t : ℕ) : Prop :=
  ∀ ⦃s : ℕ⦄ ⦃ε : ℝ⦄ ⦃μ ν : Law α⦄, μ ≈[s + t, ε] ν → μ.bind F ≈[s, ε] ν.bind F

theorem Keeps.mono {F : α → Law β} (h : Keeps F t) (le : t ≤ t') : Keeps F t' :=
  fun _ _ _ _ H => h (H.mono (Nat.add_le_add_left le _) le_rfl)

theorem HasCirc.keeps {f : α → β} (h : HasCirc f t) : Keeps (fun a => .pure (f a)) t :=
  fun _ _ _ _ H => H.map h le_rfl

theorem Keeps.bind {F : α → Law β} {G : β → Law γ} (hF : Keeps F t) (hG : Keeps G t') :
    Keeps (fun a => (F a).bind G) (t' + t) :=
  fun _ _ _ _ H => hG (hF (by rwa [Nat.add_assoc]))

theorem Keeps.comp {G : β → Law γ} {f : α → β} (hG : Keeps G t) (hf : HasCirc f t') :
    Keeps (fun a => G (f a)) (t + t') := hf.keeps.bind hG

/-- Mixing over coins drawn independently of the argument. -/
theorem Keeps.mix [Finite Ξ] (ρ : Law Ξ) {F : Ξ → α → Law β} (h : ∀ ξ, Keeps (F ξ) t) :
    Keeps (fun a => ρ.bind fun ξ => F ξ a) t := fun _ _ μ ν H => by
  rw [← ρ.bind_comm μ, ← ρ.bind_comm ν]
  exact Indist.bind ρ fun ξ => h ξ H

theorem Indist.keeps {μ ν : Law α} {F : α → Law β} {s' : ℕ} (H : μ ≈[s, ε] ν) (h : Keeps F t) (le : s' + t ≤ s) :
    μ.bind F ≈[s', ε] ν.bind F := h (H.mono le le_rfl)

/-- Substituting a uniform string for a pseudorandom one. -/
theorem Pseudorandom.keeps {K : Type} [Finite K] [Nonempty K] [Finite α] [Nonempty α] {G : K → α}
    (H : Pseudorandom s ε G) {F : α → Law β} {s' : ℕ} (h : Keeps F t) (le : s' + t ≤ s) :
    ((unif K).bind fun k => F (G k)) ≈[s', ε] (unif α).bind F := Indist.keeps H h le

end Pke
