import Lueck.Definitions.Approximation
import Shared.Algebra.Groups.Index

/-!
# Residual chains, and subgroups whose index is a power of `p`
-/

open Filter

namespace Lueck

variable {Γ Γ' : Type*} [Group Γ] [Group Γ'] {p : ℕ} {N K : Subgroup Γ}

variable (N K) in
theorem card_map_mk' [N.Normal] : Nat.card (K.map (QuotientGroup.mk' N)) = N.relIndex K := by
  rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']

namespace HasPowerIndex

variable [hp : Fact p.Prime]

theorem finiteIndex (h : HasPowerIndex p N) : N.FiniteIndex := by
  obtain ⟨e, he⟩ := h
  exact ⟨he ▸ pow_ne_zero e hp.out.ne_zero⟩

theorem iff_pow_mem [N.Normal] [N.FiniteIndex] : HasPowerIndex p N ↔ ∀ g : Γ, ∃ e, g ^ p ^ e ∈ N := by
  rw [HasPowerIndex, Subgroup.index, ← IsPGroup.iff_card, IsPGroup, QuotientGroup.forall_mk]
  simp only [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]

theorem pow_mem [N.Normal] (h : HasPowerIndex p N) (g : Γ) : ∃ e, g ^ p ^ e ∈ N :=
  have := h.finiteIndex
  iff_pow_mem.1 h g

theorem comap [N.Normal] (h : HasPowerIndex p N) (f : Γ' →* Γ) : HasPowerIndex p (N.comap f) := by
  have := h.finiteIndex
  exact iff_pow_mem.2 fun g => by simpa using h.pow_mem (f g)

theorem inf [N.Normal] [K.Normal] (hN : HasPowerIndex p N) (hK : HasPowerIndex p K) : HasPowerIndex p (N ⊓ K) := by
  obtain ⟨a, ha⟩ := hN.comap K.subtype
  obtain ⟨b, hb⟩ := hK
  exact ⟨a + b, by rw [Subgroup.index_inf, pow_add, ← ha, hb]; rfl⟩

end HasPowerIndex

namespace ResidualChain

variable (c : ResidualChain Γ)

/-- Every nontrivial element is eventually left out. -/
theorem eventually_eq_one (g : Γ) : ∀ᶠ n in atTop, g ∈ c.term n → g = 1 := by
  by_cases h : ∀ n, g ∈ c.term n
  · exact .of_forall fun _ _ => Subgroup.mem_bot.1 (c.iInf_eq_bot ▸ Subgroup.mem_iInf.2 h)
  · obtain ⟨m, hm⟩ := not_forall.1 h
    exact eventually_atTop.2 ⟨m, fun n hn hg => (hm (c.antitone hn hg)).elim⟩

/-- The indices in a residual chain of an infinite group tend to infinity. -/
theorem tendsto_index [Infinite Γ] : Tendsto (fun n => (c.term n).index) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  let x (i : Fin b) : Γ := Infinite.natEmbedding Γ i
  filter_upwards [eventually_all.2 fun ij : Fin b × Fin b => c.eventually_eq_one ((x ij.1)⁻¹ * x ij.2)] with n hn
  simpa [Subgroup.index] using Nat.card_le_card_of_injective (fun i => (x i : Γ ⧸ c.term n)) fun i j e =>
    Fin.ext ((Infinite.natEmbedding Γ).injective (inv_mul_eq_one.1 (hn (i, j) (QuotientGroup.eq.1 e))))

/-- A residual chain, restricted along an embedding. -/
def comap (f : Γ' →* Γ) (hf : Function.Injective f) : ResidualChain Γ' where
  term n := (c.term n).comap f
  normal _ := inferInstance
  finiteIndex _ := inferInstance
  antitone _ _ h := Subgroup.comap_mono (c.antitone h)
  iInf_eq_bot := by rw [← Subgroup.comap_iInf, c.iInf_eq_bot, MonoidHom.comap_bot, MonoidHom.ker_eq_bot_iff]; exact hf

/-- A residual chain without its first `m` terms. -/
def drop (m : ℕ) : ResidualChain Γ where
  term n := c.term (n + m)
  normal _ := inferInstance
  finiteIndex _ := inferInstance
  antitone _ _ h := c.antitone (Nat.add_le_add_right h m)
  iInf_eq_bot := le_bot_iff.1 ((iInf_mono fun n => c.antitone (n.le_add_right m)).trans c.iInf_eq_bot.le)

/-- A residual chain, intersected with any descending sequence of normal subgroups of finite index. -/
def inf (K : ℕ → Subgroup Γ) [∀ n, (K n).Normal] [∀ n, (K n).FiniteIndex] (hK : Antitone K) : ResidualChain Γ where
  term n := c.term n ⊓ K n
  normal _ := inferInstance
  finiteIndex _ := inferInstance
  antitone _ _ h := inf_le_inf (c.antitone h) (hK h)
  iInf_eq_bot := le_bot_iff.1 ((iInf_mono fun _ => inf_le_left).trans c.iInf_eq_bot.le)

end ResidualChain

end Lueck
