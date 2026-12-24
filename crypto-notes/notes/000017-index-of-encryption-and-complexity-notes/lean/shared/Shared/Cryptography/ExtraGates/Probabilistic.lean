import Shared.Cryptography.ExtraGates.Indist

/-! # Probabilistic circuits

A reduction is most easily described as a randomized map `α → Law β`. It has a probabilistic circuit if its coins can be
drawn in advance, from any law, so that what remains is a small circuit. The coins need not be efficiently samplable,
since the best ones are wired in at the end (`HasProbCirc.exists_best`, `IndistWith.bind_circ`). -/

noncomputable section
namespace Cryptography
open Complexity

variable {G : GateSet} {α β γ Ξ : Type} [Bits α] [Bits β] [Bits γ] {s s' t : ℕ} {ε : ℝ}

/-- A random circuit of cost `s`, with extra gates from `G`, has the output law `k a` on every input `a`. -/
def HasProbCirc (G : GateSet) (k : α → Law β) (s : ℕ) : Prop :=
  ∃ (Ξ : Type) (coins : Law Ξ) (f : Ξ → α → β), (∀ ξ, HasCircWith G (f ξ) s) ∧ ∀ a, k a = coins.map (f · a)

theorem HasCircWith.prob {f : α → β} (h : HasCircWith G f s) : HasProbCirc G (fun a => Law.pure (f a)) s :=
  ⟨Unit, .pure (), fun _ => f, fun _ => h, fun _ => rfl⟩

namespace HasProbCirc
variable {k k' : α → Law β}

theorem of_coins (coins : Law Ξ) {f : Ξ → α → β} (h : ∀ ξ, HasCircWith G (f ξ) s) :
    HasProbCirc G (fun a => coins.map (f · a)) s := ⟨Ξ, coins, f, h, fun _ => rfl⟩

/-- Any fixed law is free. -/
theorem const (ν : Law β) : HasProbCirc G (fun _ : α => ν) s := of_coins ν fun b => (IsProj.const b).with

theorem mono (h : HasProbCirc G k s) (hst : s ≤ t) : HasProbCirc G k t :=
  let ⟨Ξ, coins, f, hf, e⟩ := h; ⟨Ξ, coins, f, fun ξ => (hf ξ).mono hst, e⟩

theorem congr (h : HasProbCirc G k s) (e : ∀ a, k' a = k a) : HasProbCirc G k' s := (funext e : k' = k) ▸ h

/-- First draw `ξ`, and then run a circuit that depends on it in any way. -/
theorem advice (ρ : Law Ξ) {k : Ξ → α → Law β} (h : ∀ ξ, HasProbCirc G (k ξ) s) :
    HasProbCirc G (fun a => ρ.bind (k · a)) s := by
  choose Ω coins f hf e using h
  refine ⟨Σ ξ, Ω ξ, ρ.bind fun ξ => (coins ξ).map (Sigma.mk ξ), fun p => f p.1 p.2, fun p => hf _ _, fun a => ?_⟩
  exact ρ.bind_congr fun ξ => e ξ a

/-- The second circuit reads the input and the output of the first. -/
theorem bind {l : α → β → Law γ} (hk : HasProbCirc G k s) (hl : HasProbCirc G (fun p : α × β => l p.1 p.2) t) :
    HasProbCirc G (fun a => (k a).bind (l a)) (s + t) := by
  obtain ⟨Ξ, ρ, f, hf, ek⟩ := hk
  obtain ⟨Ξ', ρ', g, hg, el⟩ := hl
  refine ⟨Ξ × Ξ', ρ.prod ρ', fun ξ a => g ξ.2 (a, f ξ.1 a), fun ξ => (hf _).share (hg _), fun a => ?_⟩
  simp only [ek]
  exact ρ.bind_congr fun ξ => el (a, f ξ a)

theorem comp {l : β → Law γ} (hk : HasProbCirc G k s) (hl : HasProbCirc G l t) :
    HasProbCirc G (fun a => (k a).bind l) (s + t) :=
  let ⟨Ξ, ρ, g, hg, e⟩ := hl
  hk.bind (l := fun _ => l) ⟨Ξ, ρ, fun ξ p => g ξ p.2, fun ξ => (hg ξ).comp_proj (by fun_prop), fun p => e p.2⟩

theorem map {g : β → γ} (hk : HasProbCirc G k s) (hg : HasCircWith G g t) :
    HasProbCirc G (fun a => (k a).map g) (s + t) := hk.comp hg.prob

theorem comp_circ {f : γ → α} (hk : HasProbCirc G k s) (hf : HasCircWith G f t) :
    HasProbCirc G (fun c => k (f c)) (t + s) := hf.prob.comp hk

theorem comp_proj {f : γ → α} (hk : HasProbCirc G k s) (hf : IsProj f) : HasProbCirc G (fun c => k (f c)) s :=
  (hk.comp_circ (hf.with (s := 0))).mono (by omega)

/-- The output may be put together with bits of the input, at no cost. -/
theorem map_proj {g : α → β → γ} (hk : HasProbCirc G k s) (hg : IsProj fun p : α × β => g p.1 p.2) :
    HasProbCirc G (fun a => (k a).map (g a)) s :=
  hk.bind (l := fun a b => .pure (g a b)) (hg.with (s := 0)).prob

/-- Several circuits on one input, with independent coins. -/
theorem pi {ι : Type} [Fintype ι] {δ : ι → Type} [∀ i, Bits (δ i)] {k : α → ∀ i, Law (δ i)}
    (h : ∀ i, HasProbCirc G (k · i) s) : HasProbCirc G (fun a => Law.pi (k a)) (Fintype.card ι * s) := by
  choose Ξ coins f hf e using h
  refine ⟨∀ i, Ξ i, Law.pi coins, fun ξ a i => f i (ξ i) a, fun ξ => .pi_const fun i => hf i (ξ i), fun a => ?_⟩
  exact (congrArg Law.pi (funext fun i => e i a)).trans (Law.pi_map coins fun i ξ => f i ξ a)

/-- Every randomized map has a circuit that looks its answer up in a table, drawn in advance. -/
theorem table [Faithful α] [Fintype α] (k : α → Law β) : HasProbCirc G k (Fintype.card α * (len α + 2 * len β)) :=
  ⟨α → β, Law.pi k, id, fun f => (HasCirc.table f).with, fun a => (Law.pi_map_apply k a).symm⟩

/-- For some value of the coins, the expected gain is at least its mean. -/
theorem exists_best {Ω : Type} (h : HasProbCirc G k s) (μ : Law Ω) (view : Ω → α) (gain : Ω → β → ℝ) :
    ∃ f : α → β, HasCircWith G f s ∧ (μ.ex fun ω => (k (view ω)).ex (gain ω)) ≤ μ.ex fun ω => gain ω (f (view ω)) := by
  obtain ⟨Ξ, coins, f, hf, e⟩ := h
  obtain ⟨ξ, best⟩ := coins.exists_ex_le fun ξ => μ.ex fun ω => gain ω (f ξ (view ω))
  refine ⟨f ξ, hf ξ, ?_⟩
  simp only [e, Law.ex_map]
  rwa [Law.ex_comm]

end HasProbCirc

/-- Post-processing by a probabilistic circuit. -/
theorem IndistWith.bind_circ {μ ν : Law α} (h : μ ≈[G; s, ε] ν) {k : α → Law β} (hk : HasProbCirc G k t)
    (hs : s' + t ≤ s) : μ.bind k ≈[G; s', ε] ν.bind k := by
  obtain ⟨Ξ, coins, f, hf, e⟩ := hk
  have coins_first (μ : Law α) : μ.bind k = coins.bind fun ξ => μ.map (f ξ) :=
    (μ.bind_congr e).trans (μ.bind_comm coins fun a ξ => .pure (f ξ a))
  rw [coins_first, coins_first]
  exact IndistWith.bind coins fun ξ => h.map_with (hf ξ) hs

end Cryptography
