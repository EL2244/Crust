import OTThreshold.Background.Advantage

/-! # Building sources from sources

A protocol that uses only the outputs of a source is described by what it does to the source: it takes independent samples,
tosses private coins, makes something public, and computes new outputs. -/

noncomputable section
namespace OTThreshold.Source
open Complexity

variable {X Y X' Y' T : Type}

/-- The parties exchange roles. -/
abbrev swap (S : Source X Y) : Source Y X := ⟨S.views.map Prod.swap, S.outB, S.outA⟩

/-- Each party computes a new output from its old one. -/
abbrev map (S : Source X Y) (f : X → X') (g : Y → Y') : Source X' Y' :=
  ⟨S.views, fun v => f (S.outA v), fun v => g (S.outB v)⟩

/-- Two independent samples. -/
abbrev prod (S : Source X Y) (S' : Source X' Y') : Source (X × X') (Y × Y') where
  views := (S.views.prod S'.views).map fun v => ((v.1.1, v.2.1), (v.1.2, v.2.2))
  outA v := (S.outA v.1, S'.outA v.2)
  outB v := (S.outB v.1, S'.outB v.2)

/-- Independent samples, one from each `S i`. -/
abbrev pi {ι : Type} [Finite ι] (S : ι → Source X Y) : Source (ι → X) (ι → Y) where
  views := (Law.pi fun i => (S i).views).map fun v => (fun i => (v i).1, fun i => (v i).2)
  outA v i := (S i).outA (v i)
  outB v i := (S i).outB (v i)

abbrev iid (S : Source X Y) (ι : Type) [Finite ι] : Source (ι → X) (ι → Y) := pi fun _ => S

/-- Each party draws a uniform element of `Ω` in private. -/
abbrev coins (Ω : Type) [Finite Ω] [Nonempty Ω] : Source Ω Ω := ⟨(unif Ω).prod (unif Ω), fun r => r, fun r => r⟩

/-- The parties talk, so that both learn `τ` of their outputs. If `τ x y` depends only on `x`, it is a message from Alice. -/
abbrev talk (S : Source X Y) (τ : X → Y → T) : Source (X × T) (Y × T) where
  views := S.views.map fun v => ((v.1, τ (S.outA v.1) (S.outB v.2)), (v.2, τ (S.outA v.1) (S.outB v.2)))
  outA v := (S.outA v.1, v.2)
  outB v := (S.outB v.1, v.2)

@[simp] theorem correlation_swap (S : Source F2 F2) : S.swap.correlation = S.correlation :=
  S.views.ex_congr fun _ => mul_comm _ _

theorem correlation_eq_agreement (S : Source F2 F2) : S.correlation = 2 * S.agreement - 1 := by
  rw [correlation, Law.ex_bitSign_mul, agreement]

theorem IsWeakOT.mono {S : Source Sent Received} {p q ε p' q' ε' : ℝ} (h : S.IsWeakOT p q ε) (hp : p ≤ p') (hq : q ≤ q')
    (hε : ε ≤ ε') : S.IsWeakOT p' q' ε' := ⟨h.sender.trans hp, h.receiver.trans hq, h.error.trans hε⟩

/-! ## The same outputs with smaller views -/

/-- `S'` has the outputs of `S`, and each party's view in `S'` is a function of its view in `S`. -/
def Covers (S S' : Source X Y) : Prop :=
  ∃ (φ : S.ViewA → S'.ViewA) (ψ : S.ViewB → S'.ViewB), S'.views = S.views.map (fun v => (φ v.1, ψ v.2)) ∧
    ∀ v ∈ S.views.support, S'.outA (φ v.1) = S.outA v.1 ∧ S'.outB (ψ v.2) = S.outB v.2

namespace Covers

theorem outputs_eq {S S' : Source X Y} (h : S.Covers S') : S'.outputs = S.outputs := by
  obtain ⟨φ, ψ, views, same⟩ := h
  rw [outputs, views, Law.map_map]
  exact S.views.map_congr_support fun v hv => Prod.ext (same v hv).1 (same v hv).2

variable {S S' : Source Sent Received}

theorem error_eq (h : S.Covers S') : S'.error = S.error := by rw [error, h.outputs_eq, error]

theorem sender_le (h : S.Covers S') : adv S'.forSender ≤ adv S.forSender := by
  obtain ⟨φ, ψ, views, same⟩ := h
  refine le_of_eq_of_le (congrArg adv ?_) (adv_map_le S.forSender φ)
  simp only [forSender, views, Law.map_map]
  exact S.views.map_congr_support fun v hv => by rw [(same v hv).2]

theorem receiver_le (h : S.Covers S') : adv S'.forReceiver ≤ adv S.forReceiver := by
  obtain ⟨φ, ψ, views, same⟩ := h
  refine le_of_eq_of_le (congrArg adv ?_) (adv_map_le S.forReceiver fun v => (ψ v.1, v.2))
  simp only [forReceiver, views, Law.map_map]
  exact S.views.map_congr_support fun v hv => by rw [(same v hv).1, (same v hv).2]

end Covers
end OTThreshold.Source
