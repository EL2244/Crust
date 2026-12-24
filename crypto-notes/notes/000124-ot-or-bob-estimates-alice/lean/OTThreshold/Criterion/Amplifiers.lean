import OTThreshold.Background.Sources
import OTThreshold.Criterion.Transfer
import OTThreshold.Interaction.Generated

/-! # An amplifier for sources works for protocols

An honest party uses only its outputs. So what Alice sees of the amplifier, and the bit that it hides from her, depend only
on her views and Bob's signs in the samples, and the transfer applies. It applies to Bob in the same way, with an imaginary
source of his own. -/

noncomputable section
namespace OTThreshold
open Complexity Cryptography Filter Criterion

/-- Whoever has both inputs can sample both views. -/
theorem IsPPT.psample_views {A B X Y : Type} [Coded A] [Coded B] [Coded X] [Coded Y] {π : ℕ → ProtocolWithInputs A B X Y}
    (h : IsPPT π) ⦃β : Type⦄ ⦃e : β → Tree⦄ ⦃κ : β → ℕ⦄ ⦃x : β → A⦄ ⦃y : β → B⦄ (hκ : PTime e κ) (hx : PTime e x)
    (hy : PTime e y) : PSample e fun c => (π (κ c)).views (x c) (y c) := by
  have history : PTime (ext e fun _ => Tape × Tape) fun p =>
      (π (κ p.1)).history (x p.1) (y p.1) p.2.1 p.2.2 (π (κ p.1)).rounds :=
    h.ptime_history.pull (fun p : Σ _, Tape × Tape => ⟨κ p.1, (x p.1, p.2.1), y p.1, p.2.2⟩)
      (PTree.node hκ.weaken ((hx.weaken.pair PTime.var.fst).pair (hy.weaken.pair PTime.var.snd)))
  dsimp only [ProtocolWithInputs.views]
  ptime [h.coins.call]

/-! ## The amplifier, as each party sees it -/

namespace Criterion
variable {V : Type} (π : ProtocolWithInputs (List F2) (List F2) Sent Received) (N : ℕ) (S : Source F2 F2)

/-- Alice's view and Bob's choice, given her views and his signs in the samples. -/
def againstAlice (X : V → F2) (s : Fin N → V × F2) : Law (((Fin N → V) × View (List F2)) × F2) :=
  (π.views (.ofFn fun i => X (s i).1) (.ofFn fun i => (s i).2)).map fun v => ((fun i => (s i).1, v.1), (π.outB v.2).1)

/-- Bob's view and Alice's two bits, given his views and her signs in the samples. -/
def againstBob (Y : V → F2) (s : Fin N → V × F2) : Law ((((Fin N → V) × View (List F2)) × F2) × F2) :=
  (π.views (.ofFn fun i => (s i).2) (.ofFn fun i => Y (s i).1)).map fun v =>
    (((fun i => (s i).1, v.2), π.outA v.1 (π.outB v.2).1), π.outA v.1 (1 - (π.outB v.2).1))

theorem forSender_onSamples : (π.onSamples N S).forSender = (S.forAlice.iid (Fin N)).bind (againstAlice π N S.outA) :=
  (congrArg (Law.bind · (againstAlice π N S.outA)) (Law.pi_map (fun _ => S.views) fun _ v => (v.1, S.outB v.2))).symm

theorem forReceiver_onSamples : (π.onSamples N S).forReceiver = (S.forBob.iid (Fin N)).bind (againstBob π N S.outB) :=
  (congrArg (Law.bind · (againstBob π N S.outB)) (Law.pi_map (fun _ => S.views) fun _ v => (v.2, S.outA v.1))).symm

end Criterion

/-! ## Security against efficient parties

The source has the views `μ` and the outputs `X` and `Y`. It need only be samplable, and need not come from a protocol. -/

namespace Amplifier.WorksAt
variable {A B : Type} [Coded A] [Coded B] {Amp : Amplifier F2 F2} {μ : ℕ → Law (A × B)} {X : ℕ → A → F2} {Y : ℕ → B → F2}
  {I : Set ℕ} {z : ℕ → Advice} {α a b γ : ℝ} (hγ : 0 < γ) (hμ : Samplable μ) (hX : Efficient X) (hY : Efficient Y)
  (correlation : ∀ᶠ κ in along I, α ≤ Source.correlation ⟨μ κ, X κ, Y κ⟩)
include hγ hμ hX hY correlation

theorem hidden_from_alice (works : Amp.WorksAt (α - γ) (a + γ) b)
    (alice : Adv₂LE I (fun κ => advised (z κ) ((μ κ).map fun v => (v.1, Y κ v.2))) a) :
    Hidden I fun κ => advised (z κ) (Amp.run κ ⟨μ κ, X κ, Y κ⟩).forSender := by
  have ppt : PPT fun κ => againstAlice (Amp.protocol κ) (Amp.samples κ) (X κ) := by
    unfold againstAlice
    efficient [Amp.isPPT.psample_views, Amp.isPPT.outB.call, Amp.polyTime.call, hX.call]
  have hν : Samplable fun κ => (μ κ).map fun v => (v.1, Y κ v.2) := by efficient [hμ.call, hY.call]
  simp only [forSender_onSamples]
  exact hidden_of_statistical hν hX Amp.polyTime ppt hγ correlation alice fun κ ν' correlates =>
    (works κ (oneSided ν' (X κ)) correlates).2.1

theorem hidden_from_bob (works : Amp.WorksAt (α - γ) a (b + γ))
    (bob : Adv₂LE I (fun κ => advised (z κ) ((μ κ).map fun v => (v.2, X κ v.1))) b) :
    Hidden I fun κ => advised (z κ) (Amp.run κ ⟨μ κ, X κ, Y κ⟩).forReceiver := by
  have ppt : PPT fun κ => againstBob (Amp.protocol κ) (Amp.samples κ) (Y κ) := by
    unfold againstBob
    efficient [Amp.isPPT.psample_views, Amp.isPPT.outA.call, Amp.isPPT.outB.call, Amp.polyTime.call, hY.call]
  have hν : Samplable fun κ => (μ κ).map fun v => (v.2, X κ v.1) := by efficient [hμ.call, hX.call]
  simp only [forReceiver_onSamples]
  refine hidden_of_statistical hν hY Amp.polyTime ppt hγ
    (correlation.mono fun κ le => le.trans_eq (Source.correlation_swap _).symm) bob fun κ ν' correlates knows => ?_
  have secure := (works κ (oneSided ν' (Y κ)).swap (by rwa [Source.correlation_swap])).2.2 knows
  rwa [forReceiver_onSamples] at secure

/-- **Remark 11.2.** The reduction hands the attacker its advice, and needs no other. -/
theorem isOTOn_withAdvice (works : Amp.WorksAt (α - γ) (a + γ) (b + γ))
    (alice : Adv₂LE I (fun κ => advised (z κ) ((μ κ).map fun v => (v.1, Y κ v.2))) a)
    (bob : Adv₂LE I (fun κ => advised (z κ) ((μ κ).map fun v => (v.2, X κ v.1))) b) :
    IsOTOn I fun κ => (Amp.run κ ⟨μ κ, X κ, Y κ⟩).withAdvice (z κ) where
  sender := works.hidden_from_alice hγ hμ hX hY correlation alice
  receiver := (works.hidden_from_bob hγ hμ hX hY correlation bob).map (g := fun _ v => ((v.1.1, v.2), v.1.2))
    (efficient_iff.2 ((PTime.var.fst.fst.pair PTime.var.snd).pair PTime.var.fst.snd))
  error := (NegligibleOn.div_two_pow 1).trans_eventually_abs_le <| correlation.mono fun κ correlation =>
    abs_le_abs_of_nonneg (Law.pr_nonneg ..) (works κ ⟨μ κ, X κ, Y κ⟩ (by linarith)).1

/-- Uniform attackers are those with empty advice. -/
theorem isOTOn (works : Amp.WorksAt (α - γ) (a + γ) (b + γ))
    (alice : Adv₂LE I (fun κ => (μ κ).map fun v => (v.1, Y κ v.2)) a)
    (bob : Adv₂LE I (fun κ => (μ κ).map fun v => (v.2, X κ v.1)) b) : IsOTOn I fun κ => Amp.run κ ⟨μ κ, X κ, Y κ⟩ :=
  .of_withAdvice <| works.isOTOn_withAdvice (z := fun _ => []) hγ hμ hX hY correlation
    (fun f => alice f.unadvised) fun f => bob f.unadvised

end Amplifier.WorksAt

/-! ## The amplifier and its samples together are one PPT protocol -/

variable {A B : ℕ → Type} [∀ κ, Coded (A κ)] [∀ κ, Coded (B κ)] {μ : ∀ κ, Law (A κ × B κ)} {I : Set ℕ}
  {Z : Set (ℕ → Advice)}

/-- A protocol with the outputs `x` and `y`, whose views can be computed from those of `μ`. -/
theorem Generated.exists_protocol_with_outputs {X Y : Type} [Coded X] [Coded Y] [Finite X] [Finite Y] (hμ : Generated μ)
    {x : ∀ κ, A κ → X} {y : ∀ κ, B κ → Y} (hx : Efficient x) (hy : Efficient y) :
    ∃ (π : ℕ → Protocol X Y) (φ : ∀ κ, A κ → View Unit) (ψ : ∀ κ, B κ → View Unit), IsPPT π ∧ Efficient φ ∧ Efficient ψ ∧
      ∀ {T : Type} (F : View Unit → View Unit → X → Y → T) (κ : ℕ),
        (((π κ).views () ()).map fun v => F v.1 v.2 ((π κ).outA v.1) ((π κ).outB v.2)) =
          (μ κ).map fun v => F (φ κ v.1) (ψ κ v.2) (x κ v.1) (y κ v.2) := by
  obtain ⟨π, φ, ψ, hπ, hφ, hψ, same⟩ := hμ.exists_protocol hx hy
  refine ⟨π, φ, ψ, hπ, hφ, hψ, fun F κ => ?_⟩
  rw [(same κ).1, Law.map_map]
  exact (μ κ).map_congr_support fun v hv => by rw [((same κ).2 v hv).1, ((same κ).2 v hv).2]

/-- If the views `μ` are those of an OT, then that protocol is an OT. -/
theorem Generated.otExistsAgainst (hμ : Generated μ) {x : ∀ κ, A κ → Sent} {y : ∀ κ, B κ → Received} (hx : Efficient x)
    (hy : Efficient y) (ot : ∀ z ∈ Z, IsOTOn I fun κ => Source.withAdvice ⟨μ κ, x κ, y κ⟩ (z κ)) : OTExistsAgainst Z I := by
  obtain ⟨π, φ, ψ, hπ, hφ, hψ, image⟩ := hμ.exists_protocol_with_outputs hx hy
  refine ⟨π, hπ, fun z hz => ⟨?_, ?_, ?_⟩⟩
  · simp only [Source.forSender, Law.map_map, fun z : Advice => image fun v _ _ r => ((v, z), r.1)]
    exact (ot z hz).sender.map (g := fun κ (v : A κ × Advice) => (φ κ v.1, v.2)) (by efficient [hφ.call])
  · simp only [Source.forReceiver, Law.map_map, fun z : Advice => image fun _ v m r => (((v, z), m r.1), m (1 - r.1))]
    exact (ot z hz).receiver.map (g := fun κ (v : (B κ × Advice) × F2) => ((ψ κ v.1.1, v.1.2), v.2))
      (by efficient [hψ.call])
  · simp only [Source.error, Source.outputs, Law.map_map, image fun _ _ m r => (m, r)]
    exact (ot z hz).error

theorem Generated.otExistsAgainst_of_amplifier (hμ : Generated μ) {X : ∀ κ, A κ → F2} {Y : ∀ κ, B κ → F2}
    (hX : Efficient X) (hY : Efficient Y) (Amp : Amplifier F2 F2)
    (ot : ∀ z ∈ Z, IsOTOn I fun κ => (Amp.run κ ⟨μ κ, X κ, Y κ⟩).withAdvice (z κ)) : OTExistsAgainst Z I := by
  have whole := (hμ.iid Amp.polyTime).andThen Amp.isPPT (x := fun κ v => List.ofFn fun i => X κ (v i))
    (y := fun κ v => List.ofFn fun i => Y κ (v i)) (by efficient [Amp.polyTime.call, hX.call])
    (by efficient [Amp.polyTime.call, hY.call])
  exact whole.otExistsAgainst (x := fun κ v => (Amp.protocol κ).outA v.2) (y := fun κ v => (Amp.protocol κ).outB v.2)
    (by efficient [Amp.isPPT.outA.call]) (by efficient [Amp.isPPT.outB.call]) ot

end OTThreshold
