import PlantedXor.FreshNoise.Cascade
import PlantedXor.FreshNoise.Codes
import PlantedXor.FreshNoise.GateIdentity

/-!
# Garbling the gates (Lemma 15.3, Step 7)

If the generators of the inputs are hidden by uniform pads, the garbled circuit reveals only the sum that we control,
plus a uniform codeword and fresh noise.
-/

noncomputable section
namespace PlantedXor.Garbling
open Complexity Cryptography Filter

section
variable {β : Type} {e : β → Tree} {I G K V : β → Type} [∀ a, Coded (I a)] [∀ a, Fintype (I a)] [∀ a, Coded (G a)]
  [∀ a, Fintype (G a)] [∀ a, Coded (K a)] [∀ a, Fintype (K a)] [∀ a, Coded (V a)]

@[ptime] theorem ptime_onGenerators {f : ∀ a, I a → V a} {h : ∀ a, G a → V a} {Γ : ∀ a, G a → K a → V a}
    (hK : Listed e K) (hf : PTime e f) (hh : PTime e h) (hΓ : PTime e Γ) :
    PTime e fun a => onGenerators (f a) (h a) (Γ a) := by
  have hI := hf.listed
  have hG := hh.listed
  unfold onGenerators
  ptime

variable [∀ a, AddCommGroup (V a)] [∀ a, Module F2 (V a)] {C : ∀ a, XorAnd (I a) (G a)}
  {Θ : ∀ a, Wire (I a) (G a) → V a} {ω : ∀ a, G a → GateData (K a) (V a)}

@[ptime] theorem ptime_corrected (hV : PAdd e V) (hC : PTime e C) (hΘ : PTime e Θ) (hω : PTime e ω) :
    PTime e fun a => corrected (C a) (Θ a) (ω a) := by
  have hW := hΘ.listed
  have hG := hω.listed
  unfold corrected
  ptime

@[ptime] theorem papprox_garbled (hV : PAdd e V) (hI : Listed e I) (hK : Listed e K) (hC : PTime e C) (hΘ : PTime e Θ)
    (hω : PTime e ω) : PApprox e fun a => garbled (C a) (Θ a) (ω a) := by
  have hG := hω.listed
  have hΘ' := ptime_corrected hV hC hΘ hω
  unfold garbled
  ptime

end

variable {D : ℕ} {α : Type} [Setting D α] {I G K V O : α → Type} [∀ a, Coded (I a)] [∀ a, Fintype (I a)]
  [∀ a, Coded (G a)] [∀ a, Fintype (G a)] [∀ a, Coded (K a)] [∀ a, Fintype (K a)] [∀ a, Coded (O a)] [∀ a, Coded (V a)]
  [∀ a, AddCommGroup (V a)] [∀ a, Module F2 (V a)] [∀ a, Finite (V a)]

/-- The word `U` of the triple looks uniform and independent of its list `Γ`. -/
structure HidesWord (triple : ∀ a, Law (Triple (K a) (V a))) (simulate : ∀ a, Law (K a → V a)) : Prop where
  sampled : PApprox code triple
  sampled_simulate : PApprox code simulate
  hides : (fun a => (triple a).map fun x => (x.1, x.2.1)) ≈ₕ fun a => (simulate a).prod (unif (V a))

/-- Whatever the values of its factors, a gate that draws from `ρ` seems to show three independent things: a uniform pad,
a list from `simulate`, and fresh noise from `χ`. -/
structure HidesGate (ρ : ∀ a, Law (GateData (K a) (V a))) (simulate : ∀ a, Law (K a → V a)) (χ : ∀ a, Law (V a)) :
    Prop where
  sampled : PApprox code ρ
  sampled_simulate : PApprox code simulate
  sampled_noise : PApprox code χ
  hides : Hybrid (fun a (c : F2 × F2) => (ρ a).map (gateView c)) fun a _ => (unif (V a)).prod ((simulate a).prod (χ a))

/-- In every run `x` of the circuit, and with uniform pads on the inputs, `garble Θ` reveals only `∑ x o • Θ o`. -/
def RevealsOnlySum (C : ∀ a, XorAnd (I a) (G a)) (garble : ∀ a, (Wire (I a) (G a) → V a) → Law (O a))
    (ideal : ∀ a, V a → Law (O a)) : Prop :=
  Hybrid (fun a (p : {x // IsRun (C a) x} × (Wire (I a) (G a) → V a)) =>
      (unif (I a → V a)).bind fun U => garble a (p.2 + alongInputs (G a) (inputsOf p.1.1) U))
    fun a p => ideal a (codeword p.2 p.1.1)

/-- **The gates are hidden,** one after the other. -/
theorem HidesGate.revealsOnlySum {ρ : ∀ a, Law (GateData (K a) (V a))} {simulate : ∀ a, Law (K a → V a)}
    {χ : ∀ a, Law (V a)} (gate : HidesGate ρ simulate χ) {C : ∀ a, XorAnd (I a) (G a)} {rank : ∀ a, G a → ℕ}
    (ordered : ∀ a, IsOrdered (C a) (rank a)) (hC : PTime code C) (hrank : PTime code rank) (hI : Listed code I)
    (hK : Listed code K) (add : PAdd code V) (uniform : PUniform code V) :
    RevealsOnlySum C (fun a Θ => ((ρ a).iid (G a)).bind fun ω => garbled (C a) Θ ω)
      fun a => idealOutput (I a) (G a) (simulate a) (χ a) := by
  have hG : Listed code G := hC.listed
  have hfactors : Fast₂ fun a x g => factors (C a) x g := by fast
  have hview : Fast₂ fun a c (b : GateData (K a) (V a)) => gateView c b := by fast
  have hfinish : Sampled₂ fun a v (y : G a → V a × (K a → V a) × V a) => fromViews (I a) v y := by fast
  have views := cascade (X := fun a => {x // IsRun (C a) x} × (Wire (I a) (G a) → V a))
    (fun a p g b => gateView (factors (C a) p.1.1 g) b) (fun a p ω g => corrected (C a) p.2 ω (some (.inr g))) rank
    (fun a p ω ω' g same => congrArg (p.2 _ + ·) (Finset.sum_congr rfl fun g' _ => by
      obtain lt | le := lt_or_ge (rank a g) (rank a g')
      · rw [same g' lt]
      · simp only [(ordered a g' g le).1, (ordered a g' g le).2, zero_smul]))
    (gate.hides.comap fun a (p : ({x // IsRun (C a) x} × (Wire (I a) (G a) → V a)) × G a) => factors (C a) p.1.1.1 p.2)
    hG add uniform gate.sampled (gate.sampled_simulate.prod gate.sampled_noise) (by fast) (by fast) hrank.unlam
  refine (views.process (fun a p y => fromViews (I a) (codeword p.2 p.1.1) y) (by fast)).congr (fun a p => ?_)
    fun a p => idealOutput_eq _ _ _
  exact (Law.bind_comm _ _ _).trans (Law.bind_congr _ fun ω => padded_garbled_eq p.1.2 p.2 ω)

end PlantedXor.Garbling
