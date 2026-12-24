import OTThreshold.Threshold.Protocol

/-! # Pairs, and the bits of an OT

Amp writes a pair, such as the two messages of an OT, as a function on a bit. -/

noncomputable section
namespace OTThreshold.Amp
open Complexity

variable {Ω : Type}

def ofPair (p : Ω × Ω) (j : F2) : Ω := if j = 0 then p.1 else p.2

theorem iid_bit (μ : Law Ω) : μ.iid F2 = (μ.prod μ).map ofPair := by
  have inverse (x : F2 → Ω) : ofPair (x 0, x 1) = x := funext fun j => by rcases F2.eq_zero_or_one j with rfl | rfl <;> rfl
  refine Law.eq_map_of_mass_equiv ⟨ofPair, fun x => (x 0, x 1), fun _ => rfl, inverse⟩ fun p => ?_
  rw [Law.mass_pi, Law.mass_prod]
  exact Fin.prod_univ_two fun j => μ.mass (ofPair p j)

theorem iid_pairs (μ : Law Ω) (ι : Type) [Finite ι] :
    μ.iid (ι × F2) = ((μ.prod μ).iid ι).map fun s k => ofPair (s k.1) k.2 := by
  rw [Law.iid, Law.pi_uncurry, ← Law.iid, ← Law.iid, iid_bit, Law.iid, Law.pi_map]
  rfl

/-- Of two uniform messages, the chosen one and the other are uniform and independent. -/
theorem ex_unif_sent (c : F2) (φ : Sent → ℝ) :
    (unif Sent).ex φ = (unif F2).ex fun chosen => (unif F2).ex fun other => φ fun j => if j = c then chosen else other := by
  rw [unif_fun, iid_bit, Law.ex_map]
  rcases F2.eq_zero_or_one c with rfl | rfl
  · rfl
  · rw [Law.ex_prod']
    exact Law.ex_congr _ fun _ => Law.ex_congr _ fun _ => congrArg φ <|
      funext fun j => by rcases F2.eq_zero_or_one j with rfl | rfl <;> rfl

theorem one_sub_ne_self : ∀ c : F2, 1 - c ≠ c := by decide

section
variable (T : Source Sent Received) (v : T.ViewA × T.ViewB)

abbrev choice : F2 := (T.outB v.2).1

/-- The message that the receiver has chosen. -/
abbrev chosen : F2 := T.outA v.1 (choice T v)

/-- The message that he should not learn. -/
abbrev other : F2 := T.outA v.1 (1 - choice T v)

/-- The correlation of the receiver's bit with the message that he has chosen. -/
def reliability : ℝ := T.views.ex fun v => bitSign (T.outB v.2).2 * bitSign (chosen T v)

end
end OTThreshold.Amp
