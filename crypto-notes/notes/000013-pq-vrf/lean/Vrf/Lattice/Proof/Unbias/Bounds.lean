import Vrf.Lattice.Proof.Unbias.Points
/-! # Theorem 2 for free parameters -/
noncomputable section
namespace Vrf.Lattice.Unbias
open Classical Common Vrf.Core Vrf.Math Vrf.Math.OneHash
open Vrf.Qrom (Counted)
variable {P : Params} (h : 32 ≤ P.stream) (rule : Rule)
include h

theorem independent : Independent P := fun n y inj l => by
  refine ((named h (exactRule P)).each inj).law.trans ?_
  rw [unif_pi (α := Output)]; exact congrArg (PMF.map · _) (funext fun o => funext fun i => if_pos (l i))

/-- The search bound alone prices chosen keys and inputs, with the verifier's one call of H(2, ·). -/
theorem unbiased : Unbiased P rule := by
  intro A q d c caps T ε hT
  have h0 : 0 ≤ ε := ENNReal.toReal_nonneg.trans (hT [] ⟨[], by simp⟩)
  have := Qrom.luckyAnswers.1 _ _ _ (fun _ => unif P.Stream) (fun g z => ∃ y, Cell P y z ∧ output (g z) ∈ T y.1 y.2) (A.shadow ())
    (fun c => verify P c.1 c.2.1 c.2.2 >>= fun v => pure (∃ y ∈ v, y ∈ T c.1 c.2.1)) (Outer P ·) 1 q d c 1 ε h0
    ⟨fun g z ⟨y, c, _⟩ => decide_eq_true ⟨y, c⟩, fun g z => ?_⟩
    ((Qrom.counting.1 _ _ _ _ A _ 1 q d c caps).1 () _ _ (fun _ _ => rfl) fun _ _ => rfl)
    (fun c => Hop.calls_add (m := 0) (verify_calls ..) fun _ => trivial)
    fun g _ c _ r hr t => let ⟨z, hz, l⟩ := verify_meets g c.1 c.2.1 c.2.2 _ r hr t; ⟨z, hz, _, l⟩
  · rw [Nat.cast_one, one_mul] at this; exact this
  simp only [Function.update_self]
  by_cases e : Outer P z
  · obtain ⟨y, e⟩ := e
    refine (mean_ind_mono _ (E' := fun v => output v ∈ T y.1 y.2) fun v _ ⟨y', c, t⟩ => apart c e ▸ t).trans ?_
    rw [← mean_map (g := fun o => ind (o ∈ T y.1 y.2)), output_law h, mean_ind,
      ← ENNReal.ofReal_toReal (a := (unif Output).toOuterMeasure _) (mean_ind (unif Output) _ ▸ mean_ind_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hT y.1 y.2)
  · exact (mean_le _ fun _ _ => (ind_neg fun ⟨y, c, _⟩ => e ⟨y, c⟩).le).trans zero_le

omit h in
/-- Theorem 1 for counted programs. -/
def UniqueCounted (P : Params) (rule : Rule) : Prop := ∀ plain (p : Hashing P (List (scheme P rule).Claim)) (q d h l : ℕ),
  Counted Qrom.all Qrom.all 1 q d h p → Short l (fun _ => p) →
  (scheme P rule).wrong (rom P) ⟨trueOutput P, plain⟩ (fun _ => p) ≤ work q d (h + 2 * l) / 2 ^ P.T
theorem late_of (u : UniqueCounted P rule) : UnbiasedLate P rule := fun m N χ want ε A q d c caps hχ => by
  have one := late (S := (scheme P rule).toVerifier) χ want (named h rule) (ENNReal.toReal_nonneg.trans (hχ ⟨[], by simp⟩)) hχ caps
  have two := u plain_true _ q d c m (counted_claims (S := (scheme P rule).toVerifier) χ caps) (short_claims χ A.shadow)
  exact le_trans one (add_le_add two le_rfl)
end Vrf.Lattice.Unbias
