import MaskedHiding.LeafTopQueryBounds
import MaskedHiding.WitnessIndistinguishable
/-! The simulation bound on true coins for quantum adversaries.  e = n δ. -/
open Finset Classical
noncomputable section
namespace MaskedHiding.HidingStatements
open MaskedHiding Reproofs Law
variable {B Val Nn Sn St Wd Rc X P0 : Type} [LinearOrder Nn] [Fintype B] {W Ω Msg J A V Z : X → Type}
  [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)] [∀ x, Finite (A x)]
  [∀ x, Finite (Z x)]
  (I : ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
  (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc)
  [Finite P0] [Finite St] [Finite Wd] [Finite Sn] [Finite Nn] [Finite Val] [Nonempty Val]
  {m : X → ℝ} {e δ p : ℝ} {d T C T' C' N : ℕ}

/-- leaves; T + C + N ≤ T̂ = T + C + 2N; the totals d, T', C' do not enter -/
theorem sim_bound_quantum (hH : ∀ x, (I x).Hyp (m x)) (e0 : 0 ≤ e)
    (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e) (h0 : 0 ≤ δ)
    (hM : ∀ H0 x, Mass (I x) (K H0 x) (I x).s δ)
    (𝒜 : QAdv B (Pts P0 St Wd Sn Nn) Val (Rq I) Rc Bool) (hN : 𝒜.Total d T' C' N) (hE : 𝒜.Early T C 0 0)
    {ψ : Vec B} (hψ : ‖ψ‖ = 1) :
    |QReal I K 𝒜 ψ - QIdeal I K 𝒜 ψ| ≤ √(2 * (N * e)) + 2 * √(2 * (N * ((T + C + N) * δ))) :=
  have := fun x => Fintype.ofFinite (A x)
  abs_tab _ _ (zkq_leaf I K hH e0 hn h0 hM 𝒜 hN hE hψ)

/-- the early top, δ = p²; T + C + N ≤ T̂ = T + C + 7N -/
theorem sim_bound_quantum_top (hH : ∀ x, (I x).Hyp (m x)) (e0 : 0 ≤ e)
    (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e) (h0 : 0 ≤ δ) (p0 : 0 ≤ p)
    (hM : ∀ H0 x, MassTop (I x) (K H0 x) δ p) (Emp : Wd → Prop) (hs : ∀ H0 x, Sep (I x) (K H0 x) Emp)
    (𝒜 : QAdv B (Pts P0 St Wd Sn Nn) Val (Rq I) Rc Bool) (hN : 𝒜.Total d T' C' N) (hE : 𝒜.Early T C 0 0)
    {ψ : Vec B} (hψ : ‖ψ‖ = 1) :
    |QReal I K 𝒜 ψ - QIdeal I K 𝒜 ψ| ≤ √(2 * (N * e))
      + 2 * (√(2 * (N * ((T + C + N) * δ))) + √(2 * (N * ((T + C + N) * p)))) :=
  have := fun x => Fintype.ofFinite (A x)
  abs_tab _ _ (zkq_top I K hH e0 hn h0 p0 hM Emp hs 𝒜 hN hE hψ)

end MaskedHiding.HidingStatements
