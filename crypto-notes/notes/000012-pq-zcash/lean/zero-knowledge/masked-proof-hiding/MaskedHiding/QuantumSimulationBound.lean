import MaskedHiding.QuantumCompiledProver
import MaskedHiding.QuantumTrueCoinBound
import MaskedHiding.LateQueries
/-! The simulation bound of Theorem 14, against quantum adversaries.  In the page's notation, `up` is the
product u p, `e` is the salt term n δ, and T + C + N is at most T̂. -/
open Finset Classical
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding
variable {B Rq' NS NF Wd' Dg Tag D₁ Ws Sl : Type} [Fintype B] [Finite NS] [Finite NF] [Finite Wd']
  [Nonempty Wd'] [Finite Dg] [Finite Tag] [Finite D₁] [Nonempty D₁] [Finite Ws] [Nonempty Ws]
  [Finite Sl] [Nonempty Sl]
  {X P0 Val Nn Sn St Wd Rc : Type} [LinearOrder Nn] {W Ω Msg J A V Z : X → Type}
  [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)] [∀ x, Finite (A x)]
  [∀ x, Finite (Z x)]
  (I : ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
  (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc)
  [Finite P0] [Finite St] [Finite Wd] [Finite Sn] [Finite Nn] [Finite Val] [Nonempty Val] [Finite (Rq I)]
  {m : X → ℝ} {e δ p : ℝ} {d T C T' C' N : ℕ}

/-- leaves -/
theorem seeded_wi {cut} (hc : Cut I cut) (hH : ∀ x, (I x).Hyp (m x)) (e0 : 0 ≤ e)
    (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e) (h0 : 0 ≤ δ)
    (hM : ∀ H0 x, Mass (I x) (K H0 x) (I x).s δ)
    (g : QRom B (Pts P0 St Wd Sn Nn) Val Rq' Rc NS NF Wd' (Rq I) Dg Tag) (hg : g.att = seedAtt I K cut)
    (h1 : ‖g.ψ‖ = 1) (hN : g.A.Total d T' C' N) (hE : g.A.Early T C 0 0) :
    let up : ℝ := Nat.card (NS ⊕ NF) * (Nat.card Wd' : ℝ)⁻¹
    |g.real - g.ideal (fun _ => none) rdH fun H L q => simO I K H L q.1|
      ≤ 2 * √(d * (T' * up)) + (C' + N) * up + g.col
        + (√(2 * (N * e)) + 2 * √(2 * (N * ((T + C + N) * δ)))) := by
  refine seeded_wi_lift_quantum g _ _ _ (fun 𝒜 ψ a b c => ?_) h1 hN hE
  simp only [hg, seed_real K hc]
  exact sim_bound_quantum I K hH e0 hn h0 hM 𝒜 b c a

/-- the early top; δ = p² -/
theorem seeded_wi_top {Pb : Type} {cut} (hc : Cut I cut) (hH : ∀ x, (I x).Hyp (m x)) (e0 : 0 ≤ e)
    (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e) (h0 : 0 ≤ δ) (p0 : 0 ≤ p)
    (hM : ∀ H0 x, MassTop (I x) (K H0 x) δ p) (Emp : Wd → Prop) (hs : ∀ H0 x, Sep (I x) (K H0 x) Emp)
    (𝒜 : QAdv B (Pb ⊕ Pts P0 St Wd Sn Nn) Val Rq' Rc Bool) (ψ : Vec B) (hb : Pb → Val) (name o inp dg)
    (G : Wd' → Wd' → Dg → D₁ × Ws) (st : Ws → Sl) (h1 : ‖ψ‖ = 1) (hN : 𝒜.Total d T' C' N)
    (hE : 𝒜.Early T C 0 0) :
    let g : QSeeded B _ _ Val Rq' Rc NS NF Wd' (Rq I) Dg (D₁ × Sl) :=
      ⟨unif _, 𝒜, ψ, fun H => Sum.elim hb H, name, o, inp, dg, seedAtt I K cut⟩
    |g.real G st - (unif _).E fun H => 𝒜.win (fun t => Sum.elim hb (rdH H t.1))
        (replay g.tri inp fun L q => simO I K H L q.1) (fun _ => none, []) ψ|
      ≤ g.prfs G st + g.col + (√(2 * (N * e))
        + 2 * (√(2 * (N * ((T + C + N) * δ))) + √(2 * (N * ((T + C + N) * p))))) := by
  intro g
  refine seeded_wi_lift_top_quantum g hb rfl (fun _ => rfl) G st _ rdH
    (fun H L q => simO I K H L q.1) (fun 𝒜 ψ a b c => ?_) h1 hN hE
  simp only [g, seed_real K hc]
  exact sim_bound_quantum_top I K hH e0 hn h0 p0 hM Emp hs 𝒜 b c a

/-- Late queries.  The chance that more than k names share a digest is added; it is 0 when at most k names share any digest. -/
theorem seeded_wi_late {cut} (hc : Cut I cut) (hH : ∀ x, (I x).Hyp (m x)) (e0 : 0 ≤ e)
    (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e) (h0 : 0 ≤ δ)
    (hM : ∀ H0 x, Mass (I x) (K H0 x) (I x).s δ)
    (g : QRom B (Pts P0 St Wd Sn Nn) Val Rq' Rc NS NF Wd' (Rq I) Dg Tag) (hg : g.att = seedAtt I K cut)
    (h1 : ‖g.ψ‖ = 1) (hN : g.A.Total d T' C' N) (hE : g.A.Early T C 0 0) (k : ℕ) :
    let up : ℝ := Nat.card (NS ⊕ NF) * (Nat.card Wd' : ℝ)⁻¹
    let kp : ℝ := k * (Nat.card Wd' : ℝ)⁻¹
    |g.real - g.ideal (fun _ => none) rdH fun H L q => simO I K H L q.1|
      ≤ 4 * √(d * (T * up)) + (2 * C + N) * up + (2 * √(d * (T' * kp)) + C' * kp)
        + g.chance (fun H q => (g.name q, g.o q, g.dg H (g.inp q))) (g.Many k) + g.col
        + (√(2 * (N * e)) + 2 * √(2 * (N * ((T + C + N) * δ)))) := by
  intro up kp
  have a := g.late_exact h1 hN hE k
  have c := g.lift_hop (fun _ => none) rdH (fun H L q => simO I K H L q.1) (fun 𝒜 ψ a b c => by
    simp only [hg, seed_real K hc]
    exact sim_bound_quantum I K hH e0 hn h0 hM 𝒜 b c a) h1 hN hE
  rw [abs_sub_comm] at a
  exact (abs_sub_le _ _ _).trans (add_le_add ((abs_sub_le _ _ _).trans (add_le_add a g.col_hop)) c)

end MaskedHiding.HidingStatements
#print axioms MaskedHiding.HidingStatements.seeded_wi
#print axioms MaskedHiding.HidingStatements.seeded_wi_top
#print axioms MaskedHiding.HidingStatements.seeded_wi_late
