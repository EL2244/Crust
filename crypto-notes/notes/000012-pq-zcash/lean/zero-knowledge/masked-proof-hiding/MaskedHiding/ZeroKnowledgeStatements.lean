import MaskedHiding.WitnessIndistinguishable
/-! Witness indistinguishability, the resampling lemma (classical) and the simulation bound (true coins, classical).
x ranges over (format, statement); n bounds the columns,
δ₁ = 2^-384 bounds |digests| × (largest weight of a salt). -/
open Finset Classical
noncomputable section
namespace MaskedHiding.HidingStatements
open MaskedHiding Reproofs Law

theorem query_sd_classical {X Y B Out : Type} [Finite X] [Finite Y] [Nonempty Y] {μ : ℝ} (h0 : 0 ≤ μ)
    {T N : ℕ} (A : Alg X Y B Out) (h : A.Ok μ T N 0) :
    SD ((unif _).bind (A.run false)) ((unif _).bind (A.run true)) ≤ N * T * μ := query_sd_bound h0 A h

variable {Val Nn Sn St Wd Rc X P0 Out : Type} [LinearOrder Nn] {W Ω Msg J A V Z : X → Type}
  [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)] [∀ x, Finite (A x)]
  [∀ x, Finite (Z x)]
  (I : ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
  (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc)
  {m : X → ℝ} {e δ p : ℝ} {N C : ℕ}

/-- e = n δ -/
theorem wi_true_coins (hH : ∀ x, (I x).HypWI (m x)) (e0 : 0 ≤ e)
    (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e) (H : Pts P0 St Wd Sn Nn → Val)
    (𝒜 : Adv _ Val _ Rc Out) (hN : 𝒜.Reqs N) :
    SD (WI I K H false 𝒜) (WI I K H true 𝒜) ≤ √(2 * (N * e)) :=
  have := fun x => Fintype.ofFinite (A x)
  wi_true I K hH e0 hn H 𝒜 hN

variable [Finite P0] [Finite St] [Finite Wd] [Finite Sn] [Finite Nn] [Finite Val] [Nonempty Val]

/-- leaves; C + N ≤ T̂ = C + 2N.  Calls after the last attempt are not bounded. -/
theorem sim_bound_true (hH : ∀ x, (I x).Hyp (m x)) (e0 : 0 ≤ e)
    (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e) (h0 : 0 ≤ δ)
    (hM : ∀ H0 x, Mass (I x) (K H0 x) (I x).s δ)
    (𝒜 : Adv (Pts P0 St Wd Sn Nn) Val (Rq I) Rc Out) (hN : 𝒜.Reqs N) (hC : 𝒜.Early C 0) :
    SD (Real I K 𝒜) (Ideal I K 𝒜) ≤ √(2 * (N * e)) + 2 * (N * ((C + N) * δ)) :=
  have := fun x => Fintype.ofFinite (A x)
  zk_true I K hH e0 hn h0 (fun H0 x => fine_leaf _ _ (hH x) h0 (hM H0 x)) 𝒜 hN hC

/-- the early top, δ = p²; C + N ≤ T̂ = C + 7N -/
theorem sim_bound_true_top (hH : ∀ x, (I x).Hyp (m x)) (e0 : 0 ≤ e)
    (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e) (h0 : 0 ≤ δ) (p0 : 0 ≤ p)
    (hM : ∀ H0 x, MassTop (I x) (K H0 x) δ p)
    (𝒜 : Adv (Pts P0 St Wd Sn Nn) Val (Rq I) Rc Out) (hN : 𝒜.Reqs N) (hC : 𝒜.Early C 0) :
    SD (Real I K 𝒜) (Ideal I K 𝒜) ≤ √(2 * (N * e)) + 2 * (N * ((C + N) * (δ + p))) :=
  have := fun x => Fintype.ofFinite (A x)
  zk_true I K hH e0 hn (add_nonneg h0 p0) (fun H0 x => fine_top _ _ (hH x) h0 (hM H0 x)) 𝒜 hN hC

end MaskedHiding.HidingStatements
