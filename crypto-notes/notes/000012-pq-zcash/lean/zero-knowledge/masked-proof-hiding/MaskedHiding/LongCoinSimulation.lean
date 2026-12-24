import MaskedHiding.QuantumTrueCoinBound
import MaskedHiding.QuantumCompiledProver
/-! The simulation bound in full, quantum, with long coins: the protocol (provers, nonce rule, tests) may read H
on the other tags in any way, such as squeezing long coins from an answer; only the relation R may not.
Then the numbers. -/
open Finset Classical
noncomputable section
namespace MaskedHiding.HidingStatements
open MaskedHiding Reproofs Law
variable {B Val Nn Sn St Wd Rc X P0 D Rq' NS NF Wd' Dg Tag : Type} [LinearOrder Nn] [Fintype B]
  {W Ω Msg J A V Z : X → Type} [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)]
  [∀ x, Finite (A x)] [∀ x, Finite (Z x)] (R : ∀ x, W x → Prop)
  (I : (P0 → Val) → ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
  (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc)
  [Finite P0] [Finite St] [Finite Wd] [Finite Sn] [Finite Nn] [Finite Val] [Nonempty Val]
  [Finite D] [Nonempty D] {m : X → ℝ} {e δ p : ℝ} {d T C T' C' N : ℕ}

/-- the protocol under H₀, with the relation R -/
def under (H0 : P0 → Val) (x : X) := { I H0 x with R := R x }
def attH (cut : ∀ x, D → (V x →+ A x) × Ω x × (J x → V x)) (H : Pts P0 St Wd Sn Nn → Val)
    (q : Σ x, {w // R x w}) : D → Rc := seedAtt (under R I fun p => H (.inl p)) K cut H q
def simH (H : Pts P0 St Wd Sn Nn → Val) (L : St × Wd × Sn → Option (Nn × Val)) (q : Σ x, {w // R x w}) :=
  simO (under R I fun p => H (.inl p)) K H L q.1

theorem sim_bound_long_true {cut : ∀ x, D → _} (hc : ∀ H0, Cut (under R I H0) cut)
    (hH : ∀ H0 x, (under R I H0 x).Hyp (m x)) (e0 : 0 ≤ e)
    (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e) (h0 : 0 ≤ δ) :
    ((∀ H0 x, Mass (under R I H0 x) (K H0 x) (I H0 x).s δ) →
      TrueCoinQ B (attH R I K cut) (fun _ => none) rdH (simH R I K) d T C T' C' N
        (√(2 * (N * e)) + 2 * √(2 * (N * ((T + C + N) * δ))))) ∧
    (0 ≤ p → (∀ H0 x, MassTop (under R I H0 x) (K H0 x) δ p) →
      ∀ Emp, (∀ H0 x, Sep (under R I H0 x) (K H0 x) Emp) →
      TrueCoinQ B (attH R I K cut) (fun _ => none) rdH (simH R I K) d T C T' C' N (√(2 * (N * e))
        + 2 * (√(2 * (N * ((T + C + N) * δ))) + √(2 * (N * ((T + C + N) * p)))))) := by
  have := fun x => Fintype.ofFinite (A x)
  have k : ∀ H, (fun (_ : Unit) q => (unif D).map fun d => (attH R I K cut H q d, ()))
    = realO (under R I fun p => H (.inl p)) K H := fun H => seed_real K (hc _) H
  refine ⟨fun hM 𝒜 ψ hψ a b => ?_, fun p0 hM Emp hs 𝒜 ψ hψ a b => ?_⟩ <;> simp only [k]
  · exact abs_tab _ _ fun H0 => zkq_leaf (under R I H0) (fun _ => K H0) (hH H0) e0 hn h0 (fun _ => hM H0)
      𝒜 a b hψ H0
  · exact abs_tab _ _ fun H0 => zkq_top (under R I H0) (fun _ => K H0) (hH H0) e0 hn h0 p0 (fun _ => hM H0)
      Emp (fun _ => hs H0) 𝒜 a b hψ H0

/-- The simulation bound for leaves: u names, p = 1/|words|, e = nδ, T̂ = T + C + 2N -/
theorem sim_bound_long [Finite NS] [Finite NF] [Finite Wd'] [Nonempty Wd'] [Finite Dg] [Finite Tag]
    [Finite (Σ x, {w // R x w})] {cut} (hc : ∀ H0, Cut (under R I H0) cut)
    (hH : ∀ H0 x, (under R I H0 x).Hyp (m x)) (e0 : 0 ≤ e)
    (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e) (h0 : 0 ≤ δ)
    (hM : ∀ H0 x, Mass (under R I H0 x) (K H0 x) (I H0 x).s δ)
    (g : QRom B (Pts P0 St Wd Sn Nn) Val Rq' Rc NS NF Wd' (Σ x, {w // R x w}) Dg Tag)
    (hg : g.att = attH R I K cut) (h1 : ‖g.ψ‖ = 1) (b : g.A.Total d T' C' N) (hE : g.A.Early T C 0 0) :
    let up : ℝ := Nat.card (NS ⊕ NF) * (Nat.card Wd' : ℝ)⁻¹
    |g.real - g.ideal (fun _ => none) rdH (simH R I K)| ≤ 2 * √(d * (T' * up)) + (C' + N) * up + g.col
      + √(2 * N * e) + 2 * √(2 * N * (T + C + 2 * N) * δ) := by
  intro up
  refine (seeded_wi_lift_quantum g _ _ _
    (hg ▸ (sim_bound_long_true R I K hc hH e0 hn h0 (p := 0)).1 hM) h1 b hE).trans ?_
  have : √(2 * (N * ((T + C + N) * δ))) ≤ √(2 * N * (T + C + 2 * N) * δ) := Real.sqrt_le_sqrt (by
    have : (0 : ℝ) ≤ N * N * δ := by positivity
    nlinarith)
  rw [← mul_assoc 2 (N : ℝ) e]; linarith

/-- Witness indistinguishability: ε for leaves (n = 51,200) and tops (n = 2^20, 2^24), δ = 2^-384 -/
theorem numbersWitInd (N : ℝ) (hN : 0 ≤ N) :
    √(2 * N * (51200 * 2 ^ (-384 : ℤ))) ≤ 2 ^ (-183.6 : ℝ) * √N ∧
    √(2 * N * (2 ^ 20 * 2 ^ (-384 : ℤ))) = 2 ^ (-181.5 : ℝ) * √N ∧
    √(2 * N * (2 ^ 24 * 2 ^ (-384 : ℤ))) = 2 ^ (-179.5 : ℝ) * √N := by
  have k : ∀ a : ℝ, (2 : ℝ) ^ a * √N = √(2 ^ (2 * a) * N) := fun a => by
    rw [Real.sqrt_mul (by positivity), two_mul, Real.rpow_add (by norm_num), Real.sqrt_mul_self (by positivity)]
  have z : ∀ n : ℤ, (2 : ℝ) ^ (n : ℝ) = 2 ^ n := Real.rpow_intCast 2
  simp only [k]
  refine ⟨Real.sqrt_le_sqrt ?_, ?_, ?_⟩
  · rw [mul_right_comm]
    refine mul_le_mul_of_nonneg_right (le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_) hN
    rw [← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul (by norm_num),
      show (2 * -183.6 * (5 : ℕ) : ℝ) = ((84 + -384 * 5 : ℤ) : ℝ) by norm_num, z, zpow_add₀ (by norm_num),
      zpow_mul, ← mul_assoc, mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · rw [show (2 * -181.5 : ℝ) = ((21 + -384 : ℤ) : ℝ) by norm_num, z, zpow_add₀ (by norm_num)]
    generalize (2 : ℝ) ^ (-384 : ℤ) = t; congr 1; norm_num; ring
  · rw [show (2 * -179.5 : ℝ) = ((25 + -384 : ℤ) : ℝ) by norm_num, z, zpow_add₀ (by norm_num)]
    generalize (2 : ℝ) ^ (-384 : ℤ) = t; congr 1; norm_num; ring

set_option exponentiation.threshold 2000 in
/-- The simulation bound at N = u = 2^40 (leaves), N = 2^31 (tops); late queries at m = 1; inverse queries -/
theorem numbersZeroKnow : let p : ℝ := 1 / 2 ^ 256; let δ : ℝ := 1 / 2 ^ 384
    2 * √(2 ^ 107 * (2 ^ 107 * (2 ^ 40 * p))) = 1 ∧ 2 ^ 216 * (2 ^ 40 * p) = 1 ∧
    √(2 * 2 ^ 40 * (51200 * δ)) < 1 / 2 ^ 163 ∧ 2 * √(2 * 2 ^ 40 * 2 ^ 128 * δ) < 1 / 2 ^ 106 ∧
    2 * √(2 * 2 ^ 31 * 2 ^ 64 * p) = 1 / 2 ^ 79 ∧ 2 * √(2 * 2 ^ 31 * 2 ^ 64 * p ^ 2) = 1 / 2 ^ 207 ∧
    2 * √(2 ^ 127 * (2 ^ 127 * p)) = 1 ∧ 8 * √(2 ^ 169 * 2 ^ 169 * 2 ^ 40 * δ) = 1 := by
  intro p δ
  have s : ∀ a b : ℝ, 0 ≤ b → a = b ^ 2 → √a = b := fun a b h e => by rw [e, Real.sqrt_sq h]
  refine ⟨?_, by norm_num [p], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s _ (1 / 2) (by norm_num) (by norm_num [p])]; norm_num
  · rw [Real.sqrt_lt' (by positivity)]; norm_num [δ]
  · have : √(2 * 2 ^ 40 * 2 ^ 128 * δ) < 1 / 2 ^ 107 := by rw [Real.sqrt_lt' (by positivity)]; norm_num [δ]
    linarith [show (1 : ℝ) / 2 ^ 106 = 2 * (1 / 2 ^ 107) by norm_num]
  · rw [s _ (1 / 2 ^ 80) (by positivity) (by norm_num [p])]; norm_num
  · rw [s _ (1 / 2 ^ 208) (by positivity) (by norm_num [p])]; norm_num
  · rw [s _ (1 / 2) (by norm_num) (by norm_num [p])]; norm_num
  · rw [s _ (1 / 8) (by norm_num) (by norm_num [δ])]; norm_num
end MaskedHiding.HidingStatements
