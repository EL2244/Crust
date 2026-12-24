import OTThreshold.Criterion.Boosting
import OTThreshold.Criterion.Hybrid

/-! # From imaginary sources to the real one

Take the side of one party. A sample consists of its view, which determines its own sign `X`, and of the other party's sign.
Given an attacker, we boost against two tests: `X`, and the hybrid test of the attacker. That gives an imaginary source whose
correlation is about the real one, in which unlimited parties know little more than efficient parties really do, and which
the attacker cannot tell from the real source. So what hides a bit statistically, for every source with these parameters,
hides it from the attacker. -/

noncomputable section
namespace OTThreshold.Criterion
open Complexity Cryptography Filter

variable {V : Type}

/-- The source in which Alice has the view and the sign `X`, and Bob sees nothing but his own sign. -/
abbrev oneSided (ν : Law (V × F2)) (X : V → F2) : Source F2 F2 := ⟨ν, X, fun y => y⟩

section
variable {N : ℕ} (ν : Law (V × F2)) (X : V → F2) (Φ : (Fin N → V × F2) → Law F2)

/-- A fair coin chooses between the two tests. The hybrid test comes with `N` imaginary samples. -/
def twoTests : Problem V (F2 × (Fin N → V × F2)) where
  real := ν
  draw σ := (unif F2).prod ((relabel ν σ).iid (Fin N))
  test d v := if d.1 = 0 then .pure (X v) else hybridTest ν Φ d.2 v

/-- An imaginary source that passes both tests has the real correlation, and fools `Φ`. -/
theorem differences_le (σ : V → Law F2) :
    |(oneSided ν X).correlation - (oneSided (relabel ν σ) X).correlation| + |bias ν Φ - bias (relabel ν σ) Φ| ≤
      2 * 2 ^ (N.log2 + 1) * (twoTests ν X Φ).misfit σ := by
  have one : (1 : ℝ) ≤ 2 ^ (N.log2 + 1) := one_le_pow₀ one_le_two
  have own : (oneSided ν X).correlation - (oneSided (relabel ν σ) X).correlation = residual ν σ fun v => .pure (X v) :=
    (ex_sub_ex_relabel ν σ _).trans (ν.ex_congr fun p => by simp [ex_unif_F2])
  have fooled := ((relabel ν σ).iid (Fin N)).abs_ex_le fun fake => residual ν σ (hybridTest ν Φ fake)
  rw [ex_residual_hybridTest, abs_div, abs_of_pos (one_pos.trans_le one), div_le_iff₀ (one_pos.trans_le one)] at fooled
  simp only [own, Problem.misfit, twoTests, Law.ex_prod, ex_unif_F2, ite_true, one_ne_zero, ite_false, Law.ex_const]
  linarith [mul_le_mul_of_nonneg_right one (abs_nonneg (residual ν σ fun v => .pure (X v)))]

end

variable [Coded V] {I : Set ℕ} {ν : ℕ → Law (V × F2)} {X : ℕ → V → F2} {N : ℕ → ℕ} {z : ℕ → Advice} {α a γ : ℝ}
  {Φ : ∀ p : ℕ × Advice, (Fin (N p.1) → V × F2) → Law F2}

theorem isEfficient_twoTests (hν : Samplable ν) (hX : Efficient X) (hN : PolyTime N) (hΦ : PPT Φ) :
    Problem.IsEfficient fun p => twoTests (ν p.1) (X p.1) (Φ p) where
  real := by unfold twoTests; efficient [hν.call]
  test := by unfold twoTests hybridTest plant hybrid; efficient [hν.call, hX.call, hN.call, hΦ.call, pbound_two_pow_log2]
  draw _ _ _ _ ha hσ := by dsimp only [twoTests, relabel]; ptime [hν.call, hN.call]
  short _ _ := Law.support_prod_mono subset_rfl <| Law.support_pi_mono fun _ => Law.support_bind_mono subset_rfl fun _ _ =>
    Law.support_map_mono (Law.support_subset_support_unif _) _

/-- **The imaginary source** against an efficient experiment `Φ`. -/
theorem exists_imaginary_source (hν : Samplable ν) (hX : Efficient X) (hN : PolyTime N) (hΦ : PPT Φ)
    (hard : Adv₂LE I (fun κ => advised (z κ) (ν κ)) a) (hγ : 0 < γ) (c : ℕ) :
    ∀ᶠ κ in along I, ∃ ν' : Law (V × F2), adv₂ ν' ≤ a + γ ∧
      (oneSided (ν κ) (X κ)).correlation - γ ≤ (oneSided ν' (X κ)).correlation ∧
      |bias (ν κ) (Φ (κ, z κ)) - bias ν' (Φ (κ, z κ))| ≤ 1 / (κ : ℝ) ^ c := by
  have hq : PolyTime fun κ => κ ^ (c + 1) * (2 * 2 ^ ((N κ).log2 + 1)) := by efficient [hN.call, pbound_two_pow_log2]
  filter_upwards [boosting (isEfficient_twoTests hν hX hN hΦ) hard hγ hq, eventually_div_le 1 hγ,
    along_le_atTop (eventually_ge_atTop 1)] with κ ⟨σ, knows, passes⟩ small (one : 1 ≤ κ)
  have one : (1 : ℝ) ≤ κ := mod_cast one
  push_cast at passes
  rw [mul_assoc, ← le_div_iff₀' (by positivity)] at passes
  have both := (differences_le (ν κ) (X κ) (Φ (κ, z κ)) σ).trans passes
  have less (d : ℕ) (le : d ≤ c + 1) : 1 / (κ : ℝ) ^ (c + 1) ≤ 1 / (κ : ℝ) ^ d := by gcongr
  refine ⟨relabel (ν κ) σ, knows, ?_, (le_add_of_nonneg_left (abs_nonneg _)).trans (both.trans (less c c.le_succ))⟩
  refine sub_le_comm.1 ((le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (both.trans ?_)))
  exact (less 1 (by omega)).trans (by rwa [pow_one])

/-- **The transfer.** Let `run` make a view and a secret bit from `N` samples. If it hides the bit from unlimited parties for
every source with slightly worse parameters, then it hides the bit from efficient parties for the real source. -/
theorem hidden_of_statistical (hν : Samplable ν) (hX : Efficient X) (hN : PolyTime N) {U : ℕ → Type} [∀ κ, Coded (U κ)]
    {run : ∀ κ, (Fin (N κ) → V × F2) → Law (U κ × F2)} (hrun : PPT run) (hγ : 0 < γ)
    (correlation : ∀ᶠ κ in along I, α ≤ (oneSided (ν κ) (X κ)).correlation)
    (hard : Adv₂LE I (fun κ => advised (z κ) (ν κ)) a)
    (statistical : ∀ κ ν', α - γ ≤ (oneSided ν' (X κ)).correlation → adv₂ ν' ≤ a + γ →
      adv ((ν'.iid (Fin (N κ))).bind (run κ)) ≤ 1 / 2 ^ κ) :
    Hidden I fun κ => advised (z κ) (((ν κ).iid (Fin (N κ))).bind (run κ)) := by
  refine hidden_iff_guessCorrelation.2 fun D hD => .of_factor 2 fun c => ?_
  -- The experiment says whether the attacker `D` guesses the secret bit.
  let Φ (p : ℕ × Advice) (s : Fin (N p.1) → V × F2) : Law F2 := (run p.1 s).bind fun u => (D p.1 (u.1, p.2)).map (u.2 + ·)
  have hΦ : PPT Φ := by unfold Φ; efficient [hrun.call, hD.call]
  have success κ (ν' : Law (V × F2)) :
      bias ν' (Φ (κ, z κ)) = guessCorrelation (advised (z κ) ((ν'.iid (Fin (N κ))).bind (run κ))) (D κ) := by
    simp only [bias, Φ, guessCorrelation, advised, Law.ex_bind, Law.ex_map, bitSign_add, Law.ex_const_mul]
  filter_upwards [exists_imaginary_source hν hX hN hΦ hard hγ c, correlation,
    (Negligible.inv_two_pow.abs_le_inv_pow c).filter_mono along_le_atTop]
    with κ ⟨ν', knows, correlates, fools⟩ correlation tiny
  have fails : |bias ν' (Φ (κ, z κ))| ≤ 1 / 2 ^ κ := by
    rw [success]
    exact (abs_le_adv ((ν'.iid (Fin (N κ))).bind (run κ)) (f := fun u => (D κ (u, z κ)).ex bitSign) fun _ =>
      Law.abs_ex_le_const _ fun _ => (abs_bitSign _).le).trans (statistical κ ν' (by linarith) knows)
  rw [← success]
  linarith [abs_sub_abs_le_abs_sub (bias (ν κ) (Φ (κ, z κ))) (bias ν' (Φ (κ, z κ))), le_abs_self (1 / 2 ^ κ : ℝ)]

end OTThreshold.Criterion
