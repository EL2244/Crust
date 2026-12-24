import GoldreichFromLpn.Background.Circuits
import Shared.Complexity.PolyTime
import Shared.Cryptography.OneWay.Counting
import Shared.Probability.Concentration.Hoeffding

/-!
# Amplifying the hardness of sparse LPN (Lemma 6.1)

Rerandomizing the key turns one instance with many samples into independent instances with fewer. A distinguisher with a
small advantage on each of them tells the two cases apart almost surely.
-/

noncomputable section
namespace GoldreichFromLpn
open Complexity Cryptography Filter Finset Real Shared

/-- If many independent copies cannot be told apart with near certainty, then one copy allows only a small advantage.
Otherwise we could count how often the distinguisher accepts. -/
theorem indist_of_iid {X : Type} [Bits X] {μ ν : Law X} {B S : ℕ} {ε γ : ℝ}
    (h : μ.iid (Fin B) ≈[B * S + (B + 2) ^ 3, ε] ν.iid (Fin B)) (nonneg : 0 ≤ γ)
    (gap : ε + 4 * exp (-(B * γ ^ 2 / 2)) < 1) :
    μ ≈[S, γ] ν := fun D circuit => by
  by_contra! advantage
  obtain ⟨frequency, eq⟩ : ∃ frequency : (Fin B → X) → ℝ, ∀ w, (#{b | D (w b) = 1} : ℝ) / B = frequency w :=
    ⟨_, fun _ => rfl⟩
  have hoeffding (ρ : Law X) :
      ((ρ.iid (Fin B)).pr fun w => γ / 2 ≤ |frequency w - ρ.pr (D · = 1)|) ≤ 2 * exp (-(B * γ ^ 2 / 2)) := by
    simpa only [Fintype.card_fin, eq, show 2 * B * (γ / 2) ^ 2 = B * γ ^ 2 / 2 by ring] using
      ρ.hoeffding_frequency (Fin B) (D · = 1) (div_nonneg nonneg zero_le_two)
  have accepts := hoeffding μ
  have rejects := hoeffding ν
  generalize μ.pr (D · = 1) = p, ν.pr (D · = 1) = q at advantage accepts rejects
  -- The new test accepts if the frequency is far from what it is under the first distribution.
  have copies (b : Fin B) : HasCirc (fun w : Fin B → X => D (w b)) S :=
    circuit.comp_proj (f := fun w : Fin B → X => w b) (by fun_prop)
  have test := h _ (hasCirc_count copies (Fintype.card_fin B).le fun count => if γ / 2 ≤ |count / B - p| then 1 else 0)
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not, eq] at test
  have far := (ν.iid (Fin B)).pr_le_add (E := fun _ => True) (F := fun w => γ / 2 ≤ |frequency w - p|)
    (G := fun w => γ / 2 ≤ |frequency w - q|) fun w _ =>
      le_or_le_of_add_le_add (by linarith [abs_sub_le p (frequency w) q, abs_sub_comm p (frequency w)])
  rw [Law.pr_true] at far
  linarith [(abs_le.1 test).1]

section
variable {n m k B M : ℕ} {η : ℝ}

/-- `B` batches of `m` samples, with the key of the batch `b` moved by `shift b`. -/
def rerandomize (le : B * m ≤ M) (w : Samples n M k) (shift : Fin B → Str n) (b : Fin B) : Samples n m k :=
  let place (i : Fin m) : Fin M := (finProdFinEquiv (b, i)).castLE le
  unzip fun i => (w.1 (place i), w.2 (place i) + ∑ j, shift b (w.1 (place i) j))

variable [NeZero n]

/-- Whatever the key was, the batches are independent instances with uniform keys. -/
theorem lpnSamples_rerandomize (le : B * m ≤ M) (x : Str n) :
    ((lpnSamples k M η x).bind fun w => law (rerandomize le w)) =
      ((unif (Str n)).bind (lpnSamples k m η)).iid (Fin B) := by
  have one (y : Str n) : lpnSample k η (x + y) = (lpnSample k η x).map fun p => (p.1, p.2 + ∑ j, y (p.1 j)) := by
    simp [lpnSample, sum_add_distrib, add_right_comm]
  have split : ((lpnSample k η x).iid (Fin m)).iid (Fin B) =
      ((lpnSample k η x).iid (Fin M)).map fun w b i => w ((finProdFinEquiv (b, i)).castLE le) :=
    congrArg (Law.map · Function.curry) ((Law.pi_map_comp (fun _ => lpnSample k η x)
      ((Fin.castLE_injective le).comp finProdFinEquiv.injective)).trans (Law.pi_uncurry _)).symm
  conv_rhs => rw [← law_add_left x, law_bind, Law.iid, Law.pi_bind, ← unif_pi]
  refine (Law.bind_comm ..).trans (Law.bind_congr _ fun shift => ?_)
  simp only [lpnSamples_eq, one, Law.iid, Law.pi_map] at split ⊢
  rw [split]
  rfl

theorem uniformSamples_rerandomize (le : B * m ≤ M) :
    ((uniformSamples n M k).bind fun w => law (rerandomize le w)) = (uniformSamples n m k).iid (Fin B) := by
  rw [← lpnSamples_half 0, lpnSamples_rerandomize, funext lpnSamples_half, Law.bind_const]

end

/-- **Lemma 6.1.** -/
theorem SparseLpnHard.amplify {k : ℕ} {m M : ℕ → ℕ} {η : ℕ → ℝ} {ε γ : ℝ} (hard : SparseLpnHard k M η fun _ => ε)
    (hε : ε < 1) (hγ : 0 < γ) (hm : PolyBounded m) (hM : PolyBounded M)
    (many : Tendsto (fun n => M n / (m n * (n : ℝ) ^ (2 * γ))) atTop atTop) :
    SparseLpnHard k m η fun n => (n : ℝ) ^ (-γ) := by
  obtain ⟨size, polynomial, circuit⟩ := exists_hasRandomCirc
    (fun n (w : Samples n (M n) k) => law (rerandomize (Nat.div_mul_le_self (M n) (m n)) w)) (fun n => (m n, M n))
    ((psize_of_polyBounded hm).pair (psize_of_polyBounded hM)) fun e hn advice => by
      have : PTime e m := advice.fst
      have : PTime e M := advice.snd
      refine ⟨.law ?_ ?_, ?_, ?_, ?_⟩ <;> polytime
  obtain ⟨x, gap⟩ : ∃ x : ℕ, 4 * exp (-(x / 2)) < 1 - ε :=
    have := sub_pos.2 hε
    Eventually.exists (f := atTop) (by growth)
  have hB : PolyBounded fun n => M n / m n := hM.div
  intro c
  filter_upwards [hard.at_size (((hB.mul (PolyBounded.id.pow c)).add ((hB.add (.const 2)).pow 3)).add polynomial),
    many.eventually_ge_atTop (x + 1)] with n hard many _
  have batches := hard.bind_random (circuit n) le_rfl
  simp only [Law.bind_bind, lpnSamples_rerandomize, Law.bind_const, uniformSamples_rerandomize] at batches
  have one : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (NeZero.pos n)
  have enough : x ≤ (M n / m n : ℕ) * ((n : ℝ) ^ (-γ)) ^ 2 := by
    have big : 1 ≤ (n : ℝ) ^ (2 * γ) := one_le_rpow one (by linarith)
    have floor : (M n / m n : ℝ) < (M n / m n : ℕ) + 1 :=
      Nat.floor_div_eq_div (K := ℝ) (M n) (m n) ▸ Nat.lt_floor_add_one _
    rw [← div_div, le_div_iff₀ (by linarith)] at many
    rw [← rpow_natCast, ← rpow_mul (by linarith), Nat.cast_ofNat, neg_mul, rpow_neg (by linarith), mul_comm γ,
      ← div_eq_mul_inv, le_div_iff₀ (by linarith)]
    linarith
  exact indist_of_iid batches (by positivity) (lt_of_le_of_lt (b := ε + 4 * exp (-(x / 2))) (by gcongr) (by linarith))

end GoldreichFromLpn
