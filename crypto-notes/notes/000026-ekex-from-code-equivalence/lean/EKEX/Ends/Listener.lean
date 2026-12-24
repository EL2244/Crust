import EKEX.Ends.Reflections
import EKEX.Masks.Layers
import EKEX.Masks.Preparations
import EKEX.Quantum.Rules
import EKEX.Cost

/-! # From an observer to a circuit that outputs the opening

One Fourier transform turns an observer into a listener: a quantum circuit that, given a commitment, outputs a multiple of its
short opening with about the square of the observer's advantage. So if every listener is deaf, no observer has an advantage. -/

noncomputable section
namespace EKEX.Ends
open Geometry Finset LinearCode Matrix Complexity
open Masks (bias_after overhead_nonneg)
variable {p : ℕ} [Modulus p] {I Hint : Type} [Coordinates I] [Bits Hint] {G : GateSet} {k : ℕ} {T a q y ε : ℝ}

/-- For each opening that `ν` can give, `Λ` outputs each of its multiples with probability at least `u`, in the mean over the
code. It does not owe this to a share of the codes below `q`. -/
def Hears (ν : Law (I → ZMod p)) (k : ℕ) (Λ : Commitment p I → Law (I → ZMod p)) (q u : ℝ) : Prop :=
  ∀ e ∈ ν.support, ∃ (g : Code p I → ℝ) (top : ℝ), (∀ C, 0 ≤ g C ∧ g C ≤ top) ∧ q * top ≤ (randomCode p I k).ex g ∧
    u ≤ (randomCode p I k).ex g ∧ ∀ C (c : ZMod p), c ≠ 0 → g C ≤ (Λ (commit C e)).mass (c • e)

/-- No quantum circuit of size `T` hears that well. -/
def Deaf (G : GateSet) (ν : Law (I → ZMod p)) (k : ℕ) (T q u : ℝ) : Prop :=
  ∀ Λ : LongHash → Commitment p I → Law (I → ZMod p), Quantum G Λ T → ¬Mostly fun H => Hears ν k (Λ H) q u

/-- An opening drawn from `ν` comes with a hint. A random `mask` turns any opening into a fresh one, and a `guess` passes for the
hint with probability `a`. -/
structure Hinted (ν : Law (I → ZMod p)) (hint : (I → ZMod p) → Law Hint) (mask : Law (Isom p I)) (guess : Law Hint) (a : ℝ) : Prop where
  nonzero : 0 ∉ ν.support
  fresh : ∀ e ∈ ν.support, (mask.map fun g => g • e) = ν
  nonneg : 0 ≤ a
  passes : ∀ e (f : Hint → ℝ), (∀ h, 0 ≤ f h) → a * (hint e).ex f ≤ guess.ex f
  masking : Samples (fun _ : Unit => mask) (2 ^ 80)
  guessing : Samples (fun _ : Unit => guess) (2 ^ 80)
  short : len Hint ≤ 2 ^ 40

variable {ν : Law (I → ZMod p)} {hint : (I → ZMod p) → Law Hint} {mask : Law (Isom p I)} {guess : Law Hint}
  {φ : Commitment p I × Hint → ℝ}

theorem turned_eq (g : Isom p I) (B : Commitment p I) :
    turned g B = commit (ofGenerator (of fun i => g • echelon B.code i)) (g • B.syndrome) :=
  congrArg (commit · _) (Circuit.map_code B.code g.map)

theorem inv_smul_eq_rows (g : Isom p I) (y : I → ZMod p) : g⁻¹ • y = g.rows *ᵥ y :=
  funext fun i => by simpa [Isom.rows, mulVec] using dot_inv g (Pi.single i 1) y

theorem reflection_scale {c : ZMod p} (n : c ≠ 0) (v : I → ZMod p) : Isom.reflection (c • v) = .reflection v := Isom.ext fun x => by
  simp only [Isom.reflection_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_smul]
  congr 2; by_cases k : v ⬝ᵥ v = 0
  · simp [k]
  · field_simp

/-- Fourier sampling on the reflections of a commitment. -/
theorem exists_transform (bias : (observers G).Bias φ T) (large : 2 ^ 135 ≤ T) (size : Fintype.card I ≤ 2 ^ 14) (short : len Hint ≤ 2 ^ 40) :
    ∃ K : LongHash → Commitment p I × Hint → Law (I → ZMod p), Quantum G K (2.001 * (T + overhead)) ∧
      Mostly fun H => ∀ B h e (c : ZMod p), c ≠ 0 →
        |amplitude (fun B => φ (B, h)) B e| - (T + overhead) / 2 ^ 430 ≤ √((K H (B, h)).mass (c • e)) := by
  have reflected := bias_after (K := fun x : (Commitment p I × Hint) × (I → ZMod p) => .pure (turned (.reflection x.2) x.1.1, x.1.2)) bias
    (by cheap [turned_eq, Isom.reflection_smul])
  obtain ⟨K, cost, works⟩ := exists_fourier reflected (by linarith only [large, overhead_nonneg]) size
    fun x v c n => by simp only [reflection_scale n]
  refine ⟨K, cost, works.mono fun H all B h e c n => ?_⟩
  simpa only [amplitude, contrast, Law.ex_pure, dotProduct_smul, smul_eq_mul, mul_eq_zero, n, false_or] using all (B, h) (c • e)

/-- The listener masks the commitment, guesses the hint, and takes the mask off the result. -/
def listener (mask : Law (Isom p I)) (guess : Law Hint) (K : Commitment p I × Hint → Law (I → ZMod p)) (B : Commitment p I) :
    Law (I → ZMod p) := (mask.prod guess).bind fun x => (K (turned x.1 B, x.2)).map fun y => x.1⁻¹ • y

theorem Hinted.quantum_listener (H : Hinted ν hint mask guess a) (size : Fintype.card I ≤ 2 ^ 14)
    {K : LongHash → Commitment p I × Hint → Law (I → ZMod p)} (cost : Quantum G K T) :
    Quantum G (fun O => listener mask guess (K O)) (T + 2 ^ 115) := by
  have short := H.short
  have draw : Samples (fun _ : Commitment p I => mask.prod guess) (2 ^ 100) :=
    ((H.masking.prod H.guessing).after (t := 1) (fun _ : Commitment p I => ()) (by circuit)).mono (by norm_num)
  exact ((draw.quantum (by circuit)).bind (cost.call (s := 2 ^ 100)
    (before := fun x : Commitment p I × Isom p I × Hint => (turned x.2.1 x.1, x.2.2)) (after := fun x => x.1.2.1⁻¹ • x.2)
    (by circuit [turned]) (by circuit [inv_smul_eq_rows]) (by circuit))).mono (by push_cast; linarith)

/-- An opening, its hint and a code. -/
def world (ν : Law (I → ZMod p)) (hint : (I → ZMod p) → Law Hint) (k : ℕ) : Law ((I → ZMod p) × Hint × Code p I) :=
  ν.bind fun e => (hint e).bind fun h => (randomCode p I k).map fun C => (e, h, C)

/-- The amplitude with which the opening is heard. -/
def loudness (φ : Commitment p I × Hint → ℝ) (x : (I → ZMod p) × Hint × Code p I) : ℝ :=
  amplitude (fun B => φ (B, x.2.1)) (commit x.2.2 x.1) x.1

/-- A listener hears with about the mean square of the amplitude, times the chance of guessing the hint. -/
theorem Hinted.hears (H : Hinted ν hint mask guess a) {K : Commitment p I × Hint → Law (I → ZMod p)} {X : ℝ} (X0 : 0 ≤ X) (ε0 : 0 ≤ ε)
    (works : ∀ B h e (c : ZMod p), c ≠ 0 → |amplitude (fun B => φ (B, h)) B e| - ε ≤ √((K (B, h)).mass (c • e))) (fine : 1000 * ε ≤ y)
    (common : q * X ^ 2 ≤ (world ν hint k).ex fun x => min |loudness φ x| X ^ 2)
    (loud : y ^ 2 ≤ (world ν hint k).ex fun x => min |loudness φ x| X ^ 2) :
    Hears ν k (listener mask guess K) (0.998 * q) (0.998 * a * y ^ 2) := fun e m => by
  let χ (x : (I → ZMod p) × Hint × Code p I) : ℝ := max (min |loudness φ x| X - ε) 0 ^ 2
  have most : 0.998 * ((world ν hint k).ex fun x => min |loudness φ x| X ^ 2) ≤ (world ν hint k).ex χ := by
    refine le_trans ?_ (Law.ex_mono _ (φ := fun x => 0.999 * min |loudness φ x| X ^ 2 - 1000 * ε ^ 2) fun x => ?_)
    · rw [Law.ex_sub, Law.ex_const_mul, Law.ex_const]; linarith [pow_le_pow_left₀ (by positivity) fine 2]
    have := pow_le_pow_left₀ (le_min (abs_nonneg _) X0) (sub_le_iff_le_add.1 (le_max_left (min |loudness φ x| X - ε) 0)) 2
    simp only [χ]; generalize max (min |loudness φ x| X - ε) 0 = r at *
    linarith [sq_nonneg (r - 999 * ε), sq_nonneg ε]
  have mean : ((randomCode p I k).ex fun C => a * mask.ex fun g => (hint (g • e)).ex fun h => χ (g • e, h, g • C)) =
      a * (world ν hint k).ex χ := by
    rw [Law.ex_const_mul, Law.ex_comm, world, ← H.fresh e m]
    exact congrArg _ (mask.ex_congr fun g => (Law.ex_comm ..).trans (Law.ex_congr _ fun h => ex_randomCode_smul g fun C => χ (g • e, h, C)))
  have scaled := mul_le_mul_of_nonneg_left most H.nonneg
  refine ⟨_, a * X ^ 2, fun C => ⟨?_, ?_⟩, le_of_le_of_eq ?_ mean.symm, le_of_le_of_eq ?_ mean.symm, fun C c n => ?_⟩
  · exact mul_nonneg H.nonneg (Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => sq_nonneg _)
  · exact mul_le_mul_of_nonneg_left (Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ =>
      pow_le_pow_left₀ (le_max_right ..) (max_le ((sub_le_self _ ε0).trans (min_le_right ..)) X0) 2) H.nonneg
  · linarith [mul_le_mul_of_nonneg_left common H.nonneg]
  · linarith [mul_le_mul_of_nonneg_left loud H.nonneg]
  rw [listener, Law.mass_bind, Law.ex_prod, ← Law.ex_const_mul]
  refine mask.ex_mono fun g => (H.passes _ _ fun _ => sq_nonneg _).trans (guess.ex_mono fun h => ?_)
  rw [Law.mass_map, Law.pr_congr _ fun _ => inv_smul_eq_iff, smul_scalar, turned_commit]
  exact (pow_le_pow_left₀ (le_max_right ..) (max_le ((sub_le_sub_right (min_le_left ..) ε).trans (works _ h _ c n))
    (Real.sqrt_nonneg _)) 2).trans_eq (Real.sq_sqrt (Law.mass_nonneg ..))

/-- The amplitude cannot reach `y` on a share `q` of the codes: the listener would be too good. The second condition says that `y`
is large against the dependence on the random oracle. -/
def Quiet (G : GateSet) (ν : Law (I → ZMod p)) (k : ℕ) (a T q y : ℝ) : Prop :=
  Deaf G ν k (2.002 * (T + overhead)) (0.998 * q) (0.998 * a * y ^ 2) ∧ 1000 * ((T + overhead) / 2 ^ 430) ≤ y

/-- **If every listener is deaf, a short opening passes for a uniform one,** even beside its hint. -/
theorem Hinted.indist (H : Hinted ν hint mask guess a) (large : 2 ^ 135 ≤ T) (size : Fintype.card I ≤ 2 ^ 14)
    (long : 2 * k + 132 ≤ Fintype.card I) (layers : Layers (Quiet G ν k a T) 1 q ε) :
    (observers G).Indist T (2.06 * q) (1.03 * p * (ε + 1 / 2 ^ 120))
      ((randomCode p I k).bind fun C => ν.bind fun e => (hint e).map fun h => (commit C e, h))
      ((randomCode p I k).bind fun C => ν.bind fun e => (law (commit C)).prod (hint e)) := fun φ ρ bias range => by
  obtain ⟨K, cost, works⟩ := exists_transform bias large size H.short
  have ε0 : 0 ≤ (T + overhead) / 2 ^ 430 := div_nonneg (by linarith only [large, overhead_nonneg]) (pow_nonneg zero_le_two _)
  have small := layers.mostlySmall (μ := world ν hint k) (Δ := loudness φ) fun q y quiet X X0 common => not_lt.1 fun loud =>
    quiet.1 _ ((H.quantum_listener size cost).mono (by linarith only [large, overhead_nonneg]))
      (works.mono fun _ works => H.hears X0 ε0 works quiet.2 common loud.le)
  clear works ε0
  have big := p_large (p := p)
  have ρ0 : 0 ≤ 2 * ρ / p := by
    obtain ⟨h⟩ := guess.nonempty
    exact div_nonneg ((sub_self _).ge.trans (range (commit ⊥ 0, h) _)) p_pos.le
  have mean := small.ex_le (part := fun x => min |loudness φ x| (2 * ρ / p)) (fun _ => le_min (abs_nonneg _) ρ0) (fun _ => min_le_left ..)
    (Law.pr_le_one ..) fun _ => min_le_right ..
  let gap (e : I → ZMod p) (h : Hint) : ℝ := meanBias k (fun B => φ (B, h)) e - (unif _).ex (meanBias k fun B => φ (B, h))
  have each (e) (m : e ∈ ν.support) (h) :
      |gap e h| ≤ 1.03 * p * (((randomCode p I k).ex fun C => min |loudness φ (e, h, C)| (2 * ρ / p)) + 1 / 2 ^ 120) := by
    have n : e ≠ 0 := fun z => H.nonzero (z ▸ m)
    have near := (abs_sub_abs_le_abs_sub _ _).trans ((abs_sub_comm ..).trans_le
      (abs_ex_amplitude_sub_le (φ := fun B => φ (B, h)) long (fun _ => (observers G).abs_le bias _) n))
    have cut := ((randomCode p I k).abs_ex_le _).trans (Law.ex_mono _ fun C =>
      le_min le_rfl (abs_amplitude_le (φ := fun B => φ (B, h)) (fun _ _ => range _ _) n (commit C e)))
    rw [abs_mul, abs_of_nonneg (div_nonneg (by linarith) (by positivity))] at near
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((sub_le_iff_le_add'.1 near).trans (add_le_add cut le_rfl)) (by positivity))
    rw [← mul_assoc]; refine le_mul_of_one_le_left (abs_nonneg _) ?_
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; nlinarith only [big]
  calc _ = |ν.ex fun e => (hint e).ex (gap e)| := by
        simp only [gap, Law.ex_sub, Law.ex_bind, Law.ex_map, Law.ex_prod', ex_law]
        unfold meanBias; simp only [(randomCode p I k).ex_comm]
    _ ≤ ν.ex fun e => (hint e).ex fun h =>
          1.03 * p * (((randomCode p I k).ex fun C => min |loudness φ (e, h, C)| (2 * ρ / p)) + 1 / 2 ^ 120) :=
        (Law.abs_ex_le ..).trans (ν.ex_mono_support fun e m => (Law.abs_ex_le ..).trans (Law.ex_mono _ (each e m)))
    _ ≤ 1.03 * p * (q * (2 * ρ / p) + ε + 1 / 2 ^ 120) := by
        simp only [Law.ex_const_mul, Law.ex_add, Law.ex_const]
        exact mul_le_mul_of_nonneg_left (add_le_add mean le_rfl) (by positivity)
    _ = _ := by have := p_pos (p := p); field_simp; ring

end EKEX.Ends
