import LossyFunctions.Meter.Layers
import LossyFunctions.Meter.Buses
import LossyFunctions.Hybrids.Pseudorandom

/-!
# Drowning out a small component

Suppose that a sampler runs a second circuit with a small probability `β`. Let it also run that circuit whenever its
coins hit a secret place, with a random probability. The test does not notice, and the new probability drowns out `β`.
-/

noncomputable section
namespace LossyFunctions.Meter
open Complexity Cryptography Filter Function Regime

/-- A uniform number below `M` hides a shift by `d`. -/
theorem abs_ex_below_shift_le {M : ℕ} (pos : 0 < M) (d : ℕ) {φ : ℕ → ℝ} {B : ℝ} (bound : ∀ x, |φ x| ≤ B) :
    |((below M).ex fun x => φ (d + x)) - (below M).ex φ| ≤ 2 * B * (d / M) := by
  have few (ψ : ℕ → ℕ) : |∑ x ∈ Finset.range d, φ (ψ x)| ≤ d * B :=
    (Finset.abs_sum_le_sum_abs _ _).trans (by simpa using Finset.sum_le_sum (s := .range d) fun x _ => bound (ψ x))
  have split := Finset.sum_range_add φ d M
  rw [add_comm d M, Finset.sum_range_add] at split
  have first := abs_le.1 (few fun x => x)
  have last := abs_le.1 (few fun x => M + x)
  rw [ex_below pos, ex_below pos, ← sub_div, abs_div, Nat.abs_cast, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (Nat.cast_nonneg _)

/-- If the secret place has probability `q ≥ 1 / W`, then `1 / W²` is a small multiple of `q / 2M`, up to rounding. -/
theorem exists_shift {W M q : ℝ} (hW : 0 < W) (hM : 0 < M) (large : 1 / W ≤ q) (one : q ≤ 1) :
    ∃ d : ℕ, d / M ≤ 2 / W ∧ |1 / W ^ 2 - d / (M * 2) * q| ≤ 1 / M := by
  have pos : 0 < q := lt_of_lt_of_le (by positivity) large
  have unit : 0 < q / (M * 2) := by positivity
  have below := (le_div_iff₀ unit).1 (Nat.floor_le (a := 1 / W ^ 2 / (q / (M * 2))) (by positivity))
  have above := (div_lt_iff₀ unit).1 (Nat.lt_floor_add_one (1 / W ^ 2 / (q / (M * 2))))
  generalize ⌊1 / W ^ 2 / (q / (M * 2))⌋₊ = d at below above
  refine ⟨d, ?_, ?_⟩
  · calc d / M = 2 * W * (d * (1 / W / (M * 2))) := by field_simp
      _ ≤ 2 * W * (d * (q / (M * 2))) := by gcongr
      _ ≤ 2 * W * (1 / W ^ 2) := by gcongr
      _ = 2 / W := by field_simp
  · have : q / (M * 2) ≤ 1 / M := div_le_div₀ zero_le_one one hM (by linarith)
    rw [show d / (M * 2) * q = d * (q / (M * 2)) by ring, abs_of_nonneg (by linarith)]
    linarith

variable [Regime] [Attackers] {u w ℓ n m : Scale} {γ : Index → ℝ} {Y : Index → Type} [∀ i, Bits (Y i)]
  [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] {G : ∀ i, (Y i → ℝ) → ℝ} {μ ν : ∀ i, Y i → ℝ}

/-- The test changes slowly with the probability of a component. -/
theorem IsSamplerTest.slowly (hG : IsSamplerTest u ℓ n m γ G) (hν : Sampled m ν) {x x' : Index → ℝ}
    (h : Sampled m fun i y => (μ i y + ν i y * x i) / 4) (h' : Sampled m fun i y => (μ i y + ν i y * x' i) / 4)
    (near : x ~[n] x') :
    (fun i => G i fun y => (μ i y + ν i y * x i) / 4) ~[n] fun i => G i fun y => (μ i y + ν i y * x' i) / 4 :=
  hG.close h h' fun y => (near.mul (c := fun i => ν i (y i) / 4) (.const 1) ((Samples.mem_unit hν).mono fun i h =>
    abs_le.2 ⟨by push_cast; linarith [h () (y i)], by push_cast; linarith [h () (y i)]⟩)).of_sub_eq
    (.of_forall fun _ => by ring)

/-- **Lemma 9.5.** The test does not notice a component of probability `2 ^ (-2w)`, if a small circuit samples it. -/
theorem IsSamplerTest.mixture [HasGenerator] [∀ i, Data (Y i)] (hG : IsSamplerTest u ℓ n m γ G) (uw : u ≪ w)
    (wn : w ≤ n) (nm : n ≪ m) (hμ : Sampled m μ) (hν : Sampled m ν) :
    (fun i => G i fun y => (μ i y + ν i y * (1 / (2 ^ w i) ^ 2)) / 4) ~[u] fun i => G i fun y => μ i y / 4 := by
  obtain ⟨g, hg, secret⟩ := exists_trigger uw
  let reading (i) (x : ℝ) := G i fun y => (μ i y + ν i y * x) / 4
  let chance (i) (a : Str (w i)) := (unif (Str (w i))).pr fun z => g i z = g i a
  -- The probability of the component, if it is present (`b = 1`) or not, and a place of probability `q` adds to it.
  let total (i) (b t : ℕ) (q : ℝ) : ℝ := b / (2 ^ w i) ^ 2 + t / (2 ^ m i * 2) * q
  have sampler {K : Index → Type} [∀ i, Bits (K i)] {b : ℕ} (hb : b ≤ 1) (t : Index → ℕ)
      (ht : ∀* i, t i ≤ 2 ^ (m i + 1)) (p : ∀ i, K i → Str (w i) → Prop) (hp : Small₂ m p) :
      Samples m fun i k y => (μ i y + ν i y * total i b (t i) ((unif _).pr (p i k))) / 4 :=
    have hK : Short m K := hp.dom.left
    ((hμ.keyed hK).quarter
      ((hν.keyed hK).scale (P := fun i => w i * 2) (fun _ => b) (by small)
        (.of_forall fun _ => hb.trans Nat.one_le_two_pow))
      (((hν.keyed hK).scale (P := fun i => m i + 1) t (by small) ht).guard p hp)).congr fun i k y => by
        simp only [total, pow_mul, pow_succ (2 : ℝ) (m i), mul_add, add_assoc, mul_assoc]
  -- Opening the secret place, with a random `t`, goes unnoticed.
  have flood {b : ℕ} (hb : b ≤ 1) : (fun i => reading i (b / (2 ^ w i) ^ 2)) ~[u]
      fun i => (unif (Str (w i))).ex fun a => (below (2 ^ m i)).ex fun t => reading i (total i b t (chance i a)) := by
    refine (Near.ex_support (fun i => below (2 ^ m i)) (φ := fun i _ => reading i (b / (2 ^ w i) ^ 2))
      (ψ := fun i t => (unif (Str (w i))).ex fun a => reading i (total i b t (chance i a)))
      fun t ht => ?_).congr (by simp) fun i => Law.ex_comm ..
    have le : ∀* i, t i ≤ 2 ^ (m i + 1) := .of_forall fun i => by
      have := lt_of_mem_below (Nat.two_pow_pos _) (ht i)
      omega
    exact (secret (fun i p => reading i (total i b (t i) ((unif _).pr p))) fun p hp =>
      (hG.estimable (sampler hb t le p (by small))).mono (by small)).congr (by simp [total]) fun _ => rfl
  refine (((flood le_rfl).trans (.ex _ fun a => ?_)).trans (flood (Nat.zero_le 1)).symm).congr (by simp [reading])
    (by simp [reading])
  -- The component amounts to a shift of `t` by `d`.
  choose d short rounding using fun i => exists_shift (W := 2 ^ w i) (M := 2 ^ m i) (q := chance i (a i))
    (by positivity) (by positivity)
    (by simpa [mass_unif] using (unif (Str (w i))).mass_le_pr (E := fun z => g i z = g i (a i)) rfl)
    (Law.pr_le_one _ _)
  have sampled {b : ℕ} (hb : b ≤ 1) (t : Index → ℕ) (ht : ∀* i, t i ≤ 2 ^ (m i + 1)) :=
    sampler hb t ht (fun i (_ : Unit) z => g i z = g i (a i)) (by small)
  obtain ⟨B, hB, bound⟩ := hG.bounded
  refine .trans (b := fun i => (below (2 ^ m i)).ex fun t => reading i (total i 0 (d i + t) (chance i (a i))))
    (.ex_support _ fun t ht => ?_)
    (.of_le_inv_two_pow (m := fun i => 4 * B i) uw (by small) (bound.mono fun i bound => ?_))
  · have le : ∀* i, d i + t i ≤ 2 ^ (m i + 1) := w.two_le.mono fun i two => by
      have : (2 : ℝ) / 2 ^ w i ≤ 1 := (div_le_one (by positivity)).2 (le_self_pow₀ one_le_two (by omega))
      have : d i ≤ 2 ^ m i := by exact_mod_cast (div_le_one (by positivity)).1 ((short i).trans this)
      have := lt_of_mem_below (Nat.two_pow_pos _) (ht i)
      omega
    refine (hG.slowly hν (sampled le_rfl t (le.mono fun _ _ => by omega)) (sampled (Nat.zero_le 1) _ le)
      (.of_le_inv_two_pow nm (.const 1) (.of_forall fun i => ?_))).mono (by small)
    refine le_trans (le_of_eq (congrArg _ ?_)) ((rounding i).trans (by simp))
    simp only [total, chance]
    push_cast
    ring
  · refine (abs_ex_below_shift_le (Nat.two_pow_pos _) (d i) (φ := fun t => reading i (total i 0 t (chance i (a i))))
      fun _ => bound _).trans ?_
    push_cast
    exact (mul_le_mul_of_nonneg_left (short i) (by positivity)).trans (le_of_eq (by ring))

end LossyFunctions.Meter
