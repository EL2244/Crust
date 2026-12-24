import Shared.Complexity.Circuit.MajoritySize
import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Fourier.Cube

/-!
# Means of random circuits, and how to estimate them

The analysis of the search for the key speaks only of real numbers. This file connects it with circuits.
-/

namespace CipherToDecoding.Search
open Complexity Finset

variable {X Y : Type} [Bits X] [Bits Y] {S T : ℕ}

/-- `f x` is the mean of the sign `±1` that a random circuit of size `S` outputs on `x`. -/
def IsMean (f : X → ℝ) (S : ℕ) : Prop :=
  ∃ ρ : Law (X → F2), (∀ D ∈ ρ.support, HasCirc D S) ∧ ∀ x, f x = ρ.ex fun D => bitSign (D x)

namespace IsMean
variable {f g : X → ℝ}

theorem mono (h : IsMean f S) (le : S ≤ T) : IsMean f T := h.imp fun _ h => ⟨fun D hD => (h.1 D hD).mono le, h.2⟩

theorem congr (h : IsMean f S) (e : ∀ x, g x = f x) : IsMean g S := funext e ▸ h

theorem abs_le_one (h : IsMean f S) (x : X) : |f x| ≤ 1 :=
  let ⟨ρ, _, e⟩ := h
  e x ▸ ρ.abs_ex_le_const fun _ => (abs_bitSign _).le

theorem of_circ {D : X → F2} (h : HasCirc D S) : IsMean (fun x => bitSign (D x)) S :=
  ⟨.pure D, by simpa [Law.support_pure] using h, fun _ => rfl⟩

theorem ex {A : Type} (μ : Law A) {f : X → A → ℝ} (h : ∀ a, IsMean (fun x => f x a) S) :
    IsMean (fun x => μ.ex (f x)) S := by
  choose ρ circ mean using h
  exact ⟨μ.bind ρ, fun D hD => let ⟨a, _, ha⟩ := Law.mem_support_bind.1 hD; circ a D ha, fun x => μ.ex_congr (mean · x)⟩

theorem comp {g : Y → X} (hf : IsMean f S) (hg : HasCirc g T) : IsMean (fun y => f (g y)) (S + T) := by
  obtain ⟨ρ, circ, mean⟩ := hf
  refine ⟨ρ.map fun D y => D (g y), fun D hD => ?_, fun y => mean (g y)⟩
  obtain ⟨D, h, rfl⟩ := Law.mem_support_map.1 hD
  exact (circ D h).comp hg

theorem mul (hf : IsMean f S) (hg : IsMean g T) : IsMean (fun x => f x * g x) (S + T + 1) := by
  obtain ⟨ρ, circ, mean⟩ := hf
  obtain ⟨ρ', circ', mean'⟩ := hg
  refine ⟨(ρ.prod ρ').map fun D x => D.1 x + D.2 x, fun D hD => ?_, fun x => ?_⟩
  · obtain ⟨D, h, rfl⟩ := Law.mem_support_map.1 hD
    exact (circ _ (Law.mem_support_prod.1 h).1).op (· + ·) (circ' _ (Law.mem_support_prod.1 h).2)
  · simp only [mean, mean', Law.ex_map, bitSign_add, ← Law.ex_prod_mul]

theorem const {c : ℝ} (h : |c| ≤ 1) : IsMean (fun _ : X => c) S := by
  have nonneg (b : F2) : 0 ≤ (1 + bitSign b * c) / 2 := by
    rcases bitSign_eq_or b with e | e <;> rw [e] <;> linarith [(abs_le.1 h).1, (abs_le.1 h).2]
  refine (ex (.ofMass _ nonneg (by rw [F2.sum_univ, bitSign_zero, bitSign_one]; ring)) (f := fun _ b => bitSign b)
    fun b => of_circ (IsProj.const b).hasCirc).congr fun _ => ?_
  rw [Law.ex_ofMass, F2.sum_univ, bitSign_zero, bitSign_one]
  ring

theorem average (hf : IsMean f S) (hg : IsMean g S) : IsMean (fun x => (f x + g x) / 2) S :=
  (ex (unif Bool) (f := fun x b => cond b (g x) (f x)) fun | true => hg | false => hf).congr
    fun x => (ex_unif_bool fun b => cond b (g x) (f x)).symm

theorem indicator {p : X → Prop} [DecidablePred p] (h : HasCirc (fun x => if p x then (1 : F2) else 0) S) :
    IsMean (fun x => if p x then 1 else 0) (S + 1) :=
  (((of_circ h).mul (const (S := 0) (c := -1) (by simp))).average (const (c := 1) (by simp))).congr fun x => by
    split_ifs <;> simp [bitSign_zero, bitSign_one]

end IsMean

theorem majority_eq_one_iff {K : ℕ} (x : Fin K → F2) : majority x = 1 ↔ ∑ i, bitSign (x i) < 0 := by
  have : ∑ i, bitSign (x i) = K - 2 * (#{i | x i = 1} : ℕ) := by
    rw [card_filter, Nat.cast_sum, mul_sum, show (K : ℝ) = ∑ _ : Fin K, 1 by simp, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [bitSign_zmod]; split_ifs <;> norm_num
  rw [this, sub_neg, majority, Fintype.card_fin]
  split_ifs with h
  · exact iff_of_true rfl (by exact_mod_cast h)
  · exact iff_of_false (by decide) (by exact_mod_cast h)

/-- The verdict on whether `m` is above `θ` is wrong by a margin of `γ`. -/
def Misjudges (θ γ m : ℝ) (verdict : F2) : Prop := θ + γ ≤ m ∧ verdict ≠ 1 ∨ m ≤ θ - γ ∧ verdict = 1

/-- A circuit with `2 N` independent samples `y` compares the mean of `f (x, y)` with a threshold. Its coins are fixed
to suit a given law of the situation `ω`, which determines `x` and the distribution of `y`. -/
theorem IsMean.exists_test {f : X × Y → ℝ} (h : IsMean f S) {θ γ : ℝ} (hθ : |θ| ≤ 1) (hγ : 0 < γ) {N : ℕ} (hN : 0 < N)
    {Ω Z : Type} (π : Law Ω) (μ : Law Z) (x : Ω → X) (y : Ω → Z → Y) :
    ∃ test : X × (Fin (2 * N) → Y) → F2, HasCirc test (2 * N * (2 * N + 2) ^ 2 + 2 * N * (S + 1)) ∧
      (π.ex fun ω => (μ.iid (Fin (2 * N))).pr fun z =>
        Misjudges θ γ (μ.ex fun z => f (x ω, y ω z)) (test (x ω, fun i => y ω (z i)))) ≤ 4 / (N * γ ^ 2) := by
  obtain ⟨K, lower, upper, vote⟩ := exists_hasCirc_majority hN
  have hK : (0 : ℝ) < K := by exact_mod_cast hN.trans_le lower
  -- take the majority of `K` random circuits, each with the mean `(θ - f) / 2`
  obtain ⟨ρ, circ, mean⟩ := (h.mul (const (S := 0) (c := -1) (by simp))).average (const hθ)
  let test (D : Fin K → X × Y → F2) (p : X × (Fin (2 * N) → Y)) : F2 :=
    majority fun i => D i (p.1, p.2 (i.castLE upper))
  obtain ⟨D, hD, best⟩ := (ρ.iid (Fin K)).exists_mem_le_ex fun D => π.ex fun ω => (μ.iid (Fin (2 * N))).pr fun z =>
    Misjudges θ γ (μ.ex fun z => f (x ω, y ω z)) (test D (x ω, fun i => y ω (z i)))
  refine ⟨test D, (vote.comp (.pi_const fun i => (circ _ (Law.mem_support_pi.1 hD i)).comp_proj
    (f := fun p : X × (Fin (2 * N) → Y) => (p.1, p.2 (i.castLE upper))) (by fun_prop))).mono
    (by rw [Fintype.card_fin, add_zero]; gcongr), best.trans ?_⟩
  -- in each situation, apply Chebyshev's inequality to the sum of their signs
  refine (Law.ex_comm _ _ _).trans_le (π.ex_le_const fun ω => ?_)
  generalize hm : (μ.ex fun z => f (x ω, y ω z)) = m
  let sign (p : (X × Y → F2) × Z) : ℝ := bitSign (p.1 (x ω, y ω p.2))
  have one : (ρ.prod μ).ex sign = (θ - m) / 2 := by
    simp only [Law.ex_prod', sign, ← mean, Law.ex_div_const, Law.ex_add, Law.ex_mul_const, Law.ex_const, hm]
    ring
  have spread : (((ρ.prod μ).iid (Fin K)).variance fun p => ∑ i, sign (p i)) ≤ K := by
    rw [Law.variance_pi_sum _ _ fun _ => sign]
    exact (sum_le_sum fun _ _ => Law.variance_le_ex_sq _ _).trans (by simp [sign, bitSign_sq])
  calc _ = ((ρ.prod μ).iid (Fin K)).pr fun p =>
          Misjudges θ γ m (majority fun i => (p i).1 (x ω, y ω (p i).2)) := by
        rw [Law.iid.eq_def (ρ.prod μ), Law.pi_prod, Law.pr_map, Law.pr_prod,
          ← Law.pi_map_comp (fun _ : Fin (2 * N) => μ) (Fin.castLE_injective upper)]
        rfl
    _ ≤ K / (K * γ / 2) ^ 2 := by
        refine le_trans (Law.pr_mono _ fun p wrong => ?_) <| (Law.chebyshev _ (fun p : Fin K → _ => ∑ i, sign (p i))
          (t := K * γ / 2) (by positivity)).trans (div_le_div_of_nonneg_right spread (by positivity))
        rw [Law.ex_pi_sum _ _ fun _ => sign, one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, le_abs]
        simp only [Misjudges, Ne, majority_eq_one_iff, not_lt] at wrong
        refine wrong.imp (fun h => ?_) fun h => ?_ <;> simp only [sign] <;> nlinarith [h.1, h.2]
    _ = 4 / (K * γ ^ 2) := by field_simp; ring
    _ ≤ _ := by gcongr

end CipherToDecoding.Search
