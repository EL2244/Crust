import Shared.Cryptography.Noise.Basic
import Shared.Cryptography.OneWay.GoldreichLevin

/-!
# From search to decision, with the same number of equations

The argument is that of Impagliazzo and Naor, Fischer and Stern, and Applebaum, Ishai and Kushilevitz. To test a guess `c`
for `⟨r, s⟩`, add `u rᵀ` to the matrix and `c u` to the vector, for a uniform `u`. A right guess gives a fresh instance, and
a wrong one gives a uniform pair. So a distinguisher predicts `⟨r, s⟩`, and Goldreich–Levin finds `s`.

The secret and the error may have any joint law, and the attacker may be given a hint about them.
-/

noncomputable section
namespace Cryptography
open Complexity Matrix Noise
open Fintype (card)

variable {ι κ Ω Z : Type} [Fintype ι] [Fintype κ] [Bits Z] {S T M N a : ℕ} {ε : ℝ} {ρ : Law Ω} {z : Ω → Z}

/-- Over any finite field: if a random inner product of the secret is hidden, then the instance looks uniform. -/
theorem Noise.indist_of_innerProduct {F : Type} [Field F] [Fintype F] [Bits F] {s : Ω → κ → F} {e : Ω → ι → F}
    (h : PseudorandomGiven (ρ.bind fun ω => (unif (Matrix ι κ F)).bind fun A => law fun r : κ → F =>
      (((z ω, A, A *ᵥ s ω + e ω), r), r ⬝ᵥ s ω)) T ε)
    (ring : RingCirc F a) (size : S + 2 * a * card ι * (card κ + 1) ≤ T) :
    (ρ.bind fun ω => law fun A : Matrix ι κ F => (z ω, A, A *ᵥ s ω + e ω)) ≈[S, 2 * ε] (ρ.map z).prod (unif _) := by
  classical
  let Question := ((Z × Matrix ι κ F × (ι → F)) × (κ → F)) × F
  let test (u : ι → F) (p : Question) := (p.1.1.1, p.1.1.2.1 + of fun i j => u i * p.1.2 j, p.1.1.2.2 + p.2 • u)
  have circ (u) : HasCirc (test u) (2 * a * card ι * (card κ + 1)) := by
    have p := IsProj.id (α := Question)
    have entry {f g k : Question → F} (hf : IsProj f) (hg : IsProj g) (hk : IsProj k) :=
      ring.add.comp₂ (hf.hasCirc (s := 0)) (ring.mul.comp_proj (hg.prodMk hk))
    exact ((p.fst.fst.fst.hasCirc (s := 0)).prodMk ((hasCirc_matrix fun i j =>
      entry (isProj_entry p.fst.fst.snd.fst i j) (.const (u i)) ((IsProj.apply j).comp p.fst.snd)).prodMk
      (HasCirc.pi_const fun i => entry ((IsProj.apply i).comp p.fst.fst.snd.snd) p.snd (.const (u i))))).mono
      (le_of_eq (by ring))
  intro D hD
  have key := Indist.prob h (unif _) fun u => (hD.comp (circ u)).mono size
  let φ (x : Z × Matrix ι κ F × (ι → F)) : ℝ := if D x = 1 then 1 else 0
  -- The acceptance probability when the guess is off by `d`.
  let accept (ω : Ω) (d : F) := (unif (Matrix ι κ F)).ex fun A => (unif (ι → F)).ex fun u => φ (z ω, A, A *ᵥ s ω + e ω + d • u)
  have shift (ω r c) : ((unif (Matrix ι κ F)).ex fun A => (unif (ι → F)).ex fun u =>
      φ (test u (((z ω, A, A *ᵥ s ω + e ω), r), c))) = accept ω (c - r ⬝ᵥ s ω) := by
    simp only [accept, Law.ex_comm (unif (Matrix ι κ F))]
    refine Law.ex_congr _ fun u => Eq.trans (Law.ex_congr _ fun A => ?_) (ex_unif_comp (law_add_right (of fun i j => u i * r j)) _)
    simp only [test, add_mulVec, outer_mulVec, sub_smul]
    congr 3
    abel
  let real := ρ.ex fun ω => (unif (Matrix ι κ F)).ex fun A => φ (z ω, A, A *ᵥ s ω + e ω)
  let ideal := ρ.ex fun ω => (unif _).ex fun x => φ (z ω, x)
  have cases (ω d) : accept ω d = if d = 0 then (unif (Matrix ι κ F)).ex fun A => φ (z ω, A, A *ᵥ s ω + e ω)
      else (unif _).ex fun x => φ (z ω, x) := by
    split_ifs with hd
    · simp [accept, hd]
    rw [ex_unif_pair]
    exact Law.ex_congr _ fun A => ex_unif_comp ((law_comp (law_additive (smul_add d) fun u : ι → F =>
      ⟨d⁻¹ • u, smul_inv_smul₀ hd u⟩) _).trans (law_add_left (A *ᵥ s ω + e ω))) fun b => φ (z ω, A, b)
  have mixture : |real - (1 / card F * real + (1 - 1 / card F) * ideal)| ≤ ε := by
    simp only [Law.pr_eq] at key
    refine (congrArg₂ (|· - ·|) ?_ ?_).symm.trans_le key
    · change ((unif _).ex fun u => ρ.ex fun ω => (unif _).ex fun A => (unif _).ex fun r =>
        φ (test u (((z ω, A, A *ᵥ s ω + e ω), r), r ⬝ᵥ s ω))) = _
      simp only [Law.ex_comm (unif (ι → F)), Law.ex_comm (unif (Matrix ι κ F)) (unif (κ → F)), shift, sub_self, cases,
        ite_true, Law.ex_const, real]
    · change ((unif _).ex fun u => ρ.ex fun ω => (unif _).ex fun A => (unif _).ex fun r => (unif F).ex fun c =>
        φ (test u (((z ω, A, A *ᵥ s ω + e ω), r), c))) = _
      simp only [Law.ex_comm (unif (ι → F)), Law.ex_comm (unif (Matrix ι κ F)) (unif (κ → F)),
        Law.ex_comm (unif (Matrix ι κ F)) (unif F), shift, sub_eq_add_neg (G := F),
        fun ω (c : F) => ex_unif_comp (law_add_right c) (accept ω), Law.ex_const]
      rw [Law.ex_congr ρ fun ω => Law.ex_congr _ (cases ω)]
      simp only [Law.ex_ite, pr_unif_eq, Law.ex_add, Law.ex_const_mul, real, ideal]
  have half : (1 / card F : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast Fintype.one_lt_card)
  rw [show real - (1 / card F * real + (1 - 1 / card F) * ideal) = (1 - 1 / card F) * (real - ideal) by ring, abs_mul,
    abs_of_nonneg (by linarith)] at mixture
  simp only [Law.pr_eq]
  change |real - ideal| ≤ _
  nlinarith [abs_nonneg (real - ideal)]

variable {s : Ω → κ → F2} {e : Ω → ι → F2}

/-- **Search to decision** for noisy parities, with a hint `z`. The accuracy of the reduction is `1 / M`. -/
theorem Noise.search_to_decision (h : Unpredictable (ρ.bind fun ω => law fun A : Matrix ι κ F2 =>
    ((z ω, A, A *ᵥ s ω + e ω), s ω)) (glSize (card κ) (S + 2 * card ι * (card κ + 1)) M) ε) (hM : 0 < M) :
    (ρ.bind fun ω => law fun A : Matrix ι κ F2 => (z ω, A, A *ᵥ s ω + e ω)) ≈[S, 2 * glError (card κ) M ε]
      (ρ.map z).prod (unif _) := by
  classical exact indist_of_innerProduct (h.innerProduct hM) ringCirc_F2 le_rfl

/-- The same with one number `N` for the dimensions, the size and the advantage. -/
theorem Noise.search_to_decision_pow (h : Unpredictable (ρ.bind fun ω => law fun A : Matrix ι κ F2 =>
    ((z ω, A, A *ᵥ s ω + e ω), s ω)) (N ^ 23) (1 / (N : ℝ) ^ 23)) (hN : 2 ≤ N) (hι : card ι ≤ N) (hκ : card κ ≤ N) :
    (ρ.bind fun ω => law fun A : Matrix ι κ F2 => (z ω, A, A *ᵥ s ω + e ω)) ≈[N, 1 / N] (ρ.map z).prod (unif _) := by
  have power (i : ℕ) (hi : i ≤ 10) : 2 ^ 13 * N ^ i ≤ N ^ 23 :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left hN 13) (Nat.pow_le_pow_right (by omega) hi)).trans (pow_add N 13 10).ge
  refine (search_to_decision (M := 4 * N) (h.mono ?_ le_rfl) (by omega)).mono (le_refl N) ?_
  · calc glSize _ _ _ ≤ glSize N (N + 2 * N * (N + 1)) (4 * N) := by unfold glSize; gcongr
      _ ≤ _ := by
        unfold glSize
        linarith [power 1 (by omega), power 2 (by omega), power 3 (by omega), power 4 (by omega), power 5 (by omega),
          power 6 (by omega), power 7 (by omega), power 10 le_rfl, Nat.zero_le (N ^ 23)]
  · have pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    have small : 2 * (card κ * (4 * N) ^ 2 + 1) * (4 * N) ≤ N ^ 23 := by
      linarith [power 1 (by omega), power 4 (by omega), Nat.mul_le_mul_right (N ^ 3) hκ, Nat.zero_le (N ^ 23)]
    have rare : 2 * (card κ * (4 * N : ℝ) ^ 2 + 1) * (1 / (N : ℝ) ^ 23) ≤ 1 / (4 * N) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast small
    have quarter : (1 / N : ℝ) = 4 * (1 / (4 * N)) := by field_simp
    rw [glError, Nat.cast_mul, Nat.cast_ofNat]
    linarith

/-- Search to decision for a uniform binary matrix, with any laws of the secret and the error. This covers LPN, errors of
fixed weight, and syndromes. -/
theorem NoisyEquations.SearchHard.decision {σ : Law (κ → F2)} {χ : Law (ι → F2)}
    (h : SearchHard ⟨unif _, σ, χ⟩ (N ^ 23) (1 / (N : ℝ) ^ 23)) (hN : 2 ≤ N) (hι : card ι ≤ N) (hκ : card κ ≤ N) :
    DecisionHard ⟨unif _, σ, χ⟩ N (1 / N) := by
  have key := search_to_decision_pow (ρ := σ.prod χ) (z := fun _ => ()) (s := Prod.fst) (e := Prod.snd) (fun D hD =>
    (Law.ex_comm (σ.prod χ) (unif _) _).trans_le (h (fun x => D ((), x)) (hD.comp_proj (by fun_prop)))) hN hι hκ
  exact decisionHard_iff_noisySample.2
    ((congrArg₂ (Indist N _) rfl (Law.prod_map_snd _ _)).mp (key.map_proj IsProj.id.snd))

end Cryptography
