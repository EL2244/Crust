import LearningDnf.Background.Basic

/-! # Small facts about probability -/

noncomputable section
namespace LearningDnf.Chance
open Pke Finset

variable {α Ω I J : Type} [Finite Ω] [Nonempty Ω] [Finite I] [Finite J]

theorem ex_congr (μ : Law α) {φ ψ : α → ℝ} (h : ∀ a, φ a = ψ a) : μ.ex φ = μ.ex ψ := congrArg μ.ex (funext h)

theorem pr_congr (μ : Law α) {E E' : α → Prop} (h : ∀ a, E a ↔ E' a) : μ.pr E = μ.pr E' :=
  congrArg μ.pr (funext fun a => propext (h a))

theorem pr_never (μ : Law α) {E : α → Prop} (h : ∀ a, ¬E a) : μ.pr E = 0 := by simp [Law.pr, h]

theorem ex_cons {n : ℕ} (φ : (Fin (n + 1) → Ω) → ℝ) :
    (unif (Fin (n + 1) → Ω)).ex φ = (unif Ω).ex fun a => (unif (Fin n → Ω)).ex fun ρ => φ (Fin.cons a ρ) :=
  congrArg (fun μ : Law ℝ => μ.ex id) (law_finCons φ)

/-- Independent samples at some of the indices are independent samples. -/
theorem ex_restrict {e : I → J} (inj : Function.Injective e) (φ : (I → Ω) → ℝ) :
    ((unif (J → Ω)).ex fun X => φ fun i => X (e i)) = (unif (I → Ω)).ex φ :=
  congrArg (fun μ : Law (I → Ω) => μ.ex φ) (law_restrict inj)

/-- One of several independent samples may be drawn again. -/
theorem ex_update [DecidableEq I] (i : I) (φ : (I → Ω) → ℝ) :
    (unif (I → Ω)).ex φ = (unif (I → Ω)).ex fun X => (unif Ω).ex fun a => φ (Function.update X i a) :=
  congrArg (fun μ : Law ℝ => μ.ex id) ((isPart_update (K := fun _ : I => Ω) i).law_eq φ)

/-- An event of probability p that is expected k times is missed with probability at most 2^-k. -/
theorem missed_le {p : ℝ} {n k : ℕ} (le_one : p ≤ 1) (expected : k ≤ n * p) : (1 - p) ^ n ≤ 1 / 2 ^ k :=
  calc (1 - p) ^ n ≤ Real.exp (-p) ^ n := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg p) n
    _ ≤ Real.exp (-(k * 1)) := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by linarith)
    _ = 1 / Real.exp 1 ^ k := by rw [Real.exp_neg, Real.exp_nat_mul, one_div]
    _ ≤ 1 / 2 ^ k := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) k)

/-- Two random variables that agree outside a rare event are close. -/
theorem close_of_agree {X Y : Ω → α} {bad : Ω → Prop} {δ : ℝ} (rare : (unif Ω).pr bad ≤ δ) (agree : ∀ ω, ¬bad ω → X ω = Y ω) :
    Close δ (law X) (law Y) :=
  (Close.of_bad (unif Ω) (f := fun ω => .pure (X ω)) (g := fun ω => .pure (Y ω)) fun ω ok => congrArg _ (agree ω ok)).mono rare

/-- If a cipher hides every message and usually decrypts it correctly, then the decryption of a uniform message looks uniform
given the ciphertext. -/
theorem pseudorandomGiven_of_hidden {M : Type} [Bits α] [Bits M] [Finite M] [Nonempty M] {enc : M → Ω → α} {dec : M → Ω → M}
    {noise : Law α} {s : ℕ} {ε δ : ℝ} (hides : ∀ μ, law (enc μ) ≈[s, ε] noise)
    (correct : ∀ μ, Close δ (law fun ω => (enc μ ω, dec μ ω)) (law fun ω => (enc μ ω, μ))) :
    PseudorandomGiven s (δ + (ε + ε)) (fun p : M × Ω => enc p.1 p.2) fun p => dec p.1 p.2 := by
  have secret : (law fun p : M × Ω => (enc p.1 p.2, p.1)) ≈[s, ε] noise.prod (unif M) := by
    have swap : noise.prod (unif M) = (unif M).bind fun μ => noise.map fun z => (z, μ) :=
      ((unif M).bind_comm noise fun μ z => .pure (z, μ)).symm
    rw [law_prod, swap]
    exact Indist.bind (unif M) fun μ => (hides μ).map_proj (f := fun z => (z, μ)) (by fun_prop)
  rw [PseudorandomGiven, law_pair (fun p : M × Ω => enc p.1 p.2) fun u : M => u]
  exact (Indist.law_prod (X := fun p : M × Ω => (enc p.1 p.2, dec p.1 p.2)) (Y := fun p : M × Ω => (enc p.1 p.2, p.1))
    fun μ => (correct μ).indist).trans secret.prod_map_fst

theorem prod_bits_eq_one {ι : Type} [Fintype ι] (z : ι → F2) : ∏ i, z i = 1 ↔ ∀ i, z i = 1 :=
  Finset.prod_eq_one_iff.trans (by simp)

end LearningDnf.Chance
