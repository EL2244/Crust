import LpnToLwe.Basic.Noise
import Shared.LinearAlgebra.Estimates

/-!
# Errors that are rare and small

An error of low noise level is rarely non-zero and almost never large. We can then cut off its tail, and there are only
polynomially many such distributions, up to a small distance.
-/

noncomputable section
namespace LpnToLwe
open Real Finset

variable {Q j T N : ℕ} {η β τ δ : ℝ} {χ : Law (ZMod Q)} {Θ A : Type}

/-- The error lies in `{0, …, R}`, and is non-zero with probability at most `β`. -/
structure RareError (R : ℕ) (β : ℝ) (χ : Law (ZMod Q)) : Prop where
  small : ∀ v ∈ χ.support, v.val ≤ R
  rare : χ.pr (· ≠ 0) ≤ β

theorem RareError.nonneg (h : RareError T β χ) : 0 ≤ β := (χ.pr_nonneg _).trans h.rare

theorem SmallError.rare (h : SmallError j η χ) (hη : 0 ≤ η) : χ.pr (· ≠ 0) ≤ 2 * (2 ^ j * η) := by
  rcases le_total 1 (2 ^ j * η) with large | small
  · linarith [χ.pr_le_one (· ≠ 0)]
  have markov : χ.pr (· ≠ 0) ≤ χ.ex fun v => 2 ^ v.val - 1 :=
    χ.pr_le_ex (fun _ => sub_nonneg.2 (one_le_pow₀ one_le_two)) fun v hv => by
      linarith [le_self_pow₀ (one_le_two (α := ℝ)) ((ZMod.val_eq_zero v).not.2 hv)]
  rw [Law.ex_sub, Law.ex_const] at markov
  have := ((h 2 one_le_two).trans (exp_le_exp.2 (by linarith))).trans (exp_le_one_add_add_sq small)
  nlinarith [show 0 ≤ 2 ^ j * η by positivity]

theorem SmallError.tail (h : SmallError j η χ) (η0 : 0 < η) (η1 : η ≤ 1) (Y : ℕ) :
    χ.pr ((j + 1) * Y ≤ ·.val) ≤ 3 * η ^ Y := by
  obtain ⟨ζ, hζ, power⟩ : ∃ ζ : ℝ, 1 ≤ ζ ∧ ζ ^ (j + 1) = η⁻¹ :=
    ⟨_, one_le_rpow ((one_le_inv₀ η0).2 η1) (by positivity), rpow_inv_natCast_pow (by positivity) j.succ_ne_zero⟩
  have : η * ζ ^ j ≤ η * η⁻¹ := mul_le_mul_of_nonneg_left (power ▸ pow_le_pow_right₀ hζ j.le_succ) η0.le
  rw [mul_inv_cancel₀ η0.ne'] at this
  have mean : (χ.ex fun v => ζ ^ v.val) ≤ 3 :=
    (h ζ hζ).trans ((exp_le_exp.2 (by linarith)).trans exp_one_lt_three.le)
  calc _ ≤ χ.pr fun v => ζ ^ ((j + 1) * Y) ≤ ζ ^ v.val := χ.pr_mono fun _ => pow_le_pow_right₀ hζ
    _ ≤ (χ.ex fun v => ζ ^ v.val) / ζ ^ ((j + 1) * Y) := χ.pr_ge_le (fun _ => by positivity) (by positivity)
    _ ≤ _ := by rw [pow_mul, power, inv_pow, div_inv_eq_mul]; gcongr

/-- A union bound for a sum of two independent errors. -/
theorem pr_add_law_le (χ χ' : Law (ZMod Q)) {E F F' : ZMod Q → Prop} (h : ∀ a b, E (a + b) → F a ∨ F' b) :
    (χ + χ').pr E ≤ χ.pr F + χ'.pr F' := by
  have : (χ + χ').pr E ≤ ((χ.prod χ').map Prod.fst).pr F + ((χ.prod χ').map Prod.snd).pr F' :=
    (χ.prod χ').pr_le_add (E := fun p => E (p.1 + p.2)) fun p => h p.1 p.2
  rwa [Law.prod_map_fst, Law.prod_map_snd] at this

/-- Cutting off the tail. -/
theorem exists_rareError (rare : χ.pr (· ≠ 0) ≤ β) (tail : χ.pr (T ≤ ·.val) ≤ τ) :
    ∃ χ', RareError T β χ' ∧ Close τ χ χ' := by
  let cut (v : ZMod Q) := if T ≤ v.val then 0 else v
  refine ⟨χ.map cut, ⟨fun v hv => ?_, (χ.pr_mono fun v => ?_).trans rare⟩,
    (close_map_map χ (fun v => v) cut).mono ((χ.pr_mono fun v hv => ?_).trans tail)⟩
  · obtain ⟨a, -, rfl⟩ := Law.mem_support_map.1 hv
    simp only [cut]
    split_ifs
    exacts [by simp, by omega]
  · exact mt fun h => by simp [cut, h]
  · exact by_contra fun h => hv (ite_eq_right h).symm

theorem close_of_mass_le_on {μ ν : Law A} {s : Finset A} (tail : μ.pr (· ∉ s) ≤ τ) (hδ : 0 ≤ δ)
    (h : ∀ a ∈ s, μ.mass a ≤ ν.mass a + δ) : Close (τ + #s * δ) μ ν := close_of_pr_le fun E => by
  classical
  have split : μ.pr E ≤ μ.pr (· ∉ s) + μ.pr (· ∈ s.filter E) :=
    μ.pr_le_add fun a ha => (em' (a ∈ s)).imp_right fun h => mem_filter.2 ⟨h, ha⟩
  have inside := sum_le_sum fun a (ha : a ∈ s.filter E) => h a (mem_filter.1 ha).1
  rw [sum_add_distrib, ← μ.pr_mem, ← ν.pr_mem, sum_const, nsmul_eq_mul] at inside
  have part : ν.pr (· ∈ s.filter E) ≤ ν.pr E := ν.pr_mono fun _ ha => (mem_filter.1 ha).2
  have : #(s.filter E) * δ ≤ #s * δ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_filter_le _ _)) hδ
  linarith

/-- **Guessing an error distribution.** A random distribution that is on average rare and below `T` is, with noticeable
probability, close to a fixed one: it is enough to guess its first `T` probabilities to within `1 / N`. -/
theorem exists_likely_law (ρ : Law Θ) (χ : Θ → Law (ZMod Q)) (hN : 0 < N) (hβ : 0 < β) (hτ : 0 < τ)
    (rare : (ρ.bind χ).pr (· ≠ 0) ≤ β) (tail : (ρ.bind χ).pr (T ≤ ·.val) ≤ τ) [NeZero Q] :
    ∃ χ₀ : Law (ZMod Q), χ₀.pr (· ≠ 0) ≤ 4 * β ∧ χ₀.pr (T ≤ ·.val) ≤ 4 * τ ∧
      1 / (2 * (N + 1 : ℝ) ^ T) ≤ ρ.pr fun θ => Close (4 * τ + T * (1 / N)) (χ θ) χ₀ := by
  have markov {E b} (hb : 0 < b) (h : (ρ.bind χ).pr E ≤ b) : 3 / 4 ≤ ρ.pr fun θ => (χ θ).pr E ≤ 4 * b := by
    have := (ρ.pr_gt_le (fun θ => (χ θ).pr_nonneg E) (c := 4 * b) (by positivity)).trans
      ((div_le_iff₀ (by positivity)).2 (h.trans (show b ≤ 1 / 4 * (4 * b) by linarith)))
    simp only [← not_le, Law.pr_not] at this
    linarith
  let good (θ) := (χ θ).pr (· ≠ 0) ≤ 4 * β ∧ (χ θ).pr (T ≤ ·.val) ≤ 4 * τ
  have often : 1 / 2 ≤ ρ.pr good := le_trans (by linarith [markov hβ rare, markov hτ tail]) (ρ.le_pr_and _ _)
  let guess (θ) (v : Fin T) : Fin (N + 1) := ⟨⌊N * (χ θ).mass (v : ℕ)⌋₊,
    Nat.lt_succ_of_le (Nat.floor_le_of_le (mul_le_of_le_one_right N.cast_nonneg (Law.mass_le_one _ _)))⟩
  obtain ⟨g, -, likely⟩ : ∃ g ∈ univ, 1 / (2 * (N + 1 : ℝ) ^ T) ≤ ρ.pr fun θ => guess θ = g ∧ good θ := by
    refine exists_le_of_sum_le univ_nonempty (le_trans (le_of_eq ?_) (ρ.pr_eq_sum_fiber good guess ▸ often))
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  obtain ⟨θ₀, rfl, good₀⟩ := ρ.exists_of_pr_pos (lt_of_lt_of_le (by positivity) likely)
  refine ⟨χ θ₀, good₀.1, good₀.2, likely.trans (ρ.pr_mono fun θ ⟨same, hθ⟩ => ?_)⟩
  refine (close_of_mass_le_on (s := (range T).image Nat.cast) (δ := 1 / N) (((χ θ).pr_mono fun a ha => ?_).trans hθ.2)
    (by positivity) (forall_mem_image.2 fun v hv => ?_)).mono (by gcongr; exact card_image_le.trans (card_range T).le)
  · exact not_lt.1 fun h => ha (mem_image.2 ⟨a.val, mem_range.2 h, ZMod.natCast_zmod_val a⟩)
  · have floors : ⌊N * (χ θ).mass v⌋₊ = ⌊N * (χ θ₀).mass v⌋₊ := congrArg Fin.val (congrFun same ⟨v, mem_range.1 hv⟩)
    have above := floors ▸ Nat.lt_floor_add_one (N * (χ θ).mass v)
    have below := Nat.floor_le (mul_nonneg N.cast_nonneg ((χ θ₀).mass_nonneg v))
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith

end LpnToLwe
