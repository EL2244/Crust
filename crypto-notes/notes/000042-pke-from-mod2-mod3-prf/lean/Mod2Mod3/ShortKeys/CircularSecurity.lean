import CircuitMinimization.Sums
import Mod2Mod3.ShortKeys.Basic
import Mod2Mod3.ShortKeys.CountingKeys
import Mod2Mod3.ShortKeys.LowDepth
import Mod2Mod3.ShortKeys.Values

/-! # For short keys, circular security is automatic (Lemma 12.9)

Given a pseudorandom generator, a solver for the hint problem with 2^y hidden bits computes sums over almost y² bits. This is
Fact 12.5, `CircuitMinimization.hints_compute_sums`. The function F supplies the generator, and with such sums we could find
its key. So the hint problem is hard as soon as y is well above the square root of the length of the key. -/

noncomputable section
namespace Mod2Mod3
open Pke Filter Function

/-- The same pseudorandomness, as the papers that we quote write it. -/
theorem PseudorandomSums.pseudorandomGiven {K : Type} {p ν Λ : ℕ} {F : K → V p → F2} (values : PseudorandomSums F ν Λ) :
    CircuitMinimization.PseudorandomGiven Λ values.input fun ω ρ => ∑ h, F (values.key ω h) (values.input ω ρ h) := by
  rw [CircuitMinimization.PseudorandomGiven, ← Law.toPke_law, ← Law.toPke_law, BlockCiphers.Standard.indist_iff,
    _root_.law_pair values.input fun y => y]
  exact values.random

/-- Pseudorandom values are the outputs of a generator. Its key lists the ν keys, and its public seed lists the inputs. -/
def PseudorandomSums.generator {n p ν Λ S t : ℕ} {F : V n → V p → F2} (values : PseudorandomSums F ν Λ)
    (circuit : HasCirc (uncurry F) S) (program : HasProg (uncurry F) S) (reads : ν * p ≤ t) (size : ν * (S + 1) + 1 ≤ t) :
    CircuitMinimization.Generator (ν * n) t Λ :=
  let write (x : Fin ν → V p) : V t := resize _ t ((blocks ν p).symm x)
  let read (h : Fin ν) (z : V (ν * n) × V t) : V n × V p := (blocks ν n z.1 h, blocks ν p (resize t _ z.2) h)
  have split (m) : IsProj (blocks ν m) := show IsProj fun (z : V (ν * m)) h i => z (finProdFinEquiv (h, i)) by fun_prop
  have write_free : IsProj write := isProj_resize.comp <|
    show IsProj fun (x : Fin ν → V p) (i : Fin (ν * p)) => x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 by fun_prop
  have read_free (h) : IsProj (read h) := .prodMk ((IsProj.apply h).comp ((split n).comp IsProj.id.fst))
    ((IsProj.apply h).comp ((split p).comp (isProj_resize.comp IsProj.id.snd)))
  { Ω := .of values.Ω
    key := fun ω => (blocks ν n).symm (values.key ω)
    seed := fun ω ρ => write (values.input ω ρ)
    output := fun _ z => ∑ h, uncurry F (read h z)
    circuit := fun _ => (HasCirc.sum Finset.univ fun h _ => circuit.comp_proj (read_free h)).mono
      (by simpa using Nat.le_of_succ_le size)
    program := fun _ _ => (HasProg.sum_const Finset.univ fun h _ => program.comp_affine (read_free h).isAffine).mono
      (by rw [Finset.card_univ, Fintype.card_fin]; rw [Nat.mul_succ] at size; omega)
    random := by
      have random := Indist.map_proj values.pseudorandomGiven (f := fun z => (fun ρ => write (z.1 ρ), z.2))
        (.prodMk (.pi fun ρ => write_free.comp (by fun_prop)) IsProj.id.snd)
      rw [Pke.law_map, Pke.law_map] at random
      simp only [read, write, uncurry, resize_resize reads, LinearEquiv.apply_symm_apply]
      exact random }

/-- Lemma 12.9 at one length. Here 2^Δ bounds the size of a branching program for F, and all the other numbers. -/
theorem hintIsHard_of_short_key : ∃ C, ∀ {Ω Coins : Type} [Finite Ω] [Nonempty Ω] [Finite Coins] [Nonempty Coins]
    {n p l Δ y L : ℕ} {F : V n → V p → F2} {key : Ω → V n} {input : Ω → Coins → V p},
    0 < n → 0 < l → 0 < Δ → C + n + p + l + L ≤ 2 ^ Δ → C * (y + n) * Δ ^ 3 ≤ y ^ 2 → y ≤ L → HasProg (uncurry F) (2 ^ Δ) →
    MildlyUnpredictable (fun ω => F (key ω)) input (2 ^ (C * L)) (1 / l) → Generic.HintIsHard y L := by
  obtain ⟨C, C_pos, solver_sums⟩ := CircuitMinimization.hints_compute_sums
  refine ⟨200 ^ 3 * C, ?_⟩
  intro Ω Coins _ _ _ _ n p l Δ y L F key input n_pos l_pos Δ_pos bound square y_le program hard
  rw [mul_assoc] at hard
  -- Every polynomial in T = 2^Δ that occurs below is at most T^200 = 2^D.
  obtain ⟨D, D_pos, power, square⟩ : ∃ D, 0 < D ∧ 2 ^ D = (2 ^ Δ) ^ 200 ∧ C * (y + n) * D * D ^ 2 ≤ y ^ 2 :=
    ⟨Δ * 200, by omega, pow_mul .., le_trans (le_of_eq (by ring)) square⟩
  have two : 2 ≤ 2 ^ Δ := Nat.le_self_pow Δ_pos.ne' 2
  generalize 2 ^ Δ = T at bound program power two
  obtain ⟨C_le, n_le, p_le, l_le, L_le⟩ : C ≤ T ∧ n ≤ T ∧ p ≤ T ∧ l ≤ T ∧ L ≤ T := by omega
  have D_le : C * D ≤ y := Nat.le_of_mul_le_mul_left (c := y + n) (by
    calc (y + n) * (C * D) = C * (y + n) * D := by ring
      _ ≤ y ^ 2 := (Nat.le_mul_of_pos_right _ (Nat.pow_pos D_pos)).trans square
      _ ≤ (y + n) * y := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)) (by omega)
  have y_pos : 0 < y := (Nat.mul_pos C_pos D_pos).trans_le D_le
  have level : D ≤ C * L := (Nat.le_mul_of_pos_left _ C_pos).trans (D_le.trans (y_le.trans (Nat.le_mul_of_pos_left _ C_pos)))
  -- The generator.
  obtain ⟨values⟩ := pseudorandom_values (Λ := C * L) l_pos (by omega)
    (le_trans (by rw [power]; monomial_bound two) (Nat.pow_le_pow_right two_pos level))
    (hard.mono (Nat.pow_le_pow_right two_pos (by omega)) le_rfl)
  have generator := values.generator (S := T ^ 10) (t := 2 ^ D)
    (program.hasCirc.mono (by simp only [len_prod, len_fun, len_F2, Fintype.card_fin]; monomial_bound two))
    (program.mono (by monomial_bound two)) (by rw [power]; monomial_bound two) (by rw [power]; monomial_bound two)
  have long_key : 2 * C * L ≤ l * (2 * (C * L)) * n :=
    (mul_assoc ..).trans_le ((Nat.le_mul_of_pos_left _ l_pos).trans (Nat.le_mul_of_pos_right _ n_pos))
  -- With it, a solver would compute sums over all keys.
  by_contra solved
  have easy := solver_sums (v := n) (Δ₂ := D) generator y_pos y_le D_pos le_rfl D_le square long_key
    (by rw [power]; monomial_bound two) solved
  rw [power] at easy
  refine sums_are_hard two n_le p_le l_pos l_le (Nat.two_pow_pos _) program (hard.mono ?_ le_rfl) easy
  rw [← power, ← pow_add]
  exact Nat.pow_le_pow_right two_pos (by omega)

/-- **Lemma 12.9.** For the hint problem with 2^y hidden bits we use keys of n ≈ y^(6/5) bits. -/
theorem hints_of_short_keys {r c q : ℕ} {s γ : ℝ} (hard : ∀ᶠ n : ℕ in atTop, HardShortKey r c q s n) (one_lt : 1 < γ)
    (γ_lt : γ < s * (6 / 5)) : ∀ᶠ y : ℕ in atTop, Generic.HintIsHard y ⌊(y : ℝ) ^ γ⌋₊ := by
  obtain ⟨C, hints⟩ := hintIsHard_of_short_key
  have s_pos : 0 < s := by linarith
  have θ_pos : (0 : ℝ) < 6 / 5 := by norm_num
  obtain ⟨n, n_up, n_low⟩ := exists_lengths θ_pos
  obtain ⟨Δ, Δ_up, Δ_low⟩ := exists_lengths (θ := 1 / 4) (by norm_num)
  have L_up := upExp_floor_rpow (β := γ) (by linarith)
  filter_upwards [(n_low.tendsto θ_pos).eventually (hard.and (hasProg_of_layered r c)), n_low.eventually_pos,
    Δ_low.eventually_pos,
    (((((UpExp.const C).add_max n_up).add_max (n_up.pow c)).add_max (n_up.pow q)).add_max L_up).eventually_le_two_pow Δ_low
      (by norm_num),
    ((((UpExp.id.mono (by norm_num)).add n_up).const_mul C).mul (Δ_up.pow 3)).eventually_le (LowExp.id.pow 2) (by norm_num),
    UpExp.id.eventually_le (lowExp_floor_rpow (by linarith)) one_lt,
    ((upExp_floor_rpow (β := 1 / 6) (by norm_num)).comp n_up (by norm_num) θ_pos.le).eventually_le Δ_low (by norm_num),
    (L_up.const_mul C).eventually_le ((lowExp_floor_rpow s_pos.le).comp n_low s_pos θ_pos) γ_lt]
    with y ⟨⟨p, F, Ω, Coins, _, _, _, _, key, input, narrow, layered, hard⟩, program⟩ n_pos Δ_pos bound square y_le small secure
  exact hints (l := n y ^ q) n_pos (Nat.pow_pos n_pos) Δ_pos (by omega) square y_le
    ((program layered).mono (Nat.pow_le_pow_right two_pos small))
    (hard.mono (Nat.pow_le_pow_right two_pos secure) (by rw [Nat.cast_pow]))

end Mod2Mod3
