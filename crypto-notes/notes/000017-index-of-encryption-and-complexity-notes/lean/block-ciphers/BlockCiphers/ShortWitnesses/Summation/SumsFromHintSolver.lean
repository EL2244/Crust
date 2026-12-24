import BlockCiphers.ShortWitnesses.KeysWithoutSampler.FindingPlantedBits
import BlockCiphers.ShortWitnesses.Summation.StepFromEncodedGenerator
import BlockCiphers.ShortWitnesses.Summation.StretchingAnEncodedGenerator

/-! A solver of the hint problem, together with a secure generator that has randomized encodings, gives small
circuits for summing polynomials of bounded degree (`sumStatement`). The proof chooses the parameters and iterates
the step of the reduction; sums in few variables are treated separately. -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

private theorem sq_le_two_pow_succ (x : ℕ) : x ^ 2 ≤ 2 ^ (x + 1) := by
  induction x with
  | zero => simp
  | succ x ih =>
    have := x.lt_two_pow_self
    rw [pow_succ 2] at ih ⊢
    rw [pow_succ 2]
    nlinarith

/-- What follows from the bound on the number of variables. -/
private theorem step_budget {c v lam E h ρ : ℕ} (hc : 4 ≤ c) (hv : c * v * delta lam E h ρ ≤ ρ ^ 2) (hh : 1 ≤ h)
    (hρ : 1 ≤ ρ) (hρv : ρ ≤ v) (dvd : Nat.clog 2 (3 * lam) ∣ ρ) :
    v / ρ * (c * delta lam E h ρ) ≤ ρ ∧ 2 * v ≤ 2 ^ ρ ∧ 2 ^ h ≤ 2 ^ ρ ∧ lam ≤ 2 ^ ρ := by
  have hδ : h ≤ delta lam E h ρ := (Nat.le_self_pow two_ne_zero h).trans (Nat.le_add_left _ _)
  generalize delta lam E h ρ = δ at hv hδ
  have budget : v / ρ * (c * δ) ≤ ρ := Nat.le_of_mul_le_mul_right (c := ρ) (by
    calc v / ρ * (c * δ) * ρ = c * (v / ρ * ρ) * δ := by ring
      _ ≤ c * v * δ := by gcongr; exact Nat.div_mul_le_self v ρ
      _ ≤ ρ * ρ := hv.trans_eq (sq ρ)) hρ
  refine ⟨budget, ?_, Nat.pow_le_pow_right two_pos ?_, ?_⟩
  · have : 4 * v * 1 ≤ c * v * δ := by gcongr; omega
    have := sq_le_two_pow_succ ρ
    omega
  · exact hδ.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans
      ((Nat.le_mul_of_pos_left _ (Nat.div_pos hρv hρ)).trans budget))
  · have := (Nat.le_pow_clog one_lt_two (3 * lam)).trans (Nat.pow_le_pow_right two_pos (Nat.le_of_dvd hρ dvd))
    omega

/-- Iterating the step from a generator with encodings, with the bound y = 2 ^ (ρ + 3). -/
private theorem sum_core : ∃ c, ∀ {lam s₀ M t E h ρ n s Z v : ℕ} {ε : ℝ} {G : Key lam → Fin (lam ^ 4) → F2},
    Sec lam s₀ ε M t → Gen lam s₀ ε E G → Notions.HintSolved n s Z → s ≤ Z → n ^ 3 ≤ s → 2 ^ (c * ρ) ≤ n →
    Z ^ 3 * s ^ c ≤ s₀ → Z ^ 2 * s ^ c ≤ M → s ^ c * ε ≤ 1 → 1 ≤ h → Nat.clog 2 (3 * lam) ∣ ρ →
    c * v * delta lam E h ρ ≤ ρ ^ 2 → 1 ≤ ρ → ρ ≤ v → ρ ≤ lam → t ≤ 2 ^ ρ →
    Notions.SumsEasy v (2 ^ h - 1) (· ≤ 2 ^ (ρ - 1)) (Z ^ 3 * s ^ c) := by
  obtain ⟨b, steps⟩ := stepStatement
  obtain ⟨a, core⟩ := coreStatement solveStatement b
  refine ⟨4 * a + b + 4, ?_⟩
  intro lam s₀ M t E h ρ n s Z v ε G sec gen hint hZ hs hn hs₀ hM hε hh dvd hv hρ hρv hlam ht
  obtain ⟨budget, hvq, hhq, hlamq⟩ := step_budget (by omega) hv hh hρ hρv dvd
  have queries : v / ρ * (b * delta lam E h ρ) ≤ ρ := le_trans (by gcongr; omega) budget
  have hy : 2 ^ (ρ + 3) = 8 * 2 ^ ρ := by ring
  have pos : 1 ≤ s := (Nat.one_le_pow _ _ ((Nat.two_pow_pos _).trans_le hn)).trans hs
  have hsa : s ^ a ≤ s ^ (4 * a + b + 4) := Nat.pow_le_pow_right pos (by omega)
  have half : 2 ^ (ρ - 1) ≤ 2 ^ ρ := Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)
  refine sumsEasy_mono (core (y := 2 ^ (ρ + 3)) sec
    (steps sec gen hh dvd ((Nat.le_mul_of_pos_left _ (Nat.div_pos hρv hρ)).trans queries) hlam ht (by omega))
    hint hZ hs (le_trans ?_ hn) ((Nat.mul_le_mul_left _ hsa).trans hs₀) ((Nat.mul_le_mul_left _ hsa).trans hM)
    (le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hsa) sec.nonneg) hε) hh hρ hρv ?_ (by omega))
    le_rfl (fun x hx => by omega) (Nat.mul_le_mul_left _ hsa)
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by nlinarith [Nat.mul_le_mul_left a hρ])
  · rw [← pow_mul, mul_comm]
    exact Nat.pow_le_pow_right two_pos (by omega)

theorem sumStatement : Notions.SumStatement := by
  intro d
  obtain ⟨c, core⟩ := sum_core
  obtain ⟨K, hK⟩ : ∃ K, 2 * (d + 1) * (c + 1) = K := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, 50 * (c + 1) * K ^ 2 = C := ⟨_, rfl⟩
  have hcC : 50 * (c + 1) ≤ C := hC ▸ Nat.le_mul_of_pos_right _ (hK ▸ by positivity)
  refine ⟨C, (Filter.eventually_ge_atTop 2).mono fun n hn s Z l E v D hs hs' hZ hl G hG enc hΔ solved => ?_⟩
  have hns : n ≤ s := (Nat.le_self_pow three_ne_zero n).trans hs
  have hZ2 : 2 ≤ Z := by omega
  rcases le_or_gt v s.log2 with hv | hv
  · refine sumsEasy_mono (sumsEasy_of_le_log2 (by omega) hv) le_rfl
      (fun x hx => (Nat.le_self_pow (by omega) x).trans hx) ?_
    calc s * (s + 1) ≤ Z * (Z * Z) := Nat.mul_le_mul hZ (by nlinarith only [hZ, hZ2])
      _ = Z ^ 3 := by ring
      _ ≤ Z ^ 3 * s ^ C := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have hE : 1 ≤ E := (hasEnc_add_of_hasEncoding (g := (G · ⟨0, by positivity⟩)) (enc _)).one_le
    (x := (0, 0)) (y := (1, 0)) (by simp)
  obtain ⟨ρ, hρn, dvd, hδ, hρ, hρu, ht, small⟩ := exists_rho hK.le hC.le (by omega) hns hs' hl hE hv hΔ
  have hu : 2 ^ s.log2 ≤ Z := (Nat.log2_self_le (by omega)).trans hZ
  have htZ : (l * E) ^ 8 ≤ Z := (ht.trans (Nat.pow_le_pow_right two_pos hρu)).trans hu
  have hl4 : l ^ 4 ≤ Z := ((Nat.pow_le_pow_right (by omega) (by omega)).trans
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right l hE) 8)).trans htZ
  have hl4' : l ^ 4 ≤ Z ^ C := hl4.trans (Nat.le_self_pow (by omega) Z)
  -- security of the generator forces the keys to be long
  have keys := le_two_pow_of_indistinguishable hG hl hl4'
  have long : s.log2 * C ≤ l + 1 :=
    (Nat.pow_le_pow_iff_right one_lt_two).1 ((pow_mul 2 _ C ▸ Nat.pow_le_pow_left hu C).trans keys)
  have hlu : s.log2 * 50 ≤ l + 1 := (Nat.mul_le_mul_left _ (by omega)).trans long
  obtain ⟨e, he, hM, hε⟩ := exists_depth hZ2 (c := c) (by omega) (by omega) keys
  have hle : l ≤ 2 ^ e :=
    ((Nat.le_self_pow four_ne_zero l).trans hl4).trans ((Nat.le_self_pow (by omega) Z).trans hM)
  obtain ⟨sec, gen⟩ := sec_gen hG enc (by omega) hl4' hle he (add_mul_le_pow hZ2 (c := c) (by omega) htZ)
  have hsc : s ^ c ≤ Z ^ c := Nat.pow_le_pow_left hZ c
  have size (k : ℕ) : Z ^ k * s ^ c ≤ Z ^ (c + k) := Nat.add_comm k c ▸ mul_le_pow_add le_rfl hsc
  refine sumsEasy_mono (core (h := D.log2 + 1) sec gen solved hZ hs hρn (size 3) ((size 2).trans hM) ?_
    (by omega) dvd hδ hρ (by omega) (by omega) ht) (Nat.le_sub_one_of_lt Nat.lt_log2_self) small ?_
  · rw [mul_one_div, ← mul_div_assoc, div_le_one (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_right _ hsc).trans hε
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

end Pke.Kdm
