import BlockCiphers.SchemeSecurity.Background.Translation.SumsOfArithmeticCircuits
import BlockCiphers.ShortWitnesses.Summation.AssemblingSharesAndKeys
import BlockCiphers.ShortWitnesses.Summation.CircuitFromSolver
import BlockCiphers.ShortWitnesses.Summation.InductionOverStages
import BlockCiphers.ShortWitnesses.Summation.ParametersOfSummation

/-! Proves `theoremSumH`: given the statements in `PartsH`, pseudorandom pads and a suitably pseudorandom keyed
function with a randomized encoding, a solver for the hint problem yields small circuits for sums of polynomials.
Branching programs are also shown to have randomized encodings of degree three. -/

open scoped Classical

section
noncomputable section

namespace Pke.Kdm

open Finset

/-- The number m L of stages is positive, and that many stages reduce ρ / m to 4 m. -/
private theorem clog_spec {m ρ : ℕ} (hm : 1 ≤ m) (hρ : m ^ 2 ≤ ρ) :
    1 ≤ m * Nat.clog 2 (ρ / m ^ 2 + 1) ∧ ρ / m ≤ m * 2 ^ Nat.clog 2 (ρ / m ^ 2 + 1) := by
  have pos : 0 < ρ / m ^ 2 := Nat.div_pos hρ (by positivity)
  refine ⟨Nat.mul_pos hm (Nat.clog_pos one_lt_two (by omega)), (Nat.lt_mul_div_succ (ρ / m) hm).le.trans ?_⟩
  rw [Nat.div_div_eq_div_mul, ← sq]
  exact Nat.mul_le_mul_left m (Nat.le_pow_clog one_lt_two _)

/-- Quantities that are bounded in terms of the cost of a step. -/
theorem le_delta {lam E h ρ : ℕ} (hlam : 24 ≤ lam) (hρ : delta lam E h ρ ≤ ρ) :
    lam * E ≤ 2 ^ delta lam E h ρ ∧ (lam * 2 ^ h) ^ h ≤ 2 ^ delta lam E h ρ ∧ h ≤ delta lam E h ρ := by
  simp only [delta] at hρ ⊢
  have lam_le : lam ≤ 2 ^ Nat.clog 2 (3 * lam) := le_trans (by omega) (Nat.le_pow_clog one_lt_two _)
  have hm : 1 ≤ Nat.clog 2 (3 * lam) := Nat.clog_pos one_lt_two (by omega)
  generalize Nat.clog 2 (3 * lam) = m at *
  have := Nat.le_mul_of_pos_left (Nat.clog 2 (lam * E)) (clog_spec hm (ρ := ρ) (by omega)).1
  have := Nat.le_self_pow two_ne_zero h
  refine ⟨(Nat.le_pow_clog one_lt_two _).trans (Nat.pow_le_pow_right two_pos (by omega)), ?_, by omega⟩
  refine (pow_le_pow_mul (mul_le_pow_add lam_le le_rfl) h).trans (Nat.pow_le_pow_right two_pos ?_)
  rw [add_mul, mul_comm m h, ← sq]
  omega

/-- Size bounds for k + 1 stages, where l = clog 2 (lam E) and δ is at least both k l and m ^ 2. -/
private theorem stage_sizes {m ν₀ k l e δ ρ : ℕ} (hm : 1 ≤ m) (h₀ : 2 * m ≤ ν₀) (hk : 1 ≤ k) (hρ : m * ν₀ = ρ)
    (hml : m ≤ 2 * l) (he : e ≤ 2 ^ (4 * l)) (hkl : k * l ≤ δ) (hδ : 2 * δ ≤ ρ) :
    e ^ (k + 1) ≤ 2 ^ (8 * δ) ∧ ∏ j ∈ range (k + 1), e * 2 ^ (2 * nu m ν₀ j + 1) ≤ (2 ^ ρ) ^ 25 ∧
      ∑ j ∈ range (k + 1), 2 ^ (m * nu m ν₀ (j + 1)) ≤ (2 ^ ρ) ^ 3 := by
  have hmk : m * k ≤ ρ := by nlinarith
  have power : e ^ (k + 1) ≤ 2 ^ (8 * δ) :=
    (pow_le_pow_mul he _).trans (Nat.pow_le_pow_right two_pos (by nlinarith))
  have sum : ∑ j ∈ range (k + 1), (2 * nu m ν₀ j + 1) ≤ 21 * ρ :=
    calc _ ≤ ∑ j ∈ range (k + 1), 3 * nu m ν₀ j := sum_le_sum fun j _ => by have := le_nu hm h₀ j; omega
      _ ≤ 3 * (m * ν₀ + 3 * m * (k + 1)) := by rw [← mul_sum]; exact Nat.mul_le_mul_left 3 (sum_nu_le hm h₀ _)
      _ ≤ _ := by nlinarith
  refine ⟨power, ?_, ?_⟩
  · rw [prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum, ← pow_mul]
    exact (mul_le_pow_add power le_rfl).trans (Nat.pow_le_pow_right two_pos (by omega))
  · have each (j) : 2 ^ (m * nu m ν₀ (j + 1)) ≤ 2 ^ ρ :=
      Nat.pow_le_pow_right two_pos (hρ ▸ Nat.mul_le_mul_left m (nu_antitone hm h₀ (j + 1).zero_le))
    refine (sum_le_card_nsmul _ _ _ fun j _ => each j).trans ?_
    rw [card_range, smul_eq_mul, ← pow_mul]
    exact (mul_le_pow_add Nat.lt_two_pow_self.le le_rfl).trans (Nat.pow_le_pow_right two_pos (by nlinarith))

/-- For encodings of e bits, take ν₀ = ρ / m and k = m clog 2 (ρ / m ^ 2 + 1). -/
private theorem exists_params {lam E h ρ m e : ℕ} (hlam : 24 ≤ lam) (hE : 1 ≤ E) (def_m : m = Nat.clog 2 (3 * lam))
    (def_e : e = 12 * lam ^ 3 * E) (dvd : m ∣ ρ) (hδ : 2 * delta lam E h ρ ≤ ρ) :
    ∃ ν₀ k, 1 ≤ m ∧ 2 * m ≤ ν₀ ∧ m * ν₀ = ρ ∧ 2 ≤ e ∧
      e ^ k * 2 ^ (m * nu m ν₀ (k + 1)) ≤ 2 ^ (12 * delta lam E h ρ) ∧
      ∏ j ∈ range (k + 1), e * 2 ^ (2 * nu m ν₀ j + 1) ≤ (2 ^ ρ) ^ 25 ∧
      ∑ j ∈ range (k + 1), 2 ^ (m * nu m ν₀ (j + 1)) ≤ (2 ^ ρ) ^ 3 := by
  have parts : m * Nat.clog 2 (ρ / m ^ 2 + 1) * Nat.clog 2 (lam * E) + m ^ 2 ≤ delta lam E h ρ :=
    def_m ▸ (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hl : lam * E ≤ 2 ^ Nat.clog 2 (lam * E) := Nat.le_pow_clog one_lt_two _
  generalize delta lam E h ρ = δ at *
  generalize Nat.clog 2 (lam * E) = l at *
  have lam_le : lam ≤ 2 ^ l := (Nat.le_mul_of_pos_right lam hE).trans hl
  have hm : 1 ≤ m := def_m ▸ Nat.clog_pos one_lt_two (by omega)
  have hml : m ≤ 2 * l := by
    rw [def_m, two_mul]
    exact Nat.clog_le_of_le_pow (mul_le_pow_add (by omega) lam_le)
  have he : e ≤ 2 ^ (4 * l) := by
    rw [show e = 12 * lam ^ 2 * (lam * E) by rw [def_e]; ring, show 4 * l = l + l * 2 + l by ring]
    exact mul_le_pow_add (mul_le_pow_add (by omega) (pow_le_pow_mul lam_le 2)) hl
  have he₂ : 2 ≤ e := by
    have : 0 < lam ^ 3 * E := by positivity
    rw [def_e, mul_assoc]
    omega
  have h₀ : 2 * m ≤ ρ / m := (Nat.le_div_iff_mul_le hm).2 (by rw [mul_assoc, ← sq]; omega)
  have hν := Nat.mul_div_cancel' dvd
  obtain ⟨hk, hL⟩ := clog_spec hm (ρ := ρ) (by omega)
  obtain ⟨power, prod, sum⟩ := stage_sizes hm h₀ hk hν hml he (le_of_add_le_left parts) hδ
  refine ⟨_, _, hm, h₀, hν, he₂, ?_, prod, sum⟩
  -- the number of positions of the last stage is at most 2 ^ (4 m ^ 2)
  have last := Nat.mul_le_mul_left m (nu_le hm h₀ hL (Nat.le_add_right _ 1))
  rw [mul_left_comm, ← sq] at last
  exact (mul_le_pow_add ((Nat.pow_le_pow_right (by omega) (Nat.le_succ _)).trans power) le_rfl).trans
    (Nat.pow_le_pow_right two_pos (by omega))

/-- All the stages together, for a sum with 2 ^ ρ terms. -/
theorem exists_release : ∃ c, ∀ {lam s M t E h ρ y : ℕ} {ε : ℝ} {G : Key lam → Fin (lam ^ 4) → F2}, Sec lam s ε M t →
    Gen lam s ε E G → Nat.clog 2 (3 * lam) ∣ ρ → 2 * delta lam E h ρ ≤ ρ → ρ ≤ lam → t ≤ 2 ^ ρ → 2 ^ ρ ≤ y →
    Releases lam s ε M ρ y c (2 ^ (c * delta lam E h ρ)) := by
  obtain ⟨b, block⟩ := blockStatement
  obtain ⟨c, release⟩ := releaseStatement
  refine ⟨(2 * b + 30) * c + (2 * b + 12), fun {lam s M t E h ρ y ε G} sec gen dvd hδ hρ ht hy _ => ?_⟩
  have hδ' : delta lam E h ρ ≤ ρ := by omega
  have size : lam * E ≤ 2 ^ ρ := (le_delta gen.large hδ').1.trans (Nat.pow_le_pow_right two_pos hδ')
  obtain ⟨ν₀, k, hm, h₀, hν, he, queries, prod, sum⟩ := exists_params gen.large gen.one_le rfl rfl dvd hδ
  generalize def_m : Nat.clog 2 (3 * lam) = m at *
  have ν₀_le : ν₀ ≤ ρ := (Nat.le_mul_of_pos_left ν₀ hm).trans hν.le
  have blocks (r) (D : Type) [Fintype D] [Nonempty D] (hD : Fintype.card D ≤ 2 ^ (m * nu m ν₀ r)) :
      ∃ B : Block lam D s ε, B.Small (2 ^ (m * nu m ν₀ (r + 1))) (2 ^ (2 * nu m ν₀ r + 1))
        (12 * lam ^ 3 * E) ((2 ^ ρ) ^ (2 * b)) := by
    have lower := le_nu hm h₀ r
    have upper : nu m ν₀ r ≤ ν₀ := nu_antitone hm h₀ r.zero_le
    obtain ⟨B, small⟩ := block gen m _ def_m.symm (by omega) (upper.trans (ν₀_le.trans hρ)) D hD
    refine ⟨B, small.mono (positions_le hm r) le_rfl ?_⟩
    rw [two_mul, mul_assoc, pow_mul']
    refine mul_le_pow_add (Nat.pow_le_pow_left ?_ b) (Nat.pow_le_pow_left size b)
    exact Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left m upper).trans hν.le)
  obtain ⟨A, hA, stages⟩ := release _ _ sec he blocks k 0 (Fin ρ → F2) (by simp [nu, hν])
  have h2 : 2 ≤ y := (Nat.le_self_pow (by omega) 2).trans hy
  refine ⟨A, hA.trans ((Nat.pow_le_pow_left hy _).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    fun S hM Pt K σ g small => ?_⟩
  simp only [zero_add] at stages
  -- a fixed power of S + y bounds every quantity
  have hq : 2 ^ ρ ≤ S + y := hy.trans (Nat.le_add_left _ _)
  have first : S + (2 ^ ρ) ^ (2 * b) + t ≤ (S + y) ^ (2 * b + 1 + 1) := by
    rw [add_right_comm, add_comm]
    refine add_le_pow_succ (by omega) ((Nat.pow_le_pow_left hq _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))) (l := 1) ?_ (by omega)
    rw [pow_one]
    exact Nat.add_le_add_left (ht.trans hy) S
  have all := (pow_le_pow_mul (mul_le_pow_add (mul_le_pow_add first (prod.trans (Nat.pow_le_pow_left hq _)))
    (sum.trans (Nat.pow_le_pow_left hq _))) c).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ (2 * b + 12)))
  obtain ⟨R, hR⟩ := stages σ S g _ small rfl (all.trans hM)
  refine ⟨_, (hR.mono all (Nat.mul_le_mul_right g (queries.trans (Nat.pow_le_pow_right two_pos ?_)))).weaken
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 all) sec.nonneg)⟩
  exact Nat.mul_le_mul_right _ (by omega)

end Pke.Kdm
end
end

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.Kdm

structure PartsH : Prop where
  label : LabelStatementH
  release : ReleaseStatementH
  steps : StepsStatementH
  solve : SolveStatementH .mixed
  core : CoreStatementH

theorem SecH.mono {lam s s' M t t' : ℕ} {ε : ℝ} (h : SecH lam s ε M t) (hs : s' ≤ s) (ht : t ≤ t') : SecH lam s' ε M t' :=
  ⟨fun A hA => let ⟨Ω, i, j, dk, pad, p, c⟩ := h.pads A hA; ⟨Ω, i, j, dk, pad, p.mono hs le_rfl, c.mono ht⟩,
    h.small, h.two_le, h.one_le.trans ht⟩

section
open Finset
/-- All the stages together, for a sum with 2 ^ ρ terms. -/
theorem exists_releaseH (hr : ReleaseStatementH) : ∃ c, ∀ {lam s M t E h ρ y : ℕ} {ε : ℝ}, SecH lam s ε M t →
    Gen' lam s ε E → Nat.clog 2 (3 * lam) ∣ ρ → 2 * delta lam E h ρ ≤ ρ → ρ ≤ lam → t ≤ 2 ^ ρ → 2 ^ ρ ≤ y →
    Releases lam s ε M ρ y c (2 ^ (c * delta lam E h ρ)) := by
  obtain ⟨b, block⟩ := blockStatement'
  obtain ⟨c, release⟩ := hr
  refine ⟨(2 * b + 30) * c + (2 * b + 12), fun {lam s M t E h ρ y ε} sec gen dvd hδ hρ ht hy _ => ?_⟩
  have hδ' : delta lam E h ρ ≤ ρ := by omega
  have size : lam * E ≤ 2 ^ ρ := (le_delta gen.large hδ').1.trans (Nat.pow_le_pow_right two_pos hδ')
  obtain ⟨ν₀, k, hm, h₀, hν, he, queries, prod, sum⟩ := exists_params' gen.large gen.one_le rfl rfl dvd hδ
  generalize def_m : Nat.clog 2 (3 * lam) = m at *
  have ν₀_le : ν₀ ≤ ρ := (Nat.le_mul_of_pos_left ν₀ hm).trans hν.le
  have blocks (r) (D : Type) [Fintype D] [Nonempty D] (hD : Fintype.card D ≤ 2 ^ (m * nu m ν₀ r)) :
      ∃ B : Block lam D s ε, B.Small (2 ^ (m * nu m ν₀ (r + 1))) (2 ^ (2 * nu m ν₀ r + 1))
        (12 * lam ^ 3 * E) ((2 ^ ρ) ^ (2 * b)) := by
    have lower := le_nu hm h₀ r
    have upper : nu m ν₀ r ≤ ν₀ := nu_antitone hm h₀ r.zero_le
    obtain ⟨B, small⟩ := block gen m _ def_m.symm (by omega) (upper.trans (ν₀_le.trans hρ)) D hD
    refine ⟨B, small.mono (positions_le hm r) le_rfl ?_⟩
    rw [two_mul, mul_assoc, pow_mul']
    refine mul_le_pow_add (Nat.pow_le_pow_left ?_ b) (Nat.pow_le_pow_left size b)
    exact Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left m upper).trans hν.le)
  obtain ⟨A, hA, stages⟩ := release _ _ sec he blocks k 0 (Fin ρ → F2) (by simp [nu, hν])
  have h2 : 2 ≤ y := (Nat.le_self_pow (by omega) 2).trans hy
  refine ⟨A, hA.trans ((Nat.pow_le_pow_left hy _).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    fun S hM Pt K σ g small => ?_⟩
  simp only [zero_add] at stages
  -- a fixed power of S + y bounds every quantity
  have hq : 2 ^ ρ ≤ S + y := hy.trans (Nat.le_add_left _ _)
  have first : S + (2 ^ ρ) ^ (2 * b) + t ≤ (S + y) ^ (2 * b + 1 + 1) := by
    rw [add_right_comm, add_comm]
    refine add_le_pow_succ (by omega) ((Nat.pow_le_pow_left hq _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))) (l := 1) ?_ (by omega)
    rw [pow_one]
    exact Nat.add_le_add_left (ht.trans hy) S
  have all := (pow_le_pow_mul (mul_le_pow_add (mul_le_pow_add first (prod.trans (Nat.pow_le_pow_left hq _)))
    (sum.trans (Nat.pow_le_pow_left hq _))) c).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ (2 * b + 12)))
  obtain ⟨R, hR⟩ := stages σ S g _ small rfl (all.trans hM)
  refine ⟨_, (hR.mono all (Nat.mul_le_mul_right g (queries.trans (Nat.pow_le_pow_right two_pos ?_)))).weaken
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 all) sec.nonneg)⟩
  exact Nat.mul_le_mul_right _ (by omega)

end
theorem stepStatementH (hl : LabelStatementH) (hr : ReleaseStatementH) (hs : StepsStatementH) : ∃ c, ∀ {lam s M t E h ρ y : ℕ} {ε : ℝ}, SecH lam s ε M t → Gen' lam s ε E →
    1 ≤ h → Nat.clog 2 (3 * lam) ∣ ρ → c * delta lam E h ρ ≤ ρ → ρ ≤ lam → t ≤ 2 ^ ρ → 2 ^ ρ ≤ y →
    Steps .mixed lam s ε M h ρ y c (2 ^ (c * delta lam E h ρ)) := by
  obtain ⟨c₁, label⟩ := hl
  obtain ⟨c₃, release⟩ := exists_releaseH hr
  obtain ⟨c₀, steps⟩ := hs c₁ c₁ c₃
  refine ⟨c₀ + c₁ + c₃ + 2, fun {lam s M t E h ρ y ε} sec gen h1 hm hΔ hρ ht hy => ?_⟩
  have hΔ2 : 2 * delta lam E h ρ ≤ ρ := le_trans (by gcongr; omega) hΔ
  obtain ⟨hlam, hg, hh⟩ := le_delta (E := E) (h := h) (ρ := ρ) gen.large (by omega)
  have hΔy : 2 ^ delta lam E h ρ ≤ y := (Nat.pow_le_pow_right two_pos (by omega)).trans hy
  have hhΔ : h ≤ 2 ^ delta lam E h ρ := hh.trans Nat.lt_two_pow_self.le
  replace hlam : lam ≤ y := (Nat.le_mul_of_pos_right _ gen.one_le).trans (hlam.trans hΔy)
  replace hg : (lam * 2 ^ h) ^ (c₁ * h) ≤ (2 ^ delta lam E h ρ) ^ c₁ := by rw [pow_mul']; gcongr
  refine steps _ (by omega) sec (fun K σ ρ _ _ A φ S => label sec h1 K σ ρ A φ _ S rfl)
    (release sec gen hm hΔ2 hρ ht hy) hlam (ht.trans hy) (hhΔ.trans hΔy) (sec.two_le.trans hlam)
    (hg.trans (by gcongr)) ?_
  calc _ ≤ 2 ^ delta lam E h ρ * (2 ^ (c₃ * delta lam E h ρ) * (2 ^ delta lam E h ρ) ^ c₁) := by gcongr
    _ = 2 ^ ((c₁ + c₃ + 1) * delta lam E h ρ) := by ring
    _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (by omega))

/-- Iterating the step from a generator with encodings, with the bound y = 2 ^ (ρ + 3). -/
theorem sum_coreH (P : PartsH) : ∃ c, ∀ {lam s₀ M t E h ρ n s Z v : ℕ} {ε : ℝ},
    SecH lam s₀ ε M t → Gen' lam s₀ ε E → Notions.HintSolved n s Z → s ≤ Z → n ^ 3 ≤ s → 2 ^ (c * ρ) ≤ n →
    Z ^ 3 * s ^ c ≤ s₀ → Z ^ 2 * s ^ c ≤ M → s ^ c * ε ≤ 1 → 1 ≤ h → Nat.clog 2 (3 * lam) ∣ ρ →
    c * v * delta lam E h ρ ≤ ρ ^ 2 → 1 ≤ ρ → ρ ≤ v → ρ ≤ lam → t ≤ 2 ^ ρ →
    Notions.SumsEasy v (2 ^ h - 1) (· ≤ 2 ^ (ρ - 1)) (Z ^ 3 * s ^ c) := by
  obtain ⟨b, steps⟩ := stepStatementH P.label P.release P.steps
  obtain ⟨a, core⟩ := P.core P.solve b
  refine ⟨4 * a + b + 4, ?_⟩
  intro lam s₀ M t E h ρ n s Z v ε sec gen hint hZ hs hn hs₀ hM hε hh dvd hv hρ hρv hlam ht
  obtain ⟨budget, hvq, hhq, hlamq⟩ := step_budget' (by omega) hv hh hρ hρv dvd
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

/-- Given keys with an unsampled distribution and helped pads, a solver for the planted problem sums
polynomials. -/
theorem theoremSumH (P : PartsH) (d : ℕ) : ∃ C, ∀ᶠ n in Filter.atTop, ∀ s Z l E v D π : ℕ, n ^ 3 ≤ s → s ≤ n ^ d → s ≤ Z → 24 ≤ l →
    ∀ (f : Key l → V π → F2), SecH l (Z ^ C) (1 / (Z ^ C : ℕ)) (Z ^ C) E →
      WeakPrfs.Helped (Fin (l ^ 4)) f (Z ^ C) (1 / (Z ^ C : ℕ)) → π ≤ 2 * l →
      HasEnc (fun p : (F2 × V π) × Key l => p.1.1 + f p.2 p.1.2) E → Z ^ C ≤ 2 ^ l →
      C * v * (l.log2 * (l * E).log2 * (2 + s.log2 / l.log2 ^ 2).log2 + D.log2 ^ 2) ≤ s.log2 ^ 2 →
      Notions.HintSolved n s Z → Notions.SumsEasy v D (· ^ C ≤ s) (Z ^ 3 * s ^ C) := by
  obtain ⟨c, core⟩ := sum_coreH P
  obtain ⟨K, hK⟩ : ∃ K, 2 * (d + 1) * (c + 1) = K := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, 50 * (c + 1) * K ^ 2 = C := ⟨_, rfl⟩
  have hcC : 50 * (c + 1) ≤ C := hC ▸ Nat.le_mul_of_pos_right _ (hK ▸ by positivity)
  refine ⟨C, (Filter.eventually_ge_atTop 2).mono fun n hn s Z l E v D π hs hs' hZ hl f hG help hπ enc keys hΔ solved => ?_⟩
  have hns : n ≤ s := (Nat.le_self_pow three_ne_zero n).trans hs
  have hZ2 : 2 ≤ Z := by omega
  rcases le_or_gt v s.log2 with hv | hv
  · refine sumsEasy_mono (sumsEasy_of_le_log2 (by omega) hv) le_rfl
      (fun x hx => (Nat.le_self_pow (by omega) x).trans hx) ?_
    calc s * (s + 1) ≤ Z * (Z * Z) := Nat.mul_le_mul hZ (by nlinarith only [hZ, hZ2])
      _ = Z ^ 3 := by ring
      _ ≤ Z ^ 3 * s ^ C := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have hE : 1 ≤ E := enc.one_le (x := ((0, 0), 0)) (y := ((1, 0), 0)) (by simp)
  obtain ⟨ρ, hρn, dvd, hδ, hρ, hρu, ht, small⟩ := exists_rho hK.le hC.le (by omega) hns hs' (by omega : 2 ≤ l) hE hv hΔ
  have hu : 2 ^ s.log2 ≤ Z := (Nat.log2_self_le (by omega)).trans hZ
  have htZ : (l * E) ^ 8 ≤ Z := (ht.trans (Nat.pow_le_pow_right two_pos hρu)).trans hu
  have lE : l ≤ l * E := Nat.le_mul_of_pos_right l hE
  have hl4 : l ^ 4 ≤ Z := ((Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.pow_le_pow_left lE 8)).trans htZ
  have keys' : Z ^ C ≤ 2 ^ (l + 1) := keys.trans (Nat.pow_le_pow_right two_pos l.le_succ)
  have long : s.log2 * C ≤ l + 1 :=
    (Nat.pow_le_pow_iff_right one_lt_two).1 ((pow_mul 2 _ C ▸ Nat.pow_le_pow_left hu C).trans keys')
  have hlu : s.log2 * 50 ≤ l + 1 := (Nat.mul_le_mul_left _ (by omega)).trans long
  have room := add_mul_le_pow hZ2 (c := c) (C := C) (by omega) htZ
  have big : 24 ≤ l * E := hl.trans lE
  have s₁ : E ≤ (l * E) ^ 8 := (Nat.le_mul_of_pos_left E (by omega)).trans (Nat.le_self_pow (by omega) _)
  have s₂ : (π + 2) ^ 3 * 5 ≤ (l * E) ^ 8 :=
    calc _ ≤ (3 * (l * E)) ^ 3 * 5 := by gcongr; omega
      _ = 135 * (l * E) ^ 3 := by ring
      _ ≤ (l * E) ^ 2 * (l * E) ^ 6 :=
        Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left big 2)) (Nat.pow_le_pow_right (Nat.zero_lt_of_lt big) (by norm_num))
      _ = _ := by ring
  have up {k : ℕ} (hk : k ≤ c + 3) : Z ^ k ≤ Z ^ C := Nat.pow_le_pow_right (by omega) (by omega)
  have sec : SecH l (Z ^ (c + 3)) (1 / (Z ^ C : ℕ)) (Z ^ C) ((l * E) ^ 8) := hG.mono (up le_rfl) s₁
  have gen : Gen' l (Z ^ (c + 3)) (1 / (Z ^ C : ℕ)) E :=
    ⟨⟨π, f, help.mono (le_trans (by gcongr) room) le_rfl, enc⟩, sec.one_div_le, hl, hE⟩
  have hsc : s ^ c ≤ Z ^ c := Nat.pow_le_pow_left hZ c
  have size (k : ℕ) : Z ^ k * s ^ c ≤ Z ^ (c + k) := Nat.add_comm k c ▸ mul_le_pow_add le_rfl hsc
  refine sumsEasy_mono (core (h := D.log2 + 1) sec gen solved hZ hs hρn (size 3) ((size 2).trans (up (by omega))) ?_
    (by omega) dvd hδ hρ (by omega) (by omega) ht) (Nat.le_sub_one_of_lt Nat.lt_log2_self) small ?_
  · rw [mul_one_div, div_le_one (by positivity)]
    exact_mod_cast hsc.trans (up (by omega))
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

end Pke.Kdm
