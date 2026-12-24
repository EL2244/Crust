import Shared.Cryptography.Spaces
import Shared.Cryptography.Noise.NormalForm
import Shared.Cryptography.Noise.SearchToDecision
import Shared.Cryptography.OneWay.Fields

/-! # The standard reductions between forms of LWE

Here `a` is the size of one operation modulo `q`, which is polynomial in `log q` by `ringCirc_zmod`. -/

noncomputable section
namespace Cryptography
open Complexity Matrix Noise NoisyEquations
open Fintype (card)

variable {q k k' m m' n g S T N a : ℕ} {ε : ℝ}

/-- **Search to decision over a small field,** with the same number of equations and any laws of the secret and the error. -/
theorem NoisyEquations.SearchHard.decision_field {F ι κ : Type} [Field F] [Fintype F] [Bits F] [Fintype ι] [Fintype κ]
    {σ : Law (κ → F)} {χ : Law (ι → F)} (h : SearchHard ⟨unif _, σ, χ⟩ (N ^ 46) (1 / (N : ℝ) ^ 46)) (ring : RingCirc F N)
    (hF : card F ≤ N) (short : len F ≤ N) (hι : card ι ≤ N) (hκ : card κ ≤ N) : DecisionHard ⟨unif _, σ, χ⟩ N (1 / N) := by
  classical
  have hN : 2 ≤ N := Fintype.one_lt_card.trans_le hF
  have power (t j i : ℕ) (le : j + i ≤ t := by omega) : 2 ^ j * N ^ i ≤ N ^ t :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN j)).trans ((pow_add N j i).ge.trans (Nat.pow_le_pow_right (by omega) le))
  have hard : Unpredictable ((σ.prod χ).bind fun ω => law fun A : Matrix ι κ F => (((), A, A *ᵥ ω.1 + ω.2), ω.1))
      (N ^ 46) (1 / (N : ℝ) ^ 46) := fun D hD =>
    (Law.ex_comm (σ.prod χ) (unif _) _).trans_le (h (fun x => D ((), x)) (hD.comp_proj (by fun_prop)))
  have hidden := Unpredictable.innerProduct_field (s := N ^ 6) (M := N ^ 3) (N := N ^ 13) (hard.mono ?size le_rfl)
    (Nat.pow_pos (by omega)) ?points
  case size =>
    calc _ ≤ N * (N * (N ^ 13 * N ^ 6 + (N ^ 13 + 2) ^ 3 + 3 * N)) := by gcongr
      _ ≤ _ := by linarith [power 46 5 2, power 46 5 3, power 46 5 15, power 46 5 21, power 46 5 28, power 46 5 41,
        Nat.zero_le (N ^ 46)]
  case points =>
    calc _ ≤ N * (8 * N * N * (N ^ 3) ^ 2 + 1) := by unfold glPoints; gcongr
      _ ≤ _ := by linarith [power 13 4 9, power 13 4 1, Nat.zero_le (N ^ 13)]
  have key := indist_of_innerProduct (S := N) (ρ := σ.prod χ) (z := fun _ => ()) (s := Prod.fst) (e := Prod.snd) hidden ring <|
    calc _ ≤ N + 2 * N * N * (N + 1) := by gcongr
      _ ≤ _ := by linarith [power 6 3 3, power 6 3 2, power 6 3 1, Nat.zero_le (N ^ 6)]
  refine decisionHard_iff_noisySample.2
    (((congrArg₂ (Indist N _) rfl (Law.prod_map_snd _ _)).mp (key.map_proj IsProj.id.snd)).mono le_rfl ?_)
  have pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have small : 2 * (card F * N ^ 13 * (4 * N ^ 3 + 1)) * (4 * N) ≤ N ^ 46 :=
    calc _ ≤ 2 * (N * N ^ 13 * (4 * N ^ 3 + 1)) * (4 * N) := by gcongr
      _ ≤ _ := by linarith [power 46 6 18, power 46 6 15, Nat.zero_le (N ^ 46)]
  have rare : 2 * (card F * (N : ℝ) ^ 13 * (4 * (N : ℝ) ^ 3 + 1)) * (1 / (N : ℝ) ^ 46) ≤ 1 / (4 * N) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast small
  have accuracy := one_div_natCast_le (S := 4 * N) (T := N ^ 3) (by omega) (by linarith [power 3 2 1])
  have quarter : (1 / N : ℝ) = 4 * (1 / (4 * N)) := by field_simp
  push_cast at accuracy ⊢
  linarith

section
variable [NeZero q] {χ : Law (ZMod q)}

/-- More unknowns, fewer equations and a further independent error make search no easier. -/
theorem lwe_search_mono (h : (lwe q k m χ).SearchHard T ε) (ring : RingCirc (ZMod q) a) (hk : k ≤ k') (hm : m' ≤ m)
    (ν : Law (ZMod q)) (size : S + a * (2 * m' * (k' + 1) + k') ≤ T) :
    (lwe q k' m' (ν.bind fun d => χ.map (· + d))).SearchHard S ε := by
  rw [lwe_eq] at h ⊢
  rw [← addError_iid]
  exact ((h.fewer (by simpa)).wider ring (by simpa) (by simp only [Fintype.card_fin]; linarith)).addError
    (T := S + a * m') ring _ (by simp)

/-- The same for decision. -/
theorem lwe_decision_mono (h : (lwe q k m χ).DecisionHard T ε) (ring : RingCirc (ZMod q) a) (hk : k ≤ k') (hm : m' ≤ m)
    (ν : Law (ZMod q)) (size : S + a * (2 * m' * (k' + 1)) ≤ T) :
    (lwe q k' m' (ν.bind fun d => χ.map (· + d))).DecisionHard S ε := by
  rw [lwe_eq] at h ⊢
  rw [← addError_iid]
  exact ((h.fewer (by simpa)).wider ring (by simpa) (by simp only [Fintype.card_fin]; linarith)).addError
    (T := S + a * m') ring _ (by simp)

/-- Search to decision for LWE with a small prime modulus. -/
theorem lwe_decision_of_search (h : (lwe q k m χ).SearchHard (N ^ 46) (1 / (N : ℝ) ^ 46)) (prime : q.Prime)
    (hq : 4 * q ^ 3 ≤ N) (hk : k ≤ N) (hm : m ≤ N) : (lwe q k m χ).DecisionHard N (1 / N) := by
  have := Fact.mk prime
  have short : len (ZMod q) ≤ q := len_zmod.trans_le (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)
  have small : q ≤ N := by linarith [Nat.le_self_pow three_ne_zero q, Nat.zero_le q]
  have size : 4 * card (ZMod q) ^ 2 * len (ZMod q) ≤ N := by
    rw [ZMod.card]
    linarith [Nat.mul_le_mul_left (q ^ 2) short]
  have table := ringCirc_table (ZMod q)
  exact SearchHard.decision_field h ⟨table.add.mono size, table.sub.mono size, table.mul.mono size⟩ (by rwa [ZMod.card])
    (short.trans small) (by simpa) (by simpa)

end
end Cryptography
