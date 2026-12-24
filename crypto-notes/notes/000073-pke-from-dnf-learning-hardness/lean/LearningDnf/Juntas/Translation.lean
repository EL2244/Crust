import BlockCiphers.Standard.Translation.Foundations
import Bridges.ThreeXors.Conclusions
import LearningDnf.Definitions
import LearningDnf.Juntas.Strings
import Shared.Cryptography.PublicKey.Notions

/-! # The scheme for juntas, in the terms of the statements

The proof shows that an encryption of 0 looks like one of 1. The statement lets the attacker choose its messages after it has
seen the key, which at most doubles its size and its advantage. -/

noncomputable section
namespace LearningDnf.Juntas
open Filter Complexity Cryptography BlockCiphers.Standard
open Pke.Cca (System)

variable {n S : ℕ} {δ ε : ℝ} {E : System (Str n) (Str n) (Str n) F2 (Str n)}

/-- The secret key is the coins of key generation. The first bit that decryption outputs says whether it accepts. -/
def toEncryption (E : System (Str n) (Str n) (Str n) F2 (Str n)) : Encryption (Str n) (Str n) F2 (Str n) where
  gen := law fun ρ => (E.key ρ, ρ)
  enc key μ := law (E.enc key μ)
  dec ρ c := if (E.dec ρ c).1 = 1 then some (E.dec ρ c).2 else none

theorem toEncryption_joined (E : System (Str n) (Str n) (Str n) F2 (Str n)) :
    Bridges.toEncryption (joined E) = toEncryption E := by
  have left {a b : ℕ} (x : Str a) (y : Str b) : Pke.left (ThreeXors.append x y) = x :=
    (congrArg Pke.left (Bridges.append_eq x y)).trans (Pke.left_append x y)
  have right {a b : ℕ} (x : Str a) (y : Str b) : Pke.right (ThreeXors.append x y) = y :=
    (congrArg Pke.right (Bridges.append_eq x y)).trans (Pke.right_append x y)
  refine congrArg₂ (Cryptography.Encryption.mk _) (funext₂ fun key μ => congrArg law (funext fun r => ?_)) (funext₂ fun ρ c => ?_)
  · exact (congrArg₂ (fun (z : Str (n + 1)) r => E.enc (Pke.left z) (Pke.right z 0) r) (left _ r) (right _ r)).trans
      (congrArg₂ (fun key (μ : Str 1) => E.enc key (μ 0) r) (left key _) (right key _))
  · exact congrArg₂ (toEncryption E).dec (left ρ c) (right ρ c)

theorem correct_toEncryption (h : E.Correct δ) : (toEncryption E).CorrectForMostKeys δ := by
  refine le_trans ((unif (Str n)).pr_mono fun ρ ⟨μ, errs⟩ => ?_) ((pr_unif_eq_pr _).ge.trans h)
  by_contra! right
  refine errs (Law.pr_eq_zero_iff.2 fun c possible => ?_)
  obtain ⟨r, rfl⟩ := mem_support_law.1 possible
  simp [toEncryption, right]

theorem hides_toEncryption (h : Hides E S ε) : (toEncryption E).Hides S ε := by
  have same (μ : F2) : ((toEncryption E).view fun _ => μ).toPke = Pke.law (view E μ) := by
    rw [← Law.toPke_law, law_prod]
    rfl
  have nonneg : 0 ≤ ε := (abs_nonneg _).trans (h _ (Pke.IsProj.const 0).hasCirc)
  intro μ μ'
  rw [← indist_iff, same, same]
  rcases F2.eq_zero_or_one μ with rfl | rfl <;> rcases F2.eq_zero_or_one μ' with rfl | rfl
  exacts [(Pke.Indist.refl _).mono le_rfl nonneg, h, Pke.Indist.symm h, (Pke.Indist.refl _).mono le_rfl nonneg]

theorem PassiveSchemeExists.encryption (h : PassiveSchemeExists) : PassiveEncryptionExists := by
  obtain ⟨P, E, time, secure⟩ := h
  obtain ⟨key, encrypt, decrypt⟩ := polyTime_joined time
  refine ⟨_, _, _, _, Bridges.isEfficient_toEncryption (E := fun t => joined (E t)) key encrypt decrypt .self, fun j => ?_⟩
  filter_upwards [secure j, secure (j + 1), eventually_ge_atTop 3] with t ⟨correct, _⟩ ⟨_, hides⟩ three_le
  have pos : 0 < t ^ j := by positivity
  have size : 2 * t ^ j + 1 ≤ t ^ (j + 1) := by rw [pow_succ]; nlinarith
  have advantage : (2 * (1 / (t ^ (j + 1) : ℕ)) : ℝ) ≤ 1 / (t ^ j : ℕ) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast Nat.le_of_succ_le size
  rw [toEncryption_joined]
  exact ⟨correct_toEncryption correct, ((hides_toEncryption hides).mono size le_rfl).cpa.mono le_rfl advantage⟩

end LearningDnf.Juntas
