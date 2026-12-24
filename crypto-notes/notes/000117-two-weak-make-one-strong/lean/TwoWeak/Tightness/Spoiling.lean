import TwoWeak.Background.Negligible
import TwoWeak.Models.UniformTests
import TwoWeak.Tightness.BadBlocks
import Shared.LinearAlgebra.Estimates

/-!
# Spoiling a pseudorandom family

This is the example of Section 6.4. With probability `ε`, a pseudorandom member is replaced by a trivial one. The result is
`ε`-pseudorandom, and with probability `εᵐ` all the factors of a product are trivial.
-/

noncomputable section
namespace TwoWeak.Tightness
open Complexity Cryptography
variable {Name : Type} {G : ℕ → Type} {A : ∀ κ, Access Name (G κ)} {n m : ℕ → ℕ} {ε : ℕ → ℝ} {p : ∀ κ, G κ → ℝ}

namespace BadBlocks
variable (B : BadBlocks n ε) (trivial : ∀ κ, G κ) (F : Family G)

/-- The key has one more block. If that block is bad, the member is the trivial one. -/
@[reducible] def spoil : Family G where
  Key κ := Block (n κ) × F.Key κ
  member κ K := if B.bad κ K.1 then trivial κ else F.member κ K.2

/-- All `m` factors are trivial if all their extra blocks are bad. -/
theorem share_pow_le (κ m : ℕ) {f : (Fin m → G κ) → ℝ} (nonneg : ∀ g, 0 ≤ f g) (accepts : (f fun _ => trivial κ) = 1) :
    (unif _).pr (B.bad κ ·) ^ m ≤ (unif _).ex fun K : Fin m → _ => f fun j => (B.spoil trivial F).member κ (K j) := by
  refine le_of_eq_of_le ?_ (Law.pr_le_ex _ (E := fun K => ∀ j, B.bad κ (K j).1) (fun _ => nonneg _)
    fun K bad => by simp [bad, accepts])
  rw [unif_pi fun _ : Fin m => Block (n κ) × F.Key κ, Law.pr_pi_forall _ fun _ (K : Block (n κ) × F.Key κ) => B.bad κ K.1]
  rw [Finset.prod_const, Finset.card_fin, ← pr_unif_comp ((law_fst (Ξ := F.Key κ) fun u => u).trans law_id) (B.bad κ ·)]

variable {F}

theorem spoil_secure [Coded Name] [∀ κ, Group (G κ)] [∀ κ, TopologicalSpace (G κ)] (lawful : ∀ κ, (A κ).IsLawful)
    {setting : Setting} (strong : F.IsPseudorandom A setting 0) (p) (test : IsEfficientTest A setting p) :
    (B.spoil trivial F).advantage A p ≲ ε := by
  obtain ⟨δ, small, secure⟩ := strong.secure p test
  obtain ⟨_, -, test⟩ := test.nonUniform
  refine ⟨δ, small, fun κ => ?_⟩
  have range := (test κ).mem_Icc (lawful κ).unitary
  have mean_nonneg := (lawful κ).mean.const_le ((test κ).continuous (lawful κ)) fun g => (range g).1
  have mean_le := (lawful κ).mean.le_const ((test κ).continuous (lawful κ)) fun g => (range g).2
  obtain ⟨e, share, nonneg, le_one⟩ : ∃ e, (unif _).pr (B.bad κ ·) = e ∧ 0 ≤ e ∧ e ≤ 1 :=
    ⟨_, rfl, Law.pr_nonneg .., Law.pr_le_one ..⟩
  have mixture : (law ((B.spoil trivial F).member κ)).ex (p κ) = e * p κ (trivial κ) + (1 - e) * (law (F.member κ)).ex (p κ) := by
    rw [← share, ← Law.ex_ite]
    exact (ex_unif_pair _).trans (Law.ex_congr _ fun u => by by_cases bad : B.bad κ u <;> simp [bad])
  calc (B.spoil trivial F).advantage A p κ
      = |e * (p κ (trivial κ) - (A κ).mean (p κ)) + (1 - e) * ((law (F.member κ)).ex (p κ) - (A κ).mean (p κ))| :=
        congrArg abs (by rw [mixture]; ring)
    _ ≤ e * |p κ (trivial κ) - (A κ).mean (p κ)| + (1 - e) * F.advantage A p κ :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg nonneg, abs_of_nonneg (sub_nonneg.2 le_one)]; rfl)
    _ ≤ e + F.advantage A p κ :=
        add_le_add (mul_le_of_le_one_right nonneg (abs_sub_le_of_nonneg_of_le (range _).1 (range _).2 mean_nonneg mean_le))
          (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
    _ ≤ ε κ + δ κ := add_le_add (share.ge.trans (B.share_le κ)) (by simpa using secure κ)

/-- A distinguisher that accepts whenever all factors are trivial, and almost never accepts a uniform element, attains `εᵐ`. -/
theorem pow_le_advantage (params : Parameters n m ε) (accepts : ∀ κ, (unif _).pr (B.bad κ ·) ^ m κ ≤ (law (F.member κ)).ex (p κ))
    (rejects : (fun κ => (A κ).mean (p κ)) ≲ 0) : (fun κ => ε κ ^ m κ) ≲ F.advantage A p := by
  obtain ⟨δ, small, rejects⟩ := rejects
  have tiny := params.blockLength.negligible
  refine ⟨_, ((tiny.add tiny).poly_mul (polyBounded_of_pbound params.m_polyTime.ptime.pbound)).add small, fun κ => ?_⟩
  have rounding := (le_abs_self _).trans <|
    Real.abs_pow_sub_pow_le_mul ((abs_of_nonneg (params.ε_nonneg κ)).trans_le (params.ε_le_one κ))
      ((abs_of_nonneg ((unif _).pr_nonneg (B.bad κ ·))).trans_le (Law.pr_le_one ..)) (m κ)
  rw [abs_of_nonneg (sub_nonneg.2 (B.share_le κ))] at rounding
  have gap : _ ≤ F.advantage A p κ := le_abs_self _
  linarith [accepts κ, (rejects κ).trans_eq (zero_add _),
    mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 (B.le_share κ)) (Nat.cast_nonneg (m κ))]

end BadBlocks

end TwoWeak.Tightness
