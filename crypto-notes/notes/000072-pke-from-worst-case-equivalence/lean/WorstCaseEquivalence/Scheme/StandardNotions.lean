import WorstCaseEquivalence.Scheme.FairCoins
import Shared.Cryptography.Basic
import Shared.Complexity.Circuit.OnBits

/-!
# From the paper's notion of security to those of the shared library

The library's chosen-plaintext attacker is a special case of the paper's: it is deterministic, and remembers the public key. The
library's claim that encryption exists is about a scheme for one bit that runs on fair coins.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography Filter Scheme

theorem Secure.cpa {n S : ℕ} {s : ℝ} (secure : Secure n s) (small : 2 * S ≤ (2 : ℝ) ^ s) : (scheme n).CPA S (2 * 2 ^ (-s)) := by
  intro μ μ' hμ hμ' D hD
  obtain ⟨D', hD', same⟩ := hD.exists_on_bits
  let number := Finite.equivFin (Idx (PublicKey n))
  let message (b : F2) := if b = 0 then μ else μ'
  let A : Attacker n := ⟨len (PublicKey n), fun pk => .pure (fun b => message b pk, fun i => bit (number.symm i) pk),
    fun p => .pure (D' (Sum.elim (fun i => p.1 (number i)) fun i => bit i p.2) ())⟩
  have size : A.HasSize (2 * S) := by
    constructor <;> refine hasRandomCirc_pure ?_
    · refine ((HasCirc.pi_const (s := S) fun b => ?_).prodMk (t := 0) (IsProj.hasCirc ?_)).mono (by simp)
      · dsimp only [message]
        split_ifs <;> assumption
      · exact fun i => .inl ⟨number.symm i.1, rfl⟩
    · refine ((IsProj.comp_circ (g := fun v : Idx F2 → F2 => v ()) (by fun_prop) hD').comp_proj ?_).mono (by omega)
      rintro ⟨i | i, _⟩
      exacts [.inl ⟨.inl ⟨number i, ()⟩, rfl⟩, .inl ⟨.inr i, rfl⟩]
  have le : 2 * S ≤ ⌊(2 : ℝ) ^ s⌋₊ := Nat.le_floor (by exact_mod_cast small)
  have guess (pk : PublicKey n) (c : Ciphertext n) : D' (Sum.elim (fun i => bit i pk) fun i => bit i c) () = D (pk, c) := by
    refine Eq.trans (congrArg (D' · ()) (funext ?_)) (congrFun (same (pk, c)) ())
    rintro (i | i) <;> rfl
  have success : A.success (scheme n) = (1 - ((scheme n).view μ).pr (D · = 1) + ((scheme n).view μ').pr (D · = 1)) / 2 := by
    simp only [Attacker.success, A, Law.ex_pure, Equiv.symm_apply_apply, guess, ex_unif_F2, pr_bit_zero, message, ite_true,
      one_ne_zero, ite_false, Law.ex_div_const, Law.ex_add, Law.ex_sub, Law.ex_const]
    rfl
  have := abs_lt.1 (secure A ⟨size.1.mono le, size.2.mono le⟩)
  exact abs_le.2 ⟨by linarith [this.2], by linarith [this.1]⟩

/-- Encrypt a bit by repeating it `n` times, with the implementation that uses fair coins. -/
theorem encryptionExists_of_cpa (secure : Polynomially fun n => (scheme n).CPA) : EncryptionExists Polynomially := by
  obtain ⟨E, fast, close⟩ := scheme_is_efficient
  refine .of_scheme (E := fun n => ⟨(E n).gen, fun pk b => (E n).enc pk fun _ => b,
    fun sk c => some (if (E n).dec sk c = some (fun _ => 0) then 0 else 1)⟩)
    ⟨fast.gen, by efficient [fast.enc.call₂], by efficient [fast.dec.call₂]⟩ fun c => ?_
  have small : ∀ᶠ n : ℕ in atTop, 4 * (1 / 2 ^ n ^ 3) + 1 / (n ^ (c + 1) : ℕ) ≤ (1 / (n ^ c : ℕ) : ℝ) := by
    simp only [one_div_two_pow_eq_rpow]
    growth
  filter_upwards [secure (c + 1), small, eventually_gt_atTop 0] with n secure small pos
  obtain ⟨gen, enc, -, correct, -⟩ := close n
  refine ⟨fun b => ?_, fun b b' => ?_⟩
  · refine le_trans (Law.ex_mono _ fun keys => Law.pr_mono _ fun x => mt fun right => ?_)
      ((correct fun _ => b).trans (by positivity))
    have : Nonempty (Fin n) := ⟨⟨0, pos⟩⟩
    simp only [right, Option.some.injEq, funext_iff, forall_const]
    exact (by decide : ∀ b : F2, (if b = 0 then 0 else 1) = b) b
  · have view (μ : Str n) : Close (1 / 2 ^ n ^ 3 + 1 / 2 ^ n ^ 3) ((E n).view fun _ => μ) ((scheme n).view fun _ => μ) :=
      gen.bind_bind fun keys => (enc keys.1 μ).map _
    have hidden := secure (fun _ _ => b) (fun _ _ => b') (IsProj.const _).hasCirc (IsProj.const _).hasCirc
    exact (((view _).indist.trans hidden).trans (view _).symm.indist).mono (Nat.pow_le_pow_right pos c.le_succ) (by linarith)

end WorstCaseEquivalence
