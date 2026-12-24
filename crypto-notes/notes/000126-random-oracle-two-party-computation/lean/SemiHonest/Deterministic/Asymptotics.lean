import Shared.Cryptography.Asymptotics
import SemiHonest.Background.Diagonal
import SemiHonest.Background.Security
import SemiHonest.Deterministic.Removal

/-!
# From Theorem 8.2 to negligible errors

For each `c`, the hypothesis of the theorem holds with `δ = κ⁻ᶜ` for all large `κ`. Where it does not hold at all, the parties
simply exchange their inputs.
-/

noncomputable section
namespace SemiHonest.Deterministic
open Cryptography Shared Filter Communication.Protocol

/-- Any two functions can be computed, with no privacy, by exchanging the inputs. -/
theorem Fits.exists_exchange {X Y OA OB : Type} {n : ℕ} (fits : Fits X Y n) (dom) (fA : X → Y → OA) (fB : X → Y → OB) :
    ∃ Q : Protocol X Y OA OB, Q.NoOracle ∧ Q.Correct dom fA fB 0 ∧ Q.Private dom fA fB 0 1 ∧ Q.SendsAtMost (4 * n + 1 : ℕ) := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, -, hX, hY⟩ := fits
  have code (X : Type) [Finite X] [Nonempty X] (h : Nat.card X ≤ 2 ^ n) :
      ∃ (write : X → ℕ) (read : ℕ → X), ∀ x, read (write x % 2 ^ n) = x := by
    let e := Finite.equivFin X
    obtain ⟨read, inverse⟩ := (Fin.val_injective.comp e.injective).hasLeftInverse
    exact ⟨fun x => e x, read, fun x => by rw [Nat.mod_eq_of_lt ((e x).isLt.trans_le h)]; exact inverse x⟩
  obtain ⟨writeX, readX, eX⟩ := code X hX
  obtain ⟨writeY, readY, eY⟩ := code Y hY
  let T : Tree X Y (X × Y) := (Communication.Protocol.announce writeX n).bind fun a =>
    (Communication.Protocol.announce writeY n).swap.bind fun b => .output (readX a, readY b)
  have cost : T.cost ≤ n + n := by
    refine (cost_bind_le _ (c := n) fun a => ?_).trans (by grw [cost_announce_le])
    grw [cost_bind_le _ (c := 0) fun b => le_rfl, cost_swap, cost_announce_le, add_zero]
  obtain ⟨Q, no, correct, -, sends⟩ := exists_of_trees (dom := .univ) (f := Prod.mk) (b := 0) (fun _ => T) (fun _ => cost)
    (by simp [T, eX, eY, run]) fun _ _ _ _ => Law.pr_le_one _ _
  refine ⟨relabel Q (fun _ e => fA e.1 e.2) fun _ e => fB e.1 e.2, no, fun x y _ => ?_,
    ⟨by intros; exact .one, by intros; exact .one⟩, sends.mono (Nat.cast_le.2 (by omega))⟩
  rw [execute_relabel, Law.pr_map]
  exact (Law.pr_mono _ fun e wrong right => wrong (by simp [right])).trans (correct x y trivial)

variable {X Y OA OB : ℕ → Type} {dom : ∀ κ, Set (X κ × Y κ)} {fA : ∀ κ, X κ → Y κ → OA κ} {fB : ∀ κ, X κ → Y κ → OB κ}
  {P : ∀ κ, Protocol (X κ) (Y κ) (OA κ) (OB κ)}

theorem exists_fits (hX : Long X) (hY : Long Y) : ∃ n, PolyBounded n ∧ ∀ κ, Fits (X κ) (Y κ) (n κ) := by
  refine ⟨_, (hX.2.add hY.2).succ, fun κ => ⟨⟨(hX.1 κ).1, (hY.1 κ).1⟩, ⟨(hX.1 κ).2, (hY.1 κ).2⟩, Nat.succ_pos _, ?_, ?_⟩⟩ <;>
    exact (Nat.lt_pow_succ_log_self (b := 2) (by omega) _).le.trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem _root_.SemiHonest.ComputesPrivately.of_performs (h : Performs P fun κ => evaluation (fA κ) (fB κ)) :
    ComputesPrivately P (fun _ => .univ) fA fB where
  cost := h.1
  correct := (h.2 _ (.const 0)).imp fun _ h => ⟨h.1, fun κ => (h.2 κ).toCorrect⟩
  privacy T hT := let ⟨δ, small, secure⟩ := h.2 T hT
    ⟨fun κ => 2 * δ κ, by simpa using small.poly_mul (.const 2), fun κ => (secure κ).toPrivate⟩

/-- Negligible errors are eventually below the inverse of any polynomial `K`. -/
theorem _root_.SemiHonest.ComputesPrivately.eventually (h : ComputesPrivately P dom fA fB) {K : ℕ → ℕ} (hK : PolyBounded K) :
    ∀ᶠ κ in atTop, ∃ k, Computes (P κ) (dom κ) (fA κ) (fB κ) k (K κ + 1 : ℕ) := by
  obtain ⟨⟨-, -, k, hk, few⟩, ⟨ε, hε, correct⟩, privacy⟩ := h
  obtain ⟨ε', hε', privacy⟩ := privacy _ ((hk.succ.pow 2).mul hK.succ)
  have below {ε} (h : Negligible ε) : ∀ᶠ κ in atTop, ε κ ≤ 1 / (K κ + 1 : ℕ) := by
    filter_upwards [(h.poly_mul hK.succ).abs_le_inv_pow 0] with κ h
    exact (le_div_iff₀' (by positivity)).2 ((le_abs_self _).trans (h.trans (by simp)))
  filter_upwards [below hε, below hε'] with κ le le'
  refine ⟨k κ + 1, Nat.succ_pos _, (few κ).mono (by omega),
    (correct κ).mono le, (privacy κ).mono (Nat.floor_le_of_le (by simp)) le'⟩

theorem asymptotically_of_removable {C : ℕ} {n : ℕ → ℕ} (hn : PolyBounded n) (fits : ∀ κ, Fits (X κ) (Y κ) (n κ))
    (removable : ∀ κ, Removable C (n κ) (dom κ) (fA κ) (fB κ)) : OracleRemovableAsymptotically dom fA fB := by
  intro P h
  have rounds := h.cost.1
  let bits (κ) := 70000 * (n κ * (P κ).messages ^ 2) + 4 * κ
  suffices ∃ δ, Negligible δ ∧ ∀ κ, ∃ Q : Protocol (X κ) (Y κ) (OA κ) (OB κ), Q.NoOracle ∧
      Q.Correct (dom κ) (fA κ) (fB κ) 0 ∧ Q.Private (dom κ) (fA κ) (fB κ) 0 (δ κ) ∧ Q.SendsAtMost (bits κ) by
    obtain ⟨δ, small, h⟩ := this
    choose Q no correct privacy sends using h
    exact ⟨Q, bits, δ, by fun_prop, small, fun κ => ⟨no κ, sends κ, correct κ, privacy κ⟩⟩
  refine exists_negligible (Achieves := fun κ δ => ∃ Q : Protocol (X κ) (Y κ) (OA κ) (OB κ), Q.NoOracle ∧
    Q.Correct (dom κ) (fA κ) (fB κ) 0 ∧ Q.Private (dom κ) (fA κ) (fB κ) 0 δ ∧ Q.SendsAtMost (bits κ)) (fun κ => ?_) fun c => ?_
  · obtain ⟨Q, no, correct, privacy, sends⟩ := (fits κ).exists_exchange (dom κ) (fA κ) (fB κ)
    have := Nat.le_mul_of_pos_right (n κ) (Nat.pow_pos (n := 2) (P κ).messages_pos)
    have := (fits κ).one_le
    exact ⟨1, zero_le_one, Q, no, correct, privacy, sends.mono (Nat.cast_le.2 (by simp only [bits]; omega))⟩
  · filter_upwards [h.eventually (K := fun κ => (2 * n κ * (P κ).messages * κ ^ (c + 1)) ^ C) (by fun_prop),
      Negligible.inv_two_pow.abs_le_inv_pow (c + 1), eventually_ge_atTop 2] with κ ⟨k, computes⟩ fine large
    have : (1 : ℝ) < κ ^ (c + 1) := one_lt_pow₀ (by exact_mod_cast large) c.succ_ne_zero
    refine removable κ (P κ) k κ _ _ (by positivity) ((div_lt_one (by linarith)).2 this)
      ((div_le_iff₀ (by positivity)).1 ((le_abs_self _).trans fine)) ?_ computes
    push_cast
    rw [div_div_eq_mul_div, div_one]
    exact le_add_of_nonneg_right zero_le_one

end SemiHonest.Deterministic
