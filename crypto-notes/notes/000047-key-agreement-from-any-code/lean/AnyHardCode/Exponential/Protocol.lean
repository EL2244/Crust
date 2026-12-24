import AnyHardCode.Exponential.Refutations
import AnyHardCode.Protocol.Tracks

/-! # The protocol for a fixed field (Section 12)

Alice draws `Õ(σ)` layouts and sends them, and the parties run the refutation for those that are active, at linear cost. The
protocol is secure on every code that has a false symmetry. We give its costs in terms of `h = 2^logH`, which is about `√n`. -/

noncomputable section
namespace AnyHardCode
open Complexity

/-- A soft bound can be replaced by one that is computed. -/
theorem Soft.exists_ptime {α : Type} {Ω : α → Type} {e : α → Tree} {Λ k : α → ℕ} {f : (Σ a, Ω a) → ℕ}
    (h : Soft (fun p => Λ p.1) f fun p => k p.1) (hΛ : PTime e Λ) (hk : PTime e k) (narrow : PBound e fun a => 2 ^ k a) :
    ∃ g, PTime e g ∧ Soft Λ g k ∧ ∀ p, f p ≤ g p.1 :=
  h.le.elim fun c h => ⟨fun a => (Λ a + k a + 2) ^ c * 2 ^ k a, by polytime, ⟨c, fun _ => le_rfl⟩, h⟩

/-- **Theorem 14.1, up to logarithmic factors.** A random refutation with `Õ(2^j)` rounds and `Õ(2^k)` bits gives a protocol
with `Õ(2^j)` messages and `Õ(l 2^k)` bits, if `l = Õ(2^j)` and `2 j ≤ k`. -/
theorem exists_protocol_of_costs {I : Type} [Coded I] {Ω : I → Type} [∀ x, Finite (Ω x)] [∀ x, Coded (Ω x)]
    {setup : ∀ x, Law (Ω x)} {A : (Σ x, Ω x) → Line F2} {d : ∀ p, A p ⊢ .clear F2} {Λ k : I → ℕ} (j l t : I → ℕ)
    (hΩ : Bounded enc Ω) (draw : PApprox enc setup) (fast : Derivation.Efficient (ext enc Ω) d)
    (choice : Soft Λ (fun x => width (Ω x)) k) (first : Line.Small (fun p => Λ p.1) A fun p => k p.1)
    (costs : Derivation.Costs (fun p => Λ p.1) d (fun p => j p.1) fun p => k p.1) (few : Soft Λ l j)
    (square : ∀ x, j x + j x ≤ k x) (polynomial : PBound enc fun x => 2 ^ k x)
    (numbers : PTime enc Λ ∧ PTime enc j ∧ PTime enc k ∧ PTime enc l ∧ PTime enc t) :
    ∃ (P : I → BitAgreement) (bits s : I → ℕ), IsUniform P ∧ Soft Λ (fun x => (P x).messages) j ∧ Soft Λ bits k ∧
      PBound enc s ∧ ∀ x, SendsAtMost (P x) ((l x + 1) * bits x : ℕ) ∧ (P x).error ≤ 1 / 2 ^ l x ∧
        ∀ (E : Eve) (S : ℕ) (ε : ℝ), E.HasSize S → 0 ≤ ε →
          E.advantage (P x) ≤ 1 / 2 ^ t x + (128 * (l x + 1) + 1 : ℕ) * ε +
            (setup x).pr fun ω => ¬Alike (S + s x) ε ((A ⟨x, ω⟩).write 1) ((A ⟨x, ω⟩).write 0) := by
  obtain ⟨hΛ, hj, hk, hl, ht⟩ := numbers
  obtain ⟨L, hL, softL, length⟩ := costs.length.exists_ptime hΛ hj
    (polynomial.of_le fun x => Nat.pow_le_pow_right two_pos (le_of_add_le_left (square x)))
  obtain ⟨W, hW, softW, work⟩ := ((first.soft.add costs.work).add (choice.use Sigma.fst)).exists_ptime hΛ hk polynomial
  obtain ⟨C, s, P, uniform, hs, run⟩ := exists_protocol_of_random_refutation hΩ draw fast hl ht hL hW length
    (fun p => le_of_add_le_left (work p)) fun x ω => (codeLength_le_width ω).trans (le_of_add_le_right (work ⟨x, ω⟩))
  have rounds := (softL.add few).add (.const' 1)
  exact ⟨P, _, s, uniform, (((Soft.const 2).mul' softL).add (.const' 6)).of_le fun x => (run x).1.le,
    (Soft.const C).mul' (softW.add (rounds.mul' rounds square)), hs,
    fun x => ⟨(run x).2.1.mono (Nat.cast_le.2 (le_of_eq (by ring))), (run x).2.2⟩⟩

namespace Exponential
variable (F : Type) [Field F] [Fintype F] [DecidableEq F] [Coded F]

/-- **The protocol.** It has `Õ(h^4)` messages and `Õ(l σ h^13)` bits, and is secure on every code with a false symmetry. -/
theorem exists_protocol (ℓ : ℕ) :
    ∃ (P : Input F → BitAgreement) (c : ℕ) (loss : Input F → ℕ), IsUniform P ∧ PBound enc loss ∧ ∀ a,
      (P a).messages ≤ (a.logH + 2) ^ c * 2 ^ (4 * a.logH) ∧
      SendsAtMost (P a) ((a.l + 1) * (2 * (a.σ + 1) * ((a.logH + 2) ^ c * 2 ^ (13 * a.logH))) : ℕ) ∧
      (P a).error ≤ 1 / 2 ^ a.l ∧
      ∀ (E : Eve) (d S : ℕ) (γ : ℝ), Layout.Parameters F a.n (cells a.logH) ℓ d (rarity a.logH) → 0 ≤ γ → γ < 1 →
        FalseSymmetry a.code ℓ d (S + loss a) γ → E.HasSize S → E.advantage (P a) ≤ 2 / 2 ^ (3 * a.σ) + loss a * γ := by
  obtain ⟨A, d, fast, first, costs, hides⟩ := exists_refutation (F := F) ℓ
  obtain ⟨s, hs, hidden⟩ := first_line_hides fast.source.bounded hides
  obtain ⟨P, bits, s', uniform, messages, short, hs', run⟩ := exists_protocol_of_costs (fun a : Input F => 4 * a.logH)
    Input.l (fun a => 3 * a.σ) (Input.bounded_choice ℓ) (Input.papprox_setup ℓ) fast (Input.short_choice ℓ) first costs
    (((soft_length F).pull Input.n _ fun _ => Nat.mul_le_mul_right _ (by omega)).of_le fun _ => min_le_right _ _)
    (fun _ => by omega)
    (pbound_two_pow (n := Input.n) (Fintype.card F) 8 (by by_parts) fun a => show _ ≤ 8 * (2 * a.logH) by
      have := a.logσ_le; omega)
    (by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> by_parts)
  obtain ⟨c, messages⟩ := messages.exists_le
  obtain ⟨c', short⟩ := short.exists_le fun a => by have := a.logσ_le; omega
  refine ⟨P, c + c', fun a => s' a + s a + (128 * (a.l + 1) + 1) * (a.layouts ℓ * a.alphabets), uniform,
    (hs'.add hs).add (PTime.pbound (by by_parts)), fun a => ?_⟩
  obtain ⟨sends, error, secure⟩ := run a
  refine ⟨(messages a).trans (by gcongr <;> omega), sends.mono (Nat.cast_le.2 ?_), error,
    fun E d S γ parameters nonneg less symmetry circuit => ?_⟩
  · have : 2 ^ a.logσ ≤ 2 * (a.σ + 1) := by rw [Input.logσ, pow_succ']; gcongr; exact Nat.pow_log_le_add_one 2 a.σ
    refine Nat.mul_le_mul_left _ ((short a).trans ?_)
    rw [pow_add 2, mul_left_comm]
    gcongr <;> omega
  · have advantage := secure E S ((a.layouts ℓ * a.alphabets : ℕ) * γ) circuit (by positivity)
    have unlucky := hidden a d (S + s' a) γ parameters nonneg less (symmetry.mono (by lia) le_rfl)
    have : 0 ≤ (s' a + s a : ℝ) * γ := by positivity
    refine (advantage.trans (add_le_add le_rfl unlucky)).trans ?_
    push_cast
    linarith [add_div (1 : ℝ) 1 (2 ^ (3 * a.σ))]

end Exponential

end AnyHardCode
