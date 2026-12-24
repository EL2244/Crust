import NearLinearGoldreich.Identity.Cylinders
import NearLinearGoldreich.Identity.ThreeSteps
import Foundations.Math.Sizes

/-! # Sharing any function in three steps (Lemma 13.3, as it is used)

The paper runs the protocol twice, in Lemma 13.6 and in Lemma 18.3. Both times it is run at every point of a set Ω, so that
the parties hold functions on Ω, and what matters is how complicated these become. We do the count once, for any two
measures of cost. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich
open Finset Pke

variable {Ω K : Type}

namespace Filtration
variable (F : Filtration Ω) {a : ℕ}

theorem constant (c : F2) : F.At a fun _ => c := by
  rcases F2.eq_zero_or_one c with rfl | rfl
  exacts [F.zero, F.mono F.one (Nat.zero_le a)]

theorem indicator_bit {u : Ω → F2} (h : F.At a u) (c : F2) : F.At (a + 1) fun ω => if u ω = c then 1 else 0 := by
  simp only [F2.ite_eq, add_assoc]
  exact F.add h (F.constant _)

theorem indicator [Fintype K] {u : K → Ω → F2} (h : ∀ l, F.At a (u l)) (w : K → F2) :
    F.At (Fintype.card K * (a + 1)) fun ω => if (fun l => u l ω) = w then 1 else 0 := by
  have prod := F.prod univ fun l _ => F.indicator_bit (h l) (w l)
  rwa [show ∏ l, (fun ω => if u l ω = w l then (1 : F2) else 0) = fun ω => if (fun l => u l ω) = w then 1 else 0 from
    funext fun ω => by rw [Finset.prod_apply, ← F2.prod_add_add_one]; simp only [F2.ite_eq]] at prod

/-- A polynomial of degree d in fewer than 2^j functions of cost a. -/
theorem polynomial {α : Type} [Bits α] {φ : α → F2} {d j : ℕ} (low : DegLE φ d) (few : len α < 2 ^ j) (u : Ω → α)
    (h : ∀ i, F.At a fun ω => bit i (u ω)) : F.At (d * a + j * d) fun ω => φ (u ω) := by
  classical
  have := Fintype.ofFinite (Idx α)
  obtain ⟨ψ, low, eq⟩ : ∃ ψ : (Idx α → F2) → F2, DegLE ψ d ∧ ∀ x, φ x = ψ (bits x) := by
    induction low using DegLE.induction with
    | monomial T m hT => exact ⟨_, (degLE_monom hT).mul (e := 0) (.const m), fun _ => rfl⟩
    | zero => exact ⟨_, .const 0, fun _ => rfl⟩
    | add _ _ _ _ h h' => exact let ⟨_, low, eq⟩ := h; let ⟨_, low', eq'⟩ := h'; ⟨_, low.add low', fun x => congrArg₂ (· + ·) (eq x) (eq' x)⟩
  obtain ⟨c, expand⟩ := low.exists_tuple
  rw [show (fun ω => φ (u ω)) = ∑ T, (∏ q, fun ω => (T q).elim 1 (bits (u ω))) * fun _ => c T from
    funext fun ω => by simp only [eq, expand, monVal, Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, mul_comm]]
  refine F.sum ?_ fun T => F.mono (F.mul (F.prod (a := a) univ fun q _ => ?_) (F.constant (a := 0) _)) (by simp)
  · rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, ← Nat.card_eq_fintype_card, pow_mul]
    exact Nat.pow_le_pow_left few d
  · rcases T q with _ | i
    exacts [F.constant 1, h i]

end Filtration

/-- One step of the protocol. Alice and Bob get shares of any function of hers times any one of Bob's bits η. Her
functions are measured by A before the step and by A' after it. -/
structure Step (Bob : Filtration Ω) (η : K → Ω → F2) (B b : ℕ) (A A' : Filtration Ω) : Prop where
  keeps : ∀ a g, A.At a g → A'.At a g
  shares : ∀ a g l, A.At a g → ∃ z, A'.At (B * (a + 1)) z ∧ Bob.At (a + b) (z + g * η l)

/-- The protocol of Lemma 13.3, for one bit τ of Alice's. -/
theorem share_product [Fintype K] {Bob A₀ A₁ A₂ A₃ : Filtration Ω} {τ : Ω → F2} {η : K → Ω → F2} {B b : ℕ} (large : 10 ≤ B)
    (few : Fintype.card K ≤ B) (hτ : A₀.At (B ^ 2) τ) (hη : ∀ l, Bob.At b (η l)) (first : Step Bob η B b A₀ A₁)
    (second : Step Bob η B b A₁ A₂) (third : Step Bob η B b A₂ A₃) (π : (K → F2) → F2) :
    ∃ z, A₃.At (B ^ 13) z ∧ Bob.At (B ^ 13 * (b + 1)) (z + fun ω => τ ω * π fun l => η l ω) := by
  classical
  have pow (i : ℕ) : 10 * B ^ i ≤ B ^ (i + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ large
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ : 10 * B ^ 1 ≤ B ^ 2 ∧ 10 * B ^ 2 ≤ B ^ 3 ∧ 10 * B ^ 3 ≤ B ^ 4 ∧ 10 * B ^ 4 ≤ B ^ 5 ∧
      10 * B ^ 5 ≤ B ^ 6 ∧ 10 * B ^ 6 ≤ B ^ 7 ∧ 10 * B ^ 7 ≤ B ^ 8 ∧ 10 * B ^ 8 ≤ B ^ 9 ∧ 10 * B ^ 9 ≤ B ^ 10 ∧ 10 * B ^ 10 ≤ B ^ 11 ∧
      10 * B ^ 11 ≤ B ^ 12 ∧ 10 * B ^ 12 ≤ B ^ 13 := by simp only [pow, and_self]
  have := pow_one B
  obtain ⟨PA, σ, PB, degA, degσ, degB, identity⟩ := three_steps π
  have bits : 1 + 2 * Fintype.card K + 2 * (2 ^ Fintype.card K * Fintype.card K) < 2 ^ (B + B + 3) := by
    have a := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos few) (few.trans B.lt_two_pow_self.le)
    have b := B.lt_two_pow_self.trans_le (Nat.le_mul_self _)
    rw [pow_add, pow_add]
    omega
  -- The first step shares τ η, and the second [τ = c] [z₁ = w] η.
  choose z₁ hz₁ hβ₁ using fun l => first.shares _ τ l hτ
  replace hz₁ (l) := A₁.mono (b := B ^ 4) (hz₁ l) (by linarith)
  choose z₂ hz₂ hβ₂ using fun c w l => second.shares (B ^ 6) _ l (A₁.mono (A₁.mul (A₁.indicator_bit (first.keeps _ _ hτ) c)
    (A₁.indicator hz₁ w)) (by linarith [Nat.mul_le_mul_right (B ^ 4 + 1) few]))
  have alice {φ : F2 × (K → F2) × SecondShares K → F2} (low : DegLE φ (3 * Fintype.card K + 3)) :
      A₂.At (B ^ 10) fun ω => φ (τ ω, fun l => z₁ l ω, fun c w l => z₂ c w l ω) := by
    refine A₂.mono (A₂.polynomial (a := B ^ 8) (d := 4 * B) (j := B + B + 3) (low.mono (by omega)) (by simp; omega) _ ?_) (by linarith)
    rintro (_ | ⟨l, _⟩ | ⟨c, w, l, _⟩)
    exacts [A₂.mono (second.keeps _ _ (first.keeps _ _ hτ)) (by omega), A₂.mono (second.keeps _ _ (hz₁ l)) (by omega),
      A₂.mono (hz₂ c w l) (by linarith)]
  have bob := Bob.polynomial (a := B ^ 6 + b) (d := B ^ 3) (j := B + B + 3)
    (degB.mono (by linarith [Nat.pow_le_pow_left (Nat.add_le_add_right few 2) 2])) (by simp; omega)
    (fun ω => (fun l => η l ω, fun l => z₁ l ω + τ ω * η l ω,
      fun c w l => z₂ c w l ω + (if τ ω = c then 1 else 0) * (if (fun l => z₁ l ω) = w then 1 else 0) * η l ω)) <| by
    rintro (⟨l, _⟩ | ⟨l, _⟩ | ⟨c, w, l, _⟩)
    exacts [Bob.mono (hη l) (by omega), Bob.mono (hβ₁ l) (by omega), hβ₂ c w l]
  -- The third step shares σ η.
  choose z₃ hz₃ hβ₃ using fun l => third.shares _ _ l (alice (degσ l))
  have terms := few.trans B.lt_two_pow_self.le
  refine ⟨_, A₃.mono (A₃.add (A₃.mono (third.keeps _ _ (alice degA)) (by linarith)) (A₃.sum terms hz₃)) (by linarith), ?_⟩
  have small : b ≤ B ^ 3 * b := Nat.le_mul_of_pos_left b (by omega)
  have shares := Bob.mono (b := B ^ 13 * (b + 1)) (Bob.add (a := B ^ 11 + B ^ 3 * b) (Bob.mono (Bob.sum terms hβ₃) (by omega))
    (Bob.mono bob (by linarith))) (by linarith [Nat.mul_le_mul_right b (show B ^ 3 ≤ B ^ 13 by omega)])
  refine Eq.subst (funext fun ω => ?_) shares
  simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_apply, sum_add_distrib]
  rw [identity (τ ω) (fun l => η l ω) (fun l => z₁ l ω) _ (fun c w l => z₂ c w l ω) _ (fun _ => rfl) fun _ _ _ => rfl]
  exact (by decide : ∀ a z s b : F2, z + s + b = a + z + (a + s + b)) _ _ _ _

/-- Alice and Bob hold shares v and η of at most B bits. After three steps they hold shares of any function Φ of these
bits, at a cost polynomial in B. -/
theorem share_in_three_steps [Fintype K] {Bob A₀ A₁ A₂ A₃ : Filtration Ω} {v η : K → Ω → F2} {B b : ℕ} (large : 10 ≤ B)
    (few : Fintype.card K ≤ B) (hv : ∀ l, A₀.At 1 (v l)) (hη : ∀ l, Bob.At b (η l)) (first : Step Bob η B b A₀ A₁)
    (second : Step Bob η B b A₁ A₂) (third : Step Bob η B b A₂ A₃) (Φ : (K → F2) → F2) :
    ∃ z, A₃.At (B ^ 16) z ∧ Bob.At (B ^ 16 * (b + 1)) (z + fun ω => Φ fun l => v l ω + η l ω) := by
  classical
  -- Alice's bit says whether her shares have the value o.
  have twice : Fintype.card K * (1 + 1) ≤ B ^ 2 := by rw [sq]; exact Nat.mul_le_mul few (by omega)
  choose z hz hβ using fun o : K → F2 =>
    share_product large few (A₀.mono (A₀.indicator hv o) twice) hη first second third fun x => Φ (o + x)
  have terms : Fintype.card (K → F2) ≤ 2 ^ B := by simpa using Nat.pow_le_pow_right two_pos few
  have room : B ^ 13 + B ≤ B ^ 16 := by have two : 2 ≤ B := (by omega); monomial_bound two
  refine ⟨∑ o, z o, A₃.mono (A₃.sum terms hz) room, Eq.subst (funext fun ω => ?_) (Bob.mono (Bob.sum terms hβ) ?_)⟩
  · simp only [Pi.add_apply, Finset.sum_apply, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    rfl
  · exact le_trans (by rw [add_mul]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right B b.succ_pos) _) (Nat.mul_le_mul_right _ room)

end NearLinearGoldreich
