import OneWayHelp.Definitions.Standard
import OneWayHelp.Machines.Reduces
import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic

/-!
# Changing the security parameter

A construction at the length `n` uses its ingredient at a smaller length `φ n`. The reduction is given only `φ n`, so it
has to guess `n`.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography Filter

variable {P Q : Primitive} {C : Q.Candidate → P.Candidate}

/-- Guessing the length costs a polynomial factor. -/
theorem violated_guess {u : ℕ → ℝ} {v : ℕ → ℕ → ℝ} {φ : ℕ → ℕ} {k d : ℕ} (nonneg : ∀ ℓ n, 0 ≤ v ℓ n)
    (lt : ∀ n, n < (φ n + 1) ^ k) (le : ∀ᶠ n in atTop, u n ≤ v (φ n) n + 1 / 2 ^ φ n)
    (h : Security.ordinary.Violated u d) :
    ∃ d', Security.ordinary.Violated (fun ℓ => (guessIndex ((ℓ + 1) ^ k)).ex fun n => v ℓ n) d' := by
  have grows : Tendsto φ atTop atTop := tendsto_atTop.2 fun b => (eventually_ge_atTop (b ^ k)).mono fun n large =>
    not_lt.1 fun small => (lt n).not_ge ((Nat.pow_le_pow_left small k).trans large)
  have poly : Shared.PolyBounded fun ℓ => 2 * ((ℓ + 1) ^ k) ^ d := by fun_prop
  have negligible : ∀ᶠ ℓ : ℕ in atTop, 2 * ((ℓ + 1) ^ k) ^ d ≤ 2 ^ ℓ := by growth
  obtain ⟨d', loss⟩ := Shared.polyBounded_iff_eventually.1
    (by fun_prop : Shared.PolyBounded fun ℓ => 2 * ((ℓ + 1) ^ k) ^ d * (2 * (ℓ + 1) ^ k))
  refine ⟨d', grows.frequently (Frequently.mp h ?_)⟩
  filter_upwards [le, grows.eventually negligible, grows.eventually loss, eventually_gt_atTop 0]
    with n le negligible loss pos succeeds
  have guessed := le_ex_guessIndex (φ := fun i => v (φ n) i) (fun _ => nonneg ..) ⟨n, lt n⟩
  have below := (lt n).le
  generalize ((guessIndex ((φ n + 1) ^ k)).ex fun i => v (φ n) i) = mean at guessed
  dsimp only at guessed
  generalize (φ n + 1) ^ k = r at guessed below negligible loss
  have : 0 < r := pos.trans_le below
  have first : 1 / (r : ℝ) ^ d ≤ 1 / (n : ℝ) ^ d :=
    one_div_le_one_div_of_le (by positivity) (mod_cast Nat.pow_le_pow_left below d)
  have second : (1 / 2 ^ φ n : ℝ) ≤ 1 / (2 * (r : ℝ) ^ d) :=
    one_div_le_one_div_of_le (by positivity) (mod_cast negligible)
  have half : 1 / (2 * (r : ℝ) ^ d) = 1 / (r : ℝ) ^ d / 2 := by rw [div_div, mul_comm]
  calc _ ≤ 1 / (2 * (r : ℝ) ^ d * (2 * r)) := one_div_le_one_div_of_le (by positivity) (mod_cast loss)
    _ ≤ mean := by rw [← div_div, div_le_iff₀' (by positivity)]; linarith

/-- Let `u` and `v` be the success probabilities against `P` and `Q`. It is enough to turn each deterministic adversary
at the length `n` into one at the length `φ n` that does almost as well. -/
theorem reduces_of_lengthwise (u : P.Candidate → ∀ n, P.Adversary n → ℝ) (v : Q.Candidate → ∀ ℓ, Q.Adversary ℓ → ℝ)
    (hP : ∀ x A d, P.Breaks x A d → Security.ordinary.Violated (fun n => (A n).ex (u x n)) d)
    (hQ : ∀ x A d, Security.ordinary.Violated (fun ℓ => (A ℓ).ex (v x ℓ)) d → Q.Breaks x A d)
    (nonneg : ∀ x ℓ A, 0 ≤ v x ℓ A) (S : Q.Candidate → ∀ ℓ n, P.Adversary n → Law (Q.Adversary ℓ))
    (efficient : ∀ ⦃α X Y : Type⦄ [Coded X] [Coded Y] ⦃e : α → Tree⦄ ⦃O : α → X → Y⦄ (x : α → Q.Candidate)
      (ℓ n : α → ℕ) (A : ∀ a, P.Adversary (n a)), Offers e x O → PTime e ℓ → PTime e n → Offers e A O →
      OffersRandom e (fun a => S (x a) (ℓ a) (n a) (A a)) O)
    (φ : ℕ → ℕ) {k : ℕ} (lt : ∀ n, n < (φ n + 1) ^ k)
    (works : ∀ᶠ n in atTop, ∀ x A, u (C x) n A ≤ (S x (φ n) n A).ex (v x (φ n)) + 1 / 2 ^ φ n) :
    Reduces P Q C .univ := by
  intro Ω X Y _ _ O x A hx hA
  refine ⟨fun ω ℓ => (guessIndex ((ℓ + 1) ^ k)).bind fun n => (A ω n).bind (S (x ω) ℓ n), ?_,
    fun ω d _ _ breaks => ?_⟩
  · have hℓ : PTime (fun p : Ω × ℕ => enc p.2) fun p => p.2 := PTree.self
    have hn : PTime (ext (fun p : Ω × ℕ => enc p.2) fun p => Fin ((p.2 + 1) ^ k)) fun q => q.2.val := PTree.self.snd
    obtain ⟨r, g, hr, hg, draws⟩ := hA.pull (fun q : Σ p : Ω × ℕ, Fin ((p.2 + 1) ^ k) => (q.1.1, q.2.val)) hn
    have run := efficient (fun c => x c.1.1.1) (fun c => c.1.1.2) (fun c => c.1.2.val)
      (fun c : Σ q, Str (r q) => g c.1 c.2) (hx.pull (fun c : Σ q, Str (r q) => c.1.1.1) (.const _))
      hℓ.weaken.weaken hn.weaken hg
    have coins := OPPT.unif (O := fun q => O q.1.1) (X := fun q => Str (r q))
      (e := ext (fun p : Ω × ℕ => enc p.2) fun p => Fin ((p.2 + 1) ^ k)) (by ptime)
    exact (oppt_guessIndex (O := fun p : Ω × ℕ => O p.1) (hℓ.succ.powConst k)).bind_offersRandom
      (Ω := fun p => Q.Adversary p.2) (S := fun q => (A q.1.1 q.2).bind (S (x q.1.1) q.1.2 q.2))
      ((coins.bind_offersRandom (Ω := fun q => Q.Adversary q.1.2) run).congr fun q => by
        rw [show A q.1.1 q.2 = _ from draws q]; rfl)
  · refine (violated_guess (v := fun ℓ n => (A ω n).ex fun B => (S (x ω) ℓ n B).ex (v (x ω) ℓ))
      (fun _ _ => Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ (nonneg _ _)) lt (works.mono fun n works => ?_)
      (hP _ _ _ breaks)).imp (hQ _ _)
    exact ((A ω n).ex_mono (works (x ω))).trans_eq (by rw [Law.ex_add, Law.ex_const])

end OneWayHelp
