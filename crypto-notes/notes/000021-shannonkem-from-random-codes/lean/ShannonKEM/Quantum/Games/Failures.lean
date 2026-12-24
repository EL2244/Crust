import ShannonKEM.Quantum.Chain.Streams
import ShannonKEM.Quantum.Chain.TotalLoad
import ShannonKEM.Quantum.Facts.Statements
import ShannonKEM.Quantum.Games.Views
/-!
# Decapsulation without the secret key

The recipient and a search over all messages give the same answer, unless the attacker submits the
encryption of a point that fails to decrypt. Give one point a failing stream. Without that stream she
would almost never submit its ciphertext, so by the lemma on the chain she seldom does with it, in
proportion to her queries for this point. Each query has only one point, so these bounds add up to the
failure probability times the effective number of her queries.
-/
set_option exponentiation.threshold 2000
noncomputable section
namespace ShannonKEM.KEM.Chain
open Classical Sum Params Reprogramming
variable {L : QuantumLevel} {S : ℕ} {r : Resources} (X : L.params.Implementation)
  (sk : L.params.SecretKey) (xs : Fin S → L.params.Point)

/-- With the stream `c`, the point `x` fails to decrypt, and it is not the point of a challenge. -/
def Fails (H : L.params.Hash) (x : L.params.Point) (c : Bits (CoinPosition L.params)) : Prop :=
  X.decrypt H sk (encryptFrom H (publicKey H sk) x c) ≠ x ∘ inr ∧ ∀ s, xs s ≠ x

/-- The query that submits the ciphertext of `x` for the stream `c`. -/
def submits (H : L.params.Hash) (x : L.params.Point) (c : Bits (CoinPosition L.params)) :
    L.queries.QuerySet
  | .hash, _ => False
  | .decaps, ct => encryptFrom H (publicKey H sk) x c = X.relabel (publicKey H sk) ct

/-- The stage of the game with the search. -/
abbrev searchStage (H : L.params.Hash) : L.params.Stage S := simulatedStage H (publicKey H sk) sk.ζ xs

theorem recover_eq_search (H : L.params.Hash) (ct : L.params.Ciphertext)
    (h : ∀ x, encrypt H (publicKey H sk) x = ct → X.decrypt H sk ct = x ∘ inr) :
    X.recover H sk ct = recoverBySearch H (publicKey H sk) ct := by
  unfold recoverBySearch
  generalize found : List.find? _ _ = result
  cases result with
  | none =>
    exact ite_eq_right (by simpa using List.find?_eq_none.1 found (X.decrypt H sk ct) (by simp))
  | some μ =>
    have valid := of_decide_eq_true (List.find?_some found :)
    simp only [Implementation.recover, h _ valid]
    exact ite_eq_left valid

variable (hL : L.IsSpecified) {E : QuantumProgram (L.queries.flagged 3) (L.params.Challenge S) Unit}
  (final : L.params.Hash) (focus : Focus S)
include hL

/-- The two games are identical until a failing ciphertext is submitted. -/
theorem difference_le_submissions (H : L.params.Hash) (input) :
    |E.accepts ((X.realStage H sk xs).flaggedOracles X final focus) input -
      E.accepts ((searchStage sk xs H).flaggedOracles X final focus) input| ≤
    ∑ x, oneIf (Fails X sk xs H x (getCoins sk.seed x H)) *
      E.reaches ((searchStage sk xs H).flaggedOracles X final focus)
        (submits X sk H x (getCoins sk.seed x H)) input := by
  have same : (searchStage sk xs H).SameChallenges (X.realStage H sk xs) := rfl
  let bad (x) : L.queries.QuerySet := fun k q =>
    Fails X sk xs H x (getCoins sk.seed x H) ∧ submits X sk H x (getCoins sk.seed x H) k q
  refine (E.abs_accepts_sub_le_reaches (bad := fun k q => ∃ x, bad x k q) input
    (funext fun q => same.hash_eq X final focus rfl) ?_).trans
    ((E.reaches_le_sum _ input bad fun _ _ => id).trans (Finset.sum_le_sum fun x _ => ?_))
  · rintro (_ | _) q fine
    · exact same.hash_eq X final focus rfl
    refine same.decaps_eq X final focus fun new => recover_eq_search X sk H _ fun x valid => ?_
    have eq := (encryptWith_eq (sizes hL) ..).symm.trans valid
    exact by_contra fun wrong => fine
      ⟨x, ⟨fun right => wrong (eq ▸ right), fun s e => new s (by rw [← valid, ← e]; rfl)⟩, eq⟩
  · by_cases fails : Fails X sk xs H x (getCoins sk.seed x H)
    · rw [oneIf_pos fails, one_mul, show bad x = _ from funext fun _ => funext fun _ =>
        propext (and_iff_right fails)]
    · rw [oneIf_neg fails, zero_mul]
      simpa using E.reaches_le_sum (bad := bad x) ((searchStage sk xs H).flaggedOracles X final focus)
        input Fin.elim0 fun _ _ h => (fails h.1).elim

variable (hE : E.Within r) (real : Bool) (random : Fin S → Bits (Fin L.params.keyLength))
include hE

/-- The chance of submitting the failing ciphertext of one point. -/
theorem submission_le_load (x : L.params.Point) :
    (unif L.params.Hash).ex (fun H => oneIf (Fails X sk xs H x (getCoins sk.seed x H)) *
      E.reaches ((searchStage sk xs H).flaggedOracles X final focus)
        (submits X sk H x (getCoins sk.seed x H)) ((searchStage sk xs H).inputWith X final real random)) ≤
    (unif L.params.Hash).ex fun H => 2 * (unif _).ex fun c => oneIf (Fails X sk xs H x c) *
      E.load ((searchStage sk xs H).flaggedOracles X final focus) (layerFactor r L.params.κ)
        (fun k q => pointWeight x k q + 2 ^ 17 * oneIf (submits X sk H x c k q))
        ((searchStage sk xs H).inputWith X final real random) := by
  by_cases other : ∀ s, xs s ≠ x
  swap
  · have never (H c) : oneIf (Fails X sk xs H x c) = 0 := oneIf_neg fun h => other h.2
    simp only [never, zero_mul, Law.ex_const, mul_zero, le_refl]
  have size := sizes hL
  have := size.chain
  have same {H H'} (h : SameOff x H H') : (searchStage sk xs H).SameChallenges (searchStage sk xs H') := by
    simp only [Stage.SameChallenges, searchStage, simulatedStage, publicKey_congr (h.agree 1),
      h.encrypt_eq (other _), h.preKey_eq (other _)]
  have blind (c H H') (h : SameOff x H H') : (Fails X sk xs H' x c ↔ Fails X sk xs H x c) ∧
      (searchStage sk xs H').inputWith X final real random =
        (searchStage sk xs H).inputWith X final real random ∧
      submits X sk H' x c = submits X sk H x c := by
    refine ⟨?_, (same h).input_eq .., funext fun k => funext fun q => ?_⟩
    · rw [Fails, X.decrypt_congr (h.agree 1) (h.agree 2), encryptFrom_congr (h.agree 1) (h.agree 2),
        publicKey_congr (h.agree 1), Fails]
    · cases k <;>
        simp only [submits, encryptFrom_congr (h.agree 1) (h.agree 2), publicKey_congr (h.agree 1)]
  rw [ex_redraw (isPart_coins size sk.seed x), Law.ex_const_mul, (unif L.params.Hash).ex_comm,
    ← Law.ex_const_mul]
  refine Law.ex_mono _ fun c => le_trans (le_of_eq (Law.ex_congr _ fun H => ?_))
    (reaches_hidden (seed := sk.seed) size.short hE (blind c)
      (O₁ := fun H => (searchStage sk xs (setCoins sk.seed x H c)).flaggedOracles X final focus)
      fun H => ?_)
  · simp only [(isPart_coins size sk.seed x).get_set, blind c H _ sameOff_setCoins]
  have both {H'} (h : SameOff x H H') : SameOff x (setCoins sk.seed x H c) H' :=
    fun q hq => (sameOff_setCoins q hq).symm.trans (h q hq)
  refine ⟨fun H' h q eq outside _ => (same (both h)).hash_eq X final focus
    (eq.trans (setCoins_of_not_inStream outside).symm), fun ct new =>
    ⟨tagEnd (X.relabel (publicKey H sk) ct), fun H' h tag =>
      (same (both h)).decaps_eq X final focus fun _ => ?_⟩⟩
  simp only [searchStage, simulatedStage, publicKey_congr (h.agree 1),
    publicKey_congr (sameOff_setCoins.agree 1)]
  exact (h.recover_eq (encrypt_ne (pk := publicKey H sk) (seed := sk.seed) rfl tag)).trans
    (sameOff_setCoins.recover_eq fun e => new ((encrypt_setCoins size rfl).symm.trans e)).symm

omit hE in
/-- Summed over all points, a query weighs about the failure probability `p`. -/
theorem sum_weights_le (H : L.params.Hash) {p : ℝ} (hp : ∀ x, X.failureRate (2 ^ 40) H sk x ≤ p) (k q) :
    ∑ x, (unif _).ex (fun c => oneIf (Fails X sk xs H x c) *
      (pointWeight x k q + 2 ^ 17 * oneIf (submits X sk H x c k q))) ≤
    (p + 1 / 2 ^ 300) * (2001 / 1000 * (1 / L.params.κ)) := by
  have size := sizes hL
  have := size.chain
  have length := le_inv_length size.short
  have p0 : 0 ≤ p := (Law.pr_nonneg ..).trans (hp 0)
  have fails (x) : (unif _).pr (Fails X sk xs H x) ≤ p := by
    have small (a : CoinPosition L.params) : position a / 1088 < 2 ^ 40 ∧ position a % 1088 < 1088 := by
      have := position_lt a; have := size.sender; omega
    rw [← pr_unif_comp (law_read (place := fun a => (Fin.mk _ (small a).1, Fin.mk _ (small a).2))
      fun a b h => position_injective (by simp only [Prod.mk.injEq, Fin.mk.injEq] at h; omega))]
    refine (Law.pr_mono _ fun c h => ?_).trans (hp x)
    simpa only [encryptWith_eq size, flat, dite_eq_left (small _)] using h.1
  have submitted (x) : (unif _).pr (submits X sk H x · k q) ≤ 1 / 2 ^ 1856 := by
    cases k
    · exact (Law.pr_false _).trans_le (by positivity)
    have tags := law_restrict (Ω := Bit) (e := fun i => (inr (inl i) : CoinPosition L.params))
      fun _ _ e => inl.inj (inr.inj e)
    exact le_trans (Law.pr_mono _ fun c h => by exact congrArg tagOf h)
      ((pr_unif_comp tags (· = tagOf (X.relabel (publicKey H sk) q))).trans_le
        (pr_bits_le fun _ _ a b => a.trans b.symm))
  have each (x) : (unif _).ex (fun c => oneIf (Fails X sk xs H x c) *
      (pointWeight x k q + 2 ^ 17 * oneIf (submits X sk H x c k q))) ≤
      p * pointWeight x k q + 2 ^ 17 * (1 / 2 ^ 1856) := by
    simp only [mul_add, Law.ex_add, Law.ex_mul_const]
    refine add_le_add (mul_le_mul_of_nonneg_right (fails x) (pointWeight_nonneg x k q))
      ((Law.ex_mono _ fun c => mul_le_of_le_one_left (mul_nonneg (by norm_num) (oneIf_nonneg _))
        (oneIf_le_one _)).trans ?_)
    rw [Law.ex_const_mul]
    exact mul_le_mul_of_nonneg_left (submitted x) (by norm_num)
  have points : (Fintype.card L.params.Point : ℝ) ≤ 2 ^ 520 := by
    rw [show Fintype.card L.params.Point = 2 ^ (256 + L.params.m) by simp, Nat.cast_pow]
    exact pow_le_pow_right₀ (by norm_num) (by have := size.m_le; omega)
  have total : ∑ x, pointWeight x k q ≤ 2001 / 1000 * (1 / L.params.κ : ℝ) := by
    cases k
    · simp only [pointWeight, ← Finset.mul_sum]
      exact mul_le_of_le_one_right (by linarith) (sum_oneIf_le_one fun _ _ a b => a.symm.trans b)
    · simp only [pointWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith
  refine (Finset.sum_le_sum fun x _ => each x).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left total p0]

/-- For a fixed key, whose failure probability is at most `p H`. -/
theorem difference_le {p : L.params.Hash → ℝ} (hp : ∀ H x, X.failureRate (2 ^ 40) H sk x ≤ p H) :
    (unif L.params.Hash).ex (fun H =>
      |E.accepts ((X.realStage H sk xs).flaggedOracles X final focus)
          ((searchStage sk xs H).inputWith X final real random) -
        E.accepts ((searchStage sk xs H).flaggedOracles X final focus)
          ((searchStage sk xs H).inputWith X final real random)|) ≤
    (unif L.params.Hash).ex fun H => (p H + 1 / 2 ^ 300) * r.chainWork L.params.κ := by
  refine (Law.ex_mono _ fun H => difference_le_submissions X sk xs hL final focus H _).trans ?_
  rw [Law.ex_sum]
  refine (Finset.sum_le_sum fun x _ => submission_le_load X sk xs hL final focus hE real random x).trans ?_
  rw [← Law.ex_sum]
  refine Law.ex_mono _ fun H => ?_
  rw [← Finset.mul_sum]
  refine le_trans (le_of_eq (congrArg (2 * ·) ?_)) (load_le_chainWork hE hL
    (add_nonneg ((Law.pr_nonneg ..).trans (hp H 0)) (by positivity))
    (sum_weights_le X sk xs hL H (hp H)) ((searchStage sk xs H).flaggedOracles X final focus)
    ((searchStage sk xs H).inputWith X final real random))
  simp only [← E.load_const_mul, E.ex_load, E.sum_load]

end Chain

open Params in
/-- **Failing ciphertexts are not found**, so decapsulation can do without the secret key. -/
theorem failures_are_not_found {L : QuantumLevel} {S : ℕ} {r : Resources} {f : L.Observer S}
    (hL : L.IsSpecified) (facts : L.Facts) (X : L.params.Implementation) (hf : IsProgramWithin r f)
    (focus : Focus S) (real : Bool) :
    |X.freshKeyGame (play X f focus real) - simulatedGame (play X f focus real)| ≤
      2 ^ 10 * r.chainWork L.params.κ / 2 ^ L.lam := by
  obtain ⟨E, hE, same⟩ := hf
  refine Law.abs_ex_sub_le_const _ fun seed => Law.abs_ex_sub_le_const _ fun ζ =>
    Law.abs_ex_sub_le_const _ fun xs => ?_
  obtain ⟨p, worst, -, rare⟩ := facts.failures X seed ζ (2 ^ 40) (by
    have := (Chain.sizes hL).sender; omega)
  refine (Law.abs_ex_sub_le _ (e := fun e => (unif L.params.Hash).ex fun H =>
    (p e H + 1 / 2 ^ 300) * r.chainWork L.params.κ) fun e => ?_).trans ?_
  · have view (st) : play X f focus real st = (unif _).ex fun final => (unif _).ex fun random =>
        E.accepts (Stage.flaggedOracles X st final focus) (Stage.inputWith X st final real random) := by
      simp only [play, same, Stage.flaggedOracles, Stage.inputWith]
    have input (H sk final) := Stage.SameChallenges.input_eq X final
      (st := simulatedStage H (publicKey H sk) sk.ζ xs) (st' := X.realStage H sk xs) rfl
    simp only [view, input]
    refine (Law.abs_ex_sub_le _ fun H => Law.abs_ex_sub_le _ fun final =>
      Law.abs_ex_sub_le _ fun random => le_rfl).trans ?_
    rw [Law.ex_comm]
    refine Law.ex_le_const _ fun final => ?_
    rw [Law.ex_comm]
    exact Law.ex_le_const _ fun random =>
      Chain.difference_le X ⟨seed, e, ζ⟩ xs hL final focus hE real random (worst e)
  · have tiny : (1 : ℝ) / 2 ^ 300 ≤ 2 ^ 9 / 2 ^ L.lam := by
      rcases hL with rfl | rfl | rfl <;> norm_num [quantumLevel1, quantumLevel3, quantumLevel5]
    simp only [Law.ex_mul_const, Law.ex_add, Law.ex_const]
    exact (mul_le_mul_of_nonneg_right (add_le_add rare tiny) (Chain.chainWork_nonneg hE _)).trans_eq
      (by ring)

end ShannonKEM.KEM
