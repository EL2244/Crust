import RandomWiring.Algorithms.Majority
import RandomWiring.Algorithms.Predictor
import RandomWiring.Words

/-!
# Noticing the fault with a predictor

The attacker switches the fault on at just the point that the predictor has chosen. All other ciphertexts are
fault-free, and from them the predictor computes the fault-free value of the last one, which the attacker compares with
what it sees. The switch has `2 μ` bits, so that there is room for `μ` independent predictors, and these vote (Lemma
14.2).
-/

noncomputable section
namespace RandomWiring.WithPredictor
open Complexity Cryptography

variable {F X Q : Type} [Words F] [Bits X] {μ Z d : ℕ}

/-! ## The switch -/

/-- The two halves of the switch's input. One selects a predictor, and the other is a point. -/
def halves (μ : ℕ) : Fin (2 * μ) ≃ Fin μ ⊕ Fin μ := (finCongr (two_mul μ)).trans finSumFinEquiv.symm

/-- The input of the switch for predictor number `i` and the point `p`. -/
def slice (i : Fin μ) (p : Str μ) : Str (2 * μ) := fun k => Sum.elim (Pi.single i 1) p (halves μ k)

/-- The switch is on at one point for each predictor. -/
def switch (P : Fin μ → Predictor μ Z) (y : Str (2 * μ)) : F2 :=
  ∑ i, y ((halves μ).symm (.inl i)) * ∏ j, (y ((halves μ).symm (.inr j)) + (P i).point j + 1)

theorem switch_slice (P : Fin μ → Predictor μ Z) (i : Fin μ) (p : Str μ) :
    switch P (slice i p) = 1 ↔ p = (P i).point := by
  rw [switch, Fintype.sum_eq_single i fun i' ne => by simp [slice, ne]]
  simp [slice, F2.prod_add_add_one]

theorem isProj_slice (i : Fin μ) : IsProj (slice i) :=
  IsProj.pi fun k => (IsProj.apply (halves μ k)).comp (IsProj.sumElim (IsProj.const _) IsProj.id)

theorem depth_switch (P : Fin μ → Predictor μ Z) (large : 16 ≤ μ) : HasDepth (3 * Nat.log 2 μ) (switch P) := by
  have few : (Finset.univ : Finset (Fin μ)).card ≤ 2 ^ (Nat.log 2 μ + 1) := by
    simpa using (Nat.lt_pow_succ_log_self one_lt_two μ).le
  have four_le : 4 ≤ Nat.log 2 μ := Nat.le_log_of_pow_le one_lt_two large
  have literal (i j : Fin μ) : HasDepth 1 fun y : Str (2 * μ) => y ((halves μ).symm (.inr j)) + (P i).point j + 1 :=
    (HasDepth.apply (e := 0) _).unary (· + (P i).point j + 1)
  exact (HasDepth.sum _ (fun i _ => (HasDepth.apply _).mul (HasDepth.prod _ (fun j _ => literal i j) few)) few).mono
    (by omega)

/-! ## One comparison -/

open Classical in
/-- Is the entry of the table `y` at the predictor's point what the other entries predict, bit by bit? -/
def asPredicted (P : Predictor μ Z) (y : Str μ → X) : F2 :=
  if (fun i => P.guess fun p => bit i (y p)) = bits (y P.point) then 1 else 0

theorem size_asPredicted (P : Predictor μ Z) : HasCirc (asPredicted (X := X) P) (len X * (Z + 2)) := by
  classical
  have predicted : HasCirc (fun (y : Str μ → X) i => P.guess fun p => bit i (y p)) (Fintype.card (Idx X) * Z) :=
    HasCirc.pi_const fun i => P.small.comp_proj (by fun_prop)
  refine ((predicted.eqTest (t := 0) (g := fun y => bits (y P.point)) (IsProj.hasCirc (by fun_prop))).congr
    fun y => by unfold asPredicted; congr).mono ?_
  simp only [len_fun, len_F2, card_idx]
  exact le_of_eq (by ring)

variable [AddCommGroup X] [LinearBits X]

open Classical in
/-- A predictor that is right about the fault-free table sees whether a fault at its point shows. -/
theorem asPredicted_fault {P : Predictor μ Z} {clean Γ : Str μ → X} (right : ∀ i, ¬P.Errs fun p => bit i (clean p)) :
    asPredicted P (fun p => clean p + if p = P.point then Γ p else 0) = if Γ P.point = 0 then 1 else 0 := by
  have predicted : (fun i => P.guess fun p => bit i (clean p + if p = P.point then Γ p else 0)) =
      bits (clean P.point) :=
    funext fun i => (P.blind fun p (ne : p ≠ P.point) => by simp [ne]).trans (not_not.1 (right i))
  simp [asPredicted, predicted, Faithful.inj.eq_iff]

/-! ## The procedure -/

/-- Do most predictors find that the fault has not shown? -/
def faultFree (P : Fin μ → Predictor μ Z) (y : Str (2 * μ) → X) : F2 :=
  majority fun i => asPredicted (P i) fun p => y (slice i p)

/-- For each index, output the guess for which the fault does not show. -/
def recover (P : Fin μ → Predictor μ Z) (y : Q → F → Str (2 * μ) → X) (q : Q) : F :=
  ∑ b, if faultFree P (y q b) = 1 then b else 0

omit [AddCommGroup X] [LinearBits X] in
theorem size_recover [Fintype Q] (P : Fin μ → Predictor μ Z) : HasCirc (recover (F := F) (X := X) (Q := Q) P)
    (Fintype.card Q * (Fintype.card F * (μ * (len X * (Z + 2)) + (μ + 2) ^ 3 + 4 * width F))) := by
  refine HasCirc.pi_const fun q => ?_
  have vote (b : F) := hasCirc_majority_of (fun i => (size_asPredicted (P i)).comp_proj
    (f := fun (y : Q → F → Str (2 * μ) → X) p => y q b (slice i p)) (by fun_prop)) le_rfl
  refine (HasCirc.sum Finset.univ fun b _ =>
    (vote b).ite ((IsProj.const b).hasCirc (s := 0)) ((IsProj.const 0).hasCirc (s := 0))).mono ?_
  simp only [Finset.card_univ, Fintype.card_fin, len_word]
  exact le_of_eq (by ring)

/-- If a predictor is right about a whole ciphertext with probability 3/4, then the votes almost always find the tested
words. -/
theorem pr_recover_ne [Fintype Q] {predictors : Law (Predictor μ Z)} {ε : ℝ} (large : 16 ≤ μ)
    (good : ∀ f, HasDepth d f → (predictors.pr fun P => P.Errs f) ≤ ε) (accurate : len X * ε ≤ 1 / 4)
    {E : X → X} {faulty : (Str (2 * μ) → F2) → X → X} {x : Q → F → Str (2 * μ) → X} {V : Q → F}
    (tests : Tests (3 * Nat.log 2 μ) d E faulty x V) :
    ((predictors.iid (Fin μ)).pr fun P => recover P (fun q b p => faulty (switch P) (x q b p)) ≠ V) ≤
      Fintype.card (Q × F) * Real.exp (-(μ / 8)) := by
  classical
  choose Γ vanishes shows using tests.shows
  -- The vote of predictor number `i` on the guess `b` for `V q` does not depend on the other predictors.
  let vote (q : Q) (b : F) (i : Fin μ) (P : Predictor μ Z) : F2 :=
    asPredicted P fun p => E (x q b (slice i p)) + if p = P.point then Γ q b (slice i p) else 0
  have votes (P : Fin μ → Predictor μ Z) (q b) :
      faultFree P (fun p => faulty (switch P) (x q b p)) = majority fun i => vote q b i (P i) := by
    simp only [faultFree, vote, shows _ _ _ _ (depth_switch P large), switch_slice]
  -- It is right unless the predictor errs on some bit of the fault-free ciphertexts.
  have likely (q b i) : 1 / 2 + 1 / 4 ≤ predictors.pr fun P => vote q b i P = if b = V q then 1 else 0 := by
    have errs := predictors.pr_exists_le_card_mul_const fun j : Idx X =>
      good _ ((tests.shallow q b j).comp_proj (isProj_slice i))
    have right := predictors.pr_mono (E := fun P => ¬∃ j, P.Errs fun p => bit j (E (x q b (slice i p))))
      (E' := fun P => vote q b i P = if b = V q then 1 else 0) fun P right => by
        simp only [vote, asPredicted_fault (not_exists.1 right), vanishes]
    rw [Law.pr_not] at right
    rw [card_idx] at errs
    linarith
  refine le_trans (Law.pr_mono _ fun P wrong => ?_) (Law.pr_exists_le_card_mul_const _ fun z : Q × F =>
    (pr_majority_ne _ (vote z.1 z.2) _ (by norm_num) (likely z.1 z.2)).trans_eq
      (congrArg Real.exp (by rw [Fintype.card_fin]; ring)))
  by_contra right
  simp only [not_exists, not_not, Prod.forall] at right
  exact wrong (funext fun q => by simp [recover, votes, right])

end RandomWiring.WithPredictor
