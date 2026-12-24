import WhiteBox.Protocols.Batch
import WhiteBox.Separation.Break.Designs
import WhiteBox.Separation.Worlds

/-!
# The helper breaks every generator (Theorem 8.2(b))

Given a public string `W`, the helper scores every predictor with a short description by its loss against the keys that
agree with the program, and picks one by the exponential mechanism.

* Its choice is insensitive to a change of `Γ` at a hidden point, because no key can steer an encryption there
  (`Break/Tests`). This is all that part (a) needs to know about it.
* The chosen predictor is almost always good (`Break/Predictors`, `Break/Candidates`).
* So Eve finds Bob's bit in a real execution, which a secure generator does not allow.
-/

noncomputable section
namespace WhiteBox.Break
open Complexity Cryptography Filter Separation Shared

variable {p : Params} {Q R Q' R' : Type}

/-! ## From queries to `Γ` to bits of `H` -/

def Instance.subst (I : Instance p Q R) (C : Q → QueryAlg Q' R' R) : Instance p Q' R' where
  round ℓ y := (I.round ℓ y).subst C
  inverse ℓ x := (I.inverse ℓ x).subst C
  program v := (I.program v).subst C

theorem Instance.loss_subst (I : Instance p Q R) (C : Q → QueryAlg Q' R' R) (H : Q' → R') (guess : Predictor p) :
    (I.subst C).loss H guess = I.loss (fun q => (C q).run H) guess := by
  have rounds : (I.subst C).rounds H = I.rounds fun q => (C q).run H := funext₂ fun _ _ => QueryAlg.run_subst ..
  have inverses : (I.subst C).inverses H = I.inverses fun q => (C q).run H := funext₂ fun _ _ => QueryAlg.run_subst ..
  have program (v) : ((I.subst C).program v).run H = (I.program v).run fun q => (C q).run H := QueryAlg.run_subst ..
  have passes : (I.subst C).Passes H = I.Passes fun q => (C q).run H :=
    funext₂ fun k v => by simp only [Passes, Checks, rounds, inverses, program]
  simp only [loss, score, run_test]
  rw [passes, rounds]

theorem Instance.costsAtMost_probe {I : Instance p Q R} {cost : Q → ℕ} {w : ℕ}
    (round : ∀ ℓ y, (I.round ℓ y).CostsAtMost cost w) (inverse : ∀ ℓ x, (I.inverse ℓ x).CostsAtMost cost w)
    (program : ∀ v, (I.program v).CostsAtMost cost w) : ∀ z, (I.probe z).CostsAtMost cost (2 * w)
  | (some ℓ, y) => ((round ℓ y).bind fun x => (inverse ℓ x).map _).mono (two_mul w).ge
  | (none, v) => ((program v).map _).mono (by omega)

namespace Design
variable (D : Design) (t : ℕ)

/-- The generator, with `Γ` computed from `H`. -/
def overBits : OracleGenerator (D.p t) (D.Coins t) (Str (D.length t)) Point Bool where
  pub ρ := ((D.generator t).pub ρ).subst expand
  described W := ((D.generator t).described W).subst expand

/-- A bound on the number of bits that it reads. -/
def reads : ℕ := 2 * (3 * budget D.degree t ^ 2)

theorem budget_le_reads : budget D.degree t ≤ D.reads t := by
  have := Nat.le_self_pow two_ne_zero (budget D.degree t)
  unfold reads
  omega

theorem readsAtMost : (D.overBits t).ReadsAtMost (D.reads t) :=
  have ⟨pub, round, inverse, program⟩ := D.cheap t
  ⟨fun ρ => (atMost_subst_expand (pub ρ)).mono (Nat.le_mul_of_pos_left _ two_pos), fun W z =>
    QueryAlg.atMost_iff_costsAtMost.2 (Instance.costsAtMost_probe
      (fun ℓ y => QueryAlg.atMost_iff_costsAtMost.1 (atMost_subst_expand (round (W, ℓ, y))))
      (fun ℓ x => QueryAlg.atMost_iff_costsAtMost.1 (atMost_subst_expand (inverse (W, ℓ, x))))
      (fun v => QueryAlg.atMost_iff_costsAtMost.1 (atMost_subst_expand (program (W, v)))) z)⟩

end Design

/-! ## The oracle `Break` -/

/-- The helper makes one independent choice for each design, security parameter and public string. -/
structure Cell where
  D : Design
  t : ℕ
  W : Str (D.length t)

/-- A query is padded with the budget in unary, which is `1^w` in the paper. -/
instance : Coded Cell :=
  .comap (fun c : Cell => (budget c.D.degree c.t, (⟨c.D, c.t, c.W⟩ : Σ (D : Design) (t : ℕ), Str (D.length t))))
    (by rintro ⟨⟩ ⟨⟩ same; cases congrArg Prod.snd same; rfl)

/-- The loss of a predictor for the instance that a cell describes. -/
def Cell.loss (c : Cell) (Γ : Answers) (guess : Predictor (c.D.p c.t)) : ℝ :=
  ((c.D.generator c.t).described c.W).loss Γ guess

/-- The helper's choice, when the actual oracle is `Γ` and the predictors imagine oracles from `hashLaw N`. -/
def Cell.choice (c : Cell) (N : ℕ) (Γ : Answers) : Law (Predictor (c.D.p c.t)) :=
  let candidate : Record _ _ (c.D.reads c.t) → Predictor _ := (c.D.overBits c.t).candidate (hashLaw N) c.W
  (exponentialMechanism (sharpness (c.D.reads c.t)) fun Y => c.loss Γ (candidate Y)).map candidate

/-- **Lemma 8.5,** for a query to `Break`. A probe seldom notices a change of `Γ`, so all losses stay almost as they are,
and so does the distribution of the choice. -/
theorem choice_is_insensitive {ι : Type} [Fintype ι] [Nonempty ι] {I : Instance p (Query BitString) BitString} {w : ℕ}
    (cheap : ∀ z, (I.probe z).CostsAtMost Query.size w) (κ : ℕ) (candidate : ι → Predictor p) :
    Insensitive (fun Γ => exponentialMechanism κ fun Y => I.loss Γ (candidate Y)) (4 * κ * (p.L + 2) * w) := by
  classical
  intro Γ ν δ nonneg rare
  have seldom : (ν.ex fun Γ' => (unif (Probe p)).pr fun z => ∃ q ∈ (I.probe z).asked Γ, Γ' q ≠ Γ q) ≤ w * δ :=
    (ν.ex_comm (unif (Probe p)) _).trans_le (Law.ex_le_const _ fun z => pr_asks_changed_le (cheap z) nonneg rare)
  refine (ν.ex_mono fun Γ' =>
    statDist_exponentialMechanism_le κ.cast_nonneg fun Y => I.abs_loss_sub_le Γ (candidate Y) Γ').trans ?_
  simp only [Law.ex_const_mul]
  have := mul_le_mul_of_nonneg_left seldom (Nat.cast_nonneg (4 * κ * (p.L + 2)))
  push_cast at this ⊢
  linarith

/-- The helper answers with the guesses of the predictor that it has chosen. So Eve need not compute them herself, and runs
in polynomial time. -/
def Predictor.toOracle (guess : Predictor p) : Oracle :=
  fun z => ∃ x : Target p × Conversation p, encode x = z ∧ guess x.1 x.2 = 1

def Predictor.ofOracle (O : Oracle) : Predictor p := fun i τ => if O (encode (i, τ)) then 1 else 0

theorem Predictor.ofOracle_toOracle (guess : Predictor p) : ofOracle (toOracle guess) = guess := funext₂ fun i τ => by
  simp only [ofOracle, toOracle, encode_injective.eq_iff, exists_eq_left, decide_eq_true_eq]
  exact (F2.eq_ite _).symm

/-- The distribution of the oracle `Break`. One more cell holds a given oracle `X`, which does not depend on `Γ`. -/
def helper (X : Oracle) : Helper (Option Cell) where
  answer N c Γ := c.elim (.pure X) fun c => (c.choice N Γ).map Predictor.toOracle
  insensitive := by
    have hw : PTime enc fun c : Cell => budget c.D.degree c.t := PTree.self.fst
    obtain ⟨d, polynomial⟩ : PBound enc fun c : Cell =>
        4 * sharpness (c.D.reads c.t) * budget c.D.degree c.t * (2 * budget c.D.degree c.t) :=
      PTime.pbound (by simp only [sharpness, samples, Design.reads]; ptime)
    refine ⟨fun c => c.elim 0 fun c => 4 * sharpness (c.D.reads c.t) * budget c.D.degree c.t * (2 * budget c.D.degree c.t),
      ⟨d, ?_⟩, ?_⟩
    · rintro (_ | c)
      exacts [Nat.zero_le _,
        (polynomial c).trans (Nat.pow_le_pow_left (Nat.succ_le_succ (Tree.size_fst_le (enc (some c)))) d)]
    rintro N (_ | c)
    · exact .const _
    obtain ⟨-, round, inverse, program⟩ := c.D.cheap c.t
    refine (((choice_is_insensitive (Instance.costsAtMost_probe ?_ ?_ ?_) _ _).map _).map _).mono
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (c.D.fits c.t).tables))
    exacts [fun ℓ y => round (c.W, ℓ, y), fun ℓ x => inverse (c.W, ℓ, x), fun v => program (c.W, v)]

/-! ## The helper is almost always useful -/

/-- The probability, over the coins of the generator, that the predictor which `B` gives for `W` has a large loss. -/
def failure (D : Design) (t : ℕ) (Γ : Answers) (B : Option Cell → Oracle) : ℝ :=
  (law fun ρ => ((D.generator t).pub ρ).run Γ).pr fun W =>
    2 / D.reads t < Cell.loss ⟨D, t, W⟩ Γ (.ofOracle (B (some ⟨D, t, W⟩)))

/-- A loss depends on finitely many answers of the two oracles. -/
theorem Cell.isLocallyConstant_loss (c : Cell) :
    IsLocallyConstant fun w : Oracles (Option Cell) => c.loss w.1 (.ofOracle (w.2 (some c))) := by
  let I := (c.D.generator c.t).described c.W
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun w₀ => ?_
  filter_upwards [eventually_all.2 fun k => eventually_all.2 fun v =>
      (isLocallyConstant_run (I.test k v) isLocallyConstant_answer).eventually_eq w₀,
    eventually_all.2 fun x : Target (c.D.p c.t) × Conversation (c.D.p c.t) =>
      (isLocallyConstant_cell (some c) (encode x)).eventually_eq w₀] with w tests guesses
  rw [show (.ofOracle (w.2 (some c)) : Predictor (c.D.p c.t)) = .ofOracle (w₀.2 (some c)) from
    funext₂ fun i τ => by simp only [Predictor.ofOracle, guesses]]
  change I.loss _ _ = I.loss _ _
  simp only [Instance.loss, Instance.score, tests]

/-- On average over the oracles, the helper fails with a probability of at most `3 / 2^t`. -/
theorem helper_rarely_fails (X : Oracle) (D : Design) : (helper X).NegligibleOnAverage (failure D) where
  isLocallyConstant t := isLocallyConstant_pr
    (isLocallyConstant_map (unif _) fun ρ => isLocallyConstant_run ((D.generator t).pub ρ) isLocallyConstant_answer)
    fun W => (Cell.isLocallyConstant_loss ⟨D, t, W⟩).comp ((2 / D.reads t : ℝ) < ·)
  small := by
    refine ⟨fun t => (3 : ℕ) * (1 / 2 ^ t), Negligible.inv_two_pow.poly_mul (.const 3), fun t => ?_⟩
    filter_upwards [eventually_all.2 fun W => eventually_ge_atTop (codeLength (some (Cell.mk D t W)))] with N covered
    have long : t ≤ D.reads t := (Nat.le_add_right ..).trans (D.budget_le_reads t)
    have oneRun (ρ : D.Coins t) := chosen_candidate_is_good (isProduct_hashLaw N) (D.readsAtMost t)
      ((D.fits t).mono (D.budget_le_reads t)) ρ
    have total := (unif (D.Coins t)).ex_le_const oneRun
    rw [Law.ex_comm] at total
    refine le_trans (Law.ex_congr _ fun H => ?_).le (total.trans ?_)
    · simp only [failure, abs_of_nonneg (Law.pr_nonneg ..), pr_law]
      refine (Law.ex_comm _ (unif (D.Coins t)) _).trans (Law.ex_congr _ fun ρ => ?_)
      let c : Cell := ⟨D, t, ((D.generator t).pub ρ).run (gamma H)⟩
      have chosen := (helper X).ex_law (Γ := gamma H) (covered c.W)
        (ψ := fun O => (Law.pure O).pr fun O => 2 / D.reads t < c.loss (gamma H) (.ofOracle O))
      refine chosen.trans ?_
      change (c.choice N (gamma H)).pr (fun guess => 2 / D.reads t < c.loss (gamma H) (.ofOracle guess.toOracle)) = _
      have pub : ((D.overBits t).pub ρ).run H = c.W := QueryAlg.run_subst ..
      have loss (guess) : ((D.overBits t).described c.W).loss H guess = c.loss (gamma H) guess := Instance.loss_subst ..
      simp only [Predictor.ofOracle_toOracle, pub, loss]
      rfl
    · rw [mul_one_div, Nat.cast_ofNat]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ one_le_two long)

/-- The extra cell always holds `X`. -/
theorem helper_holds (X : Oracle) (z : BitString) :
    (helper X).NegligibleOnAverage fun _ _ B => if B none z = X z then 0 else 1 where
  isLocallyConstant _ := (isLocallyConstant_cell none z).comp fun b => if b = X z then (0 : ℝ) else 1
  small := by
    refine ⟨_, .zero, fun _ => ?_⟩
    filter_upwards [eventually_ge_atTop (codeLength (none : Option Cell))] with N covered
    refine Law.ex_le_const _ fun H => ?_
    exact (((helper X).ex_law covered (ψ := fun O => |if O z = X z then (0 : ℝ) else 1|)).trans (by simp [helper])).le

/-! ## No generator is secure -/

/-- In a real execution Eve errs only if her predictor has a large loss, or within that loss, or if the program is wrong. -/
theorem OracleGenerator.Computes.pr_wrong_le {G : Generator p} {M : OracleGenerator p G.Coins (Str G.length) Q R} {O : Q → R}
    (h : M.Computes G O) (eve : Str G.length → Predictor p) (i : Target p) {ε : ℝ} (nonneg : 0 ≤ ε) :
    (G.access.pr fun x => eve (G.pub x.1) i (conversation (G.key x.1) i x.2) ≠ bobBit (G.key x.1) i x.2) ≤
      ((law fun ρ => (M.pub ρ).run O).pr fun W => ε < (M.described W).loss O (eve W)) + (ε + 2 * G.error) := by
  rw [Generator.access, Law.pr_map, pr_unif_prod, Generator.error, pr_unif_prod, pr_law, Law.pr_eq, ← Law.ex_const_mul,
    ← (unif G.Coins).ex_const ε, ← Law.ex_add, ← Law.ex_add, Law.ex_const]
  refine Law.ex_mono _ fun ρ => ?_
  have bound := (M.described (G.pub ρ)).pr_wrong_le O (eve (G.pub ρ))
    (by simp [h.rounds, h.inverses, G.inverse_round]) (G.key ρ) i
  simp only [h.rounds, h.program, h.pub, pr_law] at bound ⊢
  split_ifs with large
  · exact (Law.pr_le_one ..).trans (le_add_of_nonneg_right (add_nonneg nonneg (mul_nonneg zero_le_two (Law.pr_nonneg ..))))
  · linarith

/-- Eve uses the predictor that the helper has chosen for the public string. -/
def Design.eve (D : Design) (B : Option Cell → Oracle) (t : ℕ) (W : Str (D.length t)) : Predictor (D.p t) :=
  .ofOracle (B (some ⟨D, t, W⟩))

/-- This takes her one question. -/
theorem Design.time_eve (D : Design) (B : Option Cell → Oracle) :
    Time (ext enc fun t => Str (D.length t) × Target (D.p t) × Conversation (D.p t))
      (fun x => D.eve B x.1 x.2.1 x.2.2.1 x.2.2.2) (.of (breakOracle B)) := by
  have cell : PTime (ext enc fun t => Str (D.length t) × Target (D.p t) × Conversation (D.p t))
      fun x => Cell.mk D x.1 x.2.1 :=
    PTree.node (by unfold budget; ptime : PTime (ext enc _) fun x => budget D.degree x.1)
      ((PTree.const (enc D)).node (PTree.self.fst.node PTree.self.snd.fst))
  have answer := Time.ask (breakOracle B) (cell.some.pair PTime.var.snd.encode).encode
  simp only [breakOracle_encode] at answer
  exact Time.name _ (fun _ (b : Bool) => if b then (1 : F2) else 0) answer (by relative)

/-- **Theorem 8.2(b).** If the helper rarely fails on any design, then no generator is secure. -/
theorem no_generator_is_secure {Γ : ObfuscationOracle} {B : Option Cell → Oracle}
    (useful : ∀ D, Negligible fun t => failure D t Γ.ask B) :
    ¬(Setting.oracles Γ.oracle (breakOracle B)).HasGenerator := by
  rintro ⟨p, G, efficient, secure⟩
  have hG := efficient.hostile
  -- By Lemmas 5.3 and 5.4, every efficient Eve errs on some target with probability `1 / t ^ d`.
  obtain ⟨d, hard⟩ := secure.exists_hard_target efficient
  obtain ⟨pub, round, inverse, program, degree, fits, cheap, design⟩ :=
    exists_design efficient (m := fun t => 8 * t ^ d) (by fun_prop)
  let D : Design := ⟨p, _, _, _, pub, round, inverse, program, degree, efficient.params, efficient.sizes, fits, cheap⟩
  have errs := hard (D.eve B) ((D.time_eve B).mono Power.le_join_right)
  -- Our Eve errs less often, since the helper and the program seldom fail and the loss is small.
  have small := (((useful D).add (Negligible.poly_mul secure.correct (.const 2))).poly_mul (.const 2)).abs_le_inv_pow d
  obtain ⟨t, ⟨i, errs⟩, small, pos⟩ := (errs.and (small.and (eventually_gt_atTop 0))).exists
  have right : _ ≤ failure D t Γ.ask B + _ := (design t).2.pr_wrong_le (D.eve B t) i (ε := 2 / D.reads t) (by positivity)
  have power : (0 : ℝ) < t ^ d := pow_pos (Nat.cast_pos.2 pos) d
  have loss : (2 / D.reads t : ℝ) ≤ 1 / t ^ d / 4 := by
    have : (8 * t ^ d : ℝ) ≤ D.reads t := by exact_mod_cast (design t).1.trans (D.budget_le_reads t)
    rw [div_div, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  push_cast at small
  linarith [(abs_le.1 small).2, one_div_pos.2 power]

end WhiteBox.Break
