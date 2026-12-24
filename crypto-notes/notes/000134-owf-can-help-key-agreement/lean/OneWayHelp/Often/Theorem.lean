import OneWayHelp.Often.NoHardPuzzles
import OneWayHelp.Separation.Relative
import OneWayHelp.Machines.Exchanges
import OneWayHelp.World.Implementation
import OneWayHelp.Statements

/-!
# The helper alone gives infinitely-often key agreement

Proposition 14.1. If the universal function is inverted at all large lengths, then both of Eve's inversions are
efficient and succeed at the same lengths. The first inverter is a subroutine of the second puzzle, which is why it has
to be efficient, and why this does not contradict Theorem 5.1(b).
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography Filter

section
variable {α Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {O : α → Q → A} {κ : α → Param} {Z : ∀ a, Helper (κ a)}
  {guess : ∀ a, Session (κ a) → Law (Table (κ a))}

theorem oppt_keyPuzzle (hκ : PTime e κ) (hZ : Offers e Z O) : OPPT e (fun a => (Z a).keyPuzzle) O := by
  unfold Helper.keyPuzzle
  oracletime

theorem oppt_readTable {ν : ∀ a, PublicKey (κ a) × Line (κ a) → Law (KeyB (κ a))} (hκ : PTime e κ) (hZ : Offers e Z O)
    (hν : OPPT (ext e fun a => PublicKey (κ a) × Line (κ a)) (fun p => ν p.1 p.2) fun p => O p.1) :
    OPPT (ext e fun a => Session (κ a)) (fun p => (Z p.1).readTable (ν p.1) p.2) fun p => O p.1 := by
  unfold Helper.readTable
  oracletime

theorem oppt_viewPuzzle (hκ : PTime e κ) (hZ : Offers e Z O)
    (hguess : OPPT (ext e fun a => Session (κ a)) (fun p => guess p.1 p.2) fun p => O p.1) :
    OPPT e (fun a => (Z a).viewPuzzle (guess a)) O := by
  unfold Helper.viewPuzzle
  oracletime

/-- Two efficient moves make an efficient adversary. -/
theorem exists_adversary_of_moves {find : ∀ a, GameView (κ a) → Law (KeyB (κ a))} (hκ : PTime e κ)
    (hguess : OPPT (ext e fun a => Session (κ a)) (fun p => guess p.1 p.2) fun p => O p.1)
    (hfind : OPPT (ext e fun a => GameView (κ a)) (fun p => find p.1 p.2) fun p => O p.1) :
    ∃ B : ∀ a, Law (Attack (κ a)), OffersRandom e B O ∧
      ∀ a (Z : Helper (κ a)), (B a).ex Z.wins = (Z.viewPuzzle (guess a)).ex fun p => (find a p.1).pr (· = p.2) := by
  obtain ⟨r, first, hr, hfirst, eq⟩ := hguess.common (f := guess) (by polytime)
  obtain ⟨r', last, hr', hlast, eq'⟩ := hfind.common (f := find) (by polytime)
  have coins : OPPT e (fun a => unif (Str (r a) × Str (r' a))) O := .unif (by polytime)
  refine ⟨_, coins.offersRandom (fun a ρ => Attack.mk (fun c => first a ρ.1 c.1) fun view => last a ρ.2 view)
    (by oracletime), fun a Z => ?_⟩
  refine (Law.ex_comm (unif (Str (r a) × Str (r' a))) (unif (KeyA (κ a) × KeyB (κ a))) _).trans ?_
  rw [Helper.viewPuzzle, Law.ex_bind]
  refine Law.ex_congr _ fun k => ?_
  rw [ex_unif_pair, Law.ex_map, eq a, ex_law]
  refine Law.ex_congr _ fun ρ => ?_
  rw [eq' a, pr_law]
  rfl

end

/-- Suppose that every efficient puzzle is solved efficiently, relative to `Z`, at all large lengths. Then an efficient
adversary wins the helper's game a quarter of the time. -/
theorem NoHardPuzzles.exists_winner {Z : ∀ κ, Helper κ} (easy : NoHardPuzzles Z) (valid : helper.Implements Z) :
    ∃ B : (∀ κ, Helper κ) → ∀ n, Law (Attack (.ceil n)), BlackBoxPPT B ∧
      ∀ᶠ n in atTop, 1 / 4 ≤ (B Z n).ex (Z (.ceil n)).wins := by
  have presentable := presentable_attacks
  have rounding : PTime enc Param.ceil := ptime_ceil PTime.self
  generalize Param.ceil = κ at presentable rounding
  have hκ : PTime (fun p : (∀ κ, Helper κ) × ℕ => enc p.2) fun p => κ p.2 := rounding.pull Prod.snd .self
  have hZ : Offers (fun p : (∀ κ, Helper κ) × ℕ => enc p.2) (fun p => p.1 (κ p.2)) fun p => ask p.1 :=
    (shortAnswers_helper.offers _ Prod.fst).apply hκ
  obtain ⟨first, hfirst, findsKeys⟩ :=
    easy (fun Z n => (Z (κ n)).keyPuzzle) (oppt_keyPuzzle hκ hZ :) (rounding.subtypeVal.powConst 4).pbound
  let guess (p : (∀ κ, Helper κ) × ℕ) := (p.1 (κ p.2)).readTable (first p)
  have hguess := oppt_readTable (ν := first) hκ hZ hfirst
  obtain ⟨second, hsecond, findsKey⟩ :=
    easy (fun Z n => (Z (κ n)).viewPuzzle (guess (Z, n))) (oppt_viewPuzzle (guess := guess) hκ hZ hguess :) (.const 1)
  obtain ⟨B, efficient, wins⟩ :=
    exists_adversary_of_moves (O := fun p : (∀ κ, Helper κ) × ℕ => ask p.1) (guess := guess) (find := second)
      hκ hguess hsecond
  refine ⟨fun Z n => B (Z, n), shortAnswers_helper.blackBoxPPT presentable efficient, ?_⟩
  filter_upwards [findsKeys, findsKey] with n findsKeys findsKey
  obtain ⟨θ, tables⟩ := valid (κ n)
  rw [wins (Z, n)]
  refine le_trans ?_ (tables.le_pr_finds (first (Z, n)) (second (Z, n)))
  have error : (1 / 2 ^ ((κ n).val / 2) : ℝ) ≤ 1 / 2 ^ 3 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by have := (κ n).large; omega))
  rw [Nat.cast_one, one_mul] at findsKey
  linarith

/-- Relative to every secure implementation, the universal function is infinitely-often one-way. -/
theorem universal_oneWay {Z : ∀ κ, Helper κ} (valid : helper.Implements Z) (secure : helper.SecureRelativeTo Z Z) :
    (OWF .infinitelyOften).SecureRelativeTo Z (universal Z) := by
  by_contra inverted
  obtain ⟨B, efficient, wins⟩ := (noHardPuzzles_of_inverted shortAnswers_helper inverted).exists_winner valid
  refine secure B efficient 1 (Eventually.frequently ?_)
  filter_upwards [wins, eventually_ge_atTop 4] with n wins large
  exact (one_div_le_one_div_of_le four_pos (by rw [pow_one]; exact_mod_cast large)).trans wins

/-- **Proposition 14.1,** from Theorem 5.1(a). -/
theorem sufficesInfinitelyOften_of (together : TogetherTheyGiveKeyAgreement) : HelperSufficesInfinitelyOften := by
  have function := blackBox_universal shortAnswers_helper
  refine ⟨⟨universal, ⟨function, fun _ _ => trivial⟩, fun _ => universal_oneWay⟩, fun ε range => ?_⟩
  obtain ⟨C, -, protocol⟩ := together
  obtain ⟨⟨efficient, agree⟩, -, preserves⟩ := protocol ε .infinitelyOften range
  have hZ := shortAnswers_helper.offers (fun p : (∀ κ, Helper κ) × ℕ => enc p.2) Prod.fst
  have both := (function.offers hZ).pair hZ
  have pairs := shortAnswers_functions.prod_id shortAnswers_helper
  refine ⟨fun Z => C (universal Z, Z), ⟨shortAnswers_helper.blackBox presentable_exchanges
    ((efficient.offers both).apply (i := Prod.snd) PTree.self), fun Z valid => agree _ ⟨trivial, valid⟩⟩,
    fun Z valid secure => ?_⟩
  -- The oracles `Z` and `(universal Z, Z)` can be computed from each other.
  have joint := ((universal_oneWay valid secure).joint secure shortAnswers_helper presentable_functions
    presentable_attacks).computed (F := fun Z => (universal Z, Z)) shortAnswers_helper
    ⟨⟨0, Sum.inl (0 : Str 0)⟩, .nat, presentable_functions.answer.sum presentable_attacks.answer⟩ both
  exact (preserves _ ⟨trivial, valid⟩ joint).computed (F := Prod.snd) pairs presentable_eavesdroppers
    (pairs.offers _ Prod.fst).snd

end OneWayHelp
