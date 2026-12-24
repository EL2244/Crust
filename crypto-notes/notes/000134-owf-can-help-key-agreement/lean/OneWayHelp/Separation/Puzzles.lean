import OneWayHelp.Separation.OneWorld
import OneWayHelp.Separation.Eavesdropping
import OneWayHelp.Separation.Padding
import OneWayHelp.Machines.Exchanges

/-!
# A construction is a puzzle

A candidate one-way function poses the puzzle of finding the input from the image, and a protocol poses that of finding
Bob's key from the transcript. To solve the puzzle is to break the construction. The strings of an efficient puzzle can
be padded to one length, which is the form that `exists_world` asks for.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography Filter

/-! ## Efficient puzzles -/

/-- A puzzle for each length, drawn in polynomial time with the helper as an oracle. -/
structure Puzzle : Type 1 where
  (Y K : ℕ → Type)
  [codedY : ∀ ℓ, Coded (Y ℓ)]
  [codedK : ∀ ℓ, Coded (K ℓ)]
  /-- What an adversary says when it has no answer. -/
  blank : ∀ ℓ, K ℓ
  draw : (∀ κ, Helper κ) → ∀ ℓ, Law (Y ℓ × K ℓ)
  efficient : OPPT (fun p : (∀ κ, Helper κ) × ℕ => enc p.2) (fun p => draw p.1 p.2) fun p => ask p.1

attribute [instance] Puzzle.codedY Puzzle.codedK

namespace Puzzle
variable (P : Puzzle)

instance (ℓ : ℕ) : Oracle (P.Y ℓ → P.K ℓ) := ⟨id⟩

/-- The puzzle with both strings padded to `n` bits. -/
def padded (Z : ∀ κ, Helper κ) (ℓ n : ℕ) : Law (Str n × Str n) := (P.draw Z ℓ).map (Prod.map (padCode n) (padCode n))

/-- The polynomial `b` bounds the queries and the strings of the puzzle, and exceeds `ℓᵈ`. -/
structure Budget (d : ℕ) (b : ℕ → ℕ) : Prop where
  time : PTime enc b
  monotone : Monotone b
  large : ∀ ℓ, ℓ < b ℓ
  size : ∀ ℓ n, HasSize (b ℓ) fun Z => P.padded Z ℓ n
  solves : ∀ {Z} {ℓ n : ℕ} {g}, 0 < ℓ → b ℓ ≤ n → Solves (1 / (n + 2)) (P.padded Z ℓ n) g →
    Solves (1 / (ℓ : ℝ) ^ d) (P.draw Z ℓ) (throughCodes (P.blank ℓ) g)

theorem exists_budget (d : ℕ) : ∃ b, P.Budget d b := by
  have : Nonempty (Tree × Tree) := ⟨.nil, .nil⟩
  have write : PTime (ext (fun a : (∀ κ, Helper κ) × ℕ => enc a.2) fun a => P.Y a.2 × P.K a.2)
    fun p => (enc p.2.1, enc p.2.2) := PTree.self.snd
  have codes := P.efficient.map (Y := fun _ => Tree × Tree)
    (f := fun (a : (∀ κ, Helper κ) × ℕ) (p : P.Y a.2 × P.K a.2) => (enc p.1, enc p.2)) write.oTime
  obtain ⟨c, queries⟩ := OPPT.exists_queryAlg shortAnswers_helper
    (μ := fun Z ℓ => (P.draw Z ℓ).map fun p => (enc p.1, enc p.2)) codes (Recognized.tree.prod .tree)
  obtain ⟨length, time, fits⟩ := P.efficient.size
  obtain ⟨c', short⟩ := time.pbound
  have le {k : ℕ} (h : k ≤ c + c' + d + 1) (ℓ : ℕ) : ((enc ℓ).size + 1) ^ k ≤ (2 * ℓ + 2) ^ (c + c' + d + 1) := by
    rw [size_enc_nat]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) h
  refine ⟨fun ℓ => (2 * ℓ + 2) ^ (c + c' + d + 1), by polytime, fun _ _ _ => Nat.pow_le_pow_left (by omega) _,
    fun _ => lt_of_lt_of_le (by omega) (Nat.le_self_pow (Nat.succ_ne_zero _) _), fun ℓ n => ?_,
    fun {Z ℓ n g} pos long h => ?_⟩
  · obtain ⟨A, within, draws⟩ := queries ℓ
    simp only [codeLength_eq] at within
    have size : HasSize _ _ := ⟨A, draws, fun a ha Z =>
      ((within a ha).asked (ask Z)).imp_right fun h x hx => (param_le_size x).trans (h x hx)⟩
    exact (size.mono (le (by omega) ℓ)).map (Prod.map (padCode n) (padCode n))
  · refine (h.of_map (unpadCode (P.draw Z ℓ).nonempty.some.1) (f' := unpadCode (P.blank ℓ)) fun p hp => ?_).mono ?_
    · have : (enc p.1).size + (enc p.2).size + 1 ≤ n :=
        (codeLength_eq p).ge.trans ((fits (Z, ℓ) p hp).trans ((short _).trans ((le (by omega) ℓ).trans long)))
      exact ⟨unpadCode_padCode _ (by omega), unpadCode_padCode _ (by omega)⟩
    · have : ℓ ^ d ≤ n :=
        (Nat.pow_le_pow_left (by rw [size_enc_nat]; omega) d).trans ((le (by omega) ℓ).trans long)
      exact one_div_le_one_div_of_le (by positivity) (mod_cast this.trans (Nat.le_add_right n 2))

/-! ## The two kinds of construction -/

/-- The puzzle of inverting a function that is built from the helper. -/
abbrev inversion {C : (∀ κ, Helper κ) → ∀ ℓ, Str ℓ → Str ℓ} (h : BlackBox C) : Puzzle where
  Y := Str
  K := Str
  blank _ := 0
  draw Z ℓ := law fun v => (C Z ℓ v, v)
  efficient :=
    have length : PTime (fun p : (∀ κ, Helper κ) × ℕ => enc p.2) fun p => p.2 := PTree.self
    OPPT.law (X := fun p : (∀ κ, Helper κ) × ℕ => Str p.2) (f := fun p v => (C p.1 p.2 v, v)) (by polytime) <|
      (offers_function.1 ((h.offers (shortAnswers_helper.offers _ Prod.fst)).apply length)).pair PTime.var.oTime

/-- The puzzle of finding Bob's key in a protocol that is built from the helper. -/
abbrev eavesdropping {C : (∀ κ, Helper κ) → ℕ → Exchange} (h : BlackBox C) : Puzzle where
  Y _ := Transcript
  K _ := List Bool
  blank _ := []
  draw Z ℓ := (C Z ℓ).execution.map fun r => (r.transcript, r.keyB)
  efficient :=
    have length : PTime (fun p : (∀ κ, Helper κ) × ℕ => enc p.2) fun p => p.2 := PTree.self
    ((h.offers (shortAnswers_helper.offers _ Prod.fst)).apply length).execution

end Puzzle

/-- Solving the first puzzle inverts the function. -/
theorem eventually_inverts : ∀ᶠ ℓ : ℕ in atTop, ∀ {Y : Type} {f : Str ℓ → Y} {g : Y → Str ℓ},
    Solves (1 / (ℓ : ℝ) ^ 1) (law fun v => (f v, v)) g → 1 / (ℓ : ℝ) ^ 1 ≤ inverts f g := by
  filter_upwards [eventually_ge_atTop 2] with ℓ large _ f g h
  have half : 1 / (ℓ : ℝ) ^ 1 ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by rw [pow_one]; exact_mod_cast large)
  refine le_trans (by linarith) (h.possible.trans ((pr_law _ _).trans_le (Law.pr_mono _ fun v mem => ?_)))
  obtain ⟨w, same⟩ := mem_support_law.1 mem
  obtain ⟨image, rfl⟩ := Prod.mk.inj same
  exact image

/-- Solving the second breaks the key agreement. -/
theorem AgreementInRange.eventually_guessed {ε : ℕ → ℝ} (range : AgreementInRange ε) :
    ∃ d, ∀ᶠ ℓ : ℕ in atTop, ∀ {P : Exchange} {E : Eavesdropper}, ε ℓ ≤ P.agreement →
      Solves (1 / (ℓ : ℝ) ^ d) (P.execution.map fun r => (r.transcript, r.keyB)) E → 1 / (ℓ : ℝ) ^ d ≤ P.guessed E := by
  obtain ⟨c, noticeable⟩ := range.noticeable
  refine ⟨c + 1, ?_⟩
  filter_upwards [noticeable, eventually_ge_atTop 8] with ℓ noticeable large P E agree h
  obtain ⟨best, asGood⟩ := P.exists_agreement_le_guessed
  have likely : P.guessed best / 4 - 1 / (ℓ : ℝ) ^ (c + 1) ≤ P.guessed E := h.likely best
  have small : 1 / (ℓ : ℝ) ^ (c + 1) ≤ 1 / (ℓ : ℝ) ^ c / 8 := by
    rw [pow_succ, ← div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (mod_cast large)
  linarith

end OneWayHelp
