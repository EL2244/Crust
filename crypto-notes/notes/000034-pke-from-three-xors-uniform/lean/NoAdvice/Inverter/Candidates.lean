import NoAdvice.Inverter.Score
import NoAdvice.Method.Experiment
import Foundations.Prob.ClosePi

/-! # The inverter

The key has a constant number of blocks of n bits, and q is a small power of n. The predictor needs nq parities and has
the advantage 1/q. For each guess of the windows, the inverter turns its outputs into batches of noisy parities and lets
the predictor vote on every bit. This gives each block up to its complement, so one more bit is guessed for each block.
Further outputs then select the key among the candidates. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice
open Pke Unif Finset NoisyPredicate Classical

/-- The constants of the inverter: the parity inside the predicate, and for each block b an assignment of blocks to the
inputs that gives b to the first input of the parity. -/
structure Inverter {k : ℕ} {T : Type} [Finite T] [Nonempty T] (P : V k → T → F2) (r : ℕ) (T' : Type) [Finite T']
    [Nonempty T'] {N : Type} [Finite N] [Nonempty N] (ν : N → F2) (Block : Type) where
  kept : Fin (r + 1) ↪ Fin k
  g : F2 → T' → F2
  π : Block → Fin k → Block
  reads : Reads P
  proj : Proj P kept g ν
  injective : ∀ b, Function.Injective (π b)
  first : ∀ b, π b (kept 0) = b

/-- A window and a bit for each block. -/
abbrev Guess (Block : Type) (q W : ℕ) : Type := Block → (Fin q × Fin q × Fin (W + 1)) × F2

variable {k r q W B G J : ℕ} {T T' N Edge Block I Z : Type} [Finite T] [Nonempty T] [Finite T'] [Nonempty T'] [Finite N]
  [Nonempty N] [Finite Edge] [Nonempty Edge] [Fintype Block] [Nonempty Block] [Fintype I] [Fintype Z] [AddCommGroup Z]
  {P : V k → T → F2} {ν : N → F2} (A : Inverter P r T' ν Block)

def Guess.window (l : Guess Block q W) (cut : Z → Fin q × Fin W) (b : Block) (v : Z) : Prop :=
  baH (l b).1.1 (l b).1.2.1 (l b).1.2.2 (cut v)

namespace Inverter

/-- The candidate for the guess l. The outputs y come in groups of G, one group for each parity in each batch. -/
def candidate (C : (I → (Fin (r + 1) → Z) × F2) × (Fin (r + 1) → Z) → F2) (cut : Z → Fin q × Fin W)
    (d : Fin B → Disguise (Fin (r + 1)) Z) (y : Fin B × I → Fin G → ((Fin k → Block × Z) × F2) × T')
    (l : Guess Block q W) (p : Block × Z) : F2 :=
  voted C d
    (fun i => pj_first (fun _ => 0, 0) G fun a => project A.kept A.g (A.π p.1) (l.window cut) (y i a).1 (y i a).2)
    (fun j => if j = 0 then p.2 else 0) + (l p.1).2

variable {C : (I → (Fin (r + 1) → Z) × F2) × (Fin (r + 1) → Z) → F2} {cut : Z → Fin q × Fin W}
  {edge : Edge → Fin k → Block × Z} {x : Block × Z → F2} {E : ℕ}

/-- The key has a window in every block. -/
def HasWindows (cut : Z → Fin q × Fin W) (x : Block × Z → F2) : Prop :=
  ∀ b, ∃ w : Fin q × Fin q × Fin (W + 1), IsWindow q (fun v => baH w.1 w.2.1 w.2.2 (cut v)) fun v => x (b, v)

theorem HasWindows.mixed (h : HasWindows cut x) : Mixed (2 * q) x := fun c => by
  rw [pr_unif_prod, ← Law.ex_const_mul]
  refine Law.const_le_ex _ fun b => ?_
  obtain ⟨w, dense, fair⟩ := h b
  have := mul_le_mul_of_nonneg_left ((fair c).ge.trans (Law.pr_mono _ fun _ => And.right)) (Nat.cast_nonneg q)
  push_cast
  linarith

/-- The key is among the candidates. -/
theorem pr_missed (edges : IsEdges edge) (windows : HasWindows cut x) (pos : 0 < q)
    (good : 1 / 2 + 1 / (2 * q : ℕ) ≤ (unif (Practice (Fin (r + 1)) N I Z)).pr fun ω => C (question ν ω) = answer ω)
    (batches : B = (2 * q) ^ 2 * E) (groups : G = (Nat.card Block * q) ^ k * E) :
    ((unif ((Fin B → Disguise (Fin (r + 1)) Z) × (Fin B × I → Fin G → (Edge × T) × T'))).pr fun ω =>
      ∀ l, A.candidate C cut ω.1 (fun i a => (output P edge x (ω.2 i a).1, (ω.2 i a).2)) l ≠ x) ≤
        (Fintype.card (Block × Z) * (Fintype.card (Fin B × I) + 1) : ℕ) * (1 / 2 ^ E) := by
  choose w window using windows
  let x₀ (b : Block) (j : Fin (r + 1)) (v : Z) : F2 := x (A.π b (A.kept j), v)
  let l : Guess Block q W := fun b => (w b, ∑ j : Fin r, x₀ b j.succ 0)
  have one (p : Block × Z) : ((unif ((Fin B → Disguise (Fin (r + 1)) Z) × (Fin B × I → Fin G → (Edge × T) × T'))).pr
      fun ω => A.candidate C cut ω.1 (fun i a => (output P edge x (ω.2 i a).1, (ω.2 i a).2)) l p ≠ x p) ≤
        (Fintype.card (Fin B × I) + 1 : ℕ) * (1 / 2 ^ E) := by
    let S (j : Fin (r + 1)) : Z := if j = 0 then p.2 else 0
    have bit : parity (x₀ p.1) S + (l p.1).2 = x p := by
      simp only [parity, Fin.sum_univ_succ, S, Fin.succ_ne_zero, ite_true, ite_false, l, x₀, A.first, add_assoc,
        CharTwo.add_self_eq_zero, add_zero]
    have small : (1 / (2 * q : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.2 (by omega)) (Nat.cast_nonneg _)
    have ideal := (pr_voted_ne (by positivity) good B (x₀ p.1) S).trans (batches ▸ one_sub_pow_le_half_pow
      (pow_le_one₀ (by positivity) small) (le_of_eq (by
        rw [Nat.cast_pow, ← mul_pow, mul_one_div, div_self (by positivity), one_pow])) E)
    have close := Close.pi fun _ : Fin B × I =>
      (close_first_usable (H := l.window cut) A.proj edges (A.injective p.1) window (fun _ => 0, 0) G).mono
        (groups ▸ one_sub_pow_le_half_pow (Law.pr_le_one ..) (pr_usable edges (A.injective p.1) window) E)
    rw [sum_const, card_univ, nsmul_eq_mul] at close
    rw [pr_unif_prod] at ideal ⊢
    rw [Nat.cast_succ, add_one_mul]
    refine le_trans ?_ (add_le_add (Law.ex_const (unif (Fin B → Disguise (Fin (r + 1)) Z)) _).le ideal)
    rw [← Law.ex_add]
    refine Law.ex_mono _ fun d => le_trans ?_
      (sub_le_iff_le_add.1 (abs_le.1 (close fun y => voted C d y S ≠ parity (x₀ p.1) S)).2)
    rw [pr_law]
    exact Law.pr_mono _ fun ω wrong right => wrong ((congrArg (· + (l p.1).2) right).trans bit)
  rw [Nat.cast_mul, mul_assoc]
  exact le_trans (Law.pr_mono _ fun ω all => not_forall.1 fun same => all l (funext same))
    (Law.pr_exists_le_card_mul_const _ one)

/-- The candidate that is charged least is the key. -/
theorem pr_wrong_le {Ω L : Type} [Finite Ω] [Nonempty Ω] [Fintype L] (list : Ω → L → Block × Z → F2)
    (best : Ω × (Fin J → (Edge × T) × T × T) → L) (reads : Reads P) (edges : IsEdges edge) (mixed : Mixed (2 * q) x)
    (room : (k + 1) * (2 * (2 * q)) ≤ Fintype.card (Block × Z))
    (many : 4 * Nat.card T ^ 4 * (Fintype.card (Block × Z) * (2 * ((k + 1) * (2 * (2 * q)))) ^ k) * E ≤ J)
    (least : ∀ ω l, (ptNum fun a => Charged P (list ω.1 (best ω)) (output P edge x (ω.2 a).1) (ω.2 a).2) ≤
      ptNum fun a => Charged P (list ω.1 l) (output P edge x (ω.2 a).1) (ω.2 a).2) :
    ((unif _).pr fun ω => ¬Equivalent P (list ω.1 (best ω)) x) ≤
      ((unif Ω).pr fun ω => ∀ l, list ω l ≠ x) + Fintype.card L * (1 / 2 ^ E) := by
  let Beats (ω : Ω × (Fin J → (Edge × T) × T × T)) (l : L) : Prop := ¬Equivalent P (list ω.1 l) x ∧
    (ptNum fun a => Charged P (list ω.1 l) (output P edge x (ω.2 a).1) (ω.2 a).2) ≤
      ptNum fun a => Charged P x (output P edge x (ω.2 a).1) (ω.2 a).2
  have rare (l) : Rare E (Beats · l) := Rare.prod (Q := fun ω ω' => Beats (ω, ω') l) fun ω => by
    by_cases right : Equivalent P (list ω l) x
    · exact rare_of_forall_not _ fun _ h => h.1 right
    · exact (rare_charged_le (pr_rates_differ reads edges mixed room right) many).mono fun _ => And.right
  refine le_trans (Law.pr_mono _ fun ω wrong => ?_)
    ((Law.pr_or_le ..).trans (add_le_add (pr_unif_fst _).le (Law.pr_exists_le_card_mul_const _ rare)))
  refine or_iff_not_imp_left.2 fun found => ?_
  obtain ⟨l, same⟩ := not_forall.1 found
  exact ⟨best ω, wrong, by simpa only [not_not.1 same] using least ω l⟩

end Inverter
end NoAdvice
