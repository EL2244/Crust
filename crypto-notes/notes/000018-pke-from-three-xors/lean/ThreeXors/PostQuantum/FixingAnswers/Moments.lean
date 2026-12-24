import ThreeXors.PostQuantum.FixingAnswers.Programs

/-! # A random table rarely favors a given program

Let the entries of the table be independent. Suppose that a program wins a game with probability at most β on average
over the table, and that this remains so when any short list of entries is fixed. Then it wins K independent games in a
row with probability at most β^K, because the earlier games reveal only a short list of entries. This is a bound on the
K-th moment of its success, and Markov's inequality turns it into an exponentially small tail. The argument is known as
presampling. -/

noncomputable section
namespace ThreeXors.PostQuantum.FixingAnswers
open Complexity Cryptography

/-! ## Tables with some fixed entries -/

section Fixed
variable {ι : Type}

open Classical in
/-- The first answer to q in the list, or b if there is none. -/
def lookup : List (ι × F2) → ι → F2 → F2
  | [], _, b => b
  | e :: fixed, q, b => if q = e.1 then e.2 else lookup fixed q b

theorem lookup_cons_self (fixed : List (ι × F2)) (q : ι) (a b : F2) : lookup ((q, a) :: fixed) q b = a := by
  rw [lookup, ite_eq_left rfl]

theorem lookup_cons_of_ne (fixed : List (ι × F2)) {q q' : ι} (ne : q' ≠ q) (a b : F2) :
    lookup ((q, a) :: fixed) q' b = lookup fixed q' b := by
  rw [lookup, ite_eq_right ne]

variable [Finite ι] (p : ι → Law F2)

/-- The table in which the listed entries are fixed, and every other entry q is drawn from `p q`. -/
def tableWith (fixed : List (ι × F2)) : Law (ι → F2) := (Law.pi p).map fun τ q => lookup fixed q (τ q)

/-- **Reading one entry.** We may draw the entry q first, unless it is already fixed, and add it to the list. -/
theorem ex_tableWith (fixed : List (ι × F2)) (q : ι) (φ : F2 → (ι → F2) → ℝ) :
    ((tableWith p fixed).ex fun τ => φ (τ q) τ) =
      (p q).ex fun b => (tableWith p ((q, lookup fixed q b) :: fixed)).ex (φ (lookup fixed q b)) := by
  classical
  simp only [tableWith, Law.ex_map]
  refine (Law.ex_pi_update p q _).trans ((Law.ex_comm _ _ _).trans (Law.ex_congr _ fun b => Law.ex_congr _ fun τ => ?_))
  refine congrArg₂ φ (by rw [Function.update_self]) (funext fun q' => ?_)
  by_cases same : q' = q
  · rw [same, Function.update_self, lookup_cons_self]
  · rw [Function.update_of_ne same, lookup_cons_of_ne fixed same]

end Fixed

/-! ## Moments of the probability of success -/

variable {N : Type} [Finite N] {arity : N → ℕ} {p : Query arity → Law F2} {X Y : Type} [Bits X] [Bits Y] {s : ℕ}

/-- To condition on the outcome of a run is to fix the entries that it reads. So a bound on the mean of Φ that holds for
all such lists of entries also holds given that outcome. -/
theorem ex_weight_mul_le {weight : Str s → ℝ} (nonneg : ∀ m, 0 ≤ weight m) {Φ : (Query arity → F2) → ℝ} {c : ℝ} {L : ℕ}
    (bound : ∀ fixed, fixed.length ≤ L → (tableWith p fixed).ex Φ ≤ c) (x : X) (steps : List (Instruction arity X s))
    (m : Str s) (fixed : List (Query arity × F2)) (short : fixed.length + steps.length ≤ L) :
    ((tableWith p fixed).ex fun τ => weight (execute τ x steps m) * Φ τ) ≤
      (tableWith p fixed).ex fun τ => weight (execute τ x steps m) * c := by
  induction steps generalizing m fixed with
  | nil =>
    change ((tableWith p fixed).ex fun τ => weight m * Φ τ) ≤ (tableWith p fixed).ex fun _ => weight m * c
    rw [Law.ex_const_mul, Law.ex_const]
    exact mul_le_mul_of_nonneg_left (bound fixed short) (nonneg m)
  | cons i steps ih =>
    have read (Ψ : (Query arity → F2) → ℝ) :=
      ex_tableWith p fixed (i.query x m) fun a τ => weight (execute τ x steps (i.next.1 ((x, m), a))) * Ψ τ
    refine ((read Φ).trans_le (Law.ex_mono _ fun b => ih _ _ ?_)).trans (read fun _ => c).ge
    simp only [List.length_cons] at short ⊢
    omega

/-- The probability that the program wins the game with the table τ. -/
def Program.success (P : Program arity X Y s) (game : Law (X × Set Y)) (τ : Query arity → F2) : ℝ :=
  game.pr fun g => P.eval τ g.1 ∈ g.2

variable {P : Program arity X Y s} {game : Law (X × Set Y)} {β : ℝ}

/-- If the program wins with probability at most β whenever at most L entries are fixed, then it wins K games with
probability at most β^K. Each game fixes at most s more entries. -/
theorem ex_success_pow_le {L : ℕ} (nonneg : 0 ≤ β)
    (hard : ∀ fixed, fixed.length ≤ L → (tableWith p fixed).ex (P.success game) ≤ β) (K : ℕ)
    (fixed : List (Query arity × F2)) (short : fixed.length + K * s ≤ L) :
    ((tableWith p fixed).ex fun τ => P.success game τ ^ K) ≤ β ^ K := by
  classical
  induction K generalizing fixed with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul] at short
    have steps := P.short
    -- Write one factor as the probability of winning a first game.
    let wins (g : X × Set Y) (m : Str s) : ℝ := if P.output.1 (g.1, m) ∈ g.2 then 1 else 0
    have first (Ψ : (Query arity → F2) → ℝ) : ((tableWith p fixed).ex fun τ => P.success game τ * Ψ τ) =
        game.ex fun g => (tableWith p fixed).ex fun τ => wins g (execute τ g.1 P.steps 0) * Ψ τ := by
      refine Eq.trans (Law.ex_congr _ fun τ => ?_) (Law.ex_comm _ _ _)
      rw [Law.ex_mul_const]
      exact congrArg (· * Ψ τ) (Law.pr_eq game _)
    calc ((tableWith p fixed).ex fun τ => P.success game τ ^ (K + 1))
        = (tableWith p fixed).ex fun τ => P.success game τ * P.success game τ ^ K :=
          Law.ex_congr _ fun τ => pow_succ' ..
      _ ≤ (tableWith p fixed).ex fun τ => P.success game τ * β ^ K := by
        rw [first, first]
        -- That game fixes at most s more entries, so the induction hypothesis bounds the other K.
        refine Law.ex_mono _ fun g => ex_weight_mul_le (weight := wins g) (L := fixed.length + s) (fun m => ?_)
          (fun longer le => ih longer (by omega)) g.1 P.steps 0 fixed (by omega)
        simp only [wins]
        split_ifs <;> norm_num
      _ ≤ β * β ^ K := by
        rw [Law.ex_mul_const]
        exact mul_le_mul_of_nonneg_right (hard fixed (by omega)) (pow_nonneg nonneg K)
      _ = β ^ (K + 1) := (pow_succ' ..).symm

/-- **Presampling.** The program beats the bound β by 1/s on at most a fraction 2^-m of the tables. This is the second
half of Lemma 30.9. -/
theorem pr_success_gt_le {m : ℕ} (pos : 0 < s) (le_one : β ≤ 1)
    (hard : ∀ fixed, fixed.length ≤ s * m * s → (tableWith p fixed).ex (P.success game) ≤ β) :
    ((Law.pi p).pr fun τ => β + 1 / s < P.success game τ) ≤ 1 / 2 ^ m := by
  have success_nonneg (τ : Query arity → F2) : 0 ≤ P.success game τ := Law.pr_nonneg _ _
  have nonneg : 0 ≤ β := (Law.ex_nonneg _ _ success_nonneg).trans (hard [] (Nat.zero_le _))
  have gap : (0 : ℝ) < 1 / s := one_div_pos.2 (Nat.cast_pos.2 pos)
  have threshold : 0 < (β + 1 / s) ^ (s * m) := pow_pos (by linarith) _
  -- Apply Markov's inequality to the moment of order s m.
  have moment : ((Law.pi p).ex fun τ => P.success game τ ^ (s * m)) ≤ β ^ (s * m) :=
    ex_success_pow_le nonneg hard (s * m) [] (by simp)
  calc ((Law.pi p).pr fun τ => β + 1 / s < P.success game τ)
      ≤ (Law.pi p).pr fun τ => (β + 1 / s) ^ (s * m) ≤ P.success game τ ^ (s * m) :=
        Law.pr_mono _ fun τ lt => pow_le_pow_left₀ (by linarith) lt.le _
    _ ≤ ((Law.pi p).ex fun τ => P.success game τ ^ (s * m)) / (β + 1 / s) ^ (s * m) :=
        Law.pr_ge_le _ (fun τ => pow_nonneg (success_nonneg τ) _) threshold
    _ ≤ β ^ (s * m) / (β + 1 / s) ^ (s * m) := div_le_div_of_nonneg_right moment threshold.le
    _ ≤ 1 / 2 ^ m := by
        rw [div_le_div_iff₀ threshold (by positivity), one_mul]
        exact pow_mul_two_pow_le pos nonneg (by nlinarith) m

end ThreeXors.PostQuantum.FixingAnswers
