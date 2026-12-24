import NoAdvice.Lpn.Assumption
import NoAdvice.Translation.Attacks

/-! # The assumption on standard LPN, in working form -/

noncomputable section
namespace NoAdvice.Paper
open Complexity Cryptography

variable {q C : ℕ} {a b T : ℕ → ℕ} (low : ∀ n, 0 < n → 0 < b n ∧ a n * n ≤ b n)
include low

theorem lowNoise (ha : PolyTime a) (hb : PolyTime b) : LowNoise (fun u => a (2 ^ u)) fun u => b (2 ^ u) :=
  ⟨(polyTime_iff.1 ha).pull (2 ^ ·) .self, (polyTime_iff.1 hb).pull (2 ^ ·) .self, fun u => (low _ u.two_pow_pos).1,
    fun u => (low _ u.two_pow_pos).2⟩

theorem LpnHard.working (h : LpnHard q C (fun n => a n / b n) T) :
    NoAdvice.LpnHard q C (fun u => a (2 ^ u)) (fun u => b (2 ^ u)) fun u => T (2 ^ u) := fun _ A => by
  obtain ⟨D, time, eq⟩ := exists_distinguisher (X := fun n => (Fin ((n ^ q) ^ C) → Str (n ^ q)) × Str ((n ^ q) ^ C)) A T
  refine (h D time).mono fun u fails => le_trans (le_of_eq ?_) (abs_le.1 fails).2
  have : NeZero (b (2 ^ u)) := ⟨(low _ u.two_pow_pos).1.ne'⟩
  have noise : bernoulliBit (a (2 ^ u) / b (2 ^ u)) =
      law fun t : Fin (b (2 ^ u)) => if t.1 < a (2 ^ u) then 1 else 0 := by
    rw [law_eq_bernoulliBit, noiseRate,
      pr_die ((Nat.le_mul_of_pos_right _ u.two_pow_pos).trans (low _ u.two_pow_pos).2)]
  have accepts {Ω : Type} [Finite Ω] [Nonempty Ω] (X : Ω → _) :
      ((Pke.unif _).pr fun ω : _ × _ => A.run (u, T (2 ^ u)) (ω.1, X ω.2) = [true]) =
        ((law X).bind (D (2 ^ u))).pr (· = 1) := by
    rw [pr_unif_same, Law.pr_bind, Law.pr, ex_unif_pair, Law.ex_comm]
    exact congrArg (unif Ω).ex (funext fun ω => (eq u (X ω)).symm)
  refine congrArg₂ (· - ·) ((accepts _).trans (congrArg (fun μ => (Law.bind μ (D (2 ^ u))).pr (· = 1)) ?_)) (accepts id)
  refine Law.ext' fun φ => ?_
  simp only [Cryptography.lpn, bernoulliBits, Law.iid, noise, ← law_pi_eq_pi, ex_law, ex_unif_pair]
  rfl

end NoAdvice.Paper
