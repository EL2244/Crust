import NoisyXor.Generator.Given

/-! # Tilting dice, unnoticed (Section 2.2 and Lemma 6.2)

This is the main idea of the paper. Every equation has a die, which starts fair. For each of `h` secrets, the die is tilted
toward the true value of its equation. The tilt is defined as the mean outcome of a *fair bet on the noisy value*.

So a reduction that is handed right sides can simply bet on them. If they are uniform, the dice do not change, because the
bets are fair. If they are noisy values under an unknown secret, the dice are tilted for that secret. Hence the effect of
one more secret cannot be noticed, although the dice themselves contain no noise. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography

/-- A fair way of betting on a bit. The die `p`, with the faces `W`, becomes `bet p a` if the bit turns out to be `a`. -/
structure Bets (W : Type) where
  bet : Law W → F2 → Law W
  fair (p : Law W) : (unif F2).bind (bet p) = p

variable {G : GateSet} {W I Left Secret : Type} [Fintype I] [Finite Secret] [Nonempty Secret] {h s : ℕ} {μ ε : ℝ}

/-- Noisy right sides for the left sides `left`, under a uniform secret. `value` gives the true value of a left side. -/
def noisyValues (μ : ℝ) (value : Left → Secret → F2) (left : I → Left) : Law (I → F2) :=
  (unif Secret).bind fun x => Law.pi fun i => (bernoulliBit μ).map (value (left i) x + ·)

namespace Bets
variable (B : Bets W)

/-- The die `p`, tilted toward the true value `a`. -/
def tilt (μ : ℝ) (p : Law W) (a : F2) : Law W := ((bernoulliBit μ).map (a + ·)).bind (B.bet p)

variable [Finite W] [Nonempty W]

/-- The die after the true values `ξ`. -/
def die (μ : ℝ) (ξ : Str h) : Law W := Fin.foldl h (fun p t => B.tilt μ p (ξ t)) (unif W)

theorem die_zero (ξ : Str 0) : B.die μ ξ = unif W := Fin.foldl_zero ..

theorem die_succ (ξ : Str (h + 1)) : B.die μ ξ = B.tilt μ (B.die μ fun t : Fin h => ξ t.castSucc) (ξ (Fin.last h)) :=
  Fin.foldl_succ_last ..

/-- One toss of every die, after `h` uniform secrets. A fixed `mask` is added to the true values of all equations. -/
def tosses (μ : ℝ) (value : Left → Secret → F2) (mask : Str h) (left : I → Left) : Law (I → W) :=
  ((unif Secret).iid (Fin h)).bind fun x => Law.pi fun i => B.die μ fun t => mask t + value (left i) (x t)

section Reduction
variable (μ : ℝ) (value : Left → Secret → F2) (mask : Str (h + 1)) (left : I → Left)

/-- The reduction draws the first `h` secrets itself, lets every die bet on the right side `y i` of its equation, and
tosses. -/
def betAndToss (y : I → F2) : Law (I → W) :=
  ((unif Secret).iid (Fin h)).bind fun x => Law.pi fun i =>
    B.bet (B.die μ fun t => mask t.castSucc + value (left i) (x t)) (mask (Fin.last h) + y i)

/-- Uniform right sides do not change the dice. -/
theorem betAndToss_uniform :
    (unif (I → F2)).bind (B.betAndToss μ value mask left) = B.tosses μ value (fun t : Fin h => mask t.castSucc) left := by
  refine (Law.bind_comm _ _ _).trans (Law.bind_congr _ fun x => ?_)
  rw [unif_fun]
  refine (Law.pi_bind (fun _ : I => unif F2) fun i y =>
    B.bet (B.die μ fun t => mask t.castSucc + value (left i) (x t)) (mask (Fin.last h) + y)).symm.trans ?_
  refine congrArg Law.pi (funext fun i => ?_)
  rw [← law_bind (mask (Fin.last h) + ·), law_add_left, B.fair]

/-- Noisy right sides tilt the dice for one more secret. -/
theorem betAndToss_noisy :
    (noisyValues μ value left).bind (B.betAndToss μ value mask left) = B.tosses μ value mask left := by
  rw [tosses, Law.iid, Law.pi_finSnoc]
  simp only [noisyValues, Law.bind_bind, Law.map_bind]
  rw [← Law.bind_comm (unif Secret)]
  refine Law.bind_congr _ fun last => (Law.bind_comm _ _ _).trans (Law.bind_congr _ fun x => ?_)
  refine (Law.pi_bind (fun i : I => (bernoulliBit μ).map (value (left i) last + ·)) fun i y =>
    B.bet (B.die μ fun t => mask t.castSucc + value (left i) (x t)) (mask (Fin.last h) + y)).symm.trans ?_
  simp only [die_succ, Fin.snoc_castSucc, Fin.snoc_last, tilt, Law.map_bind, add_assoc]

/-- With the secrets wired in, each toss is a random function of one left side and one right side. -/
theorem betAndToss_circuit [Bits Left] [Faithful Left] [Fintype Left] [Bits W] :
    HasProbCirc G (fun p : (I → Left) × (I → F2) => B.betAndToss μ value mask p.1 p.2)
      (Fintype.card I * tableSize (Left × F2) W) := by
  unfold betAndToss
  refine HasProbCirc.advice _ fun x => HasProbCirc.pi fun i => ?_
  exact (hasProbCirc_table fun q : Left × F2 =>
    B.bet (B.die μ fun t => mask t.castSucc + value q.1 (x t)) (mask (Fin.last h) + q.2)).comp_proj
      (f := fun p : (I → Left) × (I → F2) => (p.1 i, p.2 i)) (by fun_prop)

end Reduction

/-- **The tosses look uniform** if the noisy right sides do. The assumption is used once for each secret. -/
theorem tosses_look_uniform [Bits Left] [Faithful Left] [Fintype Left] [Bits W] {lefts : Law (I → Left)}
    {value : Left → Secret → F2}
    (hard : LooksUniformGiven G (s + Fintype.card I * tableSize (Left × F2) W) ε lefts (noisyValues μ value))
    (mask : Str h) : LooksUniformGiven G s (h * ε) lefts (B.tosses μ value mask) := by
  induction h with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact .of_eq fun left => by simp only [tosses, die_zero, Law.bind_const, unif_fun I W, Law.iid]
  | succ h ih =>
    have last_secret := joint_bind_indist (out' := fun _ => unif _) hard (B.betAndToss_circuit μ value mask)
    simp only [betAndToss_noisy, betAndToss_uniform] at last_secret
    exact (last_secret.trans (ih _)).mono le_rfl (le_of_eq (by push_cast; ring))

end Bets

end NoisyXor
