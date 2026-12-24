import WorstCaseLpn.Background.Noise
import Shared.Cryptography.Indist

/-! # Checking a guess at the secret (Steps 5 and 6 of Section 8.3)

The true secret satisfies clearly more than half of a few spare equations. If their right sides are uniform, then a guess that was
made without them almost never does. So whoever finds the secret can tell right sides from uniform bits. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Finset

variable {c N S : ℕ} {β ε : ℝ}

/-- A guess passes if the check rows that it violates, the ones of `e`, are at most a fraction `1/2 - β/4` of all. -/
def Passes (β : ℝ) (e : Str c) : Prop := #{t | e t = 1} ≤ c * (1 / 2 - β / 4)

/-- By Hoeffding's inequality, a check on `c` rows errs with at most this probability. -/
def checkError (β : ℝ) (c : ℕ) : ℝ := Real.exp (-(β ^ 2 * c / 8))

/-- The size of the circuit that checks a guess of `N` bits against `c` rows. -/
def checkSize (N c : ℕ) : ℕ := c * (2 * N + 1) + (c + 2) ^ 3

theorem pr_noise_passes (β0 : 0 ≤ β) (β1 : β ≤ 1) : 1 - checkError β c ≤ (noise (Fin c) β).pr (Passes β) := by
  have rate : (bernoulliBit ((1 - β) / 2)).pr (· = 1) ≤ (1 - β) / 2 := by
    rw [← Law.mass_def, mass_bernoulliBit (by linarith) (by linarith), ite_eq_left rfl]
  have tail := Law.hoeffding_count_upper (fun _ : Fin c => bernoulliBit _) univ (fun _ b => b = 1) (fun _ _ => rate)
    (ε := β / 4) (by linarith)
  rw [card_univ, Fintype.card_fin, show (1 - β) / 2 + β / 4 = 1 / 2 - β / 4 by ring] at tail
  rw [sub_le_comm, ← Law.pr_not]
  exact (Law.pr_mono _ fun e fails => (not_le.1 fails).le).trans (tail.trans_eq (congrArg Real.exp (by ring)))

theorem pr_uniform_passes (β0 : 0 ≤ β) : (unif (Str c)).pr (Passes β) ≤ checkError β c := by
  have tail := Law.hoeffding_count_lower (fun _ : Fin c => unif F2) univ (fun _ b => b = 1) (p := 1 / 2)
    (fun _ _ => by simp [pr_unif_eq]) (ε := β / 4) (by linarith)
  rw [card_univ, Fintype.card_fin] at tail
  rw [unif_fun]
  exact tail.trans_eq (congrArg Real.exp (by ring))

variable {Ω X : Type} [Bits X]

open Classical in
/-- The test guesses the secret from a view, and checks the guess against the given rows and right sides. -/
theorem hasCirc_check {guess : X → Str N} (small : HasCirc guess S) :
    HasCirc (fun p : (X × (Fin c → Str N)) × Str c => if Passes β fun t => p.1.2 t ⬝ᵥ guess p.1.1 + p.2 t then (1 : F2) else 0)
      (S + checkSize N c) := by
  have violated (t : Fin c) :
      HasCirc (fun q : ((X × (Fin c → Str N)) × Str c) × Str N => q.1.1.2 t ⬝ᵥ q.2 + q.1.2 t) (2 * N + 1) :=
    (HasCirc.op (· + ·) (hasCirc_dotProduct_of_isProj (by fun_prop) (by fun_prop))
      (IsProj.hasCirc (s := 0) (by fun_prop))).mono (by simp)
  have count := hasCirc_count violated (Fintype.card_fin c).le fun n => if (n : ℝ) ≤ c * (1 / 2 - β / 4) then 1 else 0
  exact ((small.comp_proj IsProj.id.fst.fst).share count).congr fun _ => if_congr Iff.rfl rfl rfl

/-- If the noisy right sides of the check rows look uniform, then the rest of the view does not give away the secret. -/
theorem unpredictable_of_checks (draw : Law Ω) (view : Ω → X) (check : Ω → Fin c → Str N) (ξ : Ω → Str N)
    (ideal : Law (X × (Fin c → Str N))) (β0 : 0 ≤ β) (β1 : β ≤ 1)
    (hard : (draw.bind fun ω => (noise (Fin c) β).map fun e => ((view ω, check ω), fun t => check ω t ⬝ᵥ ξ ω + e t))
      ≈[S + checkSize N c, ε] ideal.prod (unif (Str c))) :
    Unpredictable (draw.map fun ω => (view ω, ξ ω)) S (ε + 2 * checkError β c) := fun guess small => by
  have fooled := (abs_le.1 (hard _ (hasCirc_check (β := β) small))).2
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not, Law.pr_bind, Law.pr_map, Law.pr_prod] at fooled
  have found : (draw.pr fun ω => guess (view ω) = ξ ω) - checkError β c ≤ draw.ex fun ω =>
      (noise (Fin c) β).pr fun e => Passes β fun t => check ω t ⬝ᵥ guess (view ω) + (check ω t ⬝ᵥ ξ ω + e t) := by
    rw [Law.pr_eq, ← draw.ex_const (checkError β c), ← Law.ex_sub]
    refine Law.ex_mono _ fun ω => ?_
    split_ifs with right
    · simpa only [right, add_add_cancel_left] using pr_noise_passes (c := c) β0 β1
    · exact (sub_nonpos.2 (Real.exp_pos _).le).trans (Law.pr_nonneg _ _)
  have lucky : (ideal.ex fun p => (unif (Str c)).pr fun y => Passes β fun t => p.2 t ⬝ᵥ guess p.1 + y t) ≤ checkError β c :=
    Law.ex_le_const _ fun p =>
      (pr_unif_comp (law_add_left fun t => p.2 t ⬝ᵥ guess p.1) (Passes β)).trans_le (pr_uniform_passes β0)
  rw [Law.pr_map]
  linarith

end WorstCaseLpn
