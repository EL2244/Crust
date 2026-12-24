import Foundations.Circuit.Simulation
import LearningDnf.Labels.Rejection
import LearningDnf.Learning.Learners

/-! # The boosting algorithm and its size

Each round adds a voter, which is the weak learner W with its own examples. The margin of an example is the number of voters
that agree with its label minus the number that do not. A new voter gets examples whose margin is at most a random threshold
below H, so an example has weight 1 if the majority errs on it, and weight 0 once its margin has reached H. -/

noncomputable section
namespace LearningDnf.Boosting
open Pke Finset

/-- Whether the voter got its s examples, and these examples. -/
abbrev Voter (N s : ℕ) : Type := F2 × (Fin s → Example N)

variable {N s n H t M : ℕ} (W : Learner N (Fin s) s)

/-- A voter without examples votes at random. -/
def vote (coins : W.Ω × F2) (v : Voter N s) (x : V N) : F2 := if v.1 = 1 then W.predict coins.1 (v.2, x) else coins.2

def agreement (a b : F2) : ℤ := if a = b then 1 else -1

def margin (coins : Fin t → W.Ω × F2) (v : Fin t → Voter N s) (e : Example N) : ℤ :=
  ∑ i, agreement (vote W (coins i) (v i) e.1) e.2

/-- The example, marked as accepted if its margin is at most θ. -/
def trial (m : Example N → ℤ) (θ : ℕ) (e : Example N) : F2 × Example N := (if m e ≤ θ then 1 else 0, e)

/-- The voters after t rounds, the newest first, from the coins, thresholds and examples of these rounds. -/
def voters : {t : ℕ} → (Fin t → W.Ω × F2) → (Fin t → Fin s → Fin n → Fin H) → (Fin t → Fin s → Fin n → Example N) →
    Fin t → Voter N s
  | 0, _, _, _ => nofun
  | _ + 1, coins, θ, E =>
    let earlier := voters (Fin.tail coins) (Fin.tail θ) (Fin.tail E)
    Fin.cons (collect fun r j => trial (margin W (Fin.tail coins) earlier) (θ 0 r j) (E 0 r j)) earlier

theorem trial_eq_threshold (coins : Fin t → W.Ω × F2) (v : Fin t → Voter N s) (θ : ℕ) (e : Example N) :
    (trial (margin W coins v) θ e).1 = threshold 0 ((t + 1 - θ) / 2) fun i => vote W (coins i) (v i) e.1 + e.2 := by
  have each : ∀ a b : F2, agreement a b = 1 - 2 * if a + b + 0 = 1 then 1 else 0 := by decide
  have count : margin W coins v e = t - 2 * (#{i | vote W (coins i) (v i) e.1 + e.2 + (0 : Fin t → F2) i = 1} : ℕ) := by
    simp only [margin, each, sum_sub_distrib, ← mul_sum, sum_boole]
    simp
  refine if_congr ?_ rfl rfl
  beta_reduce
  omega

variable (two : 2 ≤ M) (hs : s ≤ M)
include two hs

theorem hasCirc_trial (ht : t ≤ M) (coins : Fin t → W.Ω × F2) (θ : ℕ) :
    HasCirc (fun p : (Fin t → Voter N s) × Example N => trial (margin W coins p.1) θ p.2) (M ^ 8) := by
  have one (i : Fin t) : HasCirc (fun p : (Fin t → Voter N s) × Example N => vote W (coins i) (p.1 i) p.2.1) (s + 3) :=
    (HasCirc.ite (u := 0) (t := 0) (IsProj.hasCirc (by fun_prop)) ((W.circuit _).comp_proj (by fun_prop))
      (IsProj.const _).hasCirc).mono (by simp)
  have all := HasCirc.pi_const (f := fun (p : (Fin t → Voter N s) × Example N) i => vote W (coins i) (p.1 i) p.2.1 + p.2.2)
    fun i => (one i).add (IsProj.id.snd.snd.hasCirc (s := 0))
  refine ((((hasCirc_threshold 0 ((t + 1 - θ) / 2)).comp all).prodMk (IsProj.id.snd.hasCirc (s := 0))).mono ?_).congr
    fun p => Prod.ext (trial_eq_threshold W coins p.1 θ p.2) rfl
  rw [Fintype.card_fin, len_F2]
  monomial_bound two

theorem hasCirc_voters (hn : n ≤ M) (hN : N + 2 ≤ M) (ht : t ≤ M) (coins : Fin t → W.Ω × F2)
    (θ : Fin t → Fin s → Fin n → Fin H) : HasCirc (voters W coins θ) (t * M ^ 12) := by
  induction t with
  | zero => exact (IsProj.pi nofun).hasCirc
  | succ t ih =>
    have trials := HasCirc.pi_const (f := fun (p : (Fin (t + 1) → Fin s → Fin n → Example N) × (Fin t → Voter N s)) r j =>
        trial (margin W (Fin.tail coins) p.2) (θ 0 r j) (p.1 0 r j)) fun r => HasCirc.pi_const fun j =>
      (hasCirc_trial W two hs (Nat.le_of_succ_le ht) (Fin.tail coins) (θ 0 r j)).comp_proj
        (f := fun p : (Fin (t + 1) → Fin s → Fin n → Example N) × (Fin t → Voter N s) => (p.2, p.1 0 r j)) (by fun_prop)
    have newest := (hasCirc_collect (β := Example N) two hs hn (by simp; omega)).comp trials
    have earlier := (ih (Nat.le_of_succ_le ht) (Fin.tail coins) (Fin.tail θ)).comp_proj IsProj.id.tail
    refine (earlier.share ((IsProj.id.fst.cons IsProj.id.snd).comp_circ
      (newest.prodMk (IsProj.id.snd.hasCirc (s := 0))))).mono ?_
    rw [Nat.succ_mul, Fintype.card_fin, Fintype.card_fin]
    exact Nat.add_le_add_left (by monomial_bound two) _

end LearningDnf.Boosting
