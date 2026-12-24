import Shared.Cryptography.PublicKey.Voting
import VariableDensity.Reduction.Locks.Copy
import VariableDensity.Reduction.Locks.Counting

/-!
# Locking a string under a guess (Sections 2.3 and 4.2)

The reduction cannot tell the right guess for a block from the wrong ones, but with the samples it can treat them
differently. Each bit to be locked is written as a sum of uniform shares, two for each string of the block, and each
share gets `R` copies.

* **Secrecy.** Under a wrong guess there is a string at which the guess and one of the two dummies are both wrong. That
  share is lost, and so the lock reveals nothing. If the labels are coin flips, then no lock reveals anything.
* **Opening.** Under the right guess, the majority of the copies of a share is the share plus an offset that depends
  only on the key. The number of shares is even, so the offsets cancel.
-/

noncomputable section
namespace VariableDensity
open Complexity Cryptography Finset

variable {Block : Type} [Fintype Block] [DecidableEq Block] {g a l R n : ℕ}

/-! ## Dummies and shares -/

/-- The two dummies for the guess `y` have its first or its second bit flipped. -/
def dummy (y : Str (n + 2)) (t : Fin 2) : Str (n + 2) := y + Pi.single (t.castLE (by omega)) 1

theorem dummy_ne (y : Str (n + 2)) (t : Fin 2) : dummy y t ≠ y := by simp [dummy]

theorem exists_ne_dummy (y k : Str (n + 2)) : ∃ t, k ≠ dummy y t := by
  by_contra! both
  simpa [dummy, Pi.single_apply, Fin.ext_iff] using congrFun ((both 0).symm.trans (both 1)) 0

/-- There are two shares for each string of a block, one for each dummy. -/
abbrev Share (g a : ℕ) : Type := Place g a × Fin 2

/-- Uniform shares with the sum `b`. -/
def shares (g a : ℕ) (b : F2) : Law (Share g a → F2) := (unif _).cond fun σ => ∑ s, σ s = b

theorem sum_shares [NeZero g] [NeZero a] {b : F2} {σ : Share g a → F2} (drawn : σ ∈ (shares g a b).support) : ∑ s, σ s = b :=
  ((Law.mem_support_cond (pr_unif_pos ⟨Pi.single 0 b, by simp⟩)).1 drawn).2

/-- Changing any one share turns the shares of one bit into those of another. -/
theorem shares_eq_map (s : Share g a) (b b' : F2) : shares g a b' = (shares g a b).map (· + Pi.single s (b' - b)) := by
  rw [shares, ← law_add_right (Pi.single s (b' - b)), law, Law.cond_map]
  simp [shares, sum_add_distrib, ← eq_sub_iff_add_eq]

/-! ## The lock -/

/-- A lock has `R` copies of each share of each of `l` bits. -/
abbrev Copy (g a l R : ℕ) : Type := (Fin l × Share g a) × Fin R

/-- The lock of the string `α` under the guess `y` for the block `B`, made from samples that are drawn from `μ`. -/
def lock (R : ℕ) (μ : Law (Short Block g a × F2)) (B : Block) (y : Guess g a) (α : Str l) :
    Law (Copy g a l R → Ballot Block (Guess g a)) :=
  (Law.pi fun i => shares g a (α i)).bind fun σ =>
    Law.pi fun ((i, q, t), _) => copy μ (B, q) (y q) (dummy (y q) t) (σ i (q, t))

/-- The string that a lock opens to, given the results of its copies. Each bit is the sum of the majorities for its
shares. -/
def unlock (votes : Copy g a l R → F2) : Str l := fun i => ∑ s, majority fun ρ => votes ((i, s), ρ)

/-! ## Secrecy -/

/-- If one share is lost, then the lock is independent of the string. -/
theorem lock_eq_of_lost {μ : Law (Short Block g a × F2)} {B : Block} {y : Guess g a} (q : Place g a) (t : Fin 2)
    (lost : ∀ σ σ', copy μ (B, q) (y q) (dummy (y q) t) σ = copy μ (B, q) (y q) (dummy (y q) t) σ') (α α' : Str l) :
    lock R μ B y α = lock R μ B y α' := by
  rw [lock, lock, funext fun i => shares_eq_map (q, t) (α i) (α' i), Law.pi_map, Law.map_bind]
  refine Law.bind_congr _ fun σ => congrArg Law.pi (funext fun ((i, s), _) => ?_)
  rcases eq_or_ne s (q, t) with rfl | other
  · exact lost _ _
  · simp [other]

/-- **Secrecy, for a wrong guess.** Given the key, the lock is independent of the string. -/
theorem lock_wrong {k : Short Block g a} {B : Block} {y : Guess g a} (wrong : y ≠ blockOf k B) (χ : Law F2) (α α' : Str l) :
    lock R (sample (shortF k) χ) B y α = lock R (sample (shortF k) χ) B y α' := by
  obtain ⟨q, guess_wrong⟩ := Function.ne_iff.1 wrong
  obtain ⟨t, dummy_wrong⟩ := exists_ne_dummy (y q) (blockOf k B q)
  exact lock_eq_of_lost q t (copy_wrong χ (dummy_ne _ t) guess_wrong.symm dummy_wrong) α α'

/-- **Secrecy, for uniform labels.** Every lock is independent of its string. -/
theorem lock_unif [NeZero g] [NeZero a] (B : Block) (y : Guess g a) (α α' : Str l) :
    lock R (unif _) B y α = lock R (unif _) B y α' :=
  lock_eq_of_lost 0 0 copy_unif α α'

/-! ## Opening -/

/-- The number of shares is even, so an offset that is common to all majorities does no harm. -/
theorem unlock_eq_sum {votes : Copy g a l R → F2} {σ : Fin l → Share g a → F2} {c : F2}
    (majorities : ∀ i s, (majority fun ρ => votes ((i, s), ρ)) = σ i s + c) (i : Fin l) : unlock votes i = ∑ s, σ i s := by
  have even : ∑ _ : Share g a, c = 0 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, CharTwo.add_self_eq_zero, sum_const_zero]
  simp only [unlock, majorities, sum_add_distrib, even, add_zero]

/-- **Opening.** A lock under the right guess opens with the help of the right guesses for all blocks. Each majority is
wrong with probability at most `exp (-R / 8)`. -/
theorem lock_opens [NeZero g] [NeZero a] {χ : Law F2} (rate : χ.mass 1 ≤ 1 / 8) (k : Short Block g a) (B : Block)
    (α : Str l) :
    ((lock R (sample (shortF k) χ) B (blockOf k B) α).pr fun ballots => unlock (fun c => vote (blockOf k) (ballots c)) ≠ α) ≤
      Fintype.card (Fin l × Share g a) * Real.exp (-(R / 8)) := by
  rw [lock, Law.pr_bind]
  refine Law.ex_le_const_support _ fun σ drawn => ?_
  let errs (G : Fin l × Share g a) (copies : Fin R → Ballot Block (Guess g a)) : Prop :=
    (majority fun ρ => vote (blockOf k) (copies ρ)) ≠ σ G.1 G.2 + offset k
  rw [Law.pi_uncurry, Law.pr_map]
  refine le_trans (Law.pr_mono _ fun ballots fails => ?_)
    (Law.pr_exists_le_card_mul_const _ fun G => (Law.pr_pi_apply _ G (errs G)).trans_le ?_)
  · by_contra! correct
    exact fails (funext fun i => (unlock_eq_sum (fun i s => not_not.1 (correct (i, s))) i).trans
      (sum_shares (Law.mem_support_pi.1 drawn i)))
  · obtain ⟨i, q, t⟩ := G
    have hoeffding := Voting.pr_wrong (ι := Fin R) (γ := 1 / 4) _ (vote (blockOf k)) (by norm_num)
      ((copy_right (q := (B, q)) rate (dummy_ne _ t) (σ i (q, t))).trans (by norm_num))
    exact hoeffding.trans_eq (congrArg _ (by rw [Fintype.card_fin]; ring))

/-- The program can open a lock with a counter modulo `R + 1`, in one round for each copy. -/
theorem exists_reader [NeZero R] {m : ℕ} (rounds : Fintype.card (Copy g a l R) = m) :
    ∃ M : Reader (Copy g a l R) (ZMod (R + 1)) (Str l) m, ∀ votes, M.Finds votes (unlock votes) := by
  obtain ⟨M, finds⟩ := Reader.exists_majorities (fun (G : Fin l × Share g a) b => (Pi.single G.1 b : Str l)) rounds
  refine ⟨M, fun votes => (congrArg (M.Finds votes) (funext fun i => ?_)).mp (finds votes)⟩
  rw [Finset.sum_apply, Fintype.sum_prod_type_right]
  simp only [unlock, Fintype.sum_pi_single]

/-! ## Cost -/

/-- A bound on the number of samples and gates for one lock, when there are `J` blocks. -/
def lockCost (J g a l R : ℕ) : ℕ :=
  Fintype.card (Copy g a l R) * (2 ^ (a + 3) * (J * Fintype.card (Guess g a) * ballotCost J g a))

theorem fromSamples_lock (B : Block) (y : Guess g a) (α : Str l) :
    FromSamples (fun μ => lock R μ B y α) (lockCost (Fintype.card Block) g a l R) :=
  .coins _ fun _ => .pi fun _ => fromSamples_copy _

end VariableDensity
