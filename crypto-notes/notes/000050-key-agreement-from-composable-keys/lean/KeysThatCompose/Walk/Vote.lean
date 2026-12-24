import KeysThatCompose.Background.Groups
import Shared.Cryptography.PublicKey.Voting

/-!
# The majority vote (end of Section 2.2)

One run leaves Alice and Bob with bits that agree a little more often than not. After many runs Bob picks one random bit
and sends it XORed with each of his bits, for Alice to decode by a majority vote. Whoever predicts that random bit can
predict Bob's bit in a single run, by flipping the announcements one run at a time.
-/

noncomputable section
namespace KeysThatCompose.Walk
open Complexity Cryptography Function

/-- The outcome of a run: what Eve sees, Bob's bit, and Alice's bit. -/
abbrev Outcome (V : Type) : Type := V × F2 × F2

variable {V : Type} (run : Law (Outcome V)) (N : ℕ)

/-- The probability that the two bits differ. -/
def disagreement : ℝ := run.pr fun r => r.2.1 ≠ r.2.2

/-- Eve's advantage: the probability that she names Bob's bit, minus one half. -/
def edge (E : V → Law F2) : ℝ := (run.ex fun r => (E r.1).pr (· = r.2.1)) - 1 / 2

theorem edge_pure (E : V → F2) : edge run (fun v => .pure (E v)) = (run.pr fun r => E r.1 = r.2.1) - 1 / 2 := rfl

theorem pr_bit_eq_zero {α : Type} (μ : Law α) (f : α → F2) : μ.pr (f · = 0) = 1 - μ.pr (f · = 1) := by
  rw [← Law.pr_not]
  exact μ.pr_congr fun _ => F2.ne_one_iff.symm

/-- `N` runs and the vote. For each run Eve sees its transcript and Bob's announcement. -/
def vote : Law (Outcome (Fin N → V × F2)) :=
  (unif F2).bind fun key => (run.iid (Fin N)).map fun r =>
    (fun i => ((r i).1, (r i).2.1 + key), key, majority fun i => (r i).2.1 + key + (r i).2.2)

/-- **The vote is rarely wrong,** by Hoeffding's bound. -/
theorem disagreement_vote {γ : ℝ} (nonneg : 0 ≤ γ) (h : disagreement run ≤ 1 / 2 - γ) :
    disagreement (vote run N) ≤ Real.exp (-(2 * N * γ ^ 2)) := by
  have decodes (bob alice key : F2) : bob + key + alice ≠ key → bob ≠ alice := by decide +revert
  rw [disagreement, vote, Law.pr_bind]
  refine Law.ex_le_const _ fun key => ?_
  have wrong := Voting.pr_wrong (ι := Fin N) run (fun r => r.2.1 + key + r.2.2) nonneg
    ((run.pr_mono fun _ => decodes _ _ key).trans h)
  rw [Fintype.card_fin] at wrong
  exact le_trans ((run.iid (Fin N)).pr_mono fun _ => Ne.symm) wrong

/-! ## One run at a time -/

/-- A transcript with Bob's announcement, when his key is `key`. -/
def announced (key : F2) : Law (V × F2) := run.map fun r => (r.1, r.2.1 + key)

/-- Eve's view if Bob announces the key 1 in the first `i` runs and the key 0 in the others. -/
def flipped (i : ℕ) : Law (Fin N → V × F2) := Law.pi fun j : Fin N => announced run (if j.val < i then 1 else 0)

/-- The transcript `v` is put in place `i` among simulated runs, with a random announcement. The result is Eve's view
and that announcement. -/
def embed (i : Fin N) (v : V) : Law ((Fin N → V × F2) × F2) :=
  (unif F2).bind fun s => (flipped run N i).map fun view => (update view i (v, s), s)

variable {N} (E : (Fin N → V × F2) → F2)

theorem edge_vote : edge (vote run N) (fun view => .pure (E view)) =
    ((flipped run N N).pr (E · = 1) - (flipped run N 0).pr (E · = 1)) / 2 := by
  simp only [edge_pure, vote, Law.pr_bind, ex_unif_F2, Law.pr_map, flipped, Fin.is_lt, ite_true, Nat.not_lt_zero,
    ite_false, announced, Law.pi_map, pr_bit_eq_zero]
  ring

theorem flipped_add (i : Fin N) (key : F2) :
    flipped run N (i + key.val) = (flipped run N i).bind fun view => (announced run key).map (update view i) := by
  rw [flipped, flipped, ← Law.pi_update]
  refine congrArg Law.pi (funext fun j => ?_)
  have small := key.val_lt
  rcases eq_or_ne j i with rfl | ne
  · rw [update_self]
    rcases F2.eq_zero_or_one key with rfl | rfl <;> simp
  · have := Fin.val_ne_of_ne ne
    rw [update_of_ne ne, if_congr (show j.val < i + key.val ↔ j.val < i by omega) rfl rfl]

theorem edge_embed (i : Fin N) : edge run (fun v => (embed run N i v).map fun p => E p.1 + p.2) =
    ((flipped run N (i + 1)).pr (E · = 1) - (flipped run N i).pr (E · = 1)) / 2 := by
  let accept (v : V) (s : F2) : ℝ := (flipped run N i).pr fun view => E (update view i (v, s)) = 1
  have hybrid (key : F2) : (flipped run N (i + key.val)).pr (E · = 1) = run.ex fun r => accept r.1 (r.2.1 + key) := by
    rw [flipped_add]
    exact (flipped run N i).ex_comm run _
  have right (v : V) (bit : F2) : ((embed run N i v).map fun p => E p.1 + p.2).pr (· = bit) =
      (accept v (bit + 1) - accept v (bit + 0) + 1) / 2 := by
    have move (x s : F2) : x + s = bit ↔ x = bit + s := by decide +revert
    simp only [embed, Law.pr_map, Law.pr_bind, ex_unif_F2, move, accept]
    rcases F2.eq_zero_or_one bit with rfl | rfl <;>
      simp only [zero_add, add_zero, show (1 + 1 : F2) = 0 from rfl, pr_bit_eq_zero] <;> ring
  rw [edge, run.ex_congr fun r => right r.1 r.2.1, Law.ex_div_const, Law.ex_add, Law.ex_sub, ← hybrid, ← hybrid,
    Law.ex_const, ZMod.val_zero, add_zero, show (1 : F2).val = 1 from rfl]
  ring

/-- **An eavesdropper on the vote gives one on a single run,** with `1 / N` of the advantage. -/
theorem edge_vote_eq_mul [NeZero N] : edge (vote run N) (fun view => .pure (E view)) =
    N * edge run fun v => ((unif (Fin N)).bind fun i => embed run N i v).map fun p => E p.1 + p.2 := by
  have average : (edge run fun v => ((unif (Fin N)).bind fun i => embed run N i v).map fun p => E p.1 + p.2) =
      (unif (Fin N)).ex fun i => edge run fun v => (embed run N i v).map fun p => E p.1 + p.2 := by
    simp only [edge, Law.ex_sub, Law.ex_const, Law.bind_map, Law.pr_bind]
    rw [Law.ex_comm]
  have positive : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  simp only [average, edge_vote, edge_embed, ex_unif, Fintype.card_fin, ← Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range fun i => (flipped run N (i + 1)).pr (E · = 1) - (flipped run N i).pr (E · = 1),
    Finset.sum_range_sub fun i => (flipped run N i).pr (E · = 1)]
  field_simp

end KeysThatCompose.Walk
