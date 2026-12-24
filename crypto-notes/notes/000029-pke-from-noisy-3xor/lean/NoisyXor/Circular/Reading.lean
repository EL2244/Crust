import NoisyXor.Definitions
import Shared.Complexity.Math.Sizes
import Shared.Cryptography.ExtraGates.Rejection
import Shared.Cryptography.OneWay.Counting
import Shared.Cryptography.OneWay.Losses
import Shared.Probability.Concentration.Hoeffding
import Shared.Probability.Part

/-! # Reading a change of the key from parity samples

Suppose that a table has been added to one block of a key `x`, and that samples are drawn under the result. Whoever knows `x`
can read any entry of the table. Every sample that contains its position is a noisy vote for it, and a majority decides. -/

noncomputable section
namespace NoisyXor.Circular
open Complexity Cryptography

/-- A key has a block of `2 ^ u` bits for each element of `H`. -/
abbrev Key (H : Type) (u : ℕ) : Type := H → Str u → F2

/-- A position in each block, and a right side. -/
abbrev Sample (H : Type) (u : ℕ) : Type := (H → Str u) × F2

variable {H : Type} [Fintype H] {u R B c q M : ℕ} {μ : ℝ}

/-- What is left of the right side when the true value under `x` is taken away. -/
def residue (x : Key H u) (p : Sample H u) : F2 := p.2 + ∑ h, x h (p.1 h)

/-- The residue of the first sample that has the position `v` in the block `h`. -/
def vote (x : Key H u) (h : H) (v : Str u) (group : Fin B → Sample H u) : F2 :=
  residue x (firstPassing (fun p => p.1 h = v) 0 group)

/-- The majority of the votes of `R` groups. -/
def readEntry (x : Key H u) (h : H) (v : Str u) (groups : Fin R → Fin B → Sample H u) : F2 :=
  majority fun r => vote x h v (groups r)

/-- The constant `c` is large enough for the noise rate `μ`. -/
structure Reliable (μ : ℝ) (c : ℕ) : Prop where
  nonneg : 0 ≤ μ
  search : 1 / 2 ^ c ≤ (1 / 2 - μ) / 2
  majority : 1 ≤ 2 * c * ((1 / 2 - μ) / 2) ^ 2

theorem Reliable.le_one (reliable : Reliable μ c) : μ ≤ 1 := by
  linarith [reliable.search, show (0 : ℝ) < 1 / 2 ^ c by positivity]

theorem exists_reliable (nonneg : 0 ≤ μ) (rate : μ < 1 / 2) : ∃ c, Reliable μ c := by
  have pos : 0 < (1 / 2 - μ) / 2 := by linarith
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one pos (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨b, hb⟩ := exists_nat_ge (1 / ((1 / 2 - μ) / 2) ^ 2)
  rw [div_le_iff₀ (by positivity)] at hb
  refine ⟨a + b, nonneg, le_trans ?_ ha.le, hb.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
  · rw [← one_div_pow]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · exact_mod_cast (by omega : b ≤ 2 * (a + b))

section
variable {x x' : Key H u} {h : H} {v : Str u} {entry : F2}

/-- A vote is wrong only if the group misses the position, or if the sample is noisy. -/
theorem vote_is_right (reliable : Reliable μ c)
    (differs : ∀ a : H → Str u, a h = v → ∑ i, x' i (a i) + ∑ i, x i (a i) = entry) :
    1 / 2 + (1 / 2 - μ) / 2 ≤ ((paritySample μ x').iid (Fin (2 ^ u * c))).pr (vote x h v · = entry) := by
  have position : ((unif (H → Str u)).pr fun a => a h = v) = 1 / 2 ^ u := by
    simpa using pr_eq_of_unif (law_apply (K := fun _ : H => Str u) h) v
  have passes : ((paritySample μ x').pr fun p => p.1 h = v) = 1 / 2 ^ u :=
    (congrArg (·.pr fun a => a h = v) ((unif (H → Str u)).prod_map_fst (bernoulliBit μ))).trans position
  have clean : ((paritySample μ x').pr fun p => p.1 h = v ∧ residue x p = entry) = 1 / 2 ^ u * (1 - μ) := by
    have quiet : (bernoulliBit μ).pr (· = 0) = 1 - μ :=
      (mass_bernoulliBit reliable.nonneg reliable.le_one 0).trans (ite_eq_right zero_ne_one)
    rw [← position, ← quiet, ← Law.pr_prod_and]
    refine Law.pr_congr ((unif (H → Str u)).prod (bernoulliBit μ))
      (E := fun w => w.1 h = v ∧ residue x (w.1, ∑ i, x' i (w.1 i) + w.2) = entry) fun w => and_congr_right fun at_v => ?_
    rw [residue, add_right_comm, differs _ at_v, add_eq_left]
  have close := close_firstPassing (paritySample μ x') (E := fun p => p.1 h = v) 0 (Q := 2 ^ u) (T := c)
    (by rw [passes]; simp) le_rfl
  have found := close.symm.pr_le (residue x · = entry)
  rw [Law.pr_cond (by rw [passes]; positivity), clean, passes, mul_div_cancel_left₀ _ (by positivity), Law.pr_map] at found
  unfold vote
  linarith [reliable.search]

theorem readEntry_is_right (reliable : Reliable μ c)
    (differs : ∀ a : H → Str u, a h = v → ∑ i, x' i (a i) + ∑ i, x i (a i) = entry) :
    (((paritySample μ x').iid (Fin (2 ^ u * c))).iid (Fin (c * q))).pr (readEntry x h v · ≠ entry) ≤ 1 / 2 ^ q := by
  have tail := Law.hoeffding_majority (fun _ : Fin (c * q) => (paritySample μ x').iid (Fin (2 ^ u * c)))
    (fun _ group => vote x h v group = entry) (fun _ => vote_is_right reliable differs)
    (le_trans (by positivity) reliable.search)
  refine le_trans (Law.pr_mono _ fun _ => two_mul_card_le_of_majority_ne) (tail.trans (exp_neg_le_one_div_two_pow ?_))
  rw [Fintype.card_fin, Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_left reliable.majority (Nat.cast_nonneg (α := ℝ) q)]

end

/-- `M` bounds the dimensions of keys and samples. -/
structure Fits (H : Type) [Fintype H] (u M : ℕ) : Prop where
  two : 2 ≤ M
  blocks : Fintype.card H ≤ M
  positions : 2 ^ u ≤ M
  samples : Nat.card (Sample H u) ≤ M
  length : len (Sample H u) ≤ M

theorem Fits.address (fits : Fits H u M) : u ≤ M := Nat.lt_two_pow_self.le.trans fits.positions

theorem hasCirc_residue (fits : Fits H u M) : HasCirc (fun w : Key H u × Sample H u => residue w.1 w.2) (M ^ 6) := by
  have lookup (h : H) := HasCirc.lookup (s := 0) (t := 0) (T := fun w : Key H u × Sample H u => w.1 h)
    (a := fun w => w.2.1 h) (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))
  refine (HasCirc.op (· + ·) (IsProj.id.snd.snd.hasCirc (s := 0)) (.sum Finset.univ fun h _ => lookup h)).mono ?_
  have ⟨two, _, _, _, _⟩ := fits
  have := fits.address
  simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, len_fun, len_F2]
  monomial_bound two

theorem hasCirc_readEntry (fits : Fits H u M) (hR : R ≤ M) (hB : B ≤ M) (h : H) (v : Str u) :
    HasCirc (fun w : Key H u × (Fin R → Fin B → Sample H u) => readEntry w.1 h v w.2) (M ^ 13) := by
  classical
  have votes (r : Fin R) := (hasCirc_residue fits).comp₂ (φ := residue)
    (IsProj.id.fst.hasCirc (s := 0)) ((hasCirc_firstPassing_table (fun p : Sample H u => p.1 h = v) 0 B).comp_proj
      (f := fun w : Key H u × (Fin R → Fin B → Sample H u) => w.2 r) (by fun_prop))
  refine (hasCirc_majority_of votes (Fintype.card_fin R).le).mono ?_
  have ⟨two, _, _, _, _⟩ := fits
  rw [← Nat.card_eq_fintype_card]
  monomial_bound two

end NoisyXor.Circular
