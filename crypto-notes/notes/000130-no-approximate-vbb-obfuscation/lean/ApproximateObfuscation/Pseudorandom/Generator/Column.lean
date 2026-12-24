import ApproximateObfuscation.Pseudorandom.Generator.FreshBits
import ApproximateObfuscation.Pseudorandom.Generator.Replacement
import Shared.Cryptography.OneWay.Stretch

/-!
# The hash of a column is pseudorandom

A column holds independent entries of the stream, equally many from each position. Almost surely, more of their bits are fresh
than the hash is long. Were these bits coins, the hash would be nearly uniform by the leftover hash lemma, and no efficient test
notices that they are not.
-/

set_option synthInstance.maxSize 2048

noncomputable section

namespace ApproximateObfuscation.Generator

open Complexity Cryptography Hill Finset Filter Shared

/-! ## Tests -/

theorem pr_flip (A : Law F2) : (A.map (· + 1)).pr (· = 1) = 1 - A.pr (· = 1) :=
  (A.pr_congr fun _ => F2.add_one_eq_one_iff).trans (A.pr_not _)

/-- Show `D` a sample of `μ` or of `ν` at random, and accept if it says which. -/
def challenge {X : Type} (D : X → Law F2) (μ ν : Law X) : Law F2 :=
  (unif F2).bind fun coin => if coin = 1 then μ.bind D else (ν.bind D).map (· + 1)

theorem ex_value_challenge {X Z : Type} (D : X → Law F2) (ζ : Law Z) (μ ν : Z → Law X) :
    ζ.ex (value fun z => challenge D (μ z) (ν z)) = (1 + gap D (ζ.bind μ) (ζ.bind ν)) / 2 := by
  have each (z : Z) : value (fun z => challenge D (μ z) (ν z)) z = (1 + gap D (μ z) (ν z)) / 2 := by
    rw [value, challenge, Law.pr_bind, ex_unif_F2, ite_eq_right zero_ne_one, ite_eq_left rfl, pr_flip, gap, Law.pr_bind, Law.pr_bind]
    ring
  simp only [ζ.ex_congr each, gap, Law.ex_div_const, Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_bind]

/-- For indistinguishability it is enough to bound the gap on one side, and a fixed polynomial factor does not matter. -/
theorem indist_of_gap_le {𝒜 : Attackers} {X : ℕ → Type} [∀ n, Coded (X n)] {μ ν : ∀ n, Law (X n)} (B : ℕ → ℕ)
    (hB : PTime enc B) (h : ∀ e, 𝒜.Knows e → ∀ D : ∀ n, X n → Law F2, (PSample (ext e X) fun p => D p.1 p.2) →
      ∀ M : ℕ → ℕ, PTime e M → (∀ n, 0 < M n) → ∀ᶠ n in atTop, gap (D n) (μ n) (ν n) ≤ B n / M n) : 𝒜.Indist μ ν := by
  refine fun e he D hD => negligible_def.2 fun c => ?_
  have hM : PTime e fun n => B n * n ^ c + 1 := he.ptime (by ptime)
  filter_upwards [h e he D hD _ hM fun _ => Nat.succ_pos _,
    h e he (fun n x => (D n x).map (· + 1)) (by ptime) _ hM fun _ => Nat.succ_pos _, eventually_gt_atTop 0] with n upper lower pos
  have small : (B n / (B n * n ^ c + 1 : ℕ) : ℝ) ≤ 1 / n ^ c := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    linarith
  simp only [gap, pr_flip, Law.ex_sub, Law.ex_const] at upper lower ⊢
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## Columns -/

section OneLength
variable {I V : Type} [Fintype I] (ℓ : ℕ) (list : I → V × F2)

/-- A random matrix, the views in the list, and the hash of its bits. -/
def withHash : Law (((Fin ℓ → I → F2) × (I → V)) × Str ℓ) :=
  law fun H : Fin ℓ → I → F2 => ((H, fun p => (list p).1), fun a => H a ⬝ᵥ fun p => (list p).2)

/-- The same with a uniform string in place of the hash. -/
def withCoins : Law (((Fin ℓ → I → F2) × (I → V)) × Str ℓ) :=
  (unif (Fin ℓ → I → F2)).bind fun H => law fun u : Str ℓ => ((H, fun p => (list p).1), u)

variable {Z X : Type} {L ℓ : ℕ} (g : Z × X → Str L)

/-- The leftover hash lemma, for a list in which `ℓ + 2 k` of the bits are coins. -/
theorem close_of_marked {k : ℕ} (i : I → Fin L) (s : I → (Z × X) × Bool) (many : ℓ + 2 * k ≤ #{p | (s p).2 = true}) :
    Close (1 / 2 ^ k) ((Law.pi fun p => entry g (i p) (s p)).bind (withHash ℓ))
      ((Law.pi fun p => entry g (i p) (s p)).bind (withCoins ℓ)) := by
  unfold entry
  rw [← law_pi_eq_pi]
  convert (close_hash_subcube (fun p => (s p).2 = true) (fun p => g (s p).1 (i p)) many).map
    fun q => ((q.1, fun p => view g (i p) (s p).1), q.2) using 1
  · exact Law.bind_comm (unif (I → F2)) (unif (Fin ℓ → I → F2)) _
  · exact Law.bind_const (unif (I → F2)) (withCoins ℓ fun p => (view g (i p) (s p).1, 0))

/-- A column has `r` independent entries from each position of the stream `g`. -/
def column [Finite Z] [Nonempty Z] [Finite X] [Nonempty X] (r : ℕ) : Law (Fin L × Fin r → (Z × Str L) × F2) :=
  law fun (w : Fin L × Fin r → Z × X) p => (view g p.1 (w p), g (w p) p.1)

theorem column_eq [Finite Z] [Nonempty Z] [Finite X] [Nonempty X] (r : ℕ) :
    column g r = Law.pi fun p : Fin L × Fin r => (unif (Z × X)).bind fun w => entry g p.1 (w, false) := by
  simp only [entry, Bool.false_eq_true, ite_false, law_const]
  exact law_pi_eq_pi fun (p : Fin L × Fin r) (w : Z × X) => (view g p.1 w, g w p.1)

end OneLength

/-- **One column.** Its hash looks uniform, given the matrix and all that comes before the column in the streams. -/
theorem indist_column {𝒜 : Attackers} {m : ℕ → ℕ} {f : ∀ n, Str n → Str (m n)} (hm : PTime enc m) (hf : Efficient f)
    (hard : 𝒜.CannotInvert f) : 𝒜.Indist (fun n => (column (stream (f n)) (copies n)).bind (withHash (yield n)))
      fun n => (column (stream (f n)) (copies n)).bind (withCoins (yield n)) := by
  refine indist_of_gap_le (fun n => 3 + 30 * ((3 * n + 1) * copies n)) (by ptime [ptime_copies]) fun e he D hD M hM pos => ?_
  have hstream := efficient_stream hm hf
  have hn := he.parameter
  have hr := he.ptime ptime_copies
  have hℓ := he.ptime ptime_yield
  replace hm := he.ptime hm
  -- Turn the distinguisher into tests of single entries. None of these notices the replacement of fresh bits.
  obtain ⟨tests, htests, replacement⟩ := exists_entryTests (e := e) (I := fun n => Fin (3 * n + 1) × Fin (copies n))
    (fun n p => entry (stream (f n)) p.1) (fun n => unif (Rows n (m n) × Str n))
    (fun n list => challenge (D n) (withHash (yield n) list) (withCoins (yield n) list)) hM pos (by ptime) (by ptime)
    (by ptime) (by unfold entry view entriesBefore; ptime [hstream.call]) (by unfold challenge withHash withCoins; ptime)
  filter_upwards [fresh_bits hard he (fun _ j => j.1.1) tests hm hM pos (by ptime) (by ptime) htests]
  rintro n ⟨k, hk, spare, unnoticed⟩
  have total := replacement n (fun p w => Fresh (f n) k p.1 w.2) (yield n + 2 * k) (3 / M n) ((1 + 1 / 2 ^ k) / 2)
    (by positivity) unnoticed fun s many => by
      rw [ex_value_challenge]
      gcongr
      exact (le_abs_self _).trans ((close_of_marked (stream (f n)) Prod.fst s many).abs_ex_sub_le (value_nonneg _)
        (value_le_one _))
  have rare := pr_few_fresh_le (f n) hk
  simp only [← column_eq, ex_value_challenge, ← unif_fun, decide_eq_true_eq, Fintype.card_prod, Fintype.card_fin] at total
  generalize (3 * n + 1) * copies n = height at total ⊢
  push_cast
  linear_combination 2 * total + 2 * rare + 3 * spare

end ApproximateObfuscation.Generator
