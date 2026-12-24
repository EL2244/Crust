import GoldreichFromLpn.Negligible.HardCore
import Shared.Cryptography.OneWay.ManyBits
import Shared.Probability.Concentration.CountingEvents
import Shared.Probability.Independence

/-!
# Masking many copies of a weak generator

Write the outputs of independent copies as the rows of a table. Given the earlier columns, all but a few bits of a
column look uniform. So the whole column looks uniform once we add a mask of which any few bits are independent.
-/

noncomputable section
namespace GoldreichFromLpn
open Complexity Cryptography Finset

variable {X ι : Type} [Bits X] [Fintype ι] {R : Law (ι → F2)} {m s t T : ℕ} {ε γ : ℝ}

/-- A `t`-wise independent mask makes a string uniform, if all but `t` of its bits already are. -/
theorem mask_covers (independent : R.KWiseUniform t) (free : ι → Bool) (b : ι → F2) (few : #{c | free c = false} ≤ t) :
    (R.bind fun r => law fun (u : ι → F2) c => (if free c then u c else b c) + r c) = unif (ι → F2) :=
  calc _ = R.bind fun r => law fun (u : ι → F2) c => if free c = false then b c + r c else u c :=
    R.bind_congr fun r => by
        rw [← law_comp (law_add_right r) fun (u : ι → F2) c => if free c = false then b c + r c else u c]
        exact law_congr fun u => funext fun c => by cases free c <;> rfl
    _ = (unif (ι → F2)).bind fun u => law fun (r : ι → F2) c => if free c = false then b c + r c else u c :=
        (Law.bind_comm ..).trans <| Law.bind_congr _ fun u => independent.map_eq_law few fun r r' agree =>
          funext fun c => ite_congr rfl (fun h => by rw [agree c (by simpa using h)]) fun _ => rfl
    _ = (unif (ι → F2)).bind fun u => law fun (r : ι → F2) c => if free c = false then r c else u c :=
        Law.bind_congr _ fun u => law_comp (law_add_left b) fun (r : ι → F2) c => if free c = false then r c else u c
    _ = _ := by simpa only [law, unif_fun] using Law.pi_resample (fun _ : ι => unif F2) fun c => free c = false

/-- The advantage against one column: the hard-core lemma errs a little for each copy, and more than `t` of the bits may
lie outside their hard cores. -/
def columnError (copies t : ℕ) (ε γ : ℝ) : ℝ := copies * γ + (copies * (2 * ε + γ)) ^ (t + 1)

/-- **One column.** -/
theorem masked_column {μ : Law (X × F2)} (hard : Unpredictable μ (T * (s + 1) + (T + 2) ^ 3) (1 / 2 + ε)) (hγ : 0 ≤ γ)
    (rounds : 1 < T * γ ^ 2) (independent : R.KWiseUniform t) :
    (R.bind fun r => (μ.iid ι).map fun w => (fun c => (w c).1, fun c => (w c).2 + r c))
      ≈[s, columnError (Fintype.card ι) t ε γ] ((μ.iid ι).map fun w c => (w c).1).prod (unif (ι → F2)) := by
  obtain ⟨marked, rfl, rare, looks⟩ := exists_hardCore hard hγ rounds
  refine (Indist.bind R fun r => (looks.iid ι).map_shift (by fun_prop)).trans (Close.indist ?_)
  have few : ((marked.iid ι).pr fun q => t + 1 ≤ #{c | (q c).2 = false}) ≤
      (Fintype.card ι * (2 * ε + γ)) ^ (t + 1) := by
    have nonneg : 0 ≤ ∑ _c : ι, marked.pr (·.2 = false) := sum_nonneg fun _ _ => Law.pr_nonneg ..
    refine (Law.pr_le_card_le_pow_div_factorial (fun _ : ι => marked) univ (fun _ q => q.2 = false) (t + 1)).trans
      ((div_le_self (pow_nonneg nonneg _) (Nat.one_le_cast.2 (Nat.factorial_pos _))).trans
        (pow_le_pow_left₀ nonneg ?_ _))
    exact (sum_le_card_nsmul _ _ _ fun _ _ => rare).trans_eq (nsmul_eq_mul ..)
  convert (Close.of_bad (marked.iid ι) fun q good => congrArg (Law.map · (Prod.mk fun c => (q c).1.1))
    (mask_covers independent (fun c => (q c).2) (fun c => (q c).1.2) (not_lt.1 good))).mono few using 1
  · simp only [Law.iid, Law.pi_bind, ← law_pi_eq_pi, Law.bind_map, law_map]
    exact Law.bind_comm ..
  · rw [Law.iid, Law.pi_map]
    rfl

/-- A generator with advantage `ε` has no bit that can be predicted from the earlier ones with a larger advantage. -/
theorem next_bit {μ : Law (X × Str m)} {ν : Law X} (weak : μ ≈[s + 1, ε] ν.prod (unif (Str m))) (i : Fin m) :
    Unpredictable (μ.map fun v => ((v.1, entriesBefore i v.2), v.2 i)) s (1 / 2 + ε) := fun A circuit => by
  have test := weak (fun v => if A (v.1, entriesBefore i v.2) = v.2 i then 1 else 0)
    ((circuit.comp_proj (f := fun v : X × Str m => (v.1, entriesBefore i v.2)) (by unfold entriesBefore; fun_prop)).op
      (fun a b => if a = b then 1 else 0) (IsProj.hasCirc (f := fun v : X × Str m => v.2 i) (s := 0) (by fun_prop)))
  have fair (x : X) : ((unif (Str m)).pr fun y => A (x, entriesBefore i y) = y i) = 1 / 2 := by
    have earlier (y : Str m) (b : F2) : entriesBefore i (Function.update y i b) = entriesBefore i y :=
      funext fun j => ite_congr rfl (fun lt => Function.update_of_ne (Fin.ne_of_lt lt) ..) fun _ => rfl
    rw [unif_fun, Law.pr_pi_update _ i]
    simp [earlier, eq_comm (a := A _), pr_unif_eq]
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not, Law.pr_prod, fair, Law.ex_const] at test
  rw [Law.pr_map]
  linarith [(abs_le.1 test).2]

/-- The public parameters of all copies, and the table of their outputs, with a fresh mask added to each column. -/
def masked (μ : Law (X × Str m)) (R : Law (ι → F2)) : Law ((ι → X) × (Fin m → ι → F2)) :=
  ((μ.iid ι).prod (R.iid (Fin m))).map fun ω => (fun c => (ω.1 c).1, fun i c => (ω.1 c).2 i + ω.2 i c)

/-- **The masked table is pseudorandom,** by a hybrid argument over its columns. -/
theorem masked_pseudorandom {μ : Law (X × Str m)} {ν : Law X}
    (weak : μ ≈[T * (s + 1) + (T + 2) ^ 3 + 1, ε] ν.prod (unif (Str m))) (hγ : 0 ≤ γ) (rounds : 1 < T * γ ^ 2)
    (independent : R.KWiseUniform t) :
    PseudorandomGiven (masked μ R) s (m * (2 * columnError (Fintype.card ι) t ε γ)) := by
  rw [two_mul]
  refine pseudorandomGiven_of_blocks fun i => ?_
  let earlier (r : Fin m → ι → F2) (v : ι → X × Str m) :=
    (fun c => (v c).1, entriesBefore i fun j c => (v c).2 j + r j c)
  refine Indist.pseudorandomGiven
    (μ := (R.iid (Fin m)).bind fun r => (μ.iid ι).map fun w => earlier r fun c => ((w c).1, entriesBefore i (w c).2)) ?_
  have column := Indist.bind (R.iid (Fin m)) fun r => (masked_column (next_bit weak i) hγ rounds independent).map_shift
    (f := fun v => (earlier r v.1, v.2)) (by unfold earlier entriesBefore; fun_prop)
  simp only [Law.iid, Law.pi_map] at column
  convert column using 1
  · refine Law.ext' fun ψ => (Law.ex_prod' ..).trans ((Law.ex_pi_update _ i _).trans ?_)
    refine Law.ex_congr _ fun r => Law.ex_congr _ fun fresh => Law.ex_congr _ fun w => congrArg ψ ?_
    refine Prod.ext (Prod.ext rfl (funext fun j => ite_congr rfl (fun lt => ?_) fun _ => rfl)) (by simp)
    simp [entriesBefore, lt, Fin.ne_of_lt lt]
  · rfl

end GoldreichFromLpn
