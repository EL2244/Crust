import MaxCutOneWay.Background.Resize
import MaxCutOneWay.Sanity.HardProblems
import MaxCutOneWay.Sanity.MustRead

/-!
# Some functions are as hard to invert as the theorems conclude

In each model, some function meets the definition of one-wayness. What the theorems add is a function that is also easy
to compute.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Cryptography Filter

/-! ## Programs -/

/-- Whoever does not know `s` can only guess `z` from `z + s`. -/
theorem ex_inversion_add {N : ℕ} (A : Str N → Law (Str N)) :
    ((unif (Str N)).ex fun s => inversion (fun z => z + s) A) = 1 / 2 ^ N :=
  calc _ = (unif (Str N)).ex fun z => (unif (Str N)).ex fun y => (A y).pr (· = z) := by
        simp only [inversion, add_left_inj]
        exact (Law.ex_comm ..).trans (Law.ex_congr _ fun z => ex_unif_equiv (.addLeft z) fun y => (A y).pr (· = z))
    _ = (unif (Str N)).ex fun y => (A y).ex fun z' => (unif (Str N)).pr (· = z') :=
        (Law.ex_comm ..).trans (Law.ex_congr _ fun y => (Law.ex_comm ..).trans
          (Law.ex_congr _ fun z' => Law.pr_congr _ fun _ => eq_comm))
    _ = _ := by simp [pr_unif_eq]

open Exponential in
/-- Programs get no advice, so adding a suitable string at each length is one-way against them (but not efficient). -/
theorem exists_oneWay_for_programs (n : ℕ → ℕ) {ε : ℝ} (lt : ε < 1) :
    ∃ s : ∀ N, Str N, OneWayForPrograms n (fun N (z : Str N) => z + s N) (exponential ε) := by
  have : Nonempty Complexity.WordRAM.Machine := ⟨[], 0⟩
  obtain ⟨machine, all⟩ := exists_surjective_nat Complexity.WordRAM.Machine
  let read (N : ℕ) (output : List ℕ) : Str N := ofWires _ fun p => output.getD p 0 = 1
  have undo (N : ℕ) (z : Str N) : read N (cells z) = z := by simp only [read, getD_cells]; simp
  let run (i N : ℕ) (y : Str N) : Law (Str N) := ((machine i).program.outputLaw
    ((machine i).wordLength (N :: n N :: cells y)) (N :: n N :: cells y) ⌊exponential ε N⌋₊).map (read N)
  -- At the length `N`, some string is good against the first `N` programs.
  choose s good using fun N =>
    (unif (Str N)).exists_le_ex fun s => ∑ i ∈ Finset.range N, inversion (fun z => z + s) (run i N)
  simp only [Law.ex_sum, ex_inversion_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at good
  refine ⟨s, fun A ⟨M, runs⟩ => ?_⟩
  obtain ⟨i, rfl⟩ := all M
  filter_upwards [runs, eventually_gt_atTop i,
    (Grows.infer (f := fun N => N + 1) (b := 0)).le (1 - ε) (sub_pos.2 lt)] with N runs large few
  have same : run i N = A N := funext fun y => (congrArg (Law.map · (read N)) (runs y).2).trans (by simp [undo])
  have one := Finset.single_le_sum (f := fun i => inversion (fun z => z + s N) (run i N))
    (fun _ _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..) (Finset.mem_range.2 large)
  have whole : exponential (1 - ε) N * exponential ε N = 2 ^ N := by
    rw [← exponential_add, sub_add_cancel, exponential, one_mul, Real.rpow_natCast]
  rw [scale_rpow, Nat.cast_succ] at few
  refine (same ▸ one.trans (good N)).trans_lt ?_
  rw [mul_one_div, div_lt_div_iff₀ (by positivity) (exponential_pos ..), one_mul, ← whole]
  exact mul_lt_mul_of_pos_right ((lt_add_one _).trans_le few) (exponential_pos ..)

/-! ## Circuits -/

/-- Hide the second half of the input under a function of the first. -/
def hide {N : ℕ} (h : Str N → Str N) (x : Str N × Str N) : Str N × Str N := (x.1, x.2 + h x.1)

open Classical in
/-- A random `h` agrees with each of few maps at few places, since the mean of `2 ^ agreements` is at most 4. -/
theorem exists_far_from {ι : Type} {N : ℕ} (s : Finset ι) (u : ι → Str N → Str N) :
    ∃ h : Str N → Str N, ∀ i ∈ s, (2 : ℝ) ^ (Finset.univ.filter fun a => u i a = h a).card ≤ s.card * 4 := by
  have power (i : ι) (h : Str N → Str N) :
      (2 : ℝ) ^ (Finset.univ.filter fun a => u i a = h a).card = ∏ a, (1 + if h a = u i a then 1 else 0) := by
    rw [← Finset.prod_const, Finset.prod_filter]
    exact Finset.prod_congr rfl fun a _ => by by_cases e : u i a = h a <;> simp [e, eq_comm, one_add_one_eq_two]
  have mean (i : ι) : ((unif (Str N → Str N)).ex fun h => ∏ a, (1 + if h a = u i a then 1 else 0 : ℝ)) ≤ 4 := by
    rw [ex_unif_prod fun a (v : Str N) => (1 + if v = u i a then 1 else 0 : ℝ)]
    have one (a : Str N) : ((unif (Str N)).ex fun v => (1 + if v = u i a then 1 else 0 : ℝ)) =
        1 + 1 / Fintype.card (Str N) := by
      rw [Law.ex_add, Law.ex_const, ← pr_unif_eq (u i a), Law.pr]
      congr!
    simp only [one, Finset.prod_const, Finset.card_univ]
    rw [one_div]
    exact Real.one_add_inv_pow_le_exp.trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  obtain ⟨h, good⟩ := (unif (Str N → Str N)).exists_le_ex fun h => ∑ i ∈ s, ∏ a, (1 + if h a = u i a then 1 else 0 : ℝ)
  rw [Law.ex_sum] at good
  refine ⟨h, fun i mem => (power i h).trans_le (le_trans ?_ (good.trans ?_))⟩
  · exact Finset.single_le_sum (f := fun i => ∏ a, (1 + if h a = u i a then 1 else 0 : ℝ))
      (fun _ _ => by positivity) mem
  · exact (Finset.sum_le_sum fun i _ => mean i).trans_eq (by simp)

/-- To invert `hide h` is to compute `h`, and there are few circuits with `s` gates. -/
theorem exists_hide (N s : ℕ) (le : s ≤ 2 ^ N) : ∃ h : Str N → Str N, ∀ A, InSize A s →
    inversion (hide h) A ≤ ((N + 4) * (2 * s + 2 * N) + N + 2 : ℕ) / 2 ^ N := by
  classical
  have length : Written.length (Str N × Str N) = 2 * N :=
    (congrArg₂ (· + ·) (length_str N) (length_str N)).trans (two_mul N).symm
  obtain ⟨maps, few, all⟩ := Complexity.exists_finset_mapInSize (Fin (Written.length (Str N × Str N)))
    (Fin (Written.length (Str N × Str N))) s
  simp only [Fintype.card_fin] at few
  obtain ⟨h, far⟩ := exists_far_from (maps ×ˢ (Finset.univ : Finset (Str N)))
    fun p a => (ofWires (Str N × Str N) (p.1 (wires (a, p.2)))).2 + p.2
  refine ⟨h, fun A ⟨C, ⟨r, _, g, circuit, coins⟩, same⟩ => ?_⟩
  rw [Nat.floor_natCast] at circuit
  have twice (v w : Str N) : v + w + w = v := funext fun i => CharTwo.add_cancel_right ..
  have undo : Function.Involutive (hide h) := fun x => Prod.ext rfl (twice ..)
  have count : (maps ×ˢ (Finset.univ : Finset (Str N))).card * 4 ≤ 2 ^ ((N + 4) * (2 * s + 2 * N) + N + 2) := by
    have wires : 4 * (2 * N + 2 + s) ≤ 2 ^ (N + 4) := by have := N.lt_two_pow_self; rw [pow_add]; omega
    rw [Finset.card_product, pow_add, pow_add, pow_mul, pow_add (2 ^ (N + 4))]
    rw [show (Finset.univ : Finset (Str N)).card = 2 ^ N by simp]
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (few.trans ?_))
    rw [length]
    gcongr
    omega
  calc inversion (hide h) A
      = (unif (Str N × Str N)).ex fun y => (A y).pr (hide h · = y) :=
        ex_unif_equiv undo.toPerm fun y => (A y).pr (hide h · = y)
    _ = (unif (Str N × Str N)).ex fun y => (unif (Str r)).pr fun ρ => hide h (ofWires _ (g (wires y, ρ))) = y :=
        Law.ex_congr _ fun y => by
          simpa using congrArg (Law.pr · fun w => hide h (ofWires _ w) = y) ((same y).symm.trans (coins _))
    _ = (unif (Str r)).ex fun ρ => (unif (Str N)).ex fun b => (unif (Str N)).pr fun a =>
          hide h (ofWires _ (g (wires (a, b), ρ))) = (a, b) :=
        (Law.ex_comm ..).trans (Law.ex_congr _ fun ρ => (ex_unif_pair _).trans (Law.ex_comm ..))
    _ ≤ _ := Law.ex_le_const _ fun ρ => Law.ex_le_const _ fun b => by
        have small := all (fun w => g (w, ρ))
          (Complexity.hasCirc_iff_mapInSize.1 (circuit.comp_proj (Complexity.IsProj.id.prodMk (.const _))))
        have bound := (far (_, b) (Finset.mem_product.2 ⟨small, Finset.mem_univ _⟩)).trans
          (b := _) (c := 2 ^ ((N + 4) * (2 * s + 2 * N) + N + 2)) (by exact_mod_cast count)
        rw [pr_unif, show (Fintype.card (Str N) : ℝ) = 2 ^ N by simp]
        refine div_le_div_of_nonneg_right (Nat.cast_le.2 (le_trans (Finset.card_le_card fun a => ?_)
          ((pow_le_pow_iff_right₀ one_lt_two).1 bound))) (by positivity)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hide, Prod.ext_iff]
        rintro ⟨first, second⟩
        rw [first] at second
        exact (congrArg _ second.symm).trans (funext fun i => CharTwo.add_cancel_left ..)

open Exponential in
/-- For a suitable `h` at each length, this is one-way against circuits (but not efficient). -/
theorem exists_oneWay_for_circuits {ε : ℝ} (nonneg : 0 ≤ ε) (lt : ε < 1 / 2) :
    ∃ h : ∀ N, Str N → Str N, OneWayForCircuits (fun N => hide (h N)) (exponential ε) := by
  have floor (N) := Nat.floor_le (exponential_pos ε N).le
  have whole (N : ℕ) : exponential 1 N = 2 ^ N := by rw [exponential, one_mul, Real.rpow_natCast]
  choose h hard using fun N => exists_hide N ⌊exponential ε N⌋₊
    (Nat.cast_le (α := ℝ).1 ((floor N).trans ((exponential_mono (by linarith) N).trans_eq ((whole N).trans (by simp)))))
  have size : Grows (fun N => ⌊exponential ε N⌋₊) ε := ⟨nonneg, fun b lt => .of_forall fun N =>
    (floor N).trans ((exponential_mono lt.le N).trans_eq (scale_rpow b N).symm)⟩
  have small (f : ℕ → ℕ) [h : Small f] : Grows f 0 := h.grows
  have bound : Grows (fun N => (N + 4) * (2 * ⌊exponential ε N⌋₊ + 2 * N) + N + 2 + 1) ε :=
    (((small fun N => N + 4).mul (hg := ((Grows.const 2).mul (hg := size)).add (hg := small fun N => 2 * N))).add
      (hg := small fun N => N + 3)).mono
  refine ⟨h, (bound.le (1 - ε) (by linarith)).mono fun N few A small => ?_⟩
  rw [scale_rpow, Nat.cast_succ] at few
  refine (hard N A (by simpa only [InSize, Nat.floor_natCast] using small)).trans_lt ?_
  rw [div_lt_div_iff₀ (by positivity) (exponential_pos ..), one_mul, ← whole, ← sub_add_cancel 1 ε, exponential_add]
  exact mul_lt_mul_of_pos_right ((lt_add_one _).trans_le few) (exponential_pos ..)

end MaxCutOneWay
