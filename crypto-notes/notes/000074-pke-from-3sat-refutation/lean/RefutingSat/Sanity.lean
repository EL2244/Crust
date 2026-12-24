import RefutingSat.Statements.Sanity
import RefutingSat.Hints.Problem
import RefutingSat.Hints.Witnesses
import RefutingSat.Circuits.Reading
import Shared.Cryptography.Monotonic
import Shared.LinearAlgebra.GrowthTactic
import Shared.Probability.Triangular

/-! # Proofs of the tests of the definitions -/

noncomputable section
namespace RefutingSat
open Complexity Cryptography Finset

variable {k n : ℕ} [NeZero n]

theorem pr_variables (E : (Fin k → Fin n) → Prop) :
    ((unif (Clause k n)).pr fun C => E fun l => (C l).1) = (unif _).pr E :=
  pr_unif_comp (law_pi_unif fun _ => law_fst id) E

theorem randomClause_falsified (model : Model) (x : Fin n → F2) :
    (randomClause k n model).pr (Falsifies x) = 1 / 2 ^ k := by
  have uniform : (unif (Clause k n)).pr (Falsifies x) = 1 / 2 ^ k := by
    simpa only [true_and, Law.pr_true] using! pr_falsifies (k := k) (fun _ => x) fun _ => True
  cases model with
  | uniform => exact uniform
  | distinct =>
    rcases ((unif (Clause k n)).pr_nonneg Distinct).eq_or_lt with none | pos
    · rw [randomClause, Law.cond_of_pr_eq_zero none.symm, uniform]
    · rw [randomClause, Law.pr_cond pos, div_eq_iff pos.ne', mul_comm, mul_one_div]
      exact (pr_falsifies (fun _ => x) Function.Injective).trans (by rw [← pr_variables]; rfl)

theorem rarely_satisfiable : RarelySatisfiable := by
  intro model k n m _
  refine (Law.pr_exists_le_card_mul_const _ (p := (1 - 1 / 2 ^ k) ^ m) fun x => ?_).trans_eq (by simp)
  rw [randomFormula, Law.pr_iid_forall _ (¬Falsifies x ·), Law.pr_not, randomClause_falsified, Fintype.card_fin]

theorem exhaustive_search_refutes : ExhaustiveSearchRefutes := by
  refine ⟨4 ^ (10 + 1), fun model n m _ many hard => ?_⟩
  rw [← budget_eq] at hard
  have := n.lt_two_pow_self
  have easy : Easy (2 ^ n + m) 10 (Satisfiable : Formula 3 n m → Prop) :=
    .exists (by simp) fun x => .forall (by simp) fun i => Easy.map (.forall (by simp; omega) fun l =>
      have literal : IsProj fun Φ : Formula 3 n m => Φ i l := (IsProj.apply l).comp (.apply i)
      (Easy.fin literal.fst (by omega)).map₂ (.bit literal.snd) (x · = ·)) Not
  refine hard _ (easy.decide Not) ⟨?_, fun _ => truth_eq_one.1⟩
  have rare : (2 : ℝ) ^ n * (1 - 1 / 2 ^ 3) ^ m ≤ 1 / 2 :=
    calc _ ≤ 2 ^ n * (1 - 1 / 2 ^ 3 : ℝ) ^ (6 * (n + 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) many) (by positivity)
      _ ≤ 2 ^ n * (1 / 2) ^ (n + 1) := by rw [pow_mul]; gcongr; norm_num
      _ = _ := by rw [one_div_pow, pow_succ]; field_simp
  simp only [truth_eq_one, Law.pr_not]
  linarith [rarely_satisfiable model 3 n m]

/-- The few clauses that the circuit reads usually begin with different variables, so they can be satisfied. The others can
be changed without its noticing. -/
theorem tiny_circuits_do_not_refute : TinyCircuitsDoNotRefute := by
  classical
  rintro model n m S _ tiny A circ ⟨half, sound⟩
  obtain ⟨read, few, same⟩ := reads_few_bits circ
  let seen : Finset (Fin m) := read.image (·.1)
  have collide (Φ) (accepted : A Φ = 1) : ¬Function.Injective fun i : seen => (Φ i 0).1 := fun inj => by
    let x : Fin n → F2 := Function.extend (fun i : seen => (Φ i 0).1) (fun i => (Φ i 0).2 + 1) 0
    have flip : ∀ b : F2, b + 1 ≠ b := by decide
    refine sound (fun i => if i ∈ seen then Φ i else fun _ => (0, x 0 + 1)) ((same _ _ fun j mem => ?_).trans accepted)
      ⟨x, fun i falsified => ?_⟩
    · exact congrArg (bit j.2) (ite_eq_left (mem_image_of_mem _ mem))
    · by_cases h : i ∈ seen <;> simp only [h, ite_true, ite_false] at falsified
      exacts [flip _ ((inj.extend_apply _ _ ⟨i, h⟩).symm.trans (falsified 0)), flip _ (falsified 0).symm]
  have large : (18 : ℝ) * (S + 1) ^ 2 ≤ n := by exact_mod_cast tiny
  have eighteen : (18 : ℝ) ≤ n := by nlinarith [S.cast_nonneg (α := ℝ)]
  have spread (a : Fin n) : ((randomClause 3 n model).pr fun C => (C 0).1 = a) ≤ 2 / n := by
    have uniform : ((unif (Clause 3 n)).pr fun C => (C 0).1 = a) = 1 / n := by
      rw [pr_variables (· 0 = a), unif_fun, Law.pr_pi_apply (fun _ : Fin 3 => unif (Fin n)) 0 (· = a), pr_unif_eq,
        Fintype.card_fin]
    have distinct : 1 / 2 ≤ (unif (Clause 3 n)).pr Distinct :=
      (half_injective (by exact_mod_cast eighteen)).trans (pr_variables _).ge
    cases model with
    | uniform => exact uniform.trans_le (by gcongr; norm_num)
    | distinct =>
      refine (Law.pr_cond_le (by linarith) _).trans ?_
      calc _ ≤ 1 / n / (1 / 2 : ℝ) := by rw [uniform]; gcongr
        _ = _ := by field_simp
  have birthday := Law.pr_iid_not_injective_le (ι := seen) ((randomClause 3 n model).map fun C => (C 0).1)
  rw [Law.iid, Law.pi_map, ← Law.pi_map_comp (fun _ : Fin m => randomClause 3 n model) Subtype.val_injective] at birthday
  have pairs : ((Fintype.card seen).choose 2 : ℝ) ≤ (2 * S + 1) * S := by
    have : Fintype.card seen ≤ 2 * S + 1 := (Fintype.card_coe _).trans_le (card_image_le.trans few)
    have bound := Nat.choose_le_choose 2 this
    rw [Nat.choose_two_right (2 * S + 1), Nat.add_sub_cancel, mul_left_comm, Nat.mul_div_cancel_left _ two_pos] at bound
    exact_mod_cast bound
  have rare := (half.trans (Law.pr_mono _ collide)).trans (birthday.trans (mul_le_mul pairs (Law.ex_le_const _ spread)
    (Law.ex_nonneg _ _ (Law.mass_nonneg _)) (by positivity)))
  rw [← mul_div_assoc, le_div_iff₀ (by linarith)] at rare
  nlinarith [S.cast_nonneg (α := ℝ)]

theorem hardness_is_monotone : HardnessIsMonotone := by
  rintro model k n m S _ hard m' fewer S' smaller A circ ⟨half, sound⟩
  rw [randomFormula, Law.iid, ← Law.pi_map_comp (fun _ => randomClause k n model) (Fin.castLE_injective fewer),
    Law.pr_map] at half
  exact hard (fun Φ => A fun i => Φ (Fin.castLE fewer i)) ((circ.mono smaller).comp_proj (.pi fun _ => .apply _))
    ⟨half, fun Φ accepted ⟨x, satisfies⟩ => sound _ accepted ⟨x, fun _ => satisfies _⟩⟩

theorem planting_implies_hardness : PlantingImpliesHardness := by
  rintro model k n m S _ planted ε small satisfiable looks A circ ⟨half, sound⟩
  have never : planted.pr (A · = 1) = 0 := Law.pr_eq_zero_iff.2 fun Φ mem accepted => sound Φ accepted (satisfiable Φ mem)
  linarith [(abs_le.1 (looks A circ)).1]

theorem partite_hardness_is_weaker : PartiteHardnessIsWeaker := by
  intro k clauses size hard
  filter_upwards [hard] with v hard A circ ⟨half, sound⟩
  rw [unif_fun] at half
  exact hard A circ ⟨half, fun Φ accepted ⟨x, satisfies⟩ => sound Φ accepted ⟨fun _ => x, satisfies⟩⟩

theorem rounding_is_harmless : RoundingIsHarmless := by
  intro k clauses clauses' size size' le
  refine ⟨fun hard => ?_, fun model hard => ?_⟩ <;> filter_upwards [hard, le] with v hard ⟨fewer, smaller⟩
  · rintro A circ ⟨half, sound⟩
    have fewer := Nat.floor_le_floor fewer
    exact hard (fun Φ => A fun i => Φ (Fin.castLE fewer i))
      ((circ.mono (Nat.floor_le_floor smaller)).comp_proj (.pi fun _ => .apply _))
      ⟨half.trans (pr_unif_comp (law_restrict (Fin.castLE_injective fewer)) (A · = 1)).ge,
        fun Φ accepted ⟨x, satisfies⟩ => sound _ accepted ⟨x, fun _ => satisfies _⟩⟩
  · exact hardness_is_monotone model k _ _ _ hard _ (Nat.floor_le_floor fewer) _ (Nat.floor_le_floor smaller)

theorem exhaustive_search_decides : ExhaustiveSearchDecides := by
  have decides (k) {σ : ℝ} (one_lt : 1 < σ) : ¬SatIsHard k σ := fun hard => by
    obtain ⟨c, small⟩ := exists_budget_le_two_pow 6
    have numbers : ∀ᶠ n : ℕ in Filter.atTop, 0 < n ∧ (n * 2) ^ k ≤ 2 ^ n ∧ ((2 ^ (c * n) : ℕ) : ℝ) ≤ 2 ^ (n : ℝ) ^ σ := by
      growth
    obtain ⟨n, hard, pos, few, size⟩ := (hard.and numbers).exists
    have easy : Easy (2 ^ n) 6 fun Φ : Clause k n → F2 => ∃ x, ∀ C, Φ C = 1 → ¬Falsifies x C :=
      .exists (by simp) fun x => .forall (by simpa using few) fun C =>
        (Easy.bit (.apply C)).map (· = 1 → ¬Falsifies x C)
    exact hard _ ((easy.decide id).mono ((small n pos _ le_rfl).trans (Nat.le_floor size))) fun _ => truth_eq_one
  refine fun k σ one_lt => ⟨decides k one_lt, fun ε pos hard => ?_⟩
  refine decides k (σ := (1 + σ) / 2) (by linarith) (satIsHard_of_hard (σ := σ) (by linarith) (by linarith) ?_)
  have many : ∀ᶠ v : ℕ in Filter.atTop, ((2 ^ (k + 1) * (k * 2 ^ v + 1) : ℕ) : ℝ) ≤ (2 ^ v) ^ (1 + ε) := by growth
  filter_upwards [hard.hard, many] with v hard many S using hard _ S many

/-- Another secret fits the hints only if it hits the noise wherever it differs from the true one. -/
theorem pr_other_secret_fits {M : ℕ} (g : Str M → Fin M → Str M) (x : Str M) :
    ((hints (g x) x).pr fun Y => ∃ y ∈ univ.erase x, ∀ i, Y i (y i) = g y i) ≤ (1 + 1 / 2 ^ M) ^ M - 1 := by
  let weight (i : Fin M) (b : F2) : ℝ := if b = x i then 1 else 1 / 2 ^ M
  have fits (y : Str M) : ((hints (g x) x).pr fun Y => ∀ i, Y i (y i) = g y i) ≤ ∏ i, weight i (y i) := by
    rw [hints, pr_law, unif_fun, Law.iid, Law.pr_pi_forall _ fun i noise => (if y i = x i then g x i else noise) = g y i]
    refine Finset.prod_le_prod₀ (fun _ _ => Law.pr_nonneg ..) fun i _ => ?_
    by_cases same : y i = x i <;> simp [weight, same, Law.pr_le_one, pr_unif_eq]
  refine (Law.pr_exists_mem_le ..).trans ((sum_le_sum fun y _ => fits y).trans_eq ?_)
  rw [sum_erase_eq_sub (mem_univ x), ← Fintype.prod_sum weight]
  simp [weight, sum_ite, filter_eq', filter_ne']

/-- The solver answers 1 if some secret that begins with 1 fits the hints. -/
theorem large_circuits_solve_hints : LargeCircuitsSolveHints := by
  have long : ∀ᶠ u : ℕ in Filter.atTop, 2 ^ u * 5 ≤ 2 ^ 2 ^ u := by growth
  obtain ⟨c, small⟩ := exists_budget_le_two_pow 21
  refine ⟨c + 2, ?_⟩
  filter_upwards [long] with u long
  have rare : (1 + 1 / 2 ^ 2 ^ u : ℝ) ^ 2 ^ u ≤ 5 / 4 :=
    calc _ ≤ _ := Real.one_add_pow_le_exp_mul (neg_one_lt_zero.le.trans (by positivity)) _
      _ ≤ Real.exp (1 / 5) := by gcongr; field_simp; exact_mod_cast long
      _ ≤ _ := (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  let Fits (p : PublicCircuit (2 ^ u) × (Fin (2 ^ u) → F2 → Str (2 ^ u))) (y) := ∀ i, p.2 i (y i) = labels p.1 y i
  have M_le : 2 ^ u ≤ 2 ^ 2 ^ u := Nat.lt_two_pow_self.le
  have easy : Easy (2 ^ 2 ^ u) 21 fun p => ∃ y, Fits p y ∧ y 0 = 1 := by
    refine .exists (by simp) fun y => Easy.map (f := (Fits · y)) ?_ (· ∧ y 0 = 1)
    refine Easy.of_iff (.forall (d := 15) (by simpa using M_le) fun i => .forall (d := 12) (ι := Fin (2 ^ u))
      (P := fun j p => p.2 i (y i) j = labels p.1 y i j) (by simpa using M_le) fun j => ?_)
      fun p => forall_congr' fun i => funext_iff
    have label : Cheap (2 ^ 2 ^ u) 9 fun p : PublicCircuit (2 ^ u) × (Fin (2 ^ u) → F2 → Str (2 ^ u)) => labels p.1 y i j :=
      IsProj.comp_circ (g := fun w : Fin (2 ^ u) → Str (2 ^ u) => w i j) ((IsProj.apply j).comp (.apply i))
        ((HasCirc.mono (cheap_labels (2 ^ u)) (budget_mono M_le le_rfl)).comp_proj (IsProj.id.fst.prodMk (.const y)))
    exact ((Easy.bit ((IsProj.apply j).comp ((IsProj.apply (y i)).comp ((IsProj.apply i).comp IsProj.id.snd)))).map₂
      label.easy (· = ·)).mono
  have size : budget (2 ^ 2 ^ u) 21 ≤ 2 ^ ((c + 2) * 2 ^ u) :=
    (small _ (Nat.two_pow_pos u) _ le_rfl).trans (Nat.pow_le_pow_right two_pos (by nlinarith [Nat.two_pow_pos u]))
  refine not_not.2 ⟨0, fun _ p => truth (∃ y, Fits p y ∧ y 0 = 1), fun _ => (easy.decide id).mono size, fun ρ x => ?_⟩
  have errs : ((hints (labels ρ x) x).pr fun Y => ¬truth (∃ y, Fits (ρ, Y) y ∧ y 0 = 1) = x 0) ≤ 1 / 4 := by
    refine le_trans (Law.pr_mono (unif _) fun noise wrong => ?_) ((pr_other_secret_fits (labels ρ) x).trans (by linarith))
    rcases F2.eq_zero_or_one (x 0) with h | h <;> rw [h] at wrong
    · obtain ⟨y, fits, one⟩ := not_not.1 (mt truth_eq_zero.2 wrong)
      exact ⟨y, mem_erase.2 ⟨fun same => zero_ne_one (h.symm.trans (same ▸ one)), mem_univ _⟩, fits⟩
    · exact absurd (truth_eq_one.2 ⟨x, fun _ => ite_eq_left rfl, h⟩) wrong
  have quarter : (1 : ℝ) / (2 ^ ((c + 2) * 2 ^ u) : ℕ) ≤ 1 / 4 := by
    gcongr
    exact_mod_cast Nat.pow_le_pow_right two_pos (by nlinarith [Nat.two_pow_pos u] : 2 ≤ (c + 2) * 2 ^ u)
  rw [Law.pr_not] at errs
  rw [Law.ex_const]
  linarith

/-- The description whose tables ignore the wires and add up the bits `r`. -/
def shares {l s m : ℕ} (r : Fin (l + s + m) → Fin (l + s + m) → F2) : ThreeXors.Paper.Description l s m :=
  fun i j v _ => v + r i j

theorem run_shares {l s m : ℕ} (r : Fin (l + s + m) → Fin (l + s + m) → F2) (x : Str l) (o : Fin m) :
    (shares r).run x o = ∑ j with j < o.natAdd (l + s), r (o.natAdd (l + s)) j := by
  have fold (n : ℕ) (f : Fin n → F2) : Fin.foldl n (fun v j => v + f j) 0 = ∑ j, f j := by
    induction n with
    | zero => simp
    | succ n ih => rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, ih]
  rw [ThreeXors.Paper.Description.run, ThreeXors.Paper.Description.wire, dite_eq_right (by simp; omega)]
  refine (fold _ _).trans (sum_bij (fun j _ => j.castLE (o.natAdd (l + s)).2.le)
    (fun j _ => mem_filter.2 ⟨mem_univ _, j.2⟩) (fun _ _ _ _ h => Fin.castLE_injective _ h)
    (fun j hj => ⟨⟨j, (mem_filter.1 hj).2⟩, mem_univ _, rfl⟩) fun _ _ => rfl)

/-- Each bit of a label is a sum of many bits of the public circuit. By changing summands that the solver does not read, one
can exchange the labels with the noise. -/
theorem tiny_circuits_do_not_solve_hints : TinyCircuitsDoNotSolveHints := by
  classical
  rintro u L tiny ⟨R, A, circ, finds⟩
  have few : 2 * 2 ^ L + 1 < 2 ^ u + (2 ^ u) ^ 3 := by
    have := Nat.pow_le_pow_right two_pos tiny
    have := Nat.one_lt_two_pow (n := u) (by omega)
    rw [← pow_mul, mul_comm u 3]
    omega
  have pos := Nat.two_pow_pos L
  generalize 2 ^ L = S at *
  generalize_proofs nonzero at *
  generalize 2 ^ u = M at *
  let W := Fin (M + M ^ 3 + M * M)
  let wins (b : F2) (ω) : ℝ := (unif ((W → W → F2) × (Fin M → Str M))).pr fun p =>
    A ω (shares p.1, fun i c => if c = b then labels (shares p.1) 0 i else p.2 i) = b
  have same (r : W → W → F2) (x) : labels (shares r) x = labels (shares r) 0 := funext₂ fun i j => by
    simp only [labels, run_shares]
  have above (b) : 1 / 2 + 1 / (S : ℝ) ≤ (unif _).ex (wins b) := by
    simp only [wins, pr_unif_prod]
    rw [Law.ex_comm]
    refine Law.const_le_ex _ fun r => (finds (shares r) fun _ => b).trans_eq ?_
    simp only [hints, pr_law, same r fun _ => b]
  have half (ω) : wins 0 ω = 1 - wins 1 ω := by
    obtain ⟨read, small, blind⟩ := reads_few_bits (circ ω)
    let column : Idx (PublicCircuit M × (Fin M → F2 → Str M)) → ℕ := Sum.elim (fun j => j.2.1.val) fun _ => 0
    obtain ⟨free, early, unread⟩ : ∃ j ∈ range (M + M ^ 3), j ∉ read.image column :=
      exists_mem_notMem_of_card_lt_card (by simpa using card_image_le.trans_lt (small.trans_lt few))
    rw [mem_range] at early
    let change (p : (W → W → F2) × (Fin M → Str M)) (i : W) : F2 :=
      ∑ q : Fin M × Fin M with (finProdFinEquiv q).natAdd (M + M ^ 3) = i, (labels (shares p.1) 0 q.1 q.2 + p.2 q.1 q.2)
    let swap (p : (W → W → F2) × (Fin M → Str M)) : (W → W → F2) × (Fin M → Str M) :=
      (fun i j => p.1 i j + if j.val = free then change p i else 0, labels (shares p.1) 0)
    have swapped (p) : labels (shares (swap p).1) 0 = p.2 := funext₂ fun i j => by
      have value : change p ((finProdFinEquiv (i, j)).natAdd (M + M ^ 3)) = labels (shares p.1) 0 i j + p.2 i j := by
        refine sum_eq_single_of_mem (i, j) (by simp) fun q hq ne => absurd ?_ ne
        exact finProdFinEquiv.injective (Fin.natAdd_injective _ _ (mem_filter.1 hq).2)
      have one : ∑ w : W with w < (finProdFinEquiv (i, j)).natAdd (M + M ^ 3),
          (if w.val = free then labels (shares p.1) 0 i j + p.2 i j else 0) = labels (shares p.1) 0 i j + p.2 i j := by
        rw [sum_eq_single_of_mem (⟨free, by omega⟩ : W) (by simp [Fin.lt_def]; omega)
          fun w _ ne => ite_eq_right fun h => ne (Fin.ext h), ite_eq_left rfl]
      rw [labels, run_shares]
      simp only [swap, sum_add_distrib, value, one]
      rw [← run_shares _ 0, ← add_assoc]
      exact (congrArg (· + _) (CharTwo.add_self_eq_zero _)).trans (zero_add _)
    have back : Function.Involutive swap := fun p => by
      have : change (swap p) = change p := funext fun i => sum_congr rfl fun q _ => by rw [swapped, add_comm]
      refine Prod.ext (funext₂ fun i j => ?_) (swapped p)
      simp only [swap, this] at *
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    simp only [wins]
    rw [← Law.pr_not, ← pr_unif_equiv back.toPerm]
    refine Law.pr_congr _ fun p => ?_
    rw [← F2.ne_one_iff]
    refine not_congr (iff_of_eq (congrArg (· = 1) (blind _ _ ?_)))
    rintro (⟨i, j, v, w, _⟩ | ⟨i, c, j, _⟩) mem
    · have : j.val ≠ free := fun h => unread (mem_image.2 ⟨_, mem, h⟩)
      change v + ((p.1 i j) + if j.val = free then change p i else 0) = v + p.1 i j
      rw [ite_eq_right this, add_zero]
    · change (if c = 0 then labels (shares (swap p).1) 0 i else labels (shares p.1) 0 i) j =
        (if c = 1 then labels (shares p.1) 0 i else p.2 i) j
      rw [swapped]
      rcases F2.eq_zero_or_one c with rfl | rfl <;> simp
  have zero := above 0
  have one := above 1
  simp only [funext half, Law.ex_sub, Law.ex_const] at zero
  have : (0 : ℝ) < 1 / S := by positivity
  linarith

theorem exponent_above_one_is_superpolynomial : ExponentAboveOneIsSuperpolynomial := by
  rintro β one_lt ⟨p, s, c, E, efficient, secure⟩
  refine ⟨p, s, c, E, efficient, fun j => ?_⟩
  have below : ∀ᶠ t : ℕ in Filter.atTop, 0 < t ∧ t ^ j ≤ 2 ^ ⌊Real.logb 2 t ^ β⌋₊ := by growth
  filter_upwards [secure, below] with t ⟨correct, cca⟩ ⟨pos, below⟩
  have weaker := one_div_le_one_div_of_le (α := ℝ) (by positivity) (Nat.cast_le.2 below)
  exact ⟨correct.mono weaker, cca.mono below weaker⟩

end RefutingSat
