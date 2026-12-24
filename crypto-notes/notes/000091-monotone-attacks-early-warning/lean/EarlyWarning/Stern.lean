import EarlyWarning.Statements.Tests
import EarlyWarning.Background.Columns
import EarlyWarning.Background.UniqueDecoding

/-!
# Stern's iteration is monotone (Example 5.9)

It finds the errors whenever they have the pattern that it hopes for, unless the chosen columns are dependent or the code has another
light vector with the same syndrome.
-/

noncomputable section
namespace EarlyWarning
open Matrix

theorem errorVector_filter (V : Set Position) [DecidablePred (· ∈ V)] (x : List Error) (i : Position) :
    errorVector (x.filter (·.1 ∈ V)) i = if i ∈ V then errorVector x i else 0 := by
  induction x with
  | nil => simp
  | cons a x ih =>
    by_cases ha : a.1 ∈ V
    · rw [List.filter_cons_of_pos (by simpa), errorVector_cons, errorVector_cons, Pi.add_apply, Pi.add_apply, ih]
      split_ifs with hi
      · rfl
      · rw [Pi.single_eq_of_ne (fun h : i = a.1 => hi (h ▸ ha)), zero_add]
    · rw [List.filter_cons_of_neg (by simpa), errorVector_cons, Pi.add_apply, ih]
      split_ifs with hi
      · rw [Pi.single_eq_of_ne (fun h : i = a.1 => ha (h ▸ hi)), zero_add]
      · rfl

theorem stern_solves {p : ℕ} {s : Split} {H : ParityCheck} (independent : IsUnit (H.submatrix id s.chosen))
    (unique : UniquelyDecodable H) {x : List Error} (hx : x ∈ s.pattern p) :
    stern p (H, H *ᵥ errorVector x, s) = some (errorVector x) := by
  classical
  have light : hammingNorm (errorVector x) ≤ t := (hammingNorm_errorVector_le x).trans hx.1
  have base (left : Bool) : errorVector (x.filter (·.1 ∈ s.part left)) ∈ s.base p left := by
    refine ⟨(hammingNorm_errorVector_le _).trans ?_, fun i hi => by rw [errorVector_filter, ite_eq_right hi]⟩
    rw [← List.countP_eq_length_filter]
    convert hx.2.1 left
  have found : IsUnit (H.submatrix id s.chosen) ∧ ∃ e, ∃ a ∈ s.base p true, ∃ b ∈ s.base p false,
      e = a + b + solveOn H s.chosen (H *ᵥ errorVector x - H *ᵥ (a + b)) ∧ (∀ i ∈ s.window, e i = 0) ∧ hammingNorm e ≤ t := by
    refine ⟨independent, _, _, base true, _, base false, eq_add_solveOn independent fun i hi => ?_,
      fun i hi => errorVector_eq_zero fun a ha h => hx.2.2 a ha (h ▸ hi), light⟩
    rw [Pi.add_apply, errorVector_filter, errorVector_filter]
    by_cases h : i ∈ s.half <;> simp [Split.part, h, hi, -Set.mem_range]
  refine (dite_eq_left found).trans (congrArg some ?_)
  obtain ⟨a, -, b, -, h, -, light'⟩ := found.2.choose_spec
  refine unique light' light ?_
  rw [h, mulVec_add, mulVec_solveOn independent, add_sub_cancel]

theorem mem_part_permute (s : Split) (π : Equiv.Perm Position) (left : Bool) (i : Position) :
    π i ∈ (s.permute π).part left ↔ i ∈ s.part left := by
  simp [Split.part, Split.permute]

theorem density_pattern_permute (s : Split) (p : ℕ) (π : Equiv.Perm Position) :
    density ((s.permute π).pattern p) t = density (s.pattern p) t := by
  classical
  let move : Error ≃ Error := Equiv.prodCongr π (Equiv.refl _)
  have same := law_equiv (Equiv.piCongrRight fun _ : Fin t => move) (fun x : Fin t → Error => List.ofFn x)
  rw [density, density, randomList]
  conv_lhs => rw [← same]
  rw [pr_law, pr_law]
  refine Law.pr_congr _ fun x => ?_
  have : List.ofFn ((Equiv.piCongrRight fun _ : Fin t => move) x) = (List.ofFn x).map move := by
    rw [List.map_ofFn]; rfl
  rw [this]
  simp only [Split.pattern, Set.mem_ofPred_eq, List.length_map, List.countP_map, List.forall_mem_map]
  refine and_congr_right fun _ => and_congr (forall_congr' fun left => ?_) (forall₂_congr fun a _ => ?_)
  · rw [List.countP_congr (q := fun a => decide (a.1 ∈ s.part left)) fun a _ => by simp [move, mem_part_permute]]
  · simp [move, Split.permute]

theorem downwardClosed_pattern (s : Split) (p : ℕ) : DownwardClosed (s.pattern p) := fun x hx y hy => by
  have sub : y ⊆ x := hy.elim (·.subset) (·.subset)
  exact ⟨le_trans (hy.elim (·.length_eq.le) (·.length_le)) hx.1,
    fun left => le_trans (hy.elim (·.countP_eq _ |>.le) (·.countP_le)) (hx.2.1 left), fun a ha => hx.2.2 a (sub ha)⟩

/-! ## The chance of the pattern -/

section
variable {Ω : Type} [Finite Ω] [Nonempty Ω] {A B C : Ω → Prop} [DecidablePred A] [DecidablePred B]

/-- At most `i` elements satisfy `A`, at most `j` satisfy `B`, and the others satisfy `C`. -/
def Few (A B C : Ω → Prop) [DecidablePred A] [DecidablePred B] (i j : ℕ) (x : List Ω) : Prop :=
  x.countP A ≤ i ∧ x.countP B ≤ j ∧ ∀ a ∈ x, A a ∨ B a ∨ C a

theorem pr_few_succ (AB : ∀ a, A a → ¬B a) (CA : ∀ a, C a → ¬A a) (CB : ∀ a, C a → ¬B a) (i j v : ℕ) :
    (unif Ω).pr C * (randomList Ω v).pr (Few A B C i j) +
      (unif Ω).pr A * (randomList Ω v).pr (fun x => 1 ≤ i ∧ Few A B C (i - 1) j x) +
      (unif Ω).pr B * (randomList Ω v).pr (fun x => 1 ≤ j ∧ Few A B C i (j - 1) x) ≤ (randomList Ω (v + 1)).pr (Few A B C i j) := by
  classical
  rw [randomList_succ]
  simp only [Law.pr_eq (unif Ω), ← Law.ex_mul_const, ← Law.ex_add]
  refine Law.ex_mono _ fun a => ?_
  show _ ≤ (randomList Ω v).pr fun x => Few A B C i j (a :: x)
  by_cases hC : C a
  · simp only [hC, CA a hC, CB a hC, ite_true, ite_false, one_mul, zero_mul, add_zero]
    exact Law.pr_mono _ fun x h => by simpa [Few, hC, CA a hC, CB a hC] using h
  by_cases hA : A a
  · simp only [hC, hA, AB a hA, ite_true, ite_false, one_mul, zero_mul, add_zero, zero_add]
    exact Law.pr_mono _ fun x h => ⟨by rw [List.countP_cons_of_pos (by simpa)]; have := h.1; have := h.2.1; omega,
      by simpa [AB a hA] using h.2.2.1, by simpa [hA] using h.2.2.2⟩
  by_cases hB : B a
  · simp only [hC, hA, hB, ite_true, ite_false, one_mul, zero_mul, add_zero, zero_add]
    exact Law.pr_mono _ fun x h => ⟨by simpa [hA] using h.2.1,
      by rw [List.countP_cons_of_pos (by simpa)]; have := h.1; have := h.2.2.1; omega, by simpa [hB] using h.2.2.2⟩
  · simp only [hC, hA, hB, ite_false, zero_mul, add_zero]
    exact Law.pr_nonneg _ _

theorem pr_few (AB : ∀ a, A a → ¬B a) (CA : ∀ a, C a → ¬A a) (CB : ∀ a, C a → ¬B a) {a c : ℝ}
    (hA : (unif Ω).pr A = a * c) (hB : (unif Ω).pr B = a * c) (hC : (unif Ω).pr C = c) (ha : 0 ≤ a) (v : ℕ) :
    c ^ v ≤ (randomList Ω v).pr (Few A B C 0 0) ∧ v * a * c ^ v ≤ (randomList Ω v).pr (Few A B C 1 0) ∧
      v * a * c ^ v ≤ (randomList Ω v).pr (Few A B C 0 1) ∧ v * (v - 1) * a ^ 2 * c ^ v ≤ (randomList Ω v).pr (Few A B C 1 1) := by
  classical
  have hc : 0 ≤ c := hC ▸ Law.pr_nonneg _ _
  have hac := mul_nonneg ha hc
  induction v with
  | zero => simp [Few, Law.pr_nonneg, Law.pr_pure]
  | succ v ih =>
    obtain ⟨h00, h10, h01, h11⟩ := ih
    have step := fun i j => pr_few_succ AB CA CB i j v
    have s00 := step 0 0
    have s10 := step 1 0
    have s01 := step 0 1
    have s11 := step 1 1
    simp only [hA, hB, hC, le_refl, true_and, tsub_self, nonpos_iff_eq_zero, one_ne_zero, false_and, Law.pr_false, mul_zero,
      add_zero] at s00 s10 s01 s11
    rw [pow_succ, Nat.cast_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left h00 hc]
    · nlinarith [mul_le_mul_of_nonneg_left h10 hc, mul_le_mul_of_nonneg_left h00 hac]
    · nlinarith [mul_le_mul_of_nonneg_left h01 hc, mul_le_mul_of_nonneg_left h00 hac]
    · nlinarith [mul_le_mul_of_nonneg_left h11 hc, mul_le_mul_of_nonneg_left h10 hac, mul_le_mul_of_nonneg_left h01 hac]

end

/-- One error in each half, and the others among the chosen positions outside the window. -/
theorem exists_lucky_split : ∃ s : Split, s.window.card = 2 ∧ 2 ^ (-369 : ℝ) ≤ density (s.pattern 1) t := by
  classical
  obtain ⟨chosen⟩ : Nonempty (Row ↪ Position) := Function.Embedding.nonempty_of_card_le (by rw [card_row, card_position]; norm_num)
  let R := Finset.univ.map chosen
  have hR : R.card = 32792 := by rw [Finset.card_map, Finset.card_univ, card_row]
  have hR' : Rᶜ.card = 32744 := by rw [Finset.card_compl, hR, card_position]
  obtain ⟨half, sub, card⟩ := Finset.exists_subset_card_eq (s := Rᶜ) (n := 16372) (by omega)
  obtain ⟨window, inside, two⟩ := Finset.exists_subset_card_eq (s := R) (n := 2) (by omega)
  have pr (V : Finset Position) : ((unif Error).pr fun a => a.1 ∈ V) = V.card / 65536 := by
    rw [pr_unif_fst (· ∈ V), pr_unif_mem, card_position, Nat.cast_ofNat]
  have few := (pr_few (A := fun a : Error => a.1 ∈ half) (B := fun a => a.1 ∈ Rᶜ \ half) (C := fun a => a.1 ∈ R \ window)
    (fun a h h' => (Finset.mem_sdiff.1 h').2 h) (fun a h h' => Finset.mem_compl.1 (sub h') (Finset.mem_sdiff.1 h).1)
    (fun a h h' => Finset.mem_compl.1 (Finset.mem_sdiff.1 h').1 (Finset.mem_sdiff.1 h).1) (a := 16372 / 32790) (c := 32790 / 65536)
    (by rw [pr, card]; norm_num) (by rw [pr, Finset.card_sdiff_of_subset sub, hR', card]; norm_num)
    (by rw [pr, Finset.card_sdiff_of_subset inside, hR, two]; norm_num) (by norm_num) t).2.2.2
  refine ⟨⟨chosen, half, window⟩, two, le_trans (by rw [t_eq]; numerical) (few.trans (Law.pr_mono_support _ fun x hx h => ?_))⟩
  have range (i) : i ∈ Set.range chosen ↔ i ∈ R := by simp [R]
  refine ⟨(mem_support_randomList.1 hx).le, fun left => ?_, fun a ha hw => ?_⟩
  · cases left
    · exact le_trans (List.countP_mono_left fun a _ => by simp [Split.part, range, -Set.mem_range]) h.2.1
    · exact le_trans (List.countP_mono_left fun a _ => by simp [Split.part, -Set.mem_range]) h.1
  · rcases h.2.2 a ha with h | h | h
    · exact Finset.mem_compl.1 (sub h) (inside hw)
    · exact Finset.mem_compl.1 (Finset.mem_sdiff.1 h).1 (inside hw)
    · exact (Finset.mem_sdiff.1 h).2 hw

theorem stern_is_monotone : SternIsMonotone := by
  refine ⟨fun s p coins σ dense => ?_, exists_lucky_split⟩
  let good (ρ : ParityCheck × Equiv.Perm Position) := IsUnit (ρ.1.submatrix id (s.permute ρ.2).chosen) ∧ UniquelyDecodable ρ.1
  refine Problem.isMonotone_of_good good (fun ρ => (s.permute ρ.2).pattern p) (fun ρ => downwardClosed_pattern _ p)
    (fun ρ => density_pattern_permute s p ρ.2) (fun ρ hρ x hx => stern_solves hρ.1 hρ.2 hx) dense
    ((Law.const_le_ex coins fun π => ?_).trans (Law.pr_prod' randomCode coins good).ge)
  have := randomCode.le_pr_and (fun H => IsUnit (H.submatrix id (s.permute π).chosen)) UniquelyDecodable
  have := pr_independent (s.permute π).chosen
  have := pr_uniquelyDecodable
  have : (2 : ℝ) ^ (-(1 / 2 ^ 15 : ℝ)) ≤ 1 - 1 / 65520 - 1 / 2 ^ 100 := by numerical
  linarith

end EarlyWarning
