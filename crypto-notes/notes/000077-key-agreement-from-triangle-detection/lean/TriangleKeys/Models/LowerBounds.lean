import TriangleKeys.Cost.Growth
import TriangleKeys.Models.LowerBounds.Problems
import Shared.Complexity.WordRAM.Fast.Step

/-!
# What the models cannot do

No model gives anything away: an algorithm pays for the bits that it reads and for the randomness that it produces. This
gives `2 ≤ ω'` in (2.2), and shows that the parties of Construction 2.1 cost at least `s ^ 2`. It also shows that the
hypothesis on triangles is true for exponents below 2.
-/

namespace TriangleKeys
open Filter Finset LowerBounds

variable {m : Model} {X Y : ℕ → Type} [∀ n, Written (X n)] [∀ n, Written (Y n)] {a b w τ : ℝ} {T : ℕ → ℝ}

/-! ## Reading the input -/

private theorem two_le_of_solvable {r : ℕ → ℕ} (pos : ∀ s > 0, 0 < r s) (h : Solvable m w fun s => matrixProduct (r s) s) :
    2 ≤ w := by
  by_contra! lt
  have many : ∀ᶠ s : ℕ in atTop, 0 < s ∧ 3 * (2 * ⌊(s : ℝ) ^ w⌋₊ + s) < s * s := by clear * - lt; growth
  obtain ⟨A, cost, solves⟩ := h
  obtain ⟨s, few, solves, large, many⟩ := ((sensitive_le_of_hasCost cost).and (solves.and many)).exists
  have : NeZero s := ⟨large.ne'⟩
  have : NeZero (r s) := ⟨(pos s large).ne'⟩
  exact (few (sensitive_matrixProduct (r s) s) solves).not_gt many

/-- `2 ≤ ω`. -/
theorem two_le_of_solvable_square (h : Solvable m w fun s => matrixProduct s s) : 2 ≤ w :=
  two_le_of_solvable (fun _ => id) h

/-- `2 ≤ ω'`. -/
theorem two_le_of_solvable_flat (h : Solvable m w fun s => matrixProduct ⌈√s⌉₊ s) : 2 ≤ w :=
  two_le_of_solvable (fun _ pos => Nat.ceil_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 pos))) h

/-- Triangle detection needs every cost that is polynomially less than the size of the graph. -/
theorem needs_triangles (m : Model) (sizes : Sizes) (lt : τ < 2) : Needs m sizes τ (HasClique 3) := fun A cost => by
  have many : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 3 * (2 * ⌊(n : ℝ) ^ τ⌋₊ + 1) < n / 3 * (n / 3) := by clear * - lt; growth
  have fails : ∀ᶠ n in atTop, ¬Solves (A n) (HasClique 3 n) := by
    filter_upwards [sensitive_le_of_hasCost cost, many] with n few ⟨pos, many⟩ solves
    exact (few (sensitive_triangles (by omega)) solves).not_gt many
  cases sizes
  exacts [fails.frequently, fails]

/-! ## Producing randomness -/

variable [∀ n, Faithful (Y n)]

/-- An algorithm of cost `t` has at most `2 ^ t` results on each input: a circuit has at most `t` coins, and a program
prints at most `t` bits. -/
theorem HasCost.card_support_le {A : ∀ n, X n → Law (Y n)} (h : HasCost m T A) :
    ∀ᶠ n in atTop, ∀ x, #(A n x).support ≤ 2 ^ ⌊T n⌋₊ := by
  suffices ∀ᶠ n in atTop, ∀ x, ∃ t ≤ ⌊T n⌋₊, ∃ g : Str t → List F2, ∀ y ∈ (A n x).support, ∃ r, g r = write y by
    filter_upwards [this] with n covered x
    obtain ⟨t, le, g, covers⟩ := covered x
    calc #(A n x).support
      _ ≤ #(univ.image g) := card_le_card_of_injOn write (fun y mem => by simpa using covers y mem) Faithful.injective.injOn
      _ ≤ 2 ^ t := card_image_le.trans (by simp)
      _ ≤ 2 ^ ⌊T n⌋₊ := Nat.pow_le_pow_right two_pos le
  cases m with
  | circuits explicit =>
    obtain ⟨C, -, computes⟩ := h
    filter_upwards [computes] with n ⟨size, output⟩ x
    refine ⟨(C n).1, (Nat.le_add_right ..).trans (Nat.le_floor size),
      fun coins => .ofFn ((C n).2.run (Sum.elim (bit x ·) coins)), fun y mem => ?_⟩
    have printed : write y ∈ ((C n).output x).support := output x ▸ Law.mem_support_map.2 ⟨y, mem, rfl⟩
    exact (Law.mem_support_map.1 printed).imp fun _ => And.right
  | programs =>
    obtain ⟨M, computes⟩ := h
    filter_upwards [computes] with n output x
    refine ⟨length (Y n), ?_, List.ofFn, fun y _ => ⟨_, (write_eq_ofFn y).symm⟩⟩
    obtain ⟨y, mem⟩ := (A n x).support_nonempty
    have printed : words y ∈ (M.program.outputLaw _ _ ⌊T n⌋₊).support := (output x).2 ▸ Law.mem_support_map.2 ⟨y, mem, rfl⟩
    obtain ⟨r, -, eq⟩ := Law.mem_support_map.1 printed
    simpa [words] using (congrArg List.length eq).ge.trans (M.program.length_output_le ..)

/-- It costs `n ^ b` to draw from a distribution with `n ^ b` bits of min-entropy, even up to a negligible error. -/
theorem le_of_implemented {μ : ∀ n, Law (Y n)} (h : Implemented m a fun n (_ : Unit) => μ n) (pos : 0 < b)
    (spread : ∀ᶠ n : ℕ in atTop, ∀ y, (μ n).mass y ≤ (2 : ℝ) ^ (-(n : ℝ) ^ b)) : b ≤ a := by
  by_contra! lt
  obtain ⟨c, above, below⟩ := _root_.exists_between (max_lt lt pos)
  obtain ⟨above, positive⟩ := max_lt_iff.1 above
  have tiny : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (n : ℝ) ^ c * 2 ^ (-(n : ℝ) ^ b) + 1 / (n : ℝ) ^ 1 < 1 := by
    clear * - below positive pos; growth
  obtain ⟨B, δ, ⟨T, growth, cost⟩, negligible, close⟩ := h
  refine (eventually_const (f := (atTop : Filter ℕ))).1 ?_
  filter_upwards [tiny, growth.eventually_le above, cost.card_support_le, negligible.abs_le_inv_pow 1, close, spread]
    with n tiny cheap few small close spread
  have results : (#(B n ()).support : ℝ) ≤ 2 ^ (n : ℝ) ^ c := calc
    _ ≤ (2 : ℝ) ^ (⌊T n⌋₊ : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast few ()
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two
      ((Nat.cast_le.2 (Nat.floor_mono cheap)).trans (Nat.floor_le (by positivity)))
  have unlikely : (μ n).pr (· ∈ (B n ()).support) ≤ 2 ^ (n : ℝ) ^ c * 2 ^ (-(n : ℝ) ^ b) := by
    rw [Law.pr_mem]
    refine (sum_le_sum fun y _ => spread y).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right results (by positivity)
  have certain : (B n ()).pr (· ∈ (B n ()).support) = 1 := Law.pr_eq_one_iff.2 fun _ => id
  linarith [(close ()).pr_le (· ∈ (B n ()).support), le_abs_self (δ n)]

end TriangleKeys
