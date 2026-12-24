import SizeDepth.RAM.Composition
import SizeDepth.LowerBound.Reduction
import Shared.Complexity.Timed.Diagonal

/-!
# The lower bound for random-access machines

Theorem 10.3 (b). Alternating time `n ^ a` reduces to instances of QBF of length about `n ^ a`. A RAM that decides QBF in
time `n ^ c` solves them in time `n ^ (c a)`, and by the speedup the original problem is in alternating time `n ^ (3 c a / 4)`.
If `c < 4/3`, this is less than we started with.

The paper stops here and applies the hierarchy theorem for alternating time (Lemma 10.6). We repeat the step instead, until all
of alternating polynomial time has collapsed into linear time. Then the coarsest diagonalization gives a contradiction.
-/

namespace SizeDepth

open Complexity Shared Filter

variable {f : List Bool → List Bool} {g w k : ℕ → ℕ} {a b c q : ℝ} {R : RAM} {L : Lang}

/-! ## Choosing the parameters -/

/-- A quantity of size `m ^ c` on instances of length `m ≤ n ^ a` has size `n ^ (c a)`. -/
theorem bigO_comp_length (hg : ExponentAtMost g c) (hf : InTime (fun x => x) f fun x => power a x.length) (hc : 0 ≤ c)
    (ha : 0 < a) (lt : c * a < b) : BigO (fun x => g (f x).length) fun x => power b x.length := by
  obtain ⟨C, length⟩ := hf.bigO_length
  choose worst le most using fun n => (Finset.range (C * power a n + C + 1)).exists_max_image g ⟨0, by simp⟩
  simp only [Finset.mem_range_succ_iff] at le most
  have : ExponentAtMost worst a := (((exponentAtMost_power ha).const_mul C).add_const ha.le C).of_le le
  exact (((hg.comp this hc ha).bigO_power lt).comp List.length).mono_left fun x => most _ _ (length x)

/-- A constructible function of the length of the instance is computed as fast as the instance. -/
theorem ConstructibleIn.inTime_comp (hg : ConstructibleIn g fun n => n) {T : List Bool → ℕ} (hf : InTime (fun x => x) f T) :
    InTime (fun x => x) (fun x => encode (Binary.mk (g (f x).length))) T :=
  (hf.comp ((hg.inTime_length fun _ => le_rfl).pull f)).mono (BigO.rfl.add hf.bigO_length)

/-- An easily computed function `H` of size `n ^ b` whose `j`-th power exceeds any given `O(n ^ a)`, once `H` is multiplied
by a large constant. -/
theorem exists_easy_root (j : ℕ) (pos : 0 < j) (ha : 0 ≤ a) (lt : a < j * b) :
    ∃ H : ℕ → ℕ, (BTime enc fun n : Binary ℕ => H n.val) ∧ ExponentAtMost H b ∧
      ∀ {T : List Bool → ℕ}, BigO T (fun x => power a x.length) → ∀ᶠ C in atTop, ∀ x, T x < (C * H x.length) ^ j := by
  have real : (0 : ℝ) < j := Nat.cast_pos.2 pos
  obtain ⟨H, easy, large, small⟩ := exists_between_powers (div_nonneg ha real.le) ((div_lt_iff₀' real).2 lt)
  refine ⟨H, easy, small, fun ⟨c, le⟩ => eventually_atTop.2 ⟨2 * c + 1, fun C hC x => ?_⟩⟩
  have root : power a x.length ≤ H x.length ^ j := by
    rw [power, Nat.ceil_le, ← div_mul_cancel₀ a real.ne', Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast, Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (Nat.ceil_le.1 ((Nat.le_add_right ..).trans (large _))) j
  have one : 1 ≤ H x.length ^ j := Nat.one_le_pow _ _ (by have := large x.length; omega)
  have := hC.trans (Nat.le_self_pow pos.ne' C)
  rw [Nat.mul_pow]
  nlinarith [le x]

/-- An easily computed number of size `n ^ a` can be written out in unary in little more than that time. -/
theorem inTime_pad (easy : BTime enc fun n : Binary ℕ => g n.val) (hg : ExponentAtMost g a) (ha : 0 ≤ a) (lt : a < b)
    (hb : 1 ≤ b) : InTime (fun x => x) (fun x : List Bool => encode (g x.length)) fun x => power b x.length := by
  obtain ⟨j, marks⟩ := inTime_writeUnary (i := fun x => x) (e := fun x => enc (Binary.mk x.length)) .length (easy.pull _ .self)
  have linear : BigO (fun n => n) (power b) := .of_le (le_power hb)
  have time := (linear.add linear).add (((hg.add_const ha 1).mul_small (ExponentAtMost.id.size_binary.pow_small j)).bigO_power lt)
  exact marks.mono (time.comp List.length)

/-! ## The speedup of a reduction followed by a RAM -/

/-- An input together with a number that bounds the word length `w` of the RAM that will be run for it. -/
structure Padded (w : List Bool → ℕ) where
  input : List Bool
  pad : ℕ
  enough : w input ≤ pad

/-- The short data that select a formula: the length of the input in binary, and that bound in unary. -/
def Padded.data {w : List Bool → ℕ} (ω : Padded w) : Tree := .node (enc (Binary.mk ω.input.length)) (enc ω.pad)

/-- A reduction in time `n ^ a`, followed by a RAM that takes time `n ^ c`, has formulas of cost `H³`, where `H` is little more
than `n ^ (c a / 4)`. -/
theorem quick_of_reduction (hR : R.IsUniform) (fits : RAM.InputFits w k) (easy : ∀ g ∈ [w, k], ConstructibleIn g fun n => n)
    (decides : R.Decides w k L (power c)) (hf : InTime (fun x => x) f fun x => power a x.length) (hc : 1 ≤ c) (ha : 0 < a)
    (lt : c * a < 4 * q) : ∃ H : ℕ → ℕ, ExponentAtMost H q ∧
      Quick (Padded.data (w := fun x => w (f x).length)) (fun ω => f ω.input ∈ L) (·.input) fun ω => H ω.input.length ^ 3 := by
  obtain ⟨r, above, below⟩ := exists_between lt
  have first : a < r := (le_mul_of_one_le_left ha.le hc).trans_lt above
  obtain ⟨H, hH, small, exceeds⟩ := exists_easy_root (b := q) 4 (by decide) (ha.trans first).le (by simpa using below)
  let e := Padded.data (w := fun x => w (f x).length)
  have hn : BTime e fun ω => ω.input.length := (PTree.self (e := e)).fst
  have pad : PTime e fun ω => ω.pad := (PTree.self (e := e)).snd
  have root (C : ℕ) : BTime e fun ω => C * H ω.input.length :=
    (BTime.const C).mulNat (hH.pull (fun ω : Padded _ => ⟨ω.input.length⟩) hn)
  -- For a large constant `C`, every one of the machines takes fewer than `(C H)⁴` steps.
  have prints {y} (h : InTime (fun x => x) y fun x => power a x.length) :
      ∀ᶠ C in atTop, Prints e (·.input) (fun ω => y ω.input) fun ω => C * H ω.input.length := by
    obtain ⟨M, c, out⟩ := h
    have time := ((BigO.of_le fun x : List Bool => power_le_power ha first.le x.length).const_mul c).add (.const c)
    exact (exceeds time).mono fun C lt => ⟨⟨M, fun ω => ⟨_, lt ω.input, out ω.input⟩⟩, hn, root C⟩
  have length := prints ((hf.comp .length).mono (BigO.rfl.add hf.bigO_length))
  have hw := prints ((easy w (by simp)).inTime_comp hf)
  have hk := prints ((easy k (by simp)).inTime_comp hf)
  obtain ⟨c', answer⟩ := decides
  have second := bigO_comp_length (exponentAtMost_power (zero_lt_one.trans_le hc)) hf (zero_le_one.trans hc) ha above
  have time := exceeds ((second.const_mul c').add (.const c'))
  obtain ⟨C, time, output, length, hw, hk⟩ := (time.and <| (prints hf).and <| length.and <| hw.and hk).exists
  have last : BTime e fun ω => (C * H ω.input.length) ^ 4 - 1 := ((root C).powNat (.const 4)).subNat (.const 1)
  have quick := hR.quick_after (y := fun ω : Padded _ => f ω.input) output length hw hk (fun ω => (fits _).2.1) pad
    (fun ω => ω.enough) last fun ω => Nat.sub_one_lt_of_lt (time ω.input)
  exact ⟨fun n => C * H n, small.const_mul C,
    quick.congr fun ω => (answer (f ω.input) _ (Nat.le_sub_one_of_lt (time ω.input))).symm⟩

/-- Formulas of cost `n ^ q` give alternating time little more than `n ^ q`, if the words have `n ^ o(1)` bits. The game loses
a fixed power of the bound on the word length, and this bound is chosen afterwards, as a tiny power of `n`. -/
theorem atime_of_quick {w : List Bool → ℕ} (short : ∀ δ > 0, BigO w fun x => power δ x.length) (hg : ExponentAtMost g q)
    (quick : Quick (Padded.data (w := w)) (fun ω => ω.input ∈ L) (·.input) fun ω => g ω.input.length) (hq : 0 < q)
    (lt : q < b) (hb : 1 ≤ b) : L ∈ ATIME (power b) := by
  obtain ⟨j, game⟩ := quick.atime
  obtain ⟨δ, pos, tiny⟩ : ∃ δ > 0, (j + 1) * δ = b - q :=
    ⟨(b - q) / (j + 1), div_pos (sub_pos.2 lt) (by positivity), mul_div_cancel₀ _ (by positivity)⟩
  obtain ⟨d, hd, thin, exceeds⟩ := exists_easy_root (b := δ) 1 Nat.one_pos (half_pos pos).le (by push_cast; linarith)
  obtain ⟨D, wide⟩ := (exceeds (short _ (half_pos pos))).exists
  have linear : BigO (fun n => n) (power b) := .of_le (le_power hb)
  have unary := inTime_pad (g := fun n => D * d n) (b := b) ((BTime.const D).mulNat hd) (thin.const_mul D) pos.le
    (by linarith [mul_nonneg j.cast_nonneg pos.le]) hb
  have size : ExponentAtMost (fun n => (enc (Binary.mk n)).size + (enc (D * d n)).size + 1 + 1) δ := by
    simp only [size_enc_nat]
    have pad := ((thin.const_mul D).const_mul 2).add_const pos.le 1
    exact (((ExponentAtMost.id.size_binary.mono pos.le).add pad).add_const pos.le 1).add_const pos.le 1
  have time := linear.add (((hg.add_const hq.le 1).mul (size.pow j)).bigO_power (b := b) (by linarith))
  exact game (fun x => ⟨x, D * d x.length, by simpa using (wide x).le⟩) (power b) (fun _ => rfl)
    (.node (InTime.length.mono (linear.comp _)) unary) (time.comp List.length)

/-- **One round of speedup.** If a reduction takes time `n ^ a`, and a RAM with short words decides `L` in time `n ^ c`, then
the answer and its opposite are found in alternating time about `n ^ (3 c a / 4)`. -/
theorem atime_of_reduction (hR : R.IsUniform) (fits : RAM.InputFits w k) (short : ExponentAtMost w 0)
    (easy : ∀ g ∈ [w, k], ConstructibleIn g fun n => n) (decides : R.Decides w k L (power c))
    (hf : InTime (fun x => x) f fun x => power a x.length) (hc : 1 ≤ c) (ha : 0 < a) (hb : 1 ≤ b) (lt : 3 / 4 * c * a < b) :
    {x | f x ∈ L} ∈ ATIME (power b) ∧ {x | f x ∉ L} ∈ ATIME (power b) := by
  obtain ⟨q, above, below⟩ : ∃ q, c * a / 4 < q ∧ q < b / 3 := exists_between (by linarith)
  obtain ⟨H, small, quick⟩ := quick_of_reduction (q := q) hR fits easy decides hf hc ha (by linarith)
  have words (δ : ℝ) (pos : δ > 0) := bigO_comp_length (b := δ) short hf le_rfl ha (by linarith)
  have pos : 0 < (3 : ℕ) * q := by push_cast; linarith [mul_pos (zero_lt_one.trans_le hc) ha]
  have lt : (3 : ℕ) * q < b := by push_cast; linarith
  exact ⟨atime_of_quick words (small.pow 3) quick pos lt hb, atime_of_quick words (small.pow 3) quick.not pos lt hb⟩

/-! ## The contradiction -/

/-- The lower bound, for every language that is right on closed formulas. -/
theorem AgreesWithQBF.not_decides (hQ : AgreesWithQBF L) {ε : ℝ} (pos : 0 < ε) (small : ε < 1 / 3) (R : RAM) (hR : R.IsUniform)
    (w k : ℕ → ℕ) (fits : RAM.InputFits w k) (short : ExponentAtMost w 0)
    (easy : ∀ g ∈ [w, k], ConstructibleIn g fun n => n) : ¬ R.Decides w k L (power (4 / 3 - ε)) := by
  intro decides
  have speedup {f a b} (hf) := atime_of_reduction (f := f) (a := a) (b := b) hR fits short easy decides hf (by linarith)
  have one (j : ℕ) : 1 ≤ (1 + ε / 4) ^ j := one_le_pow₀ (by linarith)
  -- Reducing to QBF and speeding up divides the exponent of alternating time by `1 + ε / 4`, again and again.
  have collapse (j : ℕ) : ATIME (power ((1 + ε / 4) ^ j)) ⊆ ATIME (power 1) := by
    induction j with
    | zero => exact fun Y h => by simpa using h
    | succ j ih =>
      intro Y hY
      have := one j
      obtain ⟨f, reduces, hf⟩ := hQ.reduces (b := (1 + ε / 4) ^ j * (1 + ε / 2)) hY (one _)
        (by rw [pow_succ]; nlinarith)
      have gain : 3 / 4 * (4 / 3 - ε) * (1 + ε / 2) < 1 := by nlinarith
      exact ih (Set.ext reduces ▸ (speedup hf (by positivity) this (by nlinarith)).1)
  -- The function `U` agrees somewhere with every reduction that takes quadratic time.
  obtain ⟨U, hU, agrees⟩ := exists_diagonal 2
  obtain ⟨m, hU⟩ := hU.inTime
  obtain ⟨j, large⟩ := pow_unbounded_of_one_lt (m : ℝ) (by linarith : 1 < 1 + ε / 4)
  have hU := hU.mono ((((ExponentAtMost.id.pow m).mono (mul_one _).le).bigO_power large).comp List.length)
  have diagonal : {x | U x ∉ L} ∈ ATIME (power 1) :=
    collapse j (speedup hU (by positivity) (one j) (by nlinarith [one j])).2
  obtain ⟨f, reduces, hf⟩ := hQ.reduces (b := (2 : ℕ)) diagonal le_rfl (by norm_num)
  obtain ⟨x, same⟩ := agrees f (by simpa only [power_natCast] using hf)
  simpa [same] using reduces x

/-- **Theorem 10.3 (b).** -/
theorem ram_lower_bound : RAMLowerBound := fun _ => AgreesWithQBF.not_decides fun _ _ => .rfl

end SizeDepth
