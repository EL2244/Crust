import ThresholdCircuits.Simulation.Program
import ThresholdCircuits.Shrink.Magnitudes

/-!
# What the program costs

A call costs a constant times the degree of its region, plus a polynomial in the length of a word for the tests. Its
formula is only polynomially larger than that of the region. The program is short, because all calls of a branch share
one routine.
-/

noncomputable section

namespace ThresholdCircuits.Simulation

open Finset Filter Shared Magnitude

variable {F : Frame} {Branch Test : Type} [Fintype Branch] [Fintype Test]

/-- A region has `q` strings, and the description of a call involves only numbers up to `Y`. -/
structure Frame.Small (F : Frame) (Branch Test : Type) [Fintype Branch] [Fintype Test] (q Y : ℕ) : Prop where
  strings : Fintype.card (F.Gen × Bool) = q
  branch : Fintype.card Branch ≤ Y
  test : Fintype.card Test ≤ Y
  child : Fintype.card F.Child ≤ Y
  place : Fintype.card F.Place ≤ Y
  bound : F.B ≤ Y
  word : F.w ≤ Y
  two_le : 2 ≤ Y

/-- The regions have few labels and formulas of size `S`, whose degree pays for their strings. -/
structure Run.Small (r : Run F Test) (S : ℕ) : Prop where
  cheap : ∀ l, CheapOnStrings (bitCode F.N) F.cells S (r.degree l) (r.entry l)
  labels : Fintype.card r.Label ≤ S
  strings_le : ∀ l, (r.length l + 1) * F.N ≤ r.degree l
  degree_le : ∀ l, r.degree l ≤ S
  signs : ∀ k, |r.inner k| ≤ 1 ∧ |r.outer k| ≤ 1

theorem bitCode_apply {N : ℕ} (x : Bits N) (j : Fin N) : ((bitCode N).equiv x j : ℕ) = (x j).toNat := by
  change (finTwoEquiv.symm (x j) : ℕ) = _
  cases x j <;> rfl

theorem Frame.Small.gen {q Y : ℕ} (h : F.Small Branch Test q Y) : Fintype.card F.Gen ≤ q := by
  have := h.strings
  simp only [Fintype.card_prod, Fintype.card_bool] at this
  omega

theorem Frame.Small.name {q Y : ℕ} (h : F.Small Branch Test q Y) :
    Fintype.card (F.Name Test) ≤ Y + Y + (q * (Y + 1) + (4 * Y + 1)) := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, h.strings]
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  gcongr
  exacts [h.child, h.place, h.bound, h.test]

/-- The formula of a call checks the inequalities, and finds the region's strings in the memory. -/
theorem eventually_cheap_body (q : ℕ) : ∀ᶠ c : ℕ in atTop,
    ∀ {F : Frame} {Branch Test : Type} [Fintype Branch] [Fintype Test] {Y S : ℕ} (run : Branch → Run F Test)
      (Z time b l) (_frame : F.Small Branch Test q Y) (_small : (run b).Small S) (_le : Y ≤ S) (_pos : 0 < F.N),
      Cheap (fun x i => Bool.toNat (x i)) (S ^ c) (c * (run b).degree l + Y ^ c) ((program run Z time).body b l) := by
  obtain ⟨P₀, hP₀, inequality⟩ := exists_cheap_inequality
  obtain ⟨P, hP, mono, le⟩ := hP₀.exists_monotone
  filter_upwards [eventually_ge_atTop (5 * q + 1), eventually_le_pow (P := fun Y => Y * 4 * P Y + 2) (by fun_prop),
    eventually_le_pow (P := fun S => S * 4 * P S + 1 + ((S + 1) ^ q * (S + 13 * (q * S) + 1) + 1)) (by fun_prop)]
    with c hc degree size F Branch Test _ _ Y S run Z time b l frame small YS N0
  have tests {Y' : ℕ} (h : Y ≤ Y') : Fintype.card (Test × Fin 4) * P₀ F.w ≤ Y' * 4 * P Y' :=
    Nat.mul_le_mul (by simpa using frame.test.trans h) ((le _).trans (mono (frame.word.trans h)))
  refine .mono (.mul (.prod_univ fun ⟨k, i⟩ => inequality _ _ _ (fun j t => ?words) fun j => ?signs)
    (cheap_readTile (small.cheap l) ((run b).short l) frame.strings ((run b).length_le l) N0 ?view
      fun k t j => ?tokens)) (le_trans ?size (size S (frame.two_le.trans YS))) ?degree
  case words => rcases ((run b).inequality Z l k i).2.2 j with _ | _ | _ <;> exact .inl ⟨_, fun _ => rfl⟩
  case signs => fin_cases i <;> fin_cases j <;> simp [Run.inequality, small.signs k]
  case view => rintro (⟨_, _ | _⟩ | _) <;> exact .inl ⟨_, fun _ => rfl⟩
  case tokens => exact .inl ⟨.inr (.inr (.inr (.inr (.inl (k, t)), .inl j))), fun _ => bitCode_apply _ j⟩
  case size =>
    gcongr ?_ + 1 + ((?_ + 1) ^ q * (S + 13 * (q * ?_) + 1) + 1)
    exacts [tests YS, frame.bound.trans YS, (small.strings_le l).trans (small.degree_le l)]
  case degree =>
    linarith only [tests le_rfl, degree Y frame.two_le, Nat.mul_le_mul_left q (small.strings_le l),
      Nat.mul_le_mul_right ((run b).degree l) hc]

/-- **The program is small and short.** -/
theorem eventually_small (q : ℕ) : ∃ c₀ : ℕ, ∀ᶠ c : ℕ in atTop,
    ∀ {F : Frame} {Branch Test : Type} [Fintype Branch] [Fintype Test] {Y S : ℕ} (run : Branch → Run F Test) (Z : ℕ)
      (_frame : F.Small Branch Test q Y) (_small : ∀ b, (run b).Small S) (_le : Y ≤ S) (_pos : 0 < F.N)
      (_token : F.N ≤ S), (program run Z (c₀ * · + Y ^ c₀)).Small (S ^ c) ∧
        (program run Z (c₀ * · + Y ^ c₀)).length ≤ Y ^ c * Fintype.card F.V := by
  obtain ⟨c₀, body⟩ := (eventually_cheap_body q).exists
  let names (Y : ℕ) := Y + Y + (q * (Y + 1) + (4 * Y + 1))
  have poly : PolyBounded names := by fun_prop
  refine ⟨c₀, ?_⟩
  filter_upwards [eventually_le_pow (P := fun S => names S + (c₀ * S + S ^ c₀)) (by fun_prop),
    eventually_le_pow (P := fun Y => (Y + 1) * (names Y + Y + Y + 1) + (q * (Y + 1) + 2 * Y + 1)) (by fun_prop)]
    with c size length F Branch Test _ _ Y S run Z frame small YS N0 NS
  have V0 := Fintype.card_pos (α := F.V)
  specialize size S (frame.two_le.trans YS)
  have twice : S + S ≤ S ^ c := le_self_add.trans (le_self_add.trans size)
  have once := le_self_add.trans twice
  constructor
  · exact
      { branch := (frame.branch.trans YS).trans once
        routine := (frame.branch.trans YS).trans once
        variant b := (small b).labels.trans once
        name := frame.name.trans (le_trans (by simp only [names]; gcongr) (le_self_add.trans size))
        offset := Fintype.card_sum.trans_le (le_trans (by simpa using add_le_add NS (frame.word.trans YS)) twice)
        degree b l := (add_le_add (Nat.mul_le_mul_left c₀ ((small b).degree_le l)) (Nat.pow_le_pow_left YS c₀)).trans
          (le_add_self.trans size)
        cheap b l := (body run Z _ b l frame (small b) YS N0).mono (le_add_self.trans (le_add_self.trans size)) le_rfl }
  have blocks : Fintype.card (F.Block Test) ≤
      q * Fintype.card F.V * (Y + 1) + ((Fintype.card F.V + Fintype.card F.V) * Y + Fintype.card F.V) := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    gcongr ?_ * _ * (?_ + 1) + ((_ + ?_) * ?_ + ?_)
    exacts [frame.gen, frame.bound, V0, frame.test, V0]
  calc (Fintype.card Branch * Fintype.card F.V + 1) *
        (Fintype.card (F.Name Test) + Fintype.card Branch + Fintype.card Branch + 1) + Fintype.card (F.Block Test)
    _ ≤ (Y * Fintype.card F.V + Fintype.card F.V) * (names Y + Y + Y + 1) + Fintype.card (F.Block Test) := by
      gcongr (?_ * _ + ?_) * (?_ + ?_ + ?_ + 1) + _
      exacts [frame.branch, V0, frame.name, frame.branch, frame.branch]
    _ ≤ Y ^ c * Fintype.card F.V := by
      linarith only [blocks, Nat.mul_le_mul_right (Fintype.card F.V) (length Y frame.two_le)]

end ThresholdCircuits.Simulation
