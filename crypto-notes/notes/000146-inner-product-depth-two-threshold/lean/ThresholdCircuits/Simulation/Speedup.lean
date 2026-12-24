import ThresholdCircuits.Simulation.Defeat
import ThresholdCircuits.Shrink.Regions
import ThresholdCircuits.Shrink.Tiling

/-!
# A program that is faster than the tiling it defeats

We divide the tiling into regions, and shrink the formula of each region until nothing is left of its degree but the
overhead for its input and its strings. The strings are shorter than the tokens of the tiling by a factor `2 ^ (72 t)`,
and we lose less than `2 ^ (6 t)` of that. The program that adds up the resulting mosaic saves the rest.

The graph has magnitude about `6 t`, a word has `2 ^ (7 t)` bits, and the shrunken formulas have magnitude `4 t`, so
that their tables are tiny compared to the graph. Everything else is polynomial in `2 ^ t`.
-/

noncomputable section

namespace ThresholdCircuits.Simulation

open Finset Filter Shared Magnitude

/-! ## Arithmetic -/

section

variable {c t u N V top : ℕ}

private theorem cells_le {child place own e y : ℕ} (hc : child ≤ 2 ^ e) (hp : place ≤ 2 ^ e) (h : e + (7 * t + 1) ≤ y) :
    child * (own + 2 ^ (7 * t)) + place ≤ 2 ^ y * (own + 1) :=
  calc _ ≤ 2 ^ e * (own + 2 ^ (7 * t)) + 2 ^ e := by gcongr
    _ ≤ 2 ^ e * (2 ^ (7 * t) + 1) * (own + 1) := by linarith only [Nat.zero_le (2 ^ e * 2 ^ (7 * t) * own)]
    _ ≤ _ := Nat.mul_le_mul_right _ (mul_le_two_pow le_rfl (add_le_two_pow (y := 0) le_rfl le_rfl) h)

private theorem rate_le {m gain J : ℕ} (hm : m ≤ 2 ^ gain) (hN : N ≤ 2 ^ J * u) (u0 : 0 < u) :
    (m / 2 ^ gain + c * 2 ^ t * N / 2 ^ J : ℝ) ≤ ((c + 1) * 2 ^ t * u : ℕ) := by
  have gone : (m / 2 ^ gain : ℝ) ≤ (2 ^ t * u : ℕ) :=
    (div_le_one_of_le₀ (mod_cast hm) (by positivity)).trans (Nat.one_le_cast.2 (Nat.mul_pos t.two_pow_pos u0))
  have strings : (N / 2 ^ J : ℝ) ≤ u := (div_le_iff₀' (by positivity)).2 (mod_cast hN)
  rw [mul_div_assoc]
  push_cast at gone ⊢
  linarith only [gone, mul_le_mul_of_nonneg_left strings (by positivity : (0 : ℝ) ≤ c * 2 ^ t)]

private theorem losses_le {K X : ℕ} (h : c * K + 1 ≤ 2 ^ t) (hX : X ≤ top * u) :
    c * 2 ^ t * u * (K * top) + 2 ^ t * X ≤ 2 ^ (2 * t) * u * top :=
  calc _ ≤ c * 2 ^ t * u * (K * top) + 2 ^ t * (top * u) := by gcongr
    _ = (c * K + 1) * (2 ^ t * u * top) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ h).trans_eq (by ring)

private theorem exists_unit {x : ℕ} (t0 : 0 < t) (x0 : 0 < x) (h : 2 ^ (70 * t) * x ≤ N) :
    ∃ u, x ≤ u ∧ 2 ^ (70 * t) * u ≤ N ∧ N ≤ 2 ^ (72 * t) * u := by
  have le := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 ((mul_comm ..).trans_le h)
  refine ⟨_, le, Nat.mul_div_le .., (Nat.lt_mul_div_succ N (70 * t).two_pow_pos).le.trans ?_⟩
  calc _ ≤ 2 ^ (70 * t) * (2 * (N / 2 ^ (70 * t))) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := (mul_assoc ..).ge.trans (Nat.mul_le_mul_right _ (mul_le_two_pow (y := 1) le_rfl le_rfl))

private theorem idle_le {J : ℕ} (regions : V * 2 ^ J ≤ top) (hN : N ≤ 2 ^ J * u) : V * N ≤ 2 ^ t * u * top := by
  linarith only [Nat.mul_le_mul_left V hN, Nat.mul_le_mul_left u regions,
    Nat.le_mul_of_pos_left (u * top) t.two_pow_pos]

private theorem time_le {call : ℕ} (hc : 2 * c + 3 ≤ 2 ^ t) (V0 : 0 < V) (hV : V ≤ top) (hcall : call ≤ u) (u0 : 0 < u)
    (hN : 2 ^ (70 * t) * u ≤ N) :
    2 ^ (66 * t) * (c * (2 ^ (2 * t) * u * top + 2 ^ (2 * t) * u * top) + V * call + V + 1) ≤ N * top :=
  calc _ ≤ 2 ^ (66 * t) * ((2 * c + 3) * (2 ^ (2 * t) * u * top)) := Nat.mul_le_mul_left _ <| by
        linarith only [Nat.mul_le_mul hV hcall, Nat.mul_le_mul hV (Nat.add_one_le_of_lt u0), V0,
          Nat.le_mul_of_pos_left (u * top) (2 * t).two_pow_pos]
    _ ≤ 2 ^ (66 * t) * (2 ^ (2 * t) * (2 ^ (2 * t) * u * top)) := by gcongr; exact le_two_pow hc
    _ = 2 ^ (70 * t) * u * top := by ring
    _ ≤ N * top := by gcongr

end

/-! ## The mosaic and the program -/

variable {𝒯 : Tower} {size degree : ℕ → ℕ}

section

variable {n top N w : ℕ} {Own : Type} [Fintype Own] (𝓡 : Regions 𝒯 n (𝒯.V top) (Bits N) (Own ⊕ Fin w → Bool))
  (fits : 𝓡.bound < 2 ^ N)

/-- The frame of the program that has one call for each region. -/
abbrev frameOf : Frame :=
  { Gen := 𝒯.Gen, V := 𝒯.V n, Top := 𝒯.V top, Child := 𝓡.Child, Place := 𝓡.Place, Own, act := 𝒯.act, N, w,
    B := 𝓡.bound, length_lt := fits }

/-- All regions of a branch use the same formulas, which read everything that a region sees. -/
abbrev uniformReading :
    𝓡.Reading (fun y i => (y i).toNat) fun (ω : (𝒯.V top → Own → Bool) × Bits w) u => Sum.elim (ω.1 u) ω.2 where
  toLayout := (frameOf 𝓡 fits).layout (fun b v c => 𝓡.child b (v, c)) 𝓡.place
  branch b := b
  input _ view := view
  branch_kind _ _ := rfl
  input_view _ _ _ := rfl
  stored _ i := .inl ⟨i, fun _ => rfl⟩

end

/-- The description of a call is polynomial in the size of a region. -/
theorem frameOf_small {n J N w C s m few r y : ℕ} {Own : Type} [Fintype Own]
    {𝓡 : Regions 𝒯 n (𝒯.V (n + J)) (Bits N) (Own ⊕ Fin w → Bool)} {cost T code R}
    (D : 𝓡.IsDivision cost T code (fun y i => (y i).toNat) R C s m few) (fits : 𝓡.bound < 2 ^ N)
    (region : C * (J + 1) ≤ y) (rounds : r ≤ 2 ^ y) (word : w ≤ 2 ^ y) :
    (frameOf 𝓡 fits).Small (Option 𝓡.Branch) (Tests 𝓡.Check r) (Fintype.card (𝒯.Gen × Bool)) (8 * 2 ^ y) := by
  have cards (x : ℕ) (hx : x ∈ _) : x ≤ 2 ^ y := le_two_pow (D.cards x hx)
  have checks := le_two_pow_of_le (D.checks.trans region)
  have := y.two_pow_pos
  simp only [List.forall_mem_cons] at cards
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩ <;>
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] <;> omega

/-- The regions are polynomial in `2 ^ t`, so the rates of `FormulasShrink` are good enough for them. -/
theorem eventually_suffice (c : ℕ) {few : ℕ → ℕ} (hsize : QuasiPolyBounded size) (hdegree : PolyBounded degree)
    (hfew : QuasiPolyBounded few) : ∃ d, ∀ a, ∀ᶠ t in atTop, ∀ N E, N ≤ 2 ^ (a * t) → 2 ^ (2 * t) ≤ N → E ≤ N →
      Rates.Suffice { degree := a * d * t, gain := a * d * t, growth := t, blowup := t ^ 2, overhead := t, rounds := t }
        (bitCode N) c t (2 * t) (N ^ 2 * size N) (N ^ 2 + degree N) N E (few N) := by
  obtain ⟨d, degrees⟩ := (eventually_le_pow (P := fun N => N + (N ^ 2 + degree N + c * N) * N) (by fun_prop)).exists
  have quasi : QuasiPolyBounded fun N => (N ^ 2 * size N + N + 2) ^ c + (few N + N + N) := by fun_prop
  refine ⟨d, fun a => ?_⟩
  filter_upwards [eventually_le_mag quasi a, eventually_gt_atTop 0] with t sizes t0 N E poly wide hE
  replace degrees : _ ≤ 2 ^ (a * d * t) :=
    (degrees N ((le_two_pow (x := 1) le_rfl).trans wide)).trans ((Nat.pow_le_pow_left poly d).trans_eq (by ring))
  exact
    { base := two_le_mag _
      token := Nat.le_mul_of_pos_left N (Nat.two_pow_pos _)
      size := le_mag (le_trans (by gcongr) (le_self_add.trans (sizes N poly)))
      degree := le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hE) N) degrees
      few := le_mag (le_trans (by gcongr) (le_add_self.trans (sizes N poly)))
      rounds := (two_mul t).ge
      wide }

/-- **The tiling is a mosaic of small degree.** If the tokens have `2 ^ (72 t) * u` bits, then the total degree is only
`2 ^ (2 t) * u` for each vertex. -/
theorem exists_mosaic (regions : 𝒯.HasRegions bitCode size degree) (hsize : QuasiPolyBounded size)
    (hdegree : PolyBounded degree) (shrink : FormulasShrink) : ∃ k, ∀ a, ∀ᶠ t in atTop,
    ∀ (n : ℕ) {N u : ℕ} {Own : Type} [Fintype Own] {T : (Own ⊕ Fin (2 ^ (7 * t)) → Bool) → Bits N → _}
      (_template : IsTemplate (bitCode N) (fun y i => (y i).toNat) (N ^ 2) (N ^ 2) T) (_poly : N ≤ 2 ^ (a * t))
      (_input : 2 ^ (k * t) * (Fintype.card Own + 1) ≤ u) (_le : u ≤ N) (_ge : N ≤ 2 ^ (72 * t) * u),
      ∃ (𝓡 : Regions 𝒯 n (𝒯.V (n + 72 * t)) (Bits N) (Own ⊕ Fin (2 ^ (7 * t)) → Bool)) (fits : _) (R : Rounds)
        (M : Mosaic (uniformReading 𝓡 fits).toLayout 𝒯.act 𝓡.Check N 𝓡.bound),
        M.Represents (bitCode N) R (fun ω => 𝒯.tiling fun v => T (Sum.elim (ω.1 v) ω.2)) (4 * t) (4 * t) (mag (4 * t))
          (2 ^ (2 * t) * u * Fintype.card (𝒯.V (n + 72 * t)) : ℕ) ∧ R.total ≤ (2 ^ (2 * t) * u : ℕ) ∧
        (frameOf 𝓡 fits).Small (Option 𝓡.Branch) (Tests 𝓡.Check R.count) (Fintype.card (𝒯.Gen × Bool))
          (8 * 2 ^ (k * t)) := by
  obtain ⟨C, few, hfew, regions⟩ := regions
  obtain ⟨c, mosaic⟩ := (Regions.eventually_exists_mosaic 𝒯).exists
  obtain ⟨d, suffice⟩ := eventually_suffice c hsize hdegree hfew
  refine ⟨73 * C + 8, fun a => ?_⟩
  have poly : QuasiPolyBounded fun t =>
    (c + 1) * (C * (72 * t + 1) ^ 2 + 1) + 1 + (t ^ 2 + a * d * t + 1) := by fun_prop
  filter_upwards [shrink (a * d), suffice a, eventually_le_two_pow poly, eventually_gt_atTop c]
    with t shrinks suffice large ht n N u Own _ T template hN input uN Nu
  have region : C * (72 * t + 1) + (7 * t + 1) ≤ (73 * C + 8) * t := by
    linarith only [Nat.le_mul_of_pos_right (C + 1) (show 0 < t by omega)]
  generalize (73 * C + 8) * t = y at region input ⊢
  have u2 := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans input
  have E : 2 ^ (C * (72 * t + 1)) ≤ N := (le_two_pow le_rfl).trans (u2.trans uN)
  -- Divide the tiling into regions in `72 t` stages, and shrink away all of their degree.
  obtain ⟨R₀, count₀, price₀, regions⟩ := regions (72 * t) N E
  obtain ⟨R₁, shrink⟩ := shrinks t le_rfl
  obtain ⟨𝓡, cost, D⟩ := regions n _ _ _ _ _ T template
  have fits : 𝓡.bound < 2 ^ N := ((D.cards _ (by simp)).trans E).trans_lt N.lt_two_pow_self
  have cells : Fintype.card (𝓡.Child × (Own ⊕ Fin (2 ^ (7 * t))) ⊕ 𝓡.Place) ≤ u := by
    simpa using (cells_le (D.cards _ (by simp)) (D.cards _ (by simp)) region).trans input
  have u0 := y.two_pow_pos.trans_le u2
  have room := suffice N _ hN ((le_two_pow le_rfl).trans (u2.trans uN)) E
  have branches := (D.cards (Fintype.card 𝓡.Branch) (by simp)).trans (le_add_self.trans (le_self_add.trans room.few))
  have gone := le_self_add.trans ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans (le_add_self.trans room.degree))
  obtain ⟨M, represents⟩ := mosaic (α := ((c + 1) * 2 ^ t * u : ℕ)) D (uniformReading 𝓡 fits) shrink room
    (by rintro _ _ (_ | _) <;> exact (Bool.toNat_lt _).trans_le (two_le_mag _)) (fun _ => cells.trans uN)
    (fun _ => (sum_le_sum fun _ _ => cells).trans (sum_const u).le) branches (Nat.cast_nonneg _) (rate_le gone Nu u0)
  have stages := count₀.trans (Nat.mul_le_mul_left C (Nat.le_add_right _ 1))
  have rounds : R₀.count + R₁.count ≤ 2 ^ y := add_le_two_pow (y := t) (le_two_pow_of_le stages) shrink.count_le
  refine ⟨𝓡, fits, _, M, represents.mono (by omega) (by dsimp only; omega) (two_pow_le_mag (le_add_self.trans large))
    ?target, ?price, frameOf_small D fits (by omega) rounds (le_two_pow le_rfl)⟩
  case target =>
    exact_mod_cast losses_le (le_self_add.trans large)
      (Nat.mul_le_mul_right u ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans (𝒯.card_mul_le n (72 * t))))
  case price =>
    have first : R₀.total ≤ 1 := price₀.trans (div_le_self zero_le_one (Nat.one_le_cast.2 (u0.trans_le uN)))
    have second : R₁.total ≤ 2 ^ t := by simpa using (R₁.total_mul_le (Nat.zero_le _)).trans shrink.total_le
    rw [Rounds.append_total, Rounds.scale_total]
    refine (add_le_add (mul_le_of_le_one_right (Nat.cast_nonneg _) first) second).trans ?_
    norm_cast
    simpa using losses_le (c := c + 1) (K := 1) (top := 1) (X := 1) (u := u) (t := t)
      (le_trans (by gcongr; omega) (le_self_add.trans large)) (by omega)

/-- **Speedup.** Every tiling with wide tokens is defeated by a program with tiny tables and a short description, whose
time is less than the number of bits in the tiling by a factor `2 ^ (66 t)`. -/
theorem speedup (regions : 𝒯.DividesIntoRegions) (shrink : FormulasShrink) : ∃ k, ∀ a, ∀ᶠ t in atTop,
    ∀ {N : ℕ} {Own : Type} [Fintype Own] {T : (Own ⊕ Fin (2 ^ (7 * t)) → Bool) → Bits N → _} (e : ℕ)
      (_template : IsTemplate (bitCode N) (fun y i => (y i).toNat) (N ^ 2) (N ^ 2) T) (_poly : N ≤ 2 ^ (a * t))
      (_wide : 2 ^ (k * t) * (Fintype.card Own + 1) ≤ N),
      ∃ (prog : Program (𝒯.V (2 ^ (6 * t))) Own (Fin (2 ^ (7 * t)))) (time : ℕ),
        Defeats prog (fun ω => 𝒯.tiling fun v => T (Sum.elim (ω.1 v) ω.2)) e ∧ prog.Small (mag (5 * t)) ∧
        prog.length ≤ 2 ^ (k * t) * Fintype.card (𝒯.V (2 ^ (6 * t))) ∧ prog.RunsIn time ∧
        2 ^ (66 * t) * (time + Fintype.card prog.Call + 1) ≤ N * Fintype.card (𝒯.V (2 ^ (6 * t))) := by
  obtain ⟨size, degree, hsize, hdegree, regions⟩ := regions.1
  obtain ⟨k, mosaic⟩ := exists_mosaic regions hsize hdegree shrink
  obtain ⟨c, program⟩ := exists_program (Fintype.card (𝒯.Gen × Bool))
  obtain ⟨c', vertices⟩ := 𝒯.eventually_card_le.exists
  refine ⟨70 + (k + (k + 3) * c), fun a => ?_⟩
  filter_upwards [mosaic a, eventually_le_two_pow (P := fun t => 72 * t + a * t + (k + 3) * t) (by fun_prop),
    eventually_ge_atTop (2 * c + c' + 3)] with t mosaic large ht N Own _ T e template hN wide
  -- The regions lie `72 t` levels below the tiling, and `u` is a fraction `2 ^ (-70 t)` of a token.
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (le_two_pow (a := 72 * t) (x := t) (z := 6 * t) (by omega))
  specialize vertices (6 * t) n (by omega)
  rw [hn]
  clear hn
  rw [add_mul, pow_add, mul_assoc, add_mul] at wide
  obtain ⟨u, input, below, above⟩ := exists_unit (by omega) (by positivity) wide
  have u2 := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans input
  have Y : 8 * 2 ^ (k * t) ≤ 2 ^ ((k + 3) * t) := mul_le_two_pow (x := 3) le_rfl le_rfl (by rw [add_mul]; omega)
  have call : (8 * 2 ^ (k * t)) ^ c ≤ 2 ^ ((k + 3) * c * t) := (Nat.pow_le_pow_left Y c).trans_eq (by ring)
  obtain ⟨𝓡, fits, R, M, represents, price, frame⟩ := mosaic n template hN
    ((Nat.mul_le_mul_right _ (le_two_pow le_rfl)).trans input)
    ((Nat.le_mul_of_pos_left u (Nat.two_pow_pos _)).trans below) above
  -- The excess of an accepted term at most doubles its degree, and that is the time of the program.
  have regions := 𝒯.card_mul_le n (72 * t)
  have V0 := Fintype.card_pos (α := 𝒯.V n)
  have fewer := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans regions
  generalize Fintype.card (𝒯.V (n + 72 * t)) = top at *
  have words : 2 * 2 ^ (7 * t) ≤ top :=
    (mul_le_two_pow (x := 1) le_rfl le_rfl).trans ((Nat.le_mul_of_pos_left _ V0).trans regions)
  have small {x : ℕ} (h : x ≤ 2 ^ t) : 2 ^ x ≤ mag (4 * t) := two_pow_le_mag h
  have excess : R.total * (2 * (2 ^ (7 * t) : ℕ)) ≤ (2 ^ (2 * t) * u * top : ℕ) := by
    rw [Nat.cast_mul _ top]
    gcongr
    exact_mod_cast words
  obtain ⟨prog, defeats, small, fast, short, calls⟩ := program (F := frameOf 𝓡 fits) (M := M)
    (time := 2 ^ (2 * t) * u * top + 2 ^ (2 * t) * u * top) e represents frame (Y.trans (small (by omega)))
    (Nat.pos_of_ne_zero (by rintro rfl; simp at wide)) (hN.trans (small (by omega)))
    (mul_le_mag (x := 4 * t + c) (z := 7 * t) le_rfl vertices) ((add_le_add le_rfl excess).trans (Nat.cast_add ..).ge)
    (le_add_right (idle_le regions above))
  refine ⟨prog, _, defeats, small.mono (le_mag le_rfl),
    short.trans (Nat.mul_le_mul (le_two_pow call (by simp only [add_mul _ _ t]; omega)) fewer), fast, ?_⟩
  rw [calls]
  exact time_le (le_two_pow_of_le (by omega)) V0 fewer ((le_two_pow call).trans u2)
    ((Nat.two_pow_pos _).trans_le u2) below

end ThresholdCircuits.Simulation
