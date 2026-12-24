import ThresholdCircuits.Simulation.Accepted
import ThresholdCircuits.Simulation.Cost

/-!
# A program that defeats a function

Given a mosaic for a function, we write the program that adds up its accepted terms and then adds one half. Modulo 1,
the program cannot have the same weighted sum as the function. Its time is about the total degree of a term, since the
accepted terms have a small excess.
-/

noncomputable section

namespace ThresholdCircuits.Simulation

open Finset Filter Counters Shared Magnitude

/-- Whatever the input `ξ` at the vertices is, `f` is not `2 ^ e` times the value of the program. -/
def Defeats {V Own : Type} {w : ℕ} (prog : Program V Own (Fin w)) (f : (V → Own → Bool) × Bits w → ℤ) (e : ℕ) : Prop :=
  ∀ ξ, ¬∀ X, f (ξ, X) = (2 : ℝ) ^ e * prog.value ξ X

variable {F : Frame} {Branch Check Test : Type} [Fintype Branch] [Fintype Check] {S q : ℕ}

theorem _root_.ThresholdCircuits.Program.Small.mono {V Own Common : Type} {P : Program V Own Common} {S' : ℕ}
    (h : P.Small S) (le : S ≤ S') : P.Small S' :=
  ⟨h.branch.trans le, h.routine.trans le, fun r => (h.variant r).trans le, h.name.trans le, h.offset.trans le,
    fun r v => (h.degree r v).trans le, fun r v => (h.cheap r v).mono le le_rfl⟩

private theorem half_far (z : ℤ) : ¬|(1 / 2 - z : ℝ)| < 1 / 2 := fun h => by
  have : (0 : ℝ) < z ∧ (z : ℝ) < 1 := by constructor <;> linarith [(abs_lt.1 h).1, (abs_lt.1 h).2]
  have : 0 < z ∧ z < 1 := mod_cast this
  omega

/-- All terms of a branch together are at most exponential in the number of regions. -/
theorem Run.Small.sum_abs_le {r : Run F Test} (h : r.Small S) (ξ : F.Top → F.Own → Bool) (X : Bits F.w) :
    ∑ x : F.V → Tile r.Label F.Gen (Bits F.N) F.B, |tileValue F.act (r.tile ξ X) x| ≤
      2 ^ ((S + (Fintype.card (F.Gen × Bool) * (F.N + 1) * F.B + S * S)) * Fintype.card F.V) := by
  have constant (s : List (Bits F.N)) : ∃ n, IsString (bitCode F.N) F.cells n fun _ => s := by
    induction s with
    | nil => exact ⟨_, .nil⟩
    | cons a _ ih => exact ⟨_, .cons (.const a) ih.choose_spec⟩
  have entry (l : r.Label) (ω : F.View) (s : _) : |r.entry l ω s| ≤ 2 ^ (S * S) := by
    refine ((h.cheap l _ _ F.cells id _ (fun i => .inl ⟨i, fun _ => rfl⟩) fun k => constant (s k)).abs_le ω).trans ?_
    rw [pow_mul]
    exact_mod_cast (Nat.pow_le_pow_left S.lt_two_pow_self.le _).trans
      (Nat.pow_le_pow_right S.two_pow_pos (h.degree_le l))
  have strings (v : F.V) (l : r.Label) := sum_abs_strings_le (B := F.B) (N := F.N + 1) (f := r.tile ξ X v l)
    (by simp [pow_succ]) (fun s ne k => (r.short l _ s ne k).trans (r.length_le l)) (entry l _)
  calc _ ≤ ∏ v, ∑ t : Tile r.Label F.Gen (Bits F.N) F.B, |r.tile ξ X v t.1 fun k => (t.2 k).1| := by
        rw [Fintype.prod_sum]
        exact sum_le_sum fun x _ => by rw [← abs_prod, tileValue]; split_ifs <;> simp
    _ ≤ _ := by
        rw [pow_mul, ← card_univ (α := F.V), ← prod_const]
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun v _ =>
          (Fintype.sum_prod_type _).trans_le ((sum_le_sum fun l _ => strings v l).trans ?_)
        rw [sum_const, nsmul_eq_mul, pow_add, pow_add]
        exact mul_le_mul_of_nonneg_right (mod_cast h.labels.trans S.lt_two_pow_self.le) (by positivity)

theorem constantRun_small (X₀ : ℤ) (N0 : 0 < F.N) (hS : F.N ≤ S) : (constantRun F Test X₀).Small S where
  cheap _ _ _ _ _ z _ hz := by
    choose m hz using hz
    exact (Cheap.const (m := F.N) (if ∀ k, m k = 0 then 1 else 0) (by split_ifs <;> simp; omega)).congr
      fun ω => if_congr (by simp only [(hz _).length]) rfl rfl
  labels := N0.trans_le hS
  strings_le _ := (one_mul _).le
  degree_le _ := hS
  signs := by rintro (_ | _ | _) <;> simp [constantRun]

section

variable {child : Branch → F.V → F.Child → F.Top} {place : Branch → F.V → F.Place → Bool}
  {M : Mosaic (F.layout child place) F.act Check F.N F.B} {R : Rounds} {f : (F.Top → F.Own → Bool) × Bits F.w → ℤ}
  {σ n e H : ℕ} {target : ℝ} (h : M.Represents (bitCode F.N) R f σ σ (mag σ) target)
include h

theorem mosaicRun_small (b : Branch) : (mosaicRun M n e H b).Small (mag σ) :=
  ⟨h.cheap b, h.card_label, h.strings_le, h.degree_le, by rintro ((_ | ⟨_, _ | _⟩) | _ | _) <;> simp⟩

/-- The statistics of a label are polynomial, so their totals will fit into a word. -/
theorem abs_stat_le (rounds : n ≤ mag σ) {W : ℕ} (strings : F.N * (Fintype.card F.Gen * (F.B + 1)) ≤ W) (b : Branch)
    (l : M.Label) (k : Tests Check n) : |(mosaicRun M n e H b).stat l k| ≤ (mag σ + mag σ * mag σ + W : ℕ) := by
  have power {r : ℕ} (hr : r ≤ n) : |exponent 0 r (M.counters l)| ≤ (mag σ * mag σ : ℕ) :=
    calc _ ≤ ∑ _ ∈ range r, (mag σ : ℤ) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by simpa using h.counters_le l i .exponent)
      _ ≤ _ := by rw [← Nat.cast_sum, Nat.cast_le]; simpa using Nat.mul_le_mul_right (mag σ) (hr.trans rounds)
  have counter (r : ℕ) (k : Counter) := abs_le.1 (h.counters_le l r k)
  generalize mag σ * mag σ = square at power ⊢
  rw [abs_le]
  obtain (k | ⟨r, _ | _⟩) | s := k <;> dsimp only
  · have := abs_le.1 (h.check_le l k); omega
  · have := counter r .weight; omega
  · have := counter r .place; have := abs_le.1 (power r.2.le); omega
  · have := abs_le.1 (power le_rfl)
    obtain ⟨x, hx, e⟩ : ∃ x ≤ W, (F.N * (Fintype.card F.Gen * (M.length l + 1)) : ℤ) = (x : ℕ) :=
      ⟨F.N * (Fintype.card F.Gen * (M.length l + 1)), le_trans (by gcongr; exact M.length_le l) strings, by simp⟩
    rw [e]
    cases s <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega

/-- All terms together are at most exponential in the number of regions. -/
theorem sum_abs_terms_le (hq : Fintype.card (F.Gen × Bool) = q) (branches : Fintype.card Branch ≤ mag σ)
    (token : F.N ≤ mag σ) (bound : F.B ≤ mag σ) (ξ : F.Top → F.Own → Bool) (X : Bits F.w) :
    ∑ t : M.Term, |tileValue F.act (M.tile t.1 (ξ, X)) t.2| ≤
      2 ^ (mag σ + (mag σ + (q * (mag σ + 1) * mag σ + mag σ * mag σ)) * Fintype.card F.V) := by
  refine (Fintype.sum_prod_type _).trans_le ((sum_le_sum fun b _ =>
    (mosaicRun_small (n := 0) (e := 0) (H := 0) h b).sum_abs_le ξ X).trans ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, pow_add 2 (mag σ), hq]
  exact_mod_cast Nat.mul_le_mul (le_two_pow_of_le branches) (Nat.pow_le_pow_right two_pos (by gcongr))

/-- A term that passes the tests is accepted, so its degree is close to the target. -/
theorem degree_le_of_passes {b : Branch} {ξ : F.Top → F.Own → Bool} {X X' : Bits F.w} {d : F.V → M.Label}
    {s : F.V → F.Gen × Bool → Str (Bits F.N) F.B} (passes : (mosaicRun M R.count e H b).Passes X X' d)
    (ne : tileValue F.act (M.tile b (ξ, X)) (fun v => (d v, s v)) ≠ 0) :
    (∑ v, M.degree (d v) : ℕ) ≤ target + R.total * (2 * F.w) := by
  obtain ⟨⟨valid, accepted⟩, -⟩ := (passes_iff ..).1 passes
  refine (h.total_le (ξ, X) (b, fun v => (d v, s v)) ((ite_eq_left valid).trans_ne ne)).trans (add_le_add le_rfl ?_)
  simpa using R.excess_le accepted

end

/-- Everything that a term writes into the memory, and every total, is at most a polynomial for each region. -/
structure WordsSuffice (F : Frame) (Test : Type) [Fintype Test] (q S H : ℕ) : Prop where
  middle : 2 * H = 2 ^ F.w
  written : F.reserved Test + F.N * (Fintype.card F.Gen * (Fintype.card F.V * (F.B + 1))) + 2 ≤ H
  totals : Fintype.card F.V * (2 * (S + S * S + S * (q * (S + 1)))) < 2 ^ F.w
  mass : S + (S + (q * (S + 1) * S + S * S)) * Fintype.card F.V + 2 * F.w ≤ H
  rounds : S + 1 < H

theorem eventually_wordsSuffice (q : ℕ) : ∀ᶠ c : ℕ in atTop,
    ∀ {F : Frame} {Branch Test : Type} [Fintype Branch] [Fintype Test] {Y S : ℕ}, F.Small Branch Test q Y → Y ≤ S →
      F.N ≤ S → S ^ c * Fintype.card F.V ≤ 2 ^ F.w → ∃ H, WordsSuffice F Test q S H := by
  have poly : PolyBounded fun S => 2 * ((S + 2 * (S * S) + S * (q * (S + 1)) + 2) + (q * (S + 1) * S + 3 * S)) := by
    fun_prop
  filter_upwards [eventually_le_pow poly] with c hc F Branch Test _ _ Y S frame YS NS words
  replace words := (Nat.mul_le_mul_right _ (hc S (frame.two_le.trans YS))).trans words
  have V0 := Fintype.card_pos (α := F.V)
  have plain := (Nat.le_mul_of_pos_right _ V0).trans words
  obtain ⟨H, middle⟩ : 2 ∣ 2 ^ F.w := dvd_pow_self 2 fun h => by rw [h] at plain; omega
  rw [middle, mul_assoc] at words
  have fits (x : ℕ) (hx : x ≤ S + 2 * (S * S) + S * (q * (S + 1)) + 2 + (q * (S + 1) * S + 3 * S)) :=
    (Nat.mul_le_mul_right _ hx).trans (Nat.le_of_mul_le_mul_left words two_pos)
  have SV := Nat.le_mul_of_pos_right S V0
  have word := frame.word.trans YS
  refine ⟨H, middle.symm, ?_, ?_, ?_, by omega⟩
  · calc _ ≤ S * Fintype.card F.V + (Fintype.card F.V + Fintype.card F.V) * (S * S) +
          S * (q * (Fintype.card F.V * (S + 1))) + 2 * Fintype.card F.V := by
          have := frame.test; have := frame.bound; have := frame.gen
          unfold Frame.reserved
          gcongr <;> omega
      _ ≤ H := le_of_eq_of_le (by ring) (fits _ le_self_add)
  · linarith only [fits (S + S * S + S * (q * (S + 1)) + 1) (by omega), middle, V0]
  · linarith only [fits (S + (q * (S + 1) * S + S * S) + 3 * S) (by omega), SV, word]

/-- **A mosaic gives a program that defeats the function that it represents.** The program is only polynomially larger
than the formulas of the mosaic, and it runs in about the time of one term. -/
theorem exists_program (q : ℕ) : ∃ c : ℕ,
    ∀ {F : Frame} {Branch Check : Type} [Fintype Branch] [Fintype Check] {child place}
      {M : Mosaic (F.layout (Branch := Branch) child place) F.act Check F.N F.B} {R : Rounds} {f} {σ Y time : ℕ}
      {target : ℝ} (e : ℕ) (_h : M.Represents (bitCode F.N) R f σ σ (mag σ) target)
      (_frame : F.Small (Option Branch) (Tests Check R.count) q Y) (_le : Y ≤ mag σ) (_pos : 0 < F.N)
      (_token : F.N ≤ mag σ) (_words : mag (σ + c) * Fintype.card F.V ≤ 2 ^ F.w)
      (_busy : target + R.total * (2 * F.w) ≤ time) (_idle : Fintype.card F.V * F.N ≤ time),
      ∃ prog : Program F.Top F.Own (Fin F.w), Defeats prog f e ∧ prog.Small (mag (σ + c)) ∧
        prog.RunsIn (c * time + Fintype.card F.V * Y ^ c) ∧ prog.length ≤ Y ^ c * Fintype.card F.V ∧
        Fintype.card prog.Call = Fintype.card F.V := by
  obtain ⟨c₀, cost⟩ := eventually_small q
  obtain ⟨c, cost, suffice, hc⟩ := (cost.and ((eventually_wordsSuffice q).and (eventually_ge_atTop c₀))).exists
  refine ⟨c, fun {F Branch Check _ _ child place M R f σ Y time target} e h frame YS N0 NS words busy idle => ?_⟩
  have power : mag σ ^ c ≤ mag (σ + c) := pow_le_mag le_rfl c.lt_two_pow_self.le
  obtain ⟨H, room⟩ := suffice frame YS NS ((Nat.mul_le_mul_right _ power).trans words)
  have written {ℓ : ℕ} (hℓ : ℓ ≤ Fintype.card F.V * (F.B + 1)) :
      F.reserved (Tests Check R.count) + F.N * (Fintype.card F.Gen * ℓ) + 2 ≤ H := le_trans (by gcongr) room.written
  have rounds : R.count ≤ mag σ := le_trans (by simp; omega) (frame.test.trans YS)
  have branches : Fintype.card Branch ≤ mag σ := le_trans (by simp) (frame.branch.trans YS)
  have bound := frame.bound.trans YS
  -- One branch adds one half, and the others add up the mosaic.
  obtain ⟨X₀, half⟩ := exists_half room.middle (written (Nat.le_mul_of_pos_right _ F.B.succ_pos))
  let run (b : Option Branch) := b.elim (constantRun F (Check ⊕ Fin R.count × Bool) X₀) (mosaicRun M R.count e H)
  have stats : ∀ b l k, |(run b).stat l k| ≤ (mag σ + mag σ * mag σ + mag σ * (q * (mag σ + 1)) : ℕ) :=
    Option.rec (fun _ _ => abs_zero.trans_le (Nat.cast_nonneg _)) (abs_stat_le h rounds (by gcongr; exact frame.gen))
  obtain ⟨small, short⟩ := cost run (mag σ + mag σ * mag σ + mag σ * (q * (mag σ + 1))) frame
    (Option.rec (constantRun_small X₀ N0 NS) (mosaicRun_small h)) YS N0 NS
  refine ⟨_, fun ξ same => ?defeats, small.mono power, fun ξ X' b d slow => ?fast, short, rfl⟩
  case fast =>
    change Option Branch at b
    change F.V → (run b).Label at d
    refine (term_eq run _ stats room.totals ξ X' b d).trans ?_
    rw [sum_eq_zero, Int.cast_zero, zero_div]
    refine fun X _ => ite_eq_right_iff.2 fun passes => sum_eq_zero fun s _ => by_contra fun ne => slow.not_ge ?_
    have degree : ∑ v : F.V, (run b).degree (d v) ≤ time := by
      obtain _ | b := b
      exacts [(sum_const F.N).trans_le idle, Nat.cast_le.1 ((degree_le_of_passes h passes ne).trans busy)]
    calc ∑ v : F.V, (c₀ * (run b).degree (d v) + Y ^ c₀)
      _ = c₀ * ∑ v : F.V, (run b).degree (d v) + Fintype.card F.V * Y ^ c₀ := by simp [sum_add_distrib, mul_sum]
      _ ≤ _ := by gcongr; exact one_le_two.trans frame.two_le
  case defeats =>
    have strings (d : F.V → M.Label) : ∑ v, (M.length (d v) + 1) ≤ Fintype.card F.V * (F.B + 1) :=
      (sum_le_sum fun v _ => Nat.succ_le_succ (M.length_le _)).trans (by simp)
    obtain ⟨z, close⟩ := weighted_close M R.count e room.middle (fun X => h.expands (ξ, X))
      (fun b d => le_self_add.trans (written (strings d))) (sum_abs_terms_le h frame.strings branches NS bound ξ)
      room.mass (lt_of_le_of_lt (by omega) room.rounds)
    simp only [same, mul_div_cancel_left₀ _ (pow_ne_zero e (two_ne_zero (α := ℝ)))] at close
    rw [weighted_value run _ stats room.totals, Fintype.sum_option, show (run none).total H ξ = _ from half ξ] at close
    exact half_far z (by simpa only [run, Option.elim, add_sub_cancel_right] using close)

end ThresholdCircuits.Simulation
