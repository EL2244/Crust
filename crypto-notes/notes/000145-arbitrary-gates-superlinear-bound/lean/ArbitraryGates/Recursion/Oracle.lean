import ArbitraryGates.Level.Weighted
import ArbitraryGates.Sums.ErrorReduction

/-! # Using a level that is only approximate (Section 4.3)

The recursion yields signed sums that are close to the routing functions. We write programs that call the exact function
instead. By Lemma 8.7 the calls can be removed afterwards, in such a way that their errors multiply instead of
adding. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {O : Oracle} {G L b d p w x κ κ' : ℕ}

/-- A signed sum of size `s` has the accuracy `E` in routing `G` arrays, with addresses of `b` bits, words of `w` bits
and keys of `d` bits. -/
def Routes (G b w d s E : ℕ) : Prop := Approximable (tensor (Fin G) (route b w d)) s E

/-- A signed sum routes `G` arrays of address length `b` with `κ` gates for each bit of their words. Each position adds
b / L¹⁴ to its accuracy, where the paper's (9.1) has b / (64 L¹³). -/
def RoutesCheaply (L b κ G : ℕ) : Prop :=
  let w := 64 * (L * b)
  Routes G b w (b / (4 * L)) (G * 2 ^ b * (κ * w)) (G * 2 ^ b * (b / L ^ 14))

theorem RoutesCheaply.mono (h : RoutesCheaply L b κ G) (le : κ ≤ κ') : RoutesCheaply L b κ' G :=
  Approximable.mono h (by gcongr) le_rfl

/-- Signed sums can do without the oracle. A program that costs as much as `2 ^ r` calls has an approximation with
`2 ^ r` times the accuracy `E`, at O(r) times its cost. -/
def Oracle.Removable (O : Oracle) (E : ℕ) : Prop :=
  ∀ {α β : Type} [Strings α] [Strings β] {F : α → β → ℝ} (r : ℕ), Runs O 1 F (2 ^ r * O.price) →
    Approximable F (2 ^ 100 * (r + 1) * (2 ^ r * O.price)) (2 ^ r * E)

theorem route_eq (x y) : route b w d x y = 𝟙[Bijective x.1 ∧ y = (permuted x.1 x.2.1, ranks x.2.2)] := by
  simp only [route, moves_eq, Prod.ext_iff, ind_and, mul_assoc]

theorem isPartialFunction_route : IsPartialFunction (tensor (Fin G) (route b w d)) :=
  ⟨fun x => ∀ g, Bijective (x g).1, fun x g => (permuted (x g).1 (x g).2.1, ranks (x g).2.2), fun x y => by
    simp only [tensor, route_eq, prod_ind, forall_and, funext_iff]⟩

/-- Some circuit routes an array exactly. -/
theorem exists_routes (b w d : ℕ) : ∃ s, ∀ G E, Routes G b w d (G * s) E := by
  have one := IsSignedSum.test (.table fun p : _ × _ => route b w d (Prod.fst p) (Prod.snd p) ≠ 0)
  have all (G : ℕ) := isSignedSum_tensor (Fin G) (F := route b w d) <|
    one.congr fun p => by simp only [route_eq, ne_eq, ind_eq_zero, not_not]
  exact ⟨_, fun G E => ⟨_, (all G).mono (Nat.mul_le_mul_right _ (Fintype.card_fin G).le), .refl _⟩⟩

/-- To permute without ranking, set the keys to zero. To rank without permuting, use the identity. -/
theorem Runs.router (h : Runs O G (route b (64 * (L * b)) d) (2 ^ b * p)) (digits : b = 4 * L * d) (pos : 0 < b)
    (words : 512 * (L * b) ≤ p) (guesses : O.guessPrice ≤ 2 * p) : Router O G L b d (2 * p) := by
  have routes := Solves.of_runs (h.finish (fun x y => (route_eq x y).symm) le_rfl)
  have : b ≤ L * b := Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero (by rintro rfl; omega))
  have cheap {n : ℕ} (short : n ≤ 64 * (L * b)) : 2 ^ b * p + (3 * (2 ^ b * n) + 4) ≤ 2 ^ b * (2 * p) := by
    linarith [Nat.mul_le_mul_left (2 ^ b) (show 3 * n + 4 ≤ p by omega), Nat.two_pow_pos b]
  refine ⟨fun ω _ fits => ?_, ?_, digits, pos, by omega, guesses⟩
  · have padded := routes.start (s := 0) fun x : _ × (Word b → ω) => (x.1, fun i => recode _ (x.2 i), 0)
    refine padded.output (s := 0) (fun (_, Y, _) i => recode ω (Y i)) ?_ (cheap := by lengths; exact cheap fits)
    rintro x _ ⟨bijective, rfl⟩
    exact ⟨bijective, fun i => by simp only [permuted_apply bijective, recode_recode (fits.trans (len_word _).ge)]⟩
  · refine (routes.start (s := 0) fun key => (id, 0, key)).output (s := 0) (fun z => z.2.2) ?_ (fun _ _ => bijective_id)
      (cheap := by lengths; exact cheap (by omega))
    rintro key _ ⟨-, rfl⟩
    rfl

/-- An address consists of 4L digits. -/
theorem dvd_length (base : 4 ∣ L) (length : b = L ^ 14 * x) : 4 * L ∣ b :=
  (Nat.mul_dvd_mul_right base L).trans ⟨L ^ 12 * x, by rw [length]; ring⟩

/-- We may write programs as if the level were exact. -/
theorem RoutesCheaply.exists_oracle (h : RoutesCheaply L b κ G) (base : 4 ∣ L) (length : b = L ^ 14 * x) (long : 7 ≤ b)
    (arrays : 0 < G) (large : 8 ≤ κ) :
    let p := κ * (64 * (L * b))
    ∃ O : Oracle, O.price = G * 2 ^ b * p ∧ O.guessPrice * x = 2 * p ∧ Router O G L b (b / (4 * L)) (2 * p) ∧
      O.Removable (G * 2 ^ b * x) := by
  intro p
  obtain ⟨pos, gain⟩ : 0 < L ∧ 0 < x := by constructor <;> exact Nat.pos_of_ne_zero (by rintro rfl; omega)
  rw [RoutesCheaply, Nat.div_eq_of_eq_mul_right (by positivity) length] at h
  have longer : b ≤ L * b := Nat.le_mul_of_pos_left b pos
  have words : 512 * (L * b) ≤ p := (Nat.mul_le_mul_right _ large).trans' (by omega)
  -- A guessed bit uses up one bit of accuracy. So its price is about that of a call, divided by the call's accuracy.
  obtain ⟨g, rate⟩ : ∃ g, g * x = 2 * p := ⟨128 * κ * L ^ 15, by simp only [p, length]; ring⟩
  let O : Oracle := ⟨tensor (Fin G) (route b (64 * (L * b)) (b / (4 * L))), G * 2 ^ b * p, g, by
    have := b.div_le_self (4 * L)
    lengths
    linarith [Nat.mul_le_mul_left (G * 2 ^ b) (show 3 * (2 * b + 128 * (L * b) + b / (4 * L)) + 2 ≤ p by omega),
      Nat.mul_pos arrays (Nat.two_pow_pos b)]⟩
  have call : Runs O G (route b (64 * (L * b)) (b / (4 * L))) (2 ^ b * p) :=
    .apart (Runs.le (Runs.call (O := O)) (mul_assoc _ _ _).le)
  have accurate : 100 ≤ G * 2 ^ b * x :=
    (Nat.mul_le_mul (Nat.mul_le_mul arrays (two_pow_le long)) gain).trans' (by decide)
  refine ⟨O, rfl, rate, call.router (Nat.mul_div_cancel' (dvd_length base length)).symm (by omega) words
    (rate ▸ Nat.le_mul_of_pos_right g gain), fun r runs => ?_⟩
  refine runs.program.error_reduction isPartialFunction_route h accurate ?_
  show G * 2 ^ b * p ≤ g * _
  rw [mul_left_comm g, rate]
  exact Nat.mul_le_mul_left _ (by omega)

end ArbitraryGates
