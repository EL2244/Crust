import QuantumOracleQueries.MainTheorem
import Shared.Complexity.Classes.Recognized
import Shared.Cryptography.Levels
import Shared.LinearAlgebra.Growth

/-!
# Security against classical queries implies security against quantum queries

The error of the simulation can be made smaller than any inverse polynomial, at a polynomial cost. So an advantage that is not
negligible survives it.
-/

noncomputable section
namespace QuantumOracleQueries
open Complexity
open Shared (PolyBounded)

/-- A game resists `A` if it resists eavesdroppers that match `A` up to any inverse polynomial. -/
theorem GameFamily.resists_of_matched {Γ : GameFamily} {A : ∀ κ, Eavesdropper (Γ.n κ) (Γ.m κ) (Γ.S κ)}
    (matched : ∀ c : ℕ, ∃ B, Γ.Resists B ∧
      ∀ κ, |(Γ.game κ).success (A κ) - (Γ.game κ).success (B κ)| ≤ 1 / (2 * κ ^ c + 2 : ℕ)) : Γ.Resists A := by
  refine Cryptography.negligible_def.2 fun c => ?_
  obtain ⟨B, resists, close⟩ := matched c
  filter_upwards [resists.abs_le_inv_pow (c + 1), Filter.eventually_ge_atTop 2] with κ small large
  replace large : (2 : ℝ) ≤ κ := by exact_mod_cast large
  calc _ ≤ 1 / ((2 * κ ^ c + 2 : ℕ) : ℝ) + 1 / κ ^ (c + 1) := (abs_sub_le _ _ _).trans (add_le_add (close κ) small)
    _ ≤ 1 / (2 * κ ^ c) + 1 / (2 * κ ^ c) := by rw [pow_succ']; push_cast; gcongr; linarith
    _ = 1 / (κ : ℝ) ^ c := by ring

/-! ## Polynomial time -/

/-- Theorem 1.1 with the error `1 / (D + 2)`, and without the count of the queries. -/
theorem exists_matching_algorithm (G : AlgebraicGates) :
    ∃ B : UniformAlgorithm ℕ Bool, InQuantumPolyTime B ∧ ∀ {n m S : ℕ} (A : QuantumCircuit G n m S 1) (game : Game n m S) (D : ℕ),
      |game.success A.run - game.success fun a => (B.given A (D + 2) a).run| ≤ 1 / (D + 2 : ℕ) := by
  obtain ⟨B, efficient, simulates⟩ := main_theorem.choose_spec G
  refine ⟨B, efficient, fun A game D => ?_⟩
  have large : (2 : ℝ) ≤ (D + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 D
  simpa only [one_div_one_div, Nat.ceil_natCast] using (simulates _ _ _ _ A (1 / (D + 2 : ℕ)) (le_max_left 1 _)
    (le_max_right 1 _) (by positivity) (one_div_le_one_div_of_le two_pos large)).2 game

/-- Eve writes down the circuit of a uniform eavesdropper, and simulates it. -/
theorem security_in_polynomial_time : SecurityInPolynomialTime := by
  intro Γ secure G A uniform
  obtain ⟨B, efficient, close⟩ := exists_matching_algorithm G
  refine Γ.resists_of_matched fun c => ?_
  have described : PTime enc fun p : Σ κ, Γ.Input κ => (A p.1).describe := uniform.call (by ptime)
  have length : PTime enc fun p : Σ κ, Γ.Input κ => Γ.S p.1 := .of_listed_fin (PTime.var (e := enc)).listed
  have eve := efficient.comp (fun p : Σ κ, Γ.Input κ => ((A p.1).describe, List.ofFn p.2, 2 * p.1 ^ c + 2)) (by ptime)
  exact ⟨_, secure (fun p => B.given (A p.1) (2 * p.1 ^ c + 2) p.2) eve, fun κ => close (A κ) (Γ.game κ) (2 * κ ^ c)⟩

/-! ## Advice -/

/-- A string of bits, read as the code of a circuit and of that circuit's advice. -/
def readAdvice (s : List Bool) : Description × List Bool := (ofPrefix _ s).getD (⟨0, 0, 0, 0, [], []⟩, [])

theorem readAdvice_encode (x : Description × List Bool) : readAdvice (encode x) = x := by simp [readAdvice]

theorem polyTime_readAdvice : PolyTime readAdvice := by
  have descriptions : Recognized (enc : List Bool → Tree) fun _ => Description :=
    .of_codes (β := fun _ => ℕ × ℕ × ℕ × ℕ × List (Option ℕ × List ℕ) × List ℕ) (by ptime)
      (fun _ D => (D.n, D.m, D.inputs, D.ancillas, D.gates, D.outputs)) (fun _ _ => rfl)
      fun _ ⟨n, m, inputs, ancillas, gates, outputs⟩ => ⟨⟨n, m, inputs, ancillas, gates, outputs⟩, rfl⟩
  exact PTime.polyTime (by unfold readAdvice; ptime)

/-- Eve's advice is the eavesdropper's circuit. -/
theorem security_against_circuits : SecurityAgainstCircuits := by
  intro Γ sizes secure G A small
  obtain ⟨B, efficient, close⟩ := exists_matching_algorithm G
  obtain ⟨d, described⟩ := short_descriptions G
  refine Γ.resists_of_matched fun c => ?_
  -- Whatever her advice says, Eve's queries must have the lengths of the game.
  let prepare (κ : ℕ) (x : Description × List Bool) (a : Γ.Input κ) :=
    ({ x.1 with n := Γ.n κ, m := Γ.m κ }, List.ofFn a, 2 * κ ^ c + 2)
  have hn : PolyTime Γ.n := sizes.ptime.fst.polyTime
  have hm : PolyTime Γ.m := sizes.ptime.snd.fst.polyTime
  have hS : PolyTime Γ.S := sizes.ptime.snd.snd.polyTime
  have eve := efficient.comp (fun p : Σ κ, List Bool × Γ.Input κ => prepare p.1 (readAdvice p.2.1) p.2.2)
    (by unfold prepare; polytime [polyTime_readAdvice])
  have lengths : PolyBounded fun κ => Γ.n κ + Γ.m κ + Γ.S κ :=
    Cryptography.polyBounded_of_pbound ((hn.ptime.pbound.add hm.ptime.pbound).add hS.ptime.pbound)
  have total := small.add lengths
  have short : PolyBounded fun κ => poly d ((A κ).size + (Γ.n κ + Γ.m κ + Γ.S κ)) := (total.pow d).add (.const d)
  refine ⟨_, secure _ (fun κ => encode ((A κ).describe, List.ofFn fun _ : Fin (Γ.S κ) => false)) eve
    (short.mono fun κ => described _ _ _ _ _ (A κ) _ (Nat.le_add_right ..) (Nat.le_add_left ..)), fun κ => ?_⟩
  have simulates (a : Γ.Input κ) (H : Oracle (Γ.n κ) (Γ.m κ)) :
      (B (prepare κ (readAdvice (encode ((A κ).describe, List.ofFn fun _ : Fin (Γ.S κ) => false))) a)).run H =
        (B.given (A κ) (2 * κ ^ c + 2) a).run H :=
    (congrArg (fun x => (B (prepare κ x a)).run H) (readAdvice_encode _)).trans rfl
  rw [funext₂ simulates]
  exact close (A κ) (Γ.game κ) (2 * κ ^ c)

/-- A circuit of polynomial size and its advice can be written in polynomially many bits. -/
theorem exists_advice_bound {G : AlgebraicGates} {n m S L : ℕ → ℕ} (A : ∀ κ, QuantumCircuit G (n κ) (m κ) (L κ + S κ) 1)
    (sizes : PolyTime fun κ => (n κ, m κ, S κ)) (small : PolyBounded fun κ => (A κ).size) (short : PolyBounded L) :
    ∃ bound, PolyBounded bound ∧ ∀ κ (z : BitString (L κ)), codeLength ((A κ).describe, List.ofFn z) ≤ bound κ := by
  obtain ⟨c, described⟩ := short_descriptions G
  have ⟨hn, hm, hS⟩ := And.intro sizes.ptime.fst (And.intro sizes.ptime.snd.fst sizes.ptime.snd.snd)
  have lengths : PolyBounded fun κ => n κ + m κ + S κ := Cryptography.polyBounded_of_pbound (PTime.pbound (by ptime))
  let t (κ : ℕ) := (A κ).size + L κ + (n κ + m κ + S κ)
  have ht : PolyBounded t := (small.add short).add lengths
  refine ⟨fun κ => poly c (t κ) + L κ * 4 + 1, by unfold poly; fun_prop, fun κ z => ?_⟩
  have circuit := described _ _ _ _ (t κ) (A κ) (fun _ => false) (by simp only [t]; omega) (by simp only [t]; omega)
  have advice := size_enc_list_le (l := List.ofFn z) (k := 3) fun b _ => by cases b <;> decide
  simp only [codeLength_eq, size_enc_pair, List.length_ofFn] at circuit advice ⊢
  omega

/-- Eve's advice consists of the eavesdropper's circuit and the eavesdropper's advice. Theorem 1.1 applies to the game in which
that advice is part of the input. -/
theorem security_with_advice : SecurityWithAdvice := by
  intro Γ sizes secure G L A advice small short
  obtain ⟨B, efficient, close⟩ := exists_matching_algorithm G
  obtain ⟨bound, polynomial, fits⟩ := exists_advice_bound A sizes small short
  refine Γ.resists_of_matched fun c => ?_
  -- Whatever her advice says, Eve's queries must have the lengths of the game.
  let prepare (κ : ℕ) (x : Description × List Bool) (a : Γ.Input κ) :=
    ({ x.1 with n := Γ.n κ, m := Γ.m κ }, x.2 ++ List.ofFn a, 2 * κ ^ c + 2)
  have hn : PolyTime Γ.n := sizes.ptime.fst.polyTime
  have hm : PolyTime Γ.m := sizes.ptime.snd.fst.polyTime
  have hS : PolyTime Γ.S := sizes.ptime.snd.snd.polyTime
  have eve := efficient.comp (fun p : Σ κ, List Bool × Γ.Input κ => prepare p.1 (readAdvice p.2.1) p.2.2)
    (by unfold prepare; polytime [polyTime_readAdvice])
  refine ⟨_, secure _ bound (fun κ H => encode ((A κ).describe, List.ofFn (advice κ H))) eve polynomial fun κ _ => fits κ _,
    fun κ => ?_⟩
  have simulates (a : Γ.Input κ) (H : Oracle (Γ.n κ) (Γ.m κ)) :
      (B (prepare κ (readAdvice (encode ((A κ).describe, List.ofFn (advice κ H)))) a)).run H =
        (B.given (A κ) (2 * κ ^ c + 2) (Fin.append (advice κ H) a)).run H :=
    (congrArg (fun x => (B (prepare κ x a)).run H) (readAdvice_encode _)).trans
      (congrArg (fun input => (B ((A κ).describe, input, 2 * κ ^ c + 2)).run H) (List.ofFn_fin_append _ a).symm)
  simp only [simulates]
  exact close (A κ) (fun H => (Γ.game κ H).map fun (a, secret) => (Fin.append (advice κ H) a, secret)) (2 * κ ^ c)

/-! ## Unlimited time -/

/-- Eavesdroppers that are limited only in their queries fall under Theorem 6.1(a). -/
theorem security_in_unlimited_time : SecurityInUnlimitedTime := by
  rintro Γ short secure A ⟨t, few⟩
  refine Γ.resists_of_matched fun c => ?_
  let E (κ : ℕ) := 2 * (2 * κ ^ c + 2)
  have hE (κ : ℕ) : (1 : ℝ) ≤ E κ := Nat.one_le_cast.2 (by simp only [E]; omega)
  have positive (κ : ℕ) : (0 : ℝ) < 1 / E κ := one_div_pos.2 (one_pos.trans_le (hE κ))
  have le_one (κ : ℕ) : (1 / E κ : ℝ) ≤ 1 := (div_le_one (one_pos.trans_le (hE κ))).2 (hE κ)
  choose B queries simulates using fun κ => simulation_in_unlimited_time _ _ _ (poly t κ + 1) (A κ) (1 / E κ) (1 / E κ)
    (Nat.le_add_left ..) (fun a => (few κ a).trans (Nat.le_succ _)) (positive κ) (le_one κ) (positive κ) (le_one κ)
  obtain ⟨d, hd⟩ : PolyBounded fun κ => 2 ^ 26 * (poly t κ + 1) ^ 5 * (Γ.S κ + Nat.clog 2 (3 * E κ)) ^ 3 * E κ ^ 3 := by
    unfold E poly; fun_prop
  refine ⟨_, secure B ⟨d, fun κ a => (hd κ).trans' ((Nat.cast_le (α := ℝ)).1 ((queries κ a).trans ?_))⟩, fun κ =>
    (simulation_matches_success _ _ _ _ _ _ _ _ (positive κ).le (simulates κ)).trans_eq (by simp only [E, Nat.cast_mul]; ring)⟩
  rw [div_pow, one_pow, div_div_eq_mul_div, div_one, div_div_eq_mul_div, div_one]
  simp only [← Real.natCeil_logb_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, le_rfl]

end QuantumOracleQueries
