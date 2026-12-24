import SearchToDecision.Solvers.Distinguisher
import SearchToDecision.Sanity.BlindSolver
import SearchToDecision.Sanity.AnyOutput
import Shared.Cryptography.Definitions.Pseudorandomness

/-!
# The definitions mean what they should

The reductions do not use this file. It checks that codes are presented as the paper says, that the assumptions are the usual
ones and are not refuted by attackers that do no work, and that the hypotheses of the reductions can be met. Three more checks
are imported: a random code is uniform (`mass_randomCode`), a solver has to read the second code (`success_of_first_code_le`),
and it gains nothing from malformed outputs (`solvable_of_any_output`).
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter Matrix LinearCode
open Fintype (card)

variable {F : Type} [Field F] {n k : ℕ} {R : ℝ}

/-! ## Codes and equivalence -/

/-- A code of dimension `k` has exactly one generator matrix in reduced row echelon form, and `echelon` is that matrix. -/
theorem eq_echelon_iff {C : LinearCode F (Fin n)} (dimension : dim C = k) (G : Matrix (Fin k) (Fin n) F) :
    G = echelon k C ↔ G.IsReducedRowEchelon ∧ ofGenerator G = C := by
  refine ⟨fun same => same ▸ echelon_spec dimension, ?_⟩
  rintro ⟨reduced, rfl⟩
  rw [dim_ofGenerator_eq_rank] at dimension
  rw [echelon_ofGenerator dimension, echelonForm_eq reduced dimension rfl]

/-- Equivalence under our monomial maps is the library's notion of monomial equivalence. -/
theorem monomialEquivalent_iff (C C' : LinearCode F (Fin n)) :
    MonomialEquivalent C C' ↔ ∃ g : MonomialMap F (Fin n), g.image C = C' := by
  have word (g : MonomialMap F (Fin n)) (v : Fin n → F) : (fun j => g.scalar j * v (g.perm j)) = v ᵥ* g.matrix := by
    ext j
    rw [g.vecMul_matrix_apply, mul_comm]
  have mem (g : MonomialMap F (Fin n)) (v : Fin n → F) : v ᵥ* g.matrix ∈ g.image C ↔ v ∈ C :=
    ⟨fun h => by simpa [MonomialMap.image_image] using (MonomialMap.mem_image (g := g⁻¹)).2 ⟨_, h, rfl⟩,
      fun h => MonomialMap.mem_image.2 ⟨v, h, rfl⟩⟩
  constructor
  · rintro ⟨π, γ, nonzero, same⟩
    let g : MonomialMap F (Fin n) := ⟨π, fun j => .mk0 _ (nonzero j)⟩
    refine ⟨g, Submodule.ext fun w => ?_⟩
    obtain ⟨v, rfl⟩ : ∃ v, v ᵥ* g.matrix = w := ⟨w ᵥ* g⁻¹.matrix, by simp⟩
    rw [mem, ← word]
    exact same v
  · rintro ⟨g, rfl⟩
    exact ⟨g.perm, fun j => g.scalar j, fun j => (g.scalar j).ne_zero, fun v => by rw [word, mem]⟩

/-- The string that a solver writes determines the monomial map, and has one field element for each entry of its matrix. -/
theorem monomialMap_bits [Bits F] [Faithful F] :
    Faithful (MonomialMap F (Fin n)) ∧ len (MonomialMap F (Fin n)) = n ^ 2 * len F := by
  refine ⟨⟨fun g h same => ?_⟩, (len_comap MonomialMap.matrix).trans (by simp [sq, mul_assoc])⟩
  have entries : g.matrix = h.matrix := Faithful.inj same
  have column (j : Fin n) : g.perm j = h.perm j ∧ (g.scalar j : F) = h.scalar j := by
    have entry : (g.scalar j : F) = if g.perm j = h.perm j then (h.scalar j : F) else 0 :=
      (ite_eq_left rfl).symm.trans (congrFun₂ entries (g.perm j) j)
    split_ifs at entry with hit
    exacts [⟨hit, entry⟩, absurd entry (g.scalar j).ne_zero]
  exact MonomialMap.ext (Equiv.ext fun j => (column j).1) (funext fun j => Units.ext (column j).2)

variable [Fintype F]

variable (F) in
omit [Field F] in
/-- The elements of every finite field can be written faithfully with `⌈log₂ q⌉` bits. -/
theorem exists_faithful_bits : ∃ _ : Bits F, Faithful F ∧ len F = Nat.clog 2 (card F) := by
  obtain ⟨e, injective⟩ := exists_code F (Nat.card_eq_fintype_card.trans_le (Nat.le_pow_clog one_lt_two (card F)))
  let _ := Bits.comap e
  exact ⟨Bits.comap e, ⟨fun a b same => injective (Faithful.inj same)⟩, (len_comap e).trans (by simp [len_fun])⟩

/-! ## Attackers that do no work fail -/

/-- The first code alone gives no advantage. -/
theorem advantage_of_first_code (D : Matrix (Fin k) (Fin n) F → Bool) : advantage (fun x : Input F n k => D x.1) = 0 := by
  have same : (equivalentCodes F n k).map Prod.fst = (independentCodes F n k).map Prod.fst :=
    Law.ext' fun φ => by simp only [Law.ex_map, ex_equivalentCodes, independentCodes, Law.ex_prod, Law.ex_const]
  exact abs_eq_zero.2 (sub_eq_zero.2 (congrArg (Law.pr · fun C => D (echelon k C)) same))

/-- Nor does the second, because `C g` is itself a uniform code. -/
theorem advantage_of_second_code (D : Matrix (Fin k) (Fin n) F → Bool) : advantage (fun x : Input F n k => D x.2) = 0 := by
  have same : (equivalentCodes F n k).map Prod.snd = (independentCodes F n k).map Prod.snd := Law.ext' fun φ => by
    rw [Law.ex_map, ex_equivalentCodes, Law.ex_comm, independentCodes, Law.prod_map_snd]
    simp only [ex_randomCode_image _ φ, Law.ex_const]
  exact abs_eq_zero.2 (sub_eq_zero.2 (congrArg (Law.pr · fun C => D (echelon k C)) same))

/-- A circuit without gates reads one bit of one code, and so has no advantage. -/
theorem Distinguishable.of_no_gates [Bits F] {ε : ℝ} (test : Distinguishable F n k 0 ε) : ε ≤ 0 := by
  obtain ⟨D, ⟨gates, none, W, wires, output⟩, gap⟩ := test
  obtain rfl : gates = 0 := by simpa using none
  cases wires
  have value (x : Input F n k) : D x = decide (bit () (D x) = 1) := by cases D x <;> simp
  refine gap.trans (le_of_eq ?_)
  rcases output () with ⟨i | i, wire⟩ | ⟨c, wire⟩
  · exact (congrArg advantage (funext fun x => (value x).trans (by rw [← congrFun wire x]; rfl))).trans
      (advantage_of_first_code fun G => decide (bit i G = 1))
  · exact (congrArg advantage (funext fun x => (value x).trans (by rw [← congrFun wire x]; rfl))).trans
      (advantage_of_second_code fun G => decide (bit i G = 1))
  · exact (congrArg advantage (funext fun x => (value x).trans (by rw [← congrFun wire x]))).trans
      (advantage_of_first_code fun _ => decide (c = 1))

/-! ## Coins do not help -/

/-- A random choice among distinguishers of size `S` is no better than the best of them. -/
theorem Distinguishable.of_randomized [Bits F] {S : ℕ} {ε : ℝ} (coins : Law (Input F n k → Bool))
    (size : ∀ D ∈ coins.support, HasCirc D S)
    (gap : ε ≤ |(coins.ex fun D => (equivalentCodes F n k).pr fun pair => D (present k pair)) -
      coins.ex fun D => (independentCodes F n k).pr fun pair => D (present k pair)|) : Distinguishable F n k S ε := by
  obtain ⟨D, mem, best⟩ := coins.exists_mem_ex_le advantage
  refine ⟨D, by simpa using size D mem, gap.trans (le_trans ?_ best)⟩
  rw [← Law.ex_sub]
  exact Law.abs_ex_le _ _

/-- The same holds for solvers. -/
theorem Solvable.of_randomized [Bits F] {S : ℕ} {p : ℝ} (coins : Law (Input F n k → MonomialMap F (Fin n)))
    (size : ∀ A ∈ coins.support, HasCirc A S) (chance : p ≤ coins.ex success) : Solvable F n k S p := by
  obtain ⟨A, mem, best⟩ := coins.exists_mem_ex_le success
  exact ⟨A, by simpa using size A mem, chance.trans best⟩

/-! ## The assumptions are one-wayness and computational indistinguishability -/

variable (F) [Bits F]

/-- To solve the search problem is to invert the function `g ↦ C g`, for a public random code `C`. -/
theorem oneWay_iff_success_le (le : k ≤ n) (S : ℕ) (ε : ℝ) :
    Cryptography.OneWayFamily ((randomCode F n k).map (echelon k))
        (fun G (g : MonomialMap F (Fin n)) => echelon k (g.image (ofGenerator G))) S ε ↔
      ∀ A : Input F n k → MonomialMap F (Fin n), HasCirc A S → success A ≤ ε := by
  refine forall₂_congr fun A _ => iff_of_eq (congrArg (· ≤ ε) ((randomCode F n k).ex_congr_support fun C mem => ?_))
  have dimension := dim_of_mem_randomCode le mem
  have spans (g : MonomialMap F (Fin n)) := (echelon_spec ((g.dim_image C).trans dimension)).2
  refine Law.pr_congr (unif (MonomialMap F (Fin n))) fun g => ?_
  simp only [(echelon_spec dimension).2, present]
  exact ⟨fun same => by rw [← spans, same, spans], congrArg _⟩

/-- Hardness of search, in its strong form, is one-wayness against circuits of polynomial size. -/
theorem searchIsStronglyHard_iff_oneWay (hR : R < 1) : SearchIsStronglyHard F R ↔
    Cryptography.Polynomially fun n : ℕ =>
      Cryptography.OneWayFamily ((randomCode F n ⌊R * n⌋₊).map (echelon ⌊R * n⌋₊))
        fun G (g : MonomialMap F (Fin n)) => echelon ⌊R * n⌋₊ (g.image (ofGenerator G)) := by
  have size (n d : ℕ) : ⌊(n : ℝ) ^ d⌋₊ = n ^ d := by rw [← Nat.cast_pow, Nat.floor_natCast]
  refine ⟨fun hard d => (hard d).mono fun n none => ?_, fun oneWay d => ?_⟩
  · refine (oneWay_iff_success_le F (floor_rate_le hR n) _ _).2 fun A small =>
      le_of_not_ge fun often => none ⟨A, ?_, by simpa using often⟩
    rwa [size]
  · refine (Eventually.and (oneWay (d + 1)) (eventually_ge_atTop 2)).mono ?_
    rintro n ⟨oneWay, two⟩ ⟨A, small, often⟩
    rw [size] at small
    have negligible := (oneWay_iff_success_le F (floor_rate_le hR n) _ _).1 oneWay A
      (small.mono (Nat.pow_le_pow_right (by omega) d.le_succ))
    have length : (1 : ℝ) < n := Nat.one_lt_cast.2 two
    simp only [Nat.cast_pow] at negligible
    exact (often.trans negligible).not_gt (one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ length d.lt_succ_self))

theorem indist_iff_advantage_le (S : ℕ) (ε : ℝ) :
    Cryptography.Indist S ε ((equivalentCodes F n k).map (present k)) ((independentCodes F n k).map (present k)) ↔
      ∀ D : Input F n k → Bool, HasCirc D S → advantage D ≤ ε := by
  have written : ∀ b : F2, (if decide (b = 1) then 1 else 0) = b := by decide
  have circuit (D : Input F n k → Bool) : HasCirc (fun x => if D x then (1 : F2) else 0) S ↔ HasCirc D S := Iff.rfl
  refine ⟨fun indist D size => ?_, fun small D size => ?_⟩
  · simpa [advantage] using indist _ ((circuit D).2 size)
  · simpa [advantage] using small (fun x => decide (D x = 1)) ((circuit _).1 (size.congr fun x => written (D x)))

theorem decisionIsHard_iff_indistinguishable : DecisionIsHard F R ↔
    Cryptography.Indistinguishable (fun n : ℕ => (equivalentCodes F n ⌊R * n⌋₊).map (present ⌊R * n⌋₊))
      fun n : ℕ => (independentCodes F n ⌊R * n⌋₊).map (present ⌊R * n⌋₊) := by
  have size (n d : ℕ) : ⌊(n : ℝ) ^ d⌋₊ = n ^ d := by rw [← Nat.cast_pow, Nat.floor_natCast]
  refine ⟨fun hard d => (hard d).mono fun n none => ?_, fun indist d => ?_⟩
  · refine (indist_iff_advantage_le F _ _).2 fun D small => le_of_not_ge fun gap => none ⟨D, ?_, by simpa using gap⟩
    rwa [size]
  · refine (Eventually.and (indist (d + 1)) (eventually_ge_atTop 2)).mono ?_
    rintro n ⟨indist, two⟩ ⟨D, small, gap⟩
    rw [size] at small
    have negligible := (indist_iff_advantage_le F _ _).1 indist D (small.mono (Nat.pow_le_pow_right (by omega) d.le_succ))
    have length : (1 : ℝ) < n := Nat.one_lt_cast.2 two
    simp only [Nat.cast_pow] at negligible
    exact (gap.trans negligible).not_gt (one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ length d.lt_succ_self))

/-! ## A subroutine has to be useful -/

variable {F} in
/-- A subroutine without advantage is no help: a reduction from it is a solver of the same size. -/
theorem BlackBoxReduction.solvable_of_no_advantage {n' k' : ℕ} {T p : ℝ} (reduction : BlackBoxReduction F n k 0 n' k' T p)
    (hT : 0 ≤ T) : Solvable F n' k' T p := by
  simpa using reduction.solvable (S := 0) ⟨fun _ => false, by simpa using (IsProj.const false).hasCirc, abs_nonneg _⟩ hT le_rfl

/-! ## Large circuits succeed, so the assumptions are about size -/

variable [Faithful F]

/-- A table of all inputs always finds the equivalence. -/
theorem exists_solvable (le : k ≤ n) : ∃ S : ℕ, Solvable F n k S 1 := by
  let Solves (x : Input F n k) (g : MonomialMap F (Fin n)) : Prop := g.image (ofGenerator x.1) = ofGenerator x.2
  refine ⟨_, fun x => Classical.epsilon (Solves x), (HasCirc.table _).mono (Nat.floor_natCast _).ge, ?_⟩
  refine (randomCode F n k).const_le_ex_support fun C mem => ((unif (MonomialMap F (Fin n))).pr_eq_one fun g => ?_).ge
  have dimension := dim_of_mem_randomCode le mem
  have solves (g' : MonomialMap F (Fin n)) : Solves (present k (C, g.image C)) g' ↔ g'.image C = g.image C := by
    simp only [Solves, present, (echelon_spec dimension).2, (echelon_spec ((g.dim_image C).trans dimension)).2]
  exact (solves _).1 (Classical.epsilon_spec ⟨g, (solves g).2 rfl⟩)

/-- So the hypothesis of the reductions can be met, with an advantage close to 1. -/
theorem exists_distinguishable (pos : 0 < R) (hR : R < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ S, Distinguishable F n ⌊R * n⌋₊ S (1 - 1 / n) := by
  filter_upwards [coincidence_negligible F pos hR 1] with n rare
  obtain ⟨S, solvable⟩ := exists_solvable F (floor_rate_le hR n)
  exact ⟨_, (solvable.distinguishable (floor_rate_le hR n) S.cast_nonneg).mono le_rfl (by rw [pow_one] at rare; linarith)⟩

end SearchToDecision
