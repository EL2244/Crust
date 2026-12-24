import RandomWiring.Algorithms.Solver
import Shared.Cryptography.Indist
import Shared.Probability.Triangular

/-!
# One list of short hints suffices

The solver wants many lists of long hints, and the cipher with a random matrix gives one list of short ones. So draw a
key of a pseudorandom formula for each guess, encrypt it under the short hint, and cut the long hints from its truth
table. The key for the right guess can be decrypted, and the other keys stay hidden. This is Proposition 17.7 at one
length, for hidden words in place of bits, and with the success probability 7/8 in place of 0.99.
-/

-- The inputs of the circuits are deeply nested tables.
set_option synthInstance.maxSize 2048

noncomputable section
namespace RandomWiring.RandomMatrix
open Complexity Cryptography

/-- A `2 ^ μ ^ 2`-pseudorandom function on `μ` bits, with size `T` and keys of at most `T` bits. -/
structure KeyedFormula (μ T : ℕ) where
  ι : Type
  [fintype : Fintype ι]
  short : Fintype.card ι ≤ T
  eval : (ι → F2) → Str μ → F2
  small : HasCirc (fun z : (ι → F2) × Str μ => eval z.1 z.2) T
  keys : Law (ι → F2)
  pseudorandom : keys.map eval ≈[2 ^ μ ^ 2, 1 / (2 ^ μ ^ 2 : ℕ)] unif _

attribute [instance] KeyedFormula.fintype

variable {F Q R : Type} [Words F] [Fintype Q] [Bits R] {μ T n l Z : ℕ}

/-- A probabilistic circuit of size `Z` finds the hidden words from one list of hints with the labels `φ`, except with
probability 1/8. Compare Definition 17.5. -/
def HasSearchSolver {ι : Type} [Finite ι] (φ : R × (Q → F) → Q → ι → F2) (Z : ℕ) : Prop :=
  ∃ solver : Law (R × (Q → F → ι → F2) → Q → F), IsRandomCircuit solver Z ∧
    ∀ ρ V, ((unif _).ex fun noise => solver.pr fun A => A (ρ, wordHints V (φ (ρ, V)) noise) ≠ V) ≤ 1 / 8

variable (Φ : KeyedFormula μ T) (φ : R × (Q → F) → Q → Φ.ι → F2)

/-- The parameter of a list of long hints: the old parameter, the encrypted keys, and the points at which this list
reads the truth tables. -/
abbrev LongParameter (F Q R : Type) [Words F] (ι : Type) (μ l : ℕ) : Type :=
  (R × (Q → F → ι → F2)) × (Fin (width F) → Fin l → Str μ)

/-- The long labels: decrypt the key for the right guess, and evaluate its formula at the given points. -/
def longLabels (z : LongParameter F Q R Φ.ι μ l × (Q → F)) (q : Q) : Pad F l :=
  fun i k => Φ.eval (z.1.1.2 q (z.2 q) + φ (z.1.1.1, z.2) q) (z.1.2 i k)

/-- List number `j` of long hints, with its parameter. The hints for each guess are cut from one truth table. -/
def longHints {ι J : Type} (point : J × Fin (width F) × Fin l → Str μ) (ρ : R) (sealed : Q → F → ι → F2)
    (tables : Q × F → Str μ → F2) (j : J) : LongParameter F Q R ι μ l × (Q → F → Pad F l) :=
  (((ρ, sealed), fun i k => point (j, i, k)), fun q b i k => tables (q, b) (point (j, i, k)))

/-- The encrypted keys depend only on the keys for the right guesses. So the other keys may be drawn afresh. -/
theorem ex_fresh_keys (V : Q → F) (labels : Q → Φ.ι → F2) (f : (Q → F → Φ.ι → F2) → (Q × F → Φ.ι → F2) → ℝ) :
    ((unif _).ex fun noise => (Φ.keys.iid (Q × F)).ex fun key =>
        f (Function.curry key + wordHints V labels noise) key) =
      (Φ.keys.iid (Q × F)).ex fun key => (unif _).ex fun noise => (Φ.keys.iid (Q × F)).ex fun fresh =>
        f (wordHints V (fun q => key (q, V q) + labels q) noise) fun x => if x.2 = V x.1 then key x else fresh x := by
  have pad (key : Q × F → Φ.ι → F2) : ((unif _).ex fun noise => f (Function.curry key + wordHints V labels noise) key) =
      (unif _).ex fun noise => f (wordHints V (fun q => key (q, V q) + labels q) noise) key := by
    refine Eq.trans (Law.ex_congr _ fun noise => ?_) (ex_unif_comp (law_add_left (Function.curry key)) _)
    refine congrArg (f · key) (funext fun q => funext fun b => ?_)
    by_cases right : b = V q <;> simp [wordHints, right]
  rw [Law.ex_comm, Law.ex_congr _ pad]
  conv => lhs; rw [Law.iid, ← Law.pi_resample _ fun x : Q × F => x.2 ≠ V x.1]
  rw [Law.ex_bind]
  refine Law.ex_congr _ fun key => ?_
  rw [Law.ex_map, Law.ex_comm]
  simp

section
variable {J : Type} [Fintype J] {point : J × Fin (width F) × Fin l → Str μ} (distinct : Function.Injective point)
include distinct

omit [Bits R] in
/-- With uniform tables for the wrong guesses, the long hints are what the solver expects. -/
theorem law_longHints (ρ : R) (V : Q → F) (key : Q × F → Φ.ι → F2) (noise : Q → F → Φ.ι → F2) :
    ∃ parameter : J → LongParameter F Q R Φ.ι μ l,
      (law fun tables : Q × F → Str μ → F2 => longHints point ρ (wordHints V (fun q => key (q, V q) + φ (ρ, V) q) noise)
        fun x => if x.2 = V x.1 then Φ.eval (key x) else tables x) =
      law fun (pads : J → Q → F → Pad F l) j =>
        (parameter j, wordHints V (longLabels Φ φ (parameter j, V)) (pads j)) := by
  let arrange : (Q × F → J × Fin (width F) × Fin l → F2) ≃ (J → Q → F → Pad F l) :=
    ⟨fun c j q b i k => c (q, b) (j, i, k), fun c x s => c s.1 x.1 x.2 s.2.1 s.2.2, fun _ => rfl, fun _ => rfl⟩
  have uniform := (law_comp (law_restrict₂ (Ω := F2) Function.injective_id distinct) arrange).trans
    (law_bijective arrange.bijective)
  refine ⟨fun j => ((ρ, wordHints V (fun q => key (q, V q) + φ (ρ, V) q) noise), fun i k => point (j, i, k)),
    (law_congr fun tables => ?_).trans (law_comp uniform _)⟩
  refine funext fun j => Prod.ext rfl (funext fun q => funext fun b => funext fun i => funext fun k => ?_)
  by_cases right : b = V q <;> simp [longHints, wordHints, longLabels, arrange, right, LinearBits.add_add_cancel_right]

/-- Let a random circuit find the words from lists of long hints except with probability `δ`, and let the tables of
random keys look uniform to it up to `ε`. Then it finds the words from the lists that are made of one list of short
hints, except with probability `δ + ε`. -/
theorem pr_fails_le {finder : Law ((J → LongParameter F Q R Φ.ι μ l × (Q → F → Pad F l)) → Q → F)} {δ ε : ℝ}
    (size : IsRandomCircuit finder Z)
    (finds : ∀ (parameter : J → LongParameter F Q R Φ.ι μ l) V,
      ((finder.prod (unif (J → Q → F → Pad F l))).pr fun c =>
        c.1 (fun j => (parameter j, wordHints V (longLabels Φ φ (parameter j, V)) (c.2 j))) ≠ V) ≤ δ)
    (pseudorandom : (Φ.keys.map Φ.eval).iid (Q × F) ≈[len (Q → F) + Z, ε] (unif _).iid (Q × F)) (ρ : R) (V : Q → F) :
    ((unif _).ex fun noise => (Φ.keys.iid (Q × F)).ex fun key => finder.pr fun A =>
      A (longHints point ρ (Function.curry key + wordHints V (φ (ρ, V)) noise) fun x => Φ.eval (key x)) ≠ V) ≤
      δ + ε := by
  classical
  refine (ex_fresh_keys Φ V (φ (ρ, V)) fun sealed key =>
    finder.pr fun A => A (longHints point ρ sealed fun x => Φ.eval (key x)) ≠ V).trans_le ?_
  refine Law.ex_le_const _ fun key => Law.ex_le_const _ fun noise => ?_
  -- The input of the circuit, as a function of the tables for the wrong guesses.
  let input (tables : Q × F → Str μ → F2) :=
    longHints point ρ (wordHints V (fun q => key (q, V q) + φ (ρ, V) q) noise)
      fun x => if x.2 = V x.1 then Φ.eval (key x) else tables x
  have ideal : (finder.ex fun A => (unif _).pr fun tables => A (input tables) ≠ V) ≤ δ := by
    obtain ⟨parameter, expected⟩ := law_longHints Φ φ distinct ρ V key noise
    exact (finder.ex_congr fun A => congrArg (·.pr (A · ≠ V)) expected).trans_le (finds parameter V)
  rw [← unif_fun, Law.iid, Law.pi_map] at pseudorandom
  have real (A) (mem : A ∈ finder.support) :
      ((Φ.keys.iid (Q × F)).pr fun fresh => A (input fun x => Φ.eval (fresh x)) ≠ V) ≤
        ((unif _).pr fun tables => A (input tables) ≠ V) + ε := by
    have wires : IsProj input := by unfold input longHints; fun_prop
    exact (pr_not_le_of_indist pseudorandom ((hasCirc_eq_const V).comp ((size A mem).comp_proj wires)) :)
  calc _ = finder.ex fun A => (Φ.keys.iid (Q × F)).pr fun fresh => A (input fun x => Φ.eval (fresh x)) ≠ V := by
        simp only [apply_ite Φ.eval]
        exact Law.ex_comm _ finder _
    _ ≤ _ := finder.ex_mono_support real
    _ ≤ δ + ε := by rw [Law.ex_add, Law.ex_const]; linarith

end

/-- The tables of random keys for all guesses together look uniform to a circuit that runs the solver. -/
theorem KeyedFormula.pseudorandom_tables (large : 32 ≤ Z) (words : Fintype.card Q ≤ Z) (guesses : Fintype.card F ≤ Z)
    (narrow : width F ≤ Z) (points : Z ^ 5 ≤ 2 ^ μ) (four_le : 4 ≤ μ) :
    (Φ.keys.map Φ.eval).iid (Q × F) ≈[len (Q → F) + Z ^ 15, 1 / 16] (unif _).iid (Q × F) := by
  have secure : Z ^ 20 ≤ 2 ^ μ ^ 2 := by
    rw [sq, pow_mul 2, show Z ^ 20 = (Z ^ 5) ^ 4 by ring]
    exact (Nat.pow_le_pow_left points 4).trans (Nat.pow_le_pow_right (by positivity) four_le)
  have pairs : Fintype.card Q * Fintype.card F * 16 ≤ Z ^ 20 := by monomial_bound large
  refine (Φ.pseudorandom.iid (Q × F)).mono (le_trans (by rw [len_fun, len_word]; monomial_bound large) secure) ?_
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, Fintype.card_prod]
  exact_mod_cast pairs.trans secure

/-- The number `n` bounds the formula and its input, the parameter, the number of hidden words, and the words. -/
structure SizesAtMost (F Q R : Type) [Words F] [Fintype Q] [Bits R] (μ T n : ℕ) : Prop where
  large : 32 ≤ n
  formula : T ≤ n
  input : μ ≤ n
  parameter : len R ≤ n
  words : Fintype.card Q ≤ n
  guesses : Fintype.card F ≤ n
  narrow : width F ≤ n

/-- **Proposition 17.7.** Pseudorandom formulas and a solver give a search solver for all labels of size `n`, if the
hint problem has length `n ^ 5`. -/
theorem hasSearchSolver (solved : HintSolved l Z) (small : HasCirc φ n) (bounds : SizesAtMost F Q R μ T n)
    (long : n ^ 5 ≤ l) (l_le : l ≤ Z) (points : Z ^ 5 ≤ 2 ^ μ) (four_le : 4 ≤ μ) : HasSearchSolver φ (Z ^ 16) := by
  classical
  obtain ⟨large, T_le, _, _, words, guesses, narrow⟩ := bounds
  have short := Φ.short.trans T_le
  have n_le : n ≤ l := (Nat.le_self_pow (by omega) n).trans long
  have Z_large : 32 ≤ Z := by omega
  have l_pos : 0 < l := by omega
  -- The long labels are small enough for the solver, which then finds the words from `Z ^ 3` lists.
  have size : HasCirc (longLabels (l := l) Φ φ) _ :=
    HasCirc.pi_const fun q => HasCirc.pi_const fun i => HasCirc.pi_const fun k => Φ.small.comp₂ (t := 0)
      ((HasCirc.lookup (s := 0) (t := 0) ((IsProj.apply q).comp IsProj.id.fst.fst.snd).hasCirc
        ((IsProj.apply q).comp IsProj.id.snd).hasCirc).add
        ((IsProj.apply q).comp_circ (small.comp_proj (IsProj.id.fst.fst.fst.prodMk IsProj.id.snd))))
      (IsProj.hasCirc (by fun_prop))
  obtain ⟨finder, finder_size, finds⟩ := solved.find_words size (le_trans (by monomial_bound large) long)
    (calc _ ≤ n ^ 5 * l := by simp only [len_prod, len_fun, len_F2, len_word, Fintype.card_fin]; monomial_bound large
      _ ≤ l ^ 2 * l := Nat.mul_le_mul_right _ (long.trans (Nat.le_self_pow (by omega) l))) l_le (by omega)
  -- A truth table has room for all these lists.
  obtain ⟨point⟩ : Nonempty (Fin (Z ^ 3) × Fin (width F) × Fin l ↪ Str μ) := Function.Embedding.nonempty_of_card_le <|
    calc _ ≤ Z ^ 3 * (Z * Z) := by simp only [Fintype.card_prod, Fintype.card_fin]; gcongr; omega
      _ = Z ^ 5 := by ring
      _ ≤ _ := by simpa using points
  refine ⟨(Φ.keys.iid (Q × F)).bind fun key => finder.map fun A z =>
    A (longHints point z.1 (Function.curry key + z.2) fun x => Φ.eval (key x)), ?_, fun ρ V => ?_⟩
  · simp only [IsRandomCircuit, Law.mem_support_bind, Law.mem_support_map]
    rintro _ ⟨key, -, A, mem, rfl⟩
    have wires : IsProj fun z : R × (Q → F → Φ.ι → F2) => longHints point z.1 z.2 fun x => Φ.eval (key x) := by
      unfold longHints
      fun_prop
    have few : len (Q → F → Φ.ι → F2) ≤ Z :=
      le_trans (by simp only [len_fun, len_F2]; monomial_bound large) (long.trans l_le)
    exact (((finder_size A mem).comp_proj wires).comp ((IsProj.id.fst.hasCirc (s := 0)).prodMk
      (HasCirc.add (s := 0) (t := 0) (IsProj.const _).hasCirc IsProj.id.snd.hasCirc))).mono (by monomial_bound Z_large)
  · have rare : 1 / (Z : ℝ) ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast Z_large)
    exact (pr_fails_le Φ φ point.injective finder_size finds
      (Φ.pseudorandom_tables Z_large (by omega) (by omega) (by omega) points four_le) ρ V).trans (by linarith)

end RandomWiring.RandomMatrix
