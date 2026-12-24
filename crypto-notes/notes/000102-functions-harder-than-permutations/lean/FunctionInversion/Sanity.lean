import FunctionInversion.Background.Inverters
import FunctionInversion.LowerBound
import Shared.Cryptography.Ideal.Basic
import Shared.Probability.PMF

/-!
# The model behaves as it should

A deterministic inverter is a rule that chooses each query from the advice, the challenge and the earlier answers. A
randomized inverter may be any probability mass function in Mathlib's sense, and its success probability is the
expected fraction of the pairs `(f, x)` on which it finds a preimage.

Advice alone is enough to invert every function, and so are queries alone. In particular the lower bounds are not
vacuous: for every `T` there are inverters with success probability 1. With neither advice nor queries, an inverter can
only guess.

The lemmas of Section 6 speak of an admissible function, and there are such functions, though not for every family of
trees.
-/

noncomputable section
namespace FunctionInversion.Sanity
open Finset Cryptography

variable {M N S T : ℕ}

/-- There are finitely many deterministic inverters. -/
theorem finitely_many_inverters : Finite (Inverter M N S T) := by
  have trees : {A : QueryAlg (Fin M) (Fin N) (Fin M) | A.AtMost T}.Finite := by
    induction T with
    | zero => exact (Set.finite_range QueryAlg.ret).subset fun | .ret x, _ => ⟨x, rfl⟩
    | succ T ih =>
      have := ih.to_subtype
      let branch (w : Fin M × (Fin N → {A : QueryAlg (Fin M) (Fin N) (Fin M) | A.AtMost T})) :=
        QueryAlg.ask w.1 fun value => (w.2 value).1
      exact ((Set.finite_range QueryAlg.ret).union (Set.finite_range branch)).subset fun
        | .ret x, _ => .inl ⟨x, rfl⟩
        | .ask x next, h => .inr ⟨(x, fun value => ⟨next value, h value⟩), rfl⟩
  have := trees.to_subtype
  exact Finite.of_surjective
    (fun w : _ × ((Fin S → Bool) → Fin N → {A : QueryAlg (Fin M) (Fin N) (Fin M) | A.AtMost T}) =>
      Inverter.mk w.1 (fun a y => (w.2 a y).1) fun a y => (w.2 a y).2)
    fun A => ⟨(A.advice, fun a y => ⟨A.search a y, A.queries a y⟩), rfl⟩

/-- **Every distribution on the deterministic inverters is a randomized inverter.** -/
theorem every_distribution_allowed (p : PMF (Inverter M N S T)) : ∃ 𝒜 : Law (Inverter M N S T), 𝒜.toPMF = p :=
  have : Finite (Inverter M N S T) := finitely_many_inverters
  Law.exists_toPMF_eq p p.support.toFinite

/-! ## Inverters without decision trees -/

/-- The answers of `f` to `T` queries in a row, when `next` chooses each query from the answers so far. -/
def answers (next : List (Fin N) → Fin M) (f : Fin M → Fin N) (T : ℕ) : List (Fin N) :=
  (fun seen => seen ++ [f (next seen)])^[T] []

theorem answers_succ (next : List (Fin N) → Fin M) (f : Fin M → Fin N) (T : ℕ) :
    answers next f (T + 1) = f (next []) :: answers (fun seen => next (f (next []) :: seen)) f T :=
  (Function.Semiconj.iterate_right (f := (f (next []) :: ·)) (ga := fun seen => seen ++ [f (next (f (next []) :: seen))])
    (gb := fun seen => seen ++ [f (next seen)]) (fun _ => rfl) T []).symm

/-- A rule for the next query gives a tree. -/
theorem exists_tree (next : List (Fin N) → Fin M) :
    ∃ A : QueryAlg (Fin M) (Fin N) (Fin M), A.AtMost T ∧ ∀ f, A.run f = next (answers next f T) := by
  induction T generalizing next with
  | zero => exact ⟨.ret (next []), trivial, fun _ => rfl⟩
  | succ T ih =>
    choose A short same using fun value => ih fun seen => next (value :: seen)
    exact ⟨.ask (next []) A, short, fun f => by rw [QueryAlg.run_ask, same, answers_succ]⟩

/-- A tree gives a rule, which is right on every function on which the tree stops in time. -/
theorem exists_rule (A : QueryAlg (Fin M) (Fin N) (Fin M)) :
    ∃ next : List (Fin N) → Fin M, ∀ T f, (A.asked f).length ≤ T → A.run f = next (answers next f T) := by
  induction A with
  | ret x => exact ⟨fun _ => x, fun _ _ _ => rfl⟩
  | ask x A ih =>
    choose next same using ih
    refine ⟨fun | [] => x | value :: seen => next value seen, fun T f short => ?_⟩
    cases T with
    | zero => simp at short
    | succ T => rw [answers_succ]; exact same (f x) T f (by simpa using short)

/-- **An inverter is a rule that chooses each of `T` queries, and then the output, from the advice, the challenge and the
answers so far.** -/
theorem inverter_iff_rule (output : (Fin M → Fin N) → Fin N → Fin M) :
    (∃ A : Inverter M N S T, A.output = output) ↔
      ∃ (advice : (Fin M → Fin N) → Fin S → Bool) (next : (Fin S → Bool) → Fin N → List (Fin N) → Fin M),
        ∀ f y, output f y = next (advice f) y (answers (next (advice f) y) f T) := by
  constructor
  · rintro ⟨A, rfl⟩
    choose next same using fun a y => exists_rule (A.search a y)
    exact ⟨A.advice, next, fun f y => same _ y T f ((A.queries _ y).length_le f)⟩
  · rintro ⟨advice, next, h⟩
    choose A short same using fun a y => exists_tree (T := T) (next a y)
    exact ⟨⟨advice, A, short⟩, funext₂ fun f y => (same _ y f).trans (h f y).symm⟩

/-! ## The success probability -/

variable [NeZero M]

/-- **The success probability on a random function counts the pairs `(f, x)` that are inverted.** -/
theorem success_eq_count [NeZero N] (𝒜 : Law (Inverter M N S T)) :
    success 𝒜 (randomFunction M N) = ∑' A, (𝒜.toPMF A).toReal *
      ((∑ f : Fin M → Fin N, (#{x | f (A.output f (f x)) = f x} : ℝ)) / (M * N ^ M)) := by
  rw [success_eq_ex_pr, Law.ex_eq_sum_support, tsum_eq_sum (s := 𝒜.support) fun A h => by simp [Law.mass_eq_zero h]]
  simp [𝒜.mass_nonneg, randomFunction, ex_unif, pr_unif, ← sum_div, div_div]

/-- **Theorem 1.2 as a count,** for a deterministic inverter, with none of the definitions of the model. -/
theorem lower_bound_by_counting {ε : ℝ} (pos : 0 < ε) (le : ε ≤ 1) (few : M ≤ N) (many : (N : ℝ) ≤ M / ε)
    (long : 2 ^ (10 ^ 6 / √(ε ^ 3)) ≤ (T : ℝ)) (short : (T : ℝ) ≤ M / 2 ^ (10 ^ 6 / √(ε ^ 3)))
    (advice : (Fin M → Fin N) → Fin S → Bool) (next : (Fin S → Bool) → Fin N → List (Fin N) → Fin M)
    (inverts : ε * (M * N ^ M) ≤ ∑ f : Fin M → Fin N,
      (#{x | f (next (advice f) (f x) (answers (next (advice f) (f x)) f T)) = f x} : ℝ)) :
    ε ^ 3 / 10 ^ 11 * M * Real.logb 2 (min (T : ℝ) (M / T)) ^ 2 ≤ S * T := by
  have : NeZero N := .of_pos ((NeZero.pos M).trans_le few)
  obtain ⟨A, output⟩ := (inverter_iff_rule _).2 ⟨advice, next, fun _ _ => rfl⟩
  refine explicit_constants ε pos le M N S T few many long short (.pure A) ?_
  rw [success_eq_count, tsum_eq_single A fun B ne => by simp [ne]]
  simpa [output, le_div_iff₀ (mul_pos (Nat.cast_pos.2 (NeZero.pos M)) (pow_pos (Nat.cast_pos.2 (NeZero.pos N)) M) :
    (0 : ℝ) < M * N ^ M)] using inverts

/-- An inverter that always finds a preimage has success probability 1. -/
theorem success_eq_one {A : Inverter M N S T} {F : Law (Fin M → Fin N)}
    (h : ∀ f ∈ F.support, ∀ x, f (A.output f (f x)) = f x) : success (.pure A) F = 1 := by
  rw [success_eq_ex_pr, Law.ex_pure, F.ex_congr_support fun f hf => Law.pr_eq_one _ (h f hf), Law.ex_const]

/-- So the inverter of the upper bound for permutations meets the hypothesis of the lower bound. -/
theorem success_on_permutations {A : Inverter M M S T} (h : A.InvertsEveryPermutation) :
    success (.pure A) (randomPermutation M) = 1 :=
  success_eq_one fun _ hf x => by
    obtain ⟨π, -, rfl⟩ := Law.mem_support_map.1 hf
    rw [h]

/-- **The advice can hold a whole table of preimages,** in `N ⌈log M⌉` bits. -/
theorem table_inverts (T : ℕ) (F : Law (Fin M → Fin N)) :
    ∃ A : Inverter M N (Nat.clog 2 M * N) T, success (.pure A) F = 1 := by
  have few : Fintype.card (Fin N → Fin M) ≤ 2 ^ (Nat.clog 2 M * N) := by
    simpa [pow_mul] using Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two M) N
  obtain ⟨A, output⟩ := Inverter.exists_of_notes (T := T) few Function.invFun (fun table y => .ret (table y))
    fun _ _ => QueryAlg.atMost_ret _
  exact ⟨A, success_eq_one fun f _ x => by rw [output]; exact Function.invFun_eq ⟨x, rfl⟩⟩

/-- Query the points of a list until one is a preimage of `y`. -/
def tryEach (y : Fin N) : List (Fin M) → QueryAlg (Fin M) (Fin N) (Fin M)
  | [] => .ret 0
  | x :: rest => .ask x fun value => if value = y then .ret x else tryEach y rest

/-- **Exhaustive search needs no advice,** and makes `M` queries. -/
theorem search_inverts (F : Law (Fin M → Fin N)) : ∃ A : Inverter M N 0 M, success (.pure A) F = 1 := by
  have queries (y : Fin N) (l : List (Fin M)) : (tryEach y l).AtMost l.length := by
    induction l with
    | nil => trivial
    | cons z l ih => exact fun value => by by_cases h : value = y <;> simp [h, ih]
  have correct (f : Fin M → Fin N) (x : Fin M) (l : List (Fin M)) (mem : x ∈ l) :
      f ((tryEach (f x) l).run f) = f x := by
    induction l with
    | nil => simp at mem
    | cons z l ih =>
      rw [tryEach, QueryAlg.run_ask]
      split_ifs with found
      exacts [found, ih (List.mem_of_ne_of_mem (fun e => found (by rw [e])) mem)]
  exact ⟨⟨fun _ => Fin.elim0, fun _ y => tryEach y (.finRange M), fun _ y => by simpa using queries y (.finRange M)⟩,
    success_eq_one fun f _ x => correct f x _ (List.mem_finRange x)⟩

omit [NeZero M] in
/-- With no advice and no queries, the output depends on the challenge alone. -/
theorem blind (A : Inverter M N 0 0) (y : Fin N) : ∃ z, ∀ f, A.output f y = z := by
  have none := A.queries Fin.elim0 y
  cases h : A.search Fin.elim0 y with
  | ret z => exact ⟨z, fun f => by rw [Inverter.output, Subsingleton.elim (A.advice f) Fin.elim0, h]; rfl⟩
  | ask q next => simp [h] at none

/-- An inverter of this kind: it returns the challenge. -/
def echo : Inverter 2 2 0 0 := ⟨fun _ => Fin.elim0, fun _ y => .ret y, fun _ _ => trivial⟩

/-- It inverts the identity, but neither it nor any other of its kind inverts both permutations of two points. -/
theorem guessing_misses_a_permutation :
    (∀ x, echo.output id x = x) ∧ ∀ A : Inverter 2 2 0 0, ¬A.InvertsEveryPermutation := by
  refine ⟨fun _ => rfl, fun A inverts => ?_⟩
  obtain ⟨z, same⟩ := blind A 1
  exact absurd (((inverts 1 1).symm.trans (same _)).trans ((same _).symm.trans (inverts (.swap 0 1) 0))) (by decide)

/-- **With no advice and no queries, an inverter can only guess.** It succeeds if it hits `x` itself, or another point
with the same value. -/
theorem guessing_fails [NeZero N] (𝒜 : Law (Inverter M N 0 0)) : success 𝒜 (randomFunction M N) ≤ 1 / M + 1 / N := by
  rw [success_eq_ex_pr]
  refine Law.ex_le_const _ fun A => ?_
  choose guess output using blind A
  -- Draw the challenge `y = f x` separately from the rest of `f`.
  calc 𝐄 f : Fin M → Fin N, Pr[x : Fin M | f (A.output f (f x)) = f x]
      = 𝐄 x : Fin M, 𝐄 f : Fin M → Fin N, 𝟙[f (guess (f x)) = f x] := by simp only [output]; exact Law.ex_comm _ _ _
    _ ≤ 𝐄 x : Fin M, 𝐄 y : Fin N, 𝐄 f : Fin M → Fin N, (𝟙[x = guess y] + 𝟙[f (guess y) = y]) :=
        Law.ex_mono _ fun x => by
          rw [← ex_update x, Law.ex_comm]
          refine Law.ex_mono _ fun y => Law.ex_mono _ fun f => ind_le_add fun hit => or_iff_not_imp_left.2 fun ne => ?_
          rwa [Function.update_self, Function.update_of_ne (Ne.symm ne)] at hit
    _ = 1 / M + 1 / N := by
        have value (z : Fin M) (y : Fin N) : Pr[f : Fin M → Fin N | f z = y] = 1 / N := by
          rw [unif_fun, Law.pr_pi_apply (fun _ => unif (Fin N)) z (· = y), pr_unif_eq, Fintype.card_fin]
        rw [Law.ex_comm]
        simp only [Law.ex_add, Law.ex_const]
        simp only [ex_ind, value, pr_unif_eq, Fintype.card_fin, Law.ex_const]

/-! ## The notions of the proof -/

omit [NeZero M] in
/-- A stopped tree has made the longest run of at most `i` steps that is not bad. -/
theorem safePrefix_is_longest {α β : Type} [DecidableEq α] (A : Tree α β) (bad : Finset α → Prop) (f : α → β) (i : ℕ) :
    ∃ j ≤ i, A.safePrefix bad i f = A.first j f ∧ (j = 0 ∨ ¬bad (A.first j f)) ∧
      ∀ l, j < l → l ≤ i → bad (A.first l f) := by
  induction i with
  | zero => exact ⟨0, le_rfl, (A.first_zero f).symm, .inl rfl, fun l lt le => absurd le lt.not_ge⟩
  | succ i ih =>
    by_cases stopped : bad (A.first (i + 1) f)
    · obtain ⟨j, le, same, safe, later⟩ := ih
      refine ⟨j, le.trans i.le_succ, by rw [Tree.safePrefix, ite_eq_left stopped, same], safe, fun l lt le => ?_⟩
      obtain early | rfl := Nat.le_or_eq_of_le_succ le
      exacts [later l lt early, stopped]
    · exact ⟨i + 1, le_rfl, A.safePrefix_eq stopped, .inr stopped, fun l lt le => absurd le lt.not_ge⟩

omit [NeZero M] in
/-- **There are parameters, trees and a function that meet Definition 5.1.** They come from the table of preimages. -/
theorem some_function_admissible : ∃ (_ : Parameters) (_ : Setting) (f : U → Y), Admissible f := by
  obtain ⟨_, hη, -⟩ := exists_parameters one_pos le_rfl le_rfl
  have : NeZero (L ^ 20 * L ^ 20) := ⟨(Nat.mul_pos (pow_pos (NeZero.pos L) _) (pow_pos (NeZero.pos L) _)).ne'⟩
  obtain ⟨A, inverts⟩ := table_inverts (L ^ 20) (randomFunction (L ^ 20 * L ^ 20) (L ^ 20 * L ^ 20))
  obtain ⟨_, -, -, many⟩ := many_admissible one_pos hη le_rfl (div_one _).ge le_rfl le_rfl inverts.ge
  exact ⟨_, _, Law.exists_of_pr_pos _ ((mul_pos η_pos (by positivity)).trans_le many)⟩

/-- The least parameters with `η = 1`. -/
@[reducible] def leastParameters : Parameters := ⟨1, 10 ^ 6, one_pos, le_rfl, by norm_num⟩

/-- Trees that query nothing. -/
@[reducible] def idleSetting [Parameters] : Setting where
  U := Fin (L ^ 20)
  Y := Fin (L ^ 20)
  tree _ := .idle
  depth _ _ _ := Subset.refl _
  many_values := (Fintype.card_fin _).ge

omit [NeZero M] in
/-- **For trees that query nothing, no function is admissible.** -/
theorem idle_not_admissible : letI := leastParameters; letI := idleSetting; ∀ f : U → Y, ¬Admissible f := by
  letI := leastParameters
  letI := idleSetting
  rintro f ⟨W, admissible⟩
  obtain ⟨x, hx⟩ := card_pos.1 (Nat.cast_pos.1 ((half_pos (mul_pos η_pos n_pos)).trans_le admissible.large))
  obtain ⟨y, hy⟩ := card_pos.1 ((NeZero.pos κL).trans_le (admissible.hosted x hx))
  exact notMem_empty x (mem_filter.1 hy).2.1

end FunctionInversion.Sanity
