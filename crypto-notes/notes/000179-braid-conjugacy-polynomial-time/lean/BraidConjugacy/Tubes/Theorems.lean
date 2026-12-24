import BraidConjugacy.Length.Landau
import BraidConjugacy.Braids.Presentation
import BraidConjugacy.Tubes.Time
import BraidConjugacy.Tubes.Program
import Shared.Complexity.Machines.Time

/-!
# The theorems, from an algorithm for the problem outside the tubes

All four algorithms are the same recursion, run with different budgets for the exponents. Theorem 6.1 has no budget and
returns the powers as a straight-line program. Theorem 1.1 has the budget `1`. Theorem 6.3 raises the budget until it is
enough.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup hiding map_one
open Complexity

variable {n : ℕ} {L : TuplePair n}

/-! ## The input -/

/-- Two tuples of words, as a conjugacy problem. -/
def problemOf (L : TuplePair n) : Problem := (n, L.map fun f => (f.1.letters, f.2.letters))

theorem valid_problemOf (L : TuplePair n) : (problemOf L).Valid :=
  List.forall_mem_map.2 fun f _ => ⟨f.1.onStrands, f.2.onStrands⟩

theorem conjugator_problemOf {φ : BraidWord n} :
    (problemOf L).Conjugator (braid φ.letters) ↔ IsConjugator φ.value L := by
  rw [isConjugator_iff]
  exact ⟨fun h f hf => h.conj _ (List.mem_map_of_mem hf), fun h => ⟨φ.onStrands.mem, List.forall_mem_map.2 h⟩⟩

theorem group_problemOf_le (L : TuplePair n) : (problemOf L).group ≤ Br 0 n :=
  (Subgroup.closure_le _).2 (by rintro _ ⟨f, hf, rfl⟩; exact (valid_problemOf L f hf).1.mem)

@[polytime] theorem polyTime_problemOf : PolyTime fun x : Σ n, TuplePair n => problemOf x.2 := by
  unfold problemOf BraidWord.letters; polytime

/-- The powers of a single braid lie in its centralizer. -/
theorem turnsWithin_single (f f' : BraidWord n) : (problemOf [(f, f')]).TurnsWithin 1 := by
  have : IsMulCommutative (problemOf [(f, f')]).group := Subgroup.isMulCommutative_closure <| by
    rintro _ ⟨_, h, rfl⟩ _ ⟨_, h', rfl⟩ _
    rw [List.mem_singleton.1 h, List.mem_singleton.1 h']
  exact fun g hg => ⟨1, one_pos, le_rfl, g, group_problemOf_le _ hg, fun _ hβ => setLike_mul_comm hg hβ, by simp⟩

/-- A power of each braid, with exponent at most the largest order, permutes the strands as the trivial braid does. -/
theorem turnsWithin_largestOrder (L : TuplePair n) : (problemOf L).TurnsWithin (largestOrder L) := by
  have perms : Subgroup.closure {π | ∃ f ∈ L, f.1.permutation = π} = (problemOf L).group.map perm := by
    have (w : BraidWord n) : perm (braid w.letters) = w.permutation := by
      simp [perm_braid, BraidWord.permutation, BraidWord.letters, evalWord, Function.comp_def]
    rw [Problem.group, MonoidHom.map_closure]
    congr 1; ext
    simp [-Prod.exists, problemOf, this]
  have finite {g} (hg : g ∈ (problemOf L).group) : perm g ^ n.factorial = 1 :=
    pow_factorial_eq_one fun _ le => perm_of_outside (group_problemOf_le L hg) (.inr le)
  intro g hg
  refine ⟨orderOf (perm g), ?_, le_csSup ⟨n.factorial, ?_⟩ ⟨_, perms ▸ ⟨g, hg, rfl⟩, rfl⟩, 1, one_mem _,
    fun _ _ => .one_left _, by rw [pow_orderOf_eq_one, map_one]⟩
  · exact (isOfFinOrder_iff_pow_eq_one.2 ⟨_, n.factorial_pos, finite hg⟩).orderOf_pos
  · rw [perms]
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact orderOf_le_of_pow_eq_one n.factorial_pos (finite hg)

namespace OuterAlgorithm

variable (O : OuterAlgorithm) {budget : Option ℕ} {p : PowerWord}

theorem isConjugator_of_solve (h : O.solve budget (problemOf L) = some p) :
    IsConjugator (BraidWord.ofLetters n (expand p)).value L := by
  obtain ⟨on : OnStrands 0 n _, conj⟩ := solve_sound h (valid_problemOf L)
  rwa [← conjugator_problemOf, on.letters_ofLetters]

/-! ## Conjugators as programs -/

/-- The answer with no budget, as a straight-line program. -/
def program (x : Σ n, TuplePair n) : Option (Program (Fin (x.1 - 1) × Bool)) :=
  (O.solve none (problemOf x.2)).map fun p => .ofPowers (p.map fun f => (BraidWord.ofLetters x.1 f.1, f.2))

include O in
/-- **Theorem 6.1.** -/
theorem simultaneousConjugacy : SimultaneousConjugacyInPolynomialTime := by
  refine ⟨O.program, ?_, fun n L => ?_⟩
  · unfold program BraidWord.ofLetters
    polytime [O.polyTime_solve, Program.ptime_ofPowers]
  rw [program]
  cases e : O.solve none (problemOf L) with
  | none =>
    intro φ h
    obtain ⟨φ, rfl⟩ := BraidWord.value_surjective φ
    simpa [e] using O.solve_complete (valid_problemOf L) (conjugator_problemOf.2 h)
  | some p =>
    simpa [Program.word_ofPowers, BraidWord.ofLetters, expand, powWord, List.filterMap_flatMap, List.flatMap_map,
      List.filterMap_flatten] using O.isConjugator_of_solve e

/-! ## Conjugators as words -/

/-- The answer with the budget `s`, written out. -/
def word (x : Σ n, TuplePair n) (s : ℕ) : Option (BraidWord x.1) :=
  (O.solve (some s) (problemOf x.2)).map fun p => .ofLetters x.1 (expand p)

theorem polyTime_word : PolyTime fun y : (Σ n, TuplePair n) × ℕ => O.word y.1 y.2 := by
  -- The exponents keep to the budget, so they can be written in unary.
  have (x : Σ n, TuplePair n) (s : ℕ) : O.word x s = (O.solve (some s) (problemOf x.2)).map fun p =>
      .ofLetters x.1 (p.flatMap fun f => powWord f.1 (min f.2.val (s + 1))) :=
    Option.map_congr fun p h => congrArg _ <| List.flatMap_congr fun f hf => by
      rw [min_eq_left (exponent_le h f hf)]
  simp only [this, BraidWord.ofLetters]
  polytime [O.polyTime_solve]

/-- The budget `s` is enough for these tuples. -/
def Suffices (L : TuplePair n) (s : ℕ) : Prop :=
  ∀ φ : BraidWord n, IsConjugator φ.value L → (O.solve (some s) (problemOf L)).isSome

theorem word_correct {s : ℕ} (h : O.Suffices L s) :
    match O.word ⟨n, L⟩ s with
    | some φ => IsConjugator φ.value L
    | none => ∀ φ : BraidGroup n, ¬ IsConjugator φ L := by
  rw [word]
  cases e : O.solve (some s) (problemOf L) with
  | none =>
    intro φ conj
    obtain ⟨φ, rfl⟩ := BraidWord.value_surjective φ
    simpa [e] using h φ conj
  | some p => exact O.isConjugator_of_solve e

include O in
/-- **Theorem 1.1.** -/
theorem conjugacy : ConjugacyInPolynomialTime := by
  refine ⟨fun x => O.word ⟨x.1, [x.2]⟩ 1,
    (O.polyTime_word.call (x := fun x : Σ n, BraidWord n × BraidWord n => (⟨x.1, [x.2]⟩, 1)) (by polytime)).polyTime,
    fun n f f' => ?_⟩
  have := O.word_correct (L := [(f, f')]) fun φ h =>
    solve_of_turnsWithin (valid_problemOf _) (conjugator_problemOf.2 h) (turnsWithin_single f f')
  dsimp only
  cases e : O.word ⟨n, [(f, f')]⟩ 1 <;>
    simpa only [e, IsConjugator, List.forall_mem_singleton, isConj_iff, not_exists] using this

/-- Try the budgets `0, 1, 2, …` until one is enough. The run with no budget tells whether there is anything to find. -/
theorem wordsInTime {T : ∀ {n}, TuplePair n → ℕ} {s : (Σ n, TuplePair n) → ℕ}
    (small : PBound (paddedBy fun x : Σ n, TuplePair n => T x.2) s) (enough : ∀ x, O.Suffices x.2 (s x)) :
    WordsInTimePolynomialIn T := by
  classical
  have test : PolyDecidable {y : (Σ n, TuplePair n) × ℕ | O.Suffices y.1.2 y.2} := by
    have {n} (L : TuplePair n) (s) :
        O.Suffices L s ↔ ((O.solve none (problemOf L)).isSome → (O.solve (some s) (problemOf L)).isSome) :=
      ⟨fun h some => h _ (O.isConjugator_of_solve (Option.some_get some).symm),
        fun h φ conj => h (solve_complete (valid_problemOf L) (conjugator_problemOf.2 conj))⟩
    simp only [this]
    polytime [O.polyTime_solve]
  have ex (x : Σ n, TuplePair n) : ∃ s, O.Suffices x.2 s := ⟨_, enough x⟩
  refine ⟨fun x => O.word x (Nat.find (ex x)),
    polyTimeIn_of_search (R := fun x s => O.Suffices x.2 s) test.pdec small enough ?_,
    fun n L => O.word_correct (Nat.find_spec (ex ⟨n, L⟩))⟩
  exact O.polyTime_word.call (x := fun y : Subtype _ => (Prod.fst y.1, Nat.find (ex y.1.1))) <| .pair (by polytime) <|
    .find (fun y : Subtype _ => ex (Prod.fst y.1)) (by polytime)
      ((PTime.pbound (n := fun y : Subtype _ => Prod.snd y.1) (by polytime)).of_le fun y => Nat.find_min' _ y.2)

include O in
/-- **Theorem 6.3(a).** -/
theorem timeInShortestConjugator : TimePolynomialInShortestConjugator := by
  obtain ⟨b, hb, le⟩ := O.smallIf_calls polyTime_problemOf.ptime
  refine O.wordsInTime (s := fun x => (b x + shortestConjugator x.2 + 1) ^ O.degree)
    ((((hb.pull id PTime.paddedBy_self).add (PTime.paddedBy_bound _).pbound).add (.const 1)).pow _) fun x φ h => ?_
  obtain ⟨φ, h, len⟩ :=
    Nat.sInf_mem (s := {ℓ | ∃ φ : BraidWord x.1, IsConjugator φ.value x.2 ∧ φ.length = ℓ}) ⟨_, φ, h, rfl⟩
  exact solve_of_short (ℓ := shortestConjugator x.2) (valid_problemOf _) φ.onStrands (conjugator_problemOf.2 h)
    (φ.length_letters.trans len).le fun J calls =>
      Nat.pow_le_pow_left (by have := le x J calls; rw [codeLength_eq]; omega) _

include O in
/-- **Theorem 6.3(b).** -/
theorem timeInLargestOrder : TimePolynomialInLargestOrder :=
  O.wordsInTime (PTime.paddedBy_bound _).pbound fun x _ h =>
    solve_of_turnsWithin (valid_problemOf _) (conjugator_problemOf.2 h) (turnsWithin_largestOrder x.2)

end OuterAlgorithm

end BraidConjugacy
