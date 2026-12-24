import MerklePuzzles.Cost.Search
import MerklePuzzles.Merkle.Batches
import MerklePuzzles.Merkle.Independence
import MerklePuzzles.Merkle.Preimages

/-!
# One run of Merkle's protocol

By the birthday paradox Bob often finds one of his values in Alice's list, and since the function is nearly injective
the two parties then hold the same point.

To invert the function, put the challenge at a random place in Alice's list and pretend that Bob named it. Bob names a
given place and holds a given point with probability at most `T / X`, where `X` is the number of points. So the
inverter's success is at least `X / T²` times the attacker's. This union bound replaces Steps 4 and 5 of Theorem 9.4.
-/

noncomputable section
namespace MerklePuzzles.Merkle
open Finset

variable {S J V : Type} {T : ℕ}

/-! ## The match -/

/-- Bob's two searches, in the form whose cost is known. -/
theorem findMatch_eq (y y' : Fin T → Option V) :
    findMatch y y' =
      (first fun h => y' h ≠ none ∧ ∃ i, y i = y' h).bind fun h => (first fun i => y i = y' h).map (·, h) := by
  have search (p : Fin T → Prop) [DecidablePred p] : Fin.find? (p ·) = first p := by rw [first]; congr!
  simp only [findMatch, search, Option.map_eq_bind]
  rfl

/-- What Bob finds is a match. -/
theorem of_findMatch_eq_some {y y' : Fin T → Option V} {p : Fin T × Fin T} (found : findMatch y y' = some p) :
    y p.1 ≠ none ∧ y p.1 = y' p.2 := by
  rw [findMatch_eq] at found
  obtain ⟨h, hh, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 found
  have same : y i = y' h := (first_eq_some.1 hi).1
  exact ⟨fun e => (first_eq_some.1 hh).1.1 (same.symm.trans e), same⟩

/-- If there is a match, Bob finds one. -/
theorem findMatch_ne_none {y y' : Fin T → Option V} {i h : Fin T} (defined : y' h ≠ none) (same : y i = y' h) :
    findMatch y y' ≠ none := by
  intro missing
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1
    fun e : (first fun h => y' h ≠ none ∧ ∃ i, y i = y' h) = none => first_eq_none.1 e h ⟨defined, i, same⟩
  obtain ⟨j, hj⟩ := (first_eq_some.1 hk).1.2
  rw [findMatch_eq, hk, Option.bind_some, Option.map_eq_none_iff] at missing
  exact first_eq_none.1 missing j hj

variable (Φ : S → J → Option V) (T)

/-- The match that Bob finds when the index is `s` and the parties' points are `x` and `x'`. -/
def matchOf (s : S) (x x' : Fin T → J) : Option (Fin T × Fin T) := findMatch (fun i => Φ s (x i)) fun h => Φ s (x' h)

theorem view_run (s : S) (x x' : Fin T → J) :
    (run T Φ).view ((s, x), x') = ((s, fun i => Φ s (x i)), (matchOf T Φ s x x').map (·.1)) := rfl

theorem key_run (s : S) (x x' : Fin T → J) : (run T Φ).key ((s, x), x') = (matchOf T Φ s x x').map (x' ·.2) := rfl

/-! ## The parties often have a point in common, and rarely disagree -/

variable [Finite S] [Nonempty S] [Fintype J] [Nonempty J] {β : ℝ}

/-- The parties disagree only if one of the `T²` pairs of points is a collision. -/
theorem error_run (h : AlmostInjective Φ β) (hβ : 0 ≤ β) : (run T Φ).error ≤ T * T * (β / Fintype.card J) := by
  -- Fix the points, so that only the index is random.
  rw [Exchange.error, ← unif_prod_unif, Law.pr_prod']
  refine Law.ex_le_const _ fun x' => ?_
  rw [← unif_prod_unif, Law.pr_prod']
  refine Law.ex_le_const _ fun x => ?_
  calc _ ≤ (unif S).pr fun s =>
          ∃ p : Fin T × Fin T, x p.1 ≠ x' p.2 ∧ Φ s (x p.1) ≠ none ∧ Φ s (x p.1) = Φ s (x' p.2) := by
        refine Law.pr_mono _ fun s (differ : ((matchOf T Φ s x x').map (·.1)).map x ≠ _) => ?_
        rw [key_run] at differ
        rcases found : matchOf T Φ s x x' with _ | p
        · simp [found] at differ
        · exact ⟨p, by simpa [found] using differ, of_findMatch_eq_some found⟩
    _ ≤ Fintype.card (Fin T × Fin T) * (β / Fintype.card J) := by
        refine Law.pr_exists_le_card_mul_const _ fun p => ?_
        by_cases same : x p.1 = x' p.2
        · exact (Law.pr_eq_zero _ fun _ collision => collision.1 same).trans_le (by positivity)
        · rw [← Nat.card_eq_fintype_card]
          exact le_trans (Law.pr_mono _ fun _ => And.right) (h.collisions _ _ same)
    _ = _ := by simp

variable [NeZero T]

/-- With probability 1/2 the lists have a common point, and with probability 1/4 the function is defined there. -/
theorem pr_match (h : AlmostInjective Φ β) (long : 2 * Fintype.card J ≤ T * T) :
    1 / 8 ≤ (unif _).pr fun c => (run T Φ).key c ≠ none := by
  let lists := unif ((Fin T → J) × (Fin T → J))
  have common : 1 / 2 ≤ lists.pr fun x => ¬ ∀ i h, x.1 i ≠ x.2 h := by
    have hT : (0 : ℝ) < T := Nat.cast_pos.2 (NeZero.pos T)
    have long : (2 * Fintype.card J : ℝ) ≤ T * T := by exact_mod_cast long
    have half : (Fintype.card J : ℝ) / (T * T) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (by linarith)
    rw [Law.pr_not]
    linarith [birthday J T]
  have defined : (lists.pr fun x => ¬ ∀ i h, x.1 i ≠ x.2 h) ≤
      lists.ex fun x => 4 * (unif S).pr fun s => (run T Φ).key ((s, x.1), x.2) ≠ none := by
    refine Law.pr_le_ex _ (fun _ => mul_nonneg (by norm_num) (Law.pr_nonneg ..)) fun x common => ?_
    obtain ⟨i, k, same⟩ : ∃ i k, x.1 i = x.2 k := by simpa using common
    suffices ((unif S).pr fun s => Φ s (x.2 k) ≠ none) ≤ (unif S).pr fun s => (run T Φ).key ((s, x.1), x.2) ≠ none by
      linarith [h.defined (x.2 k)]
    refine Law.pr_mono _ fun s value => ?_
    rw [key_run, Ne, Option.map_eq_none_iff]
    exact findMatch_ne_none (i := i) (h := k) value (congrArg _ same)
  have regroup : ((unif _).pr fun c => (run T Φ).key c ≠ none) =
      lists.ex fun x => (unif S).pr fun s => (run T Φ).key ((s, x.1), x.2) ≠ none := by
    rw [← pr_unif_equiv (Equiv.prodAssoc S (Fin T → J) (Fin T → J)).symm, ← unif_prod_unif, Law.pr_prod']
    rfl
  rw [Law.ex_const_mul] at defined
  linarith

/-! ## An attacker on a run inverts the function -/

variable {T} (attacker : (S × (Fin T → Option V)) × Option (Fin T) → Law (Option J)) (fallback : J)

/-- The inverter plants the challenge in a list of Alice's, and names its place. If the attacker gives no point, the
inverter answers `fallback`. -/
def invertByRun (challenge : S × V) : Law J :=
  (unif (Fin T × (Fin T → J))).bind fun p =>
    (attacker ((challenge.1, fun i => if i = p.1 then some challenge.2 else Φ challenge.1 (p.2 i)), some p.1)).map
      (·.getD fallback)

/-- The probability that the attacker finds a preimage of the value at the place `i`, when this place is named. -/
def opens (s : S) (i : Fin T) (x : Fin T → J) : ℝ :=
  (attacker ((s, fun i => Φ s (x i)), some i)).pr fun k => Φ s (x i) ≠ none ∧ Φ s (k.getD fallback) = Φ s (x i)

omit [Finite S] [Nonempty S] in
/-- The inverter's success is the attacker's chance to open a random place. -/
theorem sum_ex_opens (s : S) :
    ∑ i, (unif (Fin T → J)).ex (opens Φ attacker fallback s i) =
      T * (unif J).ex (invertsAt (Φ s) fun y => invertByRun Φ attacker fallback (s, y)) := by
  rw [sum_ex_eq_planted]
  refine congrArg _ (Law.ex_congr _ fun x => ?_)
  rcases hx : Φ s x with _ | y
  · simp [opens, invertsAt, hx]
  · simp [opens, invertsAt, invertByRun, Function.update_apply, apply_ite (Φ s), hx]

omit [Finite S] [Nonempty S] [NeZero T] in
/-- To win, the attacker must open some place, and her answer must be one of Bob's `T` points. -/
theorem ex_bob_le (s : S) (x : Fin T → J) :
    ((unif (Fin T → J)).ex fun x' => (attacker ((run T Φ).view ((s, x), x'))).pr
      fun k => (run T Φ).key ((s, x), x') ≠ none ∧ k = (run T Φ).key ((s, x), x')) ≤
      T / Fintype.card J * ∑ i, opens Φ attacker fallback s i x := by
  classical
  -- The probability that she opens the place `p.1` with Bob's point number `p.2`.
  let hit (p : Fin T × Fin T) (x' : Fin T → J) : ℝ := (attacker ((s, fun i => Φ s (x i)), some p.1)).pr
    fun k => (Φ s (x p.1) ≠ none ∧ Φ s (k.getD fallback) = Φ s (x p.1)) ∧ x' p.2 = k.getD fallback
  have nonneg (x' : Fin T → J) : ∀ p ∈ univ, 0 ≤ hit p x' := fun _ _ => Law.pr_nonneg ..
  -- For a fixed place, her answer is independent of his points.
  have mean (p : Fin T × Fin T) :
      (unif (Fin T → J)).ex (hit p) = opens Φ attacker fallback s p.1 x / Fintype.card J := by
    have swap {α β : Type} (μ : Law α) (ν : Law β) (E : α → β → Prop) :
      (μ.ex fun a => ν.pr fun b => E a b) = ν.ex fun b => μ.pr fun a => E a b := Law.ex_comm μ ν _
    simp only [hit, opens]
    rw [swap, Law.pr_eq, ← Law.ex_div_const]
    refine Law.ex_congr _ fun k => ?_
    split_ifs with opened
    · rw [Law.pr_congr _ fun _ => and_iff_right opened, unif_fun,
        Law.pr_pi_apply (fun _ => unif J) p.2 (· = k.getD fallback), pr_unif_eq]
    · rw [zero_div]
      exact Law.pr_eq_zero _ fun _ h => opened h.1
  calc _ ≤ (unif (Fin T → J)).ex fun x' => ∑ p, hit p x' := by
        refine Law.ex_mono _ fun x' => ?_
        rw [view_run, key_run]
        rcases found : matchOf T Φ s x x' with _ | p
        · exact (Law.pr_eq_zero _ fun _ h => h.1 rfl).trans_le (sum_nonneg (nonneg x'))
        · refine le_trans (Law.pr_mono _ ?_) (single_le_sum (nonneg x') (mem_univ p))
          rintro k ⟨-, rfl⟩
          exact ⟨⟨(of_findMatch_eq_some found).1, (of_findMatch_eq_some found).2.symm⟩, rfl⟩
    _ = _ := by
        rw [Law.ex_sum, Fintype.sum_prod_type, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        simp only [mean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Steps 4 and 5 of Theorem 9.4.** An attacker who finds the common point of a run inverts the function. -/
theorem successOn_run :
    (run T Φ).successOn (· ≠ none) attacker ≤
      T * T / Fintype.card J * anyPreimage Φ (invertByRun Φ attacker fallback) := by
  rw [Exchange.successOn, ex_unif_pair, ex_unif_pair, anyPreimage, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun s => (Law.ex_mono _ (ex_bob_le Φ attacker fallback s)).trans (le_of_eq ?_)
  rw [Law.ex_const_mul, Law.ex_sum, sum_ex_opens]
  ring

end MerklePuzzles.Merkle
