import MerkleKeySize.Background.Records
import Shared.Probability.Part
import Shared.Cryptography.Ideal.RandomOracle

/-!
# Tools for the two constructions

Asking a batch of queries, the cost of solving puzzles, and two ways of turning an attacker into a simpler one.
-/

noncomputable section
namespace MerkleKeySize
open Cryptography Finset
open scoped Classical

variable {Q R X Y α ι : Type} {O O' : Q → R} {A : QueryAlg Q R α}

/-! ## A batch of queries -/

private theorem mOfFn_query {n : ℕ} (x : Fin n → Q) :
    (List.Vector.mOfFn fun i => QueryAlg.query (x i)).run O = .ofFn (fun i => O (x i)) ∧
      (List.Vector.mOfFn fun i => QueryAlg.query (x i)).asked O = .ofFn x := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => simp [List.Vector.mOfFn, List.Vector.ofFn, ih]

/-- Query each of the points `x i`. -/
def queryAll [Fintype ι] (x : ι → Q) : QueryAlg Q R (ι → R) :=
  (List.Vector.mOfFn fun i => QueryAlg.query (x ((Fintype.equivFin ι).symm i))).map fun y i => y.get (Fintype.equivFin ι i)

@[simp] theorem run_queryAll [Fintype ι] (x : ι → Q) : (queryAll x).run O = fun i => O (x i) := by
  simp [queryAll, mOfFn_query]

@[simp] theorem length_asked_queryAll [Fintype ι] (x : ι → Q) : ((queryAll x).asked O).length = Fintype.card ι := by
  simp [queryAll, mOfFn_query]

@[simp] theorem mem_asked_queryAll [Fintype ι] {x : ι → Q} {z : Q} : z ∈ (queryAll x).asked O ↔ ∃ i, x i = z := by
  simp [queryAll, mOfFn_query, (Fintype.equivFin ι).symm.surjective.exists]

/-! ## Uniform coins -/

/-- A part of the coins may be drawn again. -/
theorem ex_resample {Ω : Type} [Finite Ω] [Nonempty Ω] [Finite X] [Nonempty X] {get : Ω → X} {set : Ω → X → Ω}
    (h : IsPart get set) (φ : Ω → ℝ) : (unif Ω).ex φ = (unif Ω).ex fun ω => (unif X).ex fun x => φ (set ω x) :=
  congrArg (·.ex φ) (h.law_eq id)

theorem pr_resample {Ω : Type} [Finite Ω] [Nonempty Ω] [Finite X] [Nonempty X] {get : Ω → X} {set : Ω → X → Ω}
    (h : IsPart get set) (E : Ω → Prop) : (unif Ω).pr E = (unif Ω).ex fun ω => (unif X).pr fun x => E (set ω x) :=
  ex_resample h _

theorem ex_pr_comm (μ : Law X) (ν : Law Y) (E : X → Y → Prop) : (μ.ex fun x => ν.pr (E x)) = ν.ex fun y => μ.pr (E · y) :=
  Law.ex_comm ..

/-- The chance that some point `x i` other than `z` has the same tag as `z`, if no tag has probability above `p`. -/
theorem pr_same_tag_le [Finite Q] [Finite R] [Nonempty R] [Fintype ι] {tag : R → Y} {p : ℝ}
    (rare : ∀ t, (unif R).pr (tag · = t) ≤ p) (x : ι → Q) (z : Q) :
    ((randomOracle Q R).pr fun O => ∃ i, x i ≠ z ∧ tag (O (x i)) = tag (O z)) ≤ Fintype.card ι * p :=
  Law.pr_exists_le_card_mul_const _ fun i => (isPart_update (x i)).pr_le fun O =>
    (Law.pr_mono _ fun y h => by simpa [h.1.symm] using h.2).trans (rare (tag (O z)))

/-! ## The cost of solving puzzles -/

/-- Whether a point is queried does not depend on its value. -/
theorem mem_asked_of_agree {z : Q} (mem : z ∈ A.asked O) (h : ∀ x ∈ A.asked O, x ≠ z → O' x = O x) : z ∈ A.asked O' := by
  induction A with
  | ret a => exact mem
  | ask x k ih => by_cases e : x = z <;> grind [QueryAlg.asked_ask]

/-- An algorithm with `q` queries tries at most `q` cells of a table. -/
theorem sum_card_asked_le [Fintype ι] [Fintype X] {q : ℕ} (hA : A.AtMost q) {place : ι → X → Q}
    (inj : ∀ i x j y, place i x = place j y → i = j ∧ x = y) (O : Q → R) [∀ i x, Decidable (place i x ∈ A.asked O)] :
    ∑ i, #{x | place i x ∈ A.asked O} ≤ q := by
  rw [← card_sigma]
  refine le_trans (card_le_card_of_injOn (fun p => place p.1 p.2) (fun p hp => by simpa using hp) ?_) (hA.card_le O)
  rintro ⟨i, x⟩ - ⟨j, y⟩ - e
  obtain ⟨rfl, rfl⟩ := inj _ _ _ _ e
  rfl

/-- **A puzzle takes half its range to solve.** Puzzle `i` has its solution at `place i (d i)` for a uniform `d i`, and the
oracle depends on `d` only at the solutions. Then `q` queries find at most `2q / |X|` solutions on average. -/
theorem sum_pr_solved_le [Fintype ι] [Fintype X] [Nonempty X] {q : ℕ} (hA : A.AtMost q) {place : ι → X → Q}
    (inj : ∀ i x j y, place i x = place j y → i = j ∧ x = y) (O : (ι → X) → Q → R)
    (hidden : ∀ d d' z, (∀ i, z = place i (d i) ↔ z = place i (d' i)) → O d z = O d' z) :
    ∑ i, ((unif (ι → X)).pr fun d => place i (d i) ∈ A.asked (O d)) ≤ 2 * q / Fintype.card X := by
  -- If a solution at `x` is found, then either `x'` is tried too, or `x` is tried when the solution is `x'`.
  have pair i d x x' (found : place i x ∈ A.asked (O (Function.update d i x))) :
      place i x' ∈ A.asked (O (Function.update d i x)) ∨ place i x ∈ A.asked (O (Function.update d i x')) :=
    or_iff_not_imp_left.2 fun untried => mem_asked_of_agree found fun z hz ne => hidden _ _ z fun j => by
      by_cases e : j = i <;> grind [Function.update_apply]
  have each i : ((unif (ι → X)).pr fun d => place i (d i) ∈ A.asked (O d)) ≤
      2 * (unif (ι → X)).ex fun d => (unif X).pr fun x => place i x ∈ A.asked (O d) := by
    rw [pr_resample (isPart_update i), ex_resample (isPart_update i) fun d => (unif X).pr fun x => place i x ∈ A.asked (O d),
      ← Law.ex_const_mul]
    refine Law.ex_mono _ fun d => ?_
    have := (unif (X × X)).pr_le_add fun p => pair i d p.1 p.2
    rw [pr_unif_fst fun x => place i x ∈ A.asked (O (Function.update d i x)), pr_unif_prod, ← unif_prod_unif,
      Law.pr_prod'] at this
    simpa only [Function.update_self, two_mul] using this
  refine (sum_le_sum fun i _ => each i).trans ?_
  rw [← mul_sum, ← Law.ex_sum, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (Law.ex_le_const _ fun d => ?_) zero_le_two
  simp only [pr_unif, ← sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast sum_card_asked_le hA inj (O d)) (Nat.cast_nonneg _)

/-! ## Simpler attackers -/

/-- Suppose that the oracle `O f` consults `f x` only to answer at `place x`. Then a run on `O f` is an algorithm that
queries `f`. -/
theorem exists_simulation [Nonempty Y] (A : QueryAlg Q R α) {place : X → Q} (inj : place.Injective) {O : (X → Y) → Q → R}
    (consults : ∀ f f' z, (∀ x, z = place x → f x = f' x) → O f z = O f' z) :
    ∃ B : QueryAlg X Y (List Q), ∀ f, B.run f = A.asked (O f) ∧ ∀ x, x ∈ B.asked f ↔ place x ∈ A.asked (O f) := by
  induction A with
  | ret a => exact ⟨.ret [], by simp⟩
  | ask z k ih =>
    choose B hB using ih
    by_cases h : ∃ x, z = place x
    · obtain ⟨x, rfl⟩ := h
      refine ⟨.ask x fun y => (B (O (fun _ => y) (place x))).map (place x :: ·), fun f => ?_⟩
      simp [consults (fun _ => f x) f (place x) fun _ e => congrArg f (inj e), hB, inj.eq_iff]
    · refine ⟨(B (O (Classical.arbitrary _) z)).map (z :: ·), fun f => ?_⟩
      simp [consults (Classical.arbitrary _) f z fun x e => absurd ⟨x, e⟩ h, hB, fun x => Ne.symm (not_exists.1 h x)]

/-- Run an algorithm without repeating a query, and give up rather than make more than `n`. -/
def truncate : QueryAlg Q R α → Record Q R → ℕ → QueryAlg Q R (Option α)
  | .ret a, _, _ => .ret (some a)
  | .ask x k, L, n =>
    match L x with
    | some y => truncate (k y) L n
    | none => if n = 0 then .ret none else .ask x fun y => truncate (k y) (L.set x y) (n - 1)

theorem atMost_truncate (A : QueryAlg Q R α) (L : Record Q R) (n : ℕ) : (truncate A L n).AtMost n := by
  induction A generalizing L n with
  | ret a => exact QueryAlg.atMost_ret _
  | ask x k ih => cases known : L x <;> cases n <;> simp [truncate, known, ih]

theorem truncate_spec {L : Record Q R} (fits : L.Fits O) (n : ℕ) :
    (truncate A L n).run O = (if #(L.newQueries A O) ≤ n then some (A.run O) else none) ∧
      (#(L.newQueries A O) ≤ n → ∀ x ∈ L.newQueries A O, x ∈ (truncate A L n).asked O) := by
  induction A generalizing L n with
  | ret a => simp [truncate]
  | ask x k ih =>
    cases known : L x with
    | some y =>
      simpa only [truncate, known, Record.newQueries_ask_old fits known, QueryAlg.run_ask, fits x y known] using ih y fits n
    | none =>
      rw [Record.newQueries_ask_new known rfl, card_insert_of_notMem Record.notMem_newQueries_set]
      cases n with
      | zero => simp [truncate, known]
      | succ n =>
        have := ih (O x) ((Record.fits_set known).2 ⟨fits, rfl⟩) n
        simp only [truncate, known, ite_eq_right n.succ_ne_zero, QueryAlg.run_ask, QueryAlg.asked_ask, Nat.add_le_add_iff_right,
          mem_insert, List.mem_cons]
        exact ⟨this.1, fun few z => Or.imp_right (this.2 few z)⟩

/-- **The birthday bound,** for runs that query at most `n` different points. -/
theorem pr_few_and_collision_le [Finite Q] [Finite R] [Nonempty R] (A : QueryAlg Q R α) (n : ℕ) {h : Q → R → Y} {p : ℝ}
    (nonneg : 0 ≤ p) (rare : ∀ x v, (unif R).pr (h x · = v) ≤ p) :
    ((randomOracle Q R).pr fun O => #(Record.empty.newQueries A O) ≤ n ∧
      ∃ x ∈ A.asked O, ∃ y ∈ A.asked O, x ≠ y ∧ h x (O x) = h y (O y)) ≤ n ^ 2 * p := by
  have birthday := (atMost_truncate A .empty n).pr_collision_le nonneg rare
  refine le_trans (le_trans (Law.pr_mono _ ?_) birthday) ?_
  · rintro O ⟨few, x, hx, y, hy, collide⟩
    have asked := (truncate_spec (A := A) (O := O) Record.fits_empty n).2 few
    exact ⟨x, asked x (by simpa using hx), y, asked y (by simpa using hy), collide⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast n.choose_le_pow 2) nonneg

end MerkleKeySize
