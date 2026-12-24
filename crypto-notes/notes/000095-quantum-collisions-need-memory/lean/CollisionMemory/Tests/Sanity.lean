import CollisionMemory.Attained.TableAndSearch
import CollisionMemory.OneCollision
import CollisionMemory.Tests.Unitaries
import Shared.Probability.Birthday

/-!
# The hypotheses can be met, and they are needed

Most tests use a classical algorithm, which copies one value after another to the record and computes its output at the end.
-/

noncomputable section
namespace CollisionMemory
open Matrix Shared.Quantum Finset Function Filter
variable {Y Out : Type} [Fintype Y] [DecidableEq Y] [Fintype Out] {M S : ℕ}

/-- The computation that does nothing, in our model and in the usual one. -/
theorem idle_exists : Nonempty (Computation Unit Unit) ∧ Nonempty (QueryAlgorithm Unit Unit) :=
  ⟨⟨⟨Unit, Unit, ket ((), ()), isState_ket _,
      fun _ => ⟨fun _ => 1, fun _ => .one _, Fintype.sum_unique _, fun _ _ => 1, fun _ _ => isUnitary_one, fun _ _ => rfl⟩,
      fun _ => basisMap fun m => (m, ()), fun _ => isIsometry_basisMap (Prod.mk_left_injective _)⟩⟩,
    ⟨⟨Unit, 0, ket ((), ()), isState_ket _, fun _ => 1, fun _ => isUnitary_one, fun _ => ()⟩⟩⟩

theorem tradeoff_for_unitaries : TradeoffForUnitaries := fun p hp ε hε =>
  (collision_tradeoff p hp ε hε).mono fun N bound _ T T1 S S1 ⟨M, A, queries, space, success⟩ => by
    obtain ⟨B, within, prob⟩ := covers_unitaries _ _ _ A S space
    exact bound T T1 S S1 ⟨M, B, ⟨fun P hP => (within.1 P hP).trans queries, within.2⟩,
      success.trans_eq (Law.ex_congr _ fun f => (prob f _).symm)⟩

/-- `CollisionTradeoff` fails without the bound on the space, by the algorithm with a table of `N ^ (1/3)` values. -/
theorem space_needed : ¬∀ p > 0, Tradeoff 1 fun N _ T _ => ∃ (M : ℕ) (A : CollisionFinder M N),
    A.HasQueries T ∧ p ≤ collisionProb A := by
  obtain ⟨p, hp, C, attained⟩ := table_and_search
  intro bound
  have cubes : Tendsto (fun s : ℕ => s ^ 3) atTop atTop := tendsto_pow_atTop (by norm_num)
  have large : ∀ᶠ s : ℕ in atTop, (|C| + 1) ^ 4 < (s : ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  obtain ⟨s, fails, large, two⟩ := ((cubes.eventually (bound p hp (1 / 6) (by norm_num))).and
    (large.and (eventually_ge_atTop 2))).exists
  have : NeZero (s ^ 3) := ⟨by positivity⟩
  obtain ⟨A, S, queries, space, -, success⟩ := attained (s ^ 3) s
    (two.trans (Nat.le_self_pow (by norm_num) s)) (by omega) le_rfl
  obtain ⟨B, within, prob⟩ := covers_unitaries _ _ _ A S space
  have s_pos : (1 : ℝ) ≤ s := by exact_mod_cast one_le_two.trans two
  have le := fails (A.queries + 1) (by omega) 1 le_rfl ⟨_, B, fun P hP => (within.1 P hP).trans (Nat.le_succ _),
    success.trans_eq (Law.ex_congr _ fun f => (prob f _).symm)⟩
  rw [Nat.cast_pow, show (s : ℝ) ^ 3 / s = s ^ 2 by field_simp, Real.sqrt_sq (by positivity)] at queries
  have few : ((A.queries + 1 : ℕ) : ℝ) ≤ (|C| + 1) * s := by
    push_cast
    nlinarith [le_abs_self C]
  have sq : (((s ^ 3 : ℕ) : ℝ) ^ (1 - 1 / 6 : ℝ)) ^ 2 = s * s ^ 4 := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity), ← pow_succ', ← Real.rpow_natCast]
    norm_num
  have : s * (s : ℝ) ^ 4 ≤ (|C| + 1) ^ 4 * s ^ 4 :=
    calc _ = _ := sq.symm
      _ ≤ ((((|C| + 1) * s) ^ 2) * 1) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) (le.trans ?_) 2
        rw [Nat.cast_one]
        gcongr
      _ = _ := by ring
  exact (le_of_mul_le_mul_right this (by positivity)).not_gt large

open Classical in
/-- With one query for each position and space for one value, any function of the input can be computed. -/
theorem exists_reader [NeZero M] [AddCommGroup Y] (out : (Fin M → Y) → Out) (space : Fintype.card Y ≤ 2 ^ S) :
    ∃ A : Algorithm (Fin M) Y Out, A.Within M S ∧ ∀ f E, A.prob f E = if E (out f) then 1 else 0 := by
  choose Q query using fun t : ℕ => exists_query (fun _ : Y => Fin.ofNat M t)
    (fun f : Fin M → Y => basisMap (· + f (Fin.ofNat M t))) (fun _ => isIsometry_basisMap (add_left_injective _))
    (fun _ _ _ ne => absurd rfl ne) fun _ _ _ => rfl
  let B : Computation (Fin M) Y := ⟨Y, Y, ket (0, 0), isState_ket _, Q, fun _ => basisMap fun m => (0, m),
    fun _ => isIsometry_basisMap (Prod.mk_right_injective _)⟩
  let entry (f : Fin M → Y) : ℕ → Y := fun t => t.casesOn 0 fun t => f (Fin.ofNat M t)
  have run (f : Fin M → Y) (t : ℕ) : B.state t f = ket ((0 : Y), fun i : Fin (t + 1) => entry f i) := by
    induction t with
    | zero =>
      ext ⟨m, record⟩
      change ket ((0 : Y), (0 : Y)) (m, record 0) = _
      simp [ket_def, funext_iff, Fin.forall_fin_one, entry]
    | succ t ih =>
      ext ⟨m, record⟩
      change ((basisMap (fun m : Y => ((0 : Y), m)) * (Q t).op f) *ᵥ fun m' => B.state t f (m', Fin.init record))
        (m, record (Fin.last _)) = _
      rw [ih, query, basisMap_mul_basisMap]
      have split : (record = fun i : Fin (t + 2) => entry f i) ↔
          (Fin.init record = fun i : Fin (t + 1) => entry f i) ∧ record (Fin.last _) = f (Fin.ofNat M t) := by
        simp only [funext_iff]
        exact Fin.forall_fin_succ'
      by_cases old : Fin.init record = fun i : Fin (t + 1) => entry f i
      · have : (fun m' : Y => ket ((0 : Y), fun i : Fin (t + 1) => entry f i) (m', Fin.init record)) = ket 0 := by
          ext m'; simp [ket_def, old]
        rw [this, basisMap_mulVec_ket]
        simp [ket_def, split, old]
      · have : (fun m' : Y => ket ((0 : Y), fun i : Fin (t + 1) => entry f i) (m', Fin.init record)) = 0 := by
          ext m'; simp [ket_def, old]
        rw [this, mulVec_zero]
        simp [ket_def, split, old]
  let P := B.measuring M fun z => out fun i => z.2 i.succ
  refine ⟨P.toAlgorithm, P.toAlgorithm_within le_rfl space, fun f E => (B.prob_measuring M _ f E).trans ?_⟩
  rw [run, outcomeProb_ket]
  simp [entry]

/-- Birthday search meets the hypotheses of `NeedsQueries`: for a 256-bit hash and a million bits of memory, `2 ^ 129`
queries suffice. -/
theorem not_needsQueries {m s : ℕ} (fits : 2 * m ≤ 2 ^ s) : ¬NeedsQueries (2 * m) s (m + 1) := by
  classical
  intro needs
  obtain ⟨A, within, prob⟩ := exists_reader (M := 2 ^ (m + 1)) (Y := Fin (2 ^ (2 * m))) (S := 2 ^ s)
    (fun f => if h : ∃ p, IsCollision f p then h.choose else (0, 0))
    ((Fintype.card_fin _).trans_le (Nat.pow_le_pow_right two_pos fits))
  refine (needs _ _ A within ?_).ne (by rw [← Nat.cast_add_one, Real.rpow_natCast]; norm_cast)
  have finds : collisionProb A = 1 - (unif (Fin (2 ^ (m + 1)) → Fin (2 ^ (2 * m)))).pr Injective := by
    rw [← Law.pr_not]
    refine Law.ex_congr _ fun f => (prob f _).trans (congrArg (fun P : Prop => if P then (1 : ℝ) else 0) (propext ?_))
    constructor
    · exact fun h injective => h.1 (injective h.2)
    · intro h
      obtain ⟨a, b, same, ne⟩ := not_injective_iff.1 h
      have some : ∃ p, IsCollision f p := ⟨(a, b), ne, same⟩
      rw [dite_eq_left some]
      exact some.choose_spec
  have x_pos : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  have many : (1 : ℝ) ≤ (2 ^ (m + 1)).choose 2 / (2 ^ (2 * m) : ℕ) := by
    rw [Nat.cast_choose_two, le_div_iff₀ (by positivity)]
    push_cast
    rw [pow_succ, two_mul, pow_add]
    nlinarith
  have rare := pr_unif_injective_le_exp (ι := Fin (2 ^ (m + 1))) (α := Fin (2 ^ (2 * m)))
  simp only [Fintype.card_fin] at rare
  linarith [rare.trans (Real.exp_le_exp.2 (neg_le_neg many)), Real.exp_neg_one_lt_d9]

omit [Fintype Out] in
/-- Among `N + 2k` positions there are `k` disjoint collisions. -/
theorem exists_disjoint_collisions {X : Type} (f : X → Y) (k : ℕ) (s : Finset X) (many : Fintype.card Y + 2 * k ≤ s.card) :
    ∃ position : Fin k × Bool → X, Injective position ∧ (∀ z, position z ∈ s) ∧
      ∀ a, f (position (a, false)) = f (position (a, true)) := by
  classical
  induction k generalizing s with
  | zero => exact ⟨fun z => z.1.elim0, fun z => z.1.elim0, fun z => z.1.elim0, fun a => a.elim0⟩
  | succ k ih =>
    obtain ⟨x, hx, y, hy, ne, same⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := s) (t := (univ : Finset Y))
      (by rw [card_univ]; omega) (f := f) fun _ _ => mem_coe.2 (mem_univ _)
    obtain ⟨old, injective, mem, collide⟩ := ih ((s.erase x).erase y) (by
      rw [card_erase_of_mem (mem_erase.2 ⟨ne.symm, hy⟩), card_erase_of_mem hx]; omega)
    have ne_x (z) : old z ≠ x := (mem_erase.1 (mem_of_mem_erase (mem z))).1
    have ne_y (z) : old z ≠ y := (mem_erase.1 (mem z)).1
    refine ⟨fun z => Fin.cases (cond z.2 y x) (fun a => old (a, z.2)) z.1, ?_, ?_, fun a => ?_⟩
    · rintro ⟨a, b⟩ ⟨a', b'⟩
      induction a using Fin.cases <;> induction a' using Fin.cases <;> cases b <;> cases b' <;>
        simp [ne, ne.symm, ne_x, ne_y, (ne_x _).symm, (ne_y _).symm, injective.eq_iff]
    · rintro ⟨a, b⟩
      induction a using Fin.cases
      · cases b <;> simpa
      · exact mem_of_mem_erase (mem_of_mem_erase (mem _))
    · induction a using Fin.cases
      exacts [same, collide _]

/-- `ManyCollisionsTradeoff` fails without write-only output: here `k = N`, and `T²S = 9N² lg N` is far below `k²N`. -/
theorem writeOnly_needed {N : ℕ} [NeZero N] (space : N ≤ 2 ^ S) :
    ∃ A : Algorithm (Fin (3 * N)) (Fin N) (Finset (Fin (3 * N) × Fin (3 * N))),
      A.Within (3 * N) S ∧ manyCollisionsProb N A = 1 := by
  classical
  obtain ⟨A, within, prob⟩ := exists_reader (M := 3 * N) (Y := Fin N) (S := S) (fun f => univ.filter (IsCollision f))
    ((Fintype.card_fin _).trans_le space)
  refine ⟨A, within, (Law.ex_congr _ fun f => (prob f _).trans (ite_eq_left ?_)).trans (Law.ex_const _ _)⟩
  obtain ⟨position, injective, -, collide⟩ := exists_disjoint_collisions f N univ (by simp; omega)
  exact ⟨fun p hp => (mem_filter.1 hp).2, position, injective,
    fun a => mem_filter.2 ⟨mem_univ _, fun eq => by simpa using injective eq, collide a⟩⟩

end CollisionMemory
