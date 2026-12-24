import AnyHardCode.Exponential.FalseSymmetry.Circuit
import AnyHardCode.Exponential.FalseSymmetry.Parameters

/-! # An exponentially hard code has a false symmetry

Suppose that it has none. The solver lists the local symmetries that no small circuit refutes (`Colors`) and refines them
(`Refinement`). Each large class is free or splits (`Blocks`, `Domains`), so a constant number of guesses make all classes
small (`Sorting`), and the search within small classes unmasks the code (`Solver`). -/

noncomputable section
namespace AnyHardCode
open Complexity Cryptography Finset Filter MulAction LinearCode

variable (F : Type) [Field F] [Fintype F] [Coded F]

/-- Without a false symmetry, short advice lets the solver unmask every copy, given its table of local symmetries. -/
theorem exists_advice_of_isEmpty [DecidableEq F] {n ℓ d m S : ℕ} {γ : ℝ} {x : Code F n} {L₀ : LocalMaps (Point F n)}
    (p : SolverParameters (Point F n) (Fintype.card Fˣ) n ℓ d m) (pos : 0 < m) (none : IsEmpty (FalseSymmetry x ℓ d S γ))
    (tests : TestsSymmetries F n S γ) (contains : ∀ g : Mask F n, g • x = x → L₀.Contains (toPerm g))
    (unrefuted : L₀.Unrefuted (Mask F n) x p.k S γ) :
    ∃ plan scripts, Plan.Short (planSize F n m) plan ∧ scripts.length ≤ 2 ^ m ∧ (∀ s ∈ scripts, s.length ≤ 2 ^ m) ∧
      ∀ h : Mask F n, trySorting x plan scripts (h • x) (L₀.table p.k (toPerm h)) • x = h • x := by
  have hk : 0 < p.k := lt_of_lt_of_le (Nat.succ_pos _) p.room
  obtain ⟨L, le, stable, keeps, refined⟩ := L₀.exists_stable p.k
  have confusion : L.confusion ≤ Fintype.card (Point F n) ^ 2 :=
    (sum_le_card_nsmul _ _ _ fun _ _ => card_le_univ _).trans (sq _).ge
  have pairs := (Nat.le_self_pow hk.ne' _).trans p.table
  rw [Fintype.card_prod, ← sq] at pairs
  have sorts : L.Sorts (pointSymmetries x) p.k m (p.N ^ p.R) (2 ^ m) :=
    LocalMaps.sorts_of_free_or_splits (L₀ := L₀) (b := p.b) hk (hk.trans_le p.marks) pos (Fintype.card_pos.trans_le p.maps)
      (fun _ below stable _ large => free_or_splits none tests (fun _ _ h => unrefuted _ _ (below h)) stable (by omega)
        p.root p.room p.marks p.blocks p.maps p.sets)
      _ p.R L le stable (by rintro _ ⟨g, fixes, rfl⟩ -; exact keeps _ (contains g fixes)) (by omega)
      ((Nat.mul_le_mul_left 4 confusion).trans_lt p.guesses)
  obtain ⟨plan, scripts, size, few, rest⟩ := exists_advice hk refined sorts
  exact ⟨plan, scripts, size, few.trans p.scripts, rest⟩

/-- The numbers in which the size of the solver is polynomial, with one bound `Q` for all of them. -/
structure SolverBudget [DecidableEq F] : Type where
  (n k r Q : ℕ)
  length : n + 2 ≤ Q
  short : k ≤ n
  gap : r ≤ Q
  table : (Fintype.card (Point F n × Point F n) + 1) ^ k ≤ Q

variable [Bits F]

variable {F} in
omit [Fintype F] [Coded F] in
/-- A circuit that unmasks every copy of a code is larger than its hardness. -/
theorem Hard.lt_size {n S : ℕ} {x : Mat F n} {T : ℝ} {f : Mat F n → Mask F n} (hard : Hard x T)
    (circuit : HasCirc (fun x' => (f x').toMatrix) S)
    (unmasks : ∀ x' (h : Mask F n), ofGenerator x' = h • ofGenerator x → f x' • ofGenerator x = ofGenerator x') : T < S := by
  refine hard (fun x' => .pure (f x').toMatrix) S
    ⟨0, S.zero_le, _, circuit.comp_proj IsProj.id.fst, fun _ => (law_const _).symm⟩ fun x' copy => ?_
  obtain ⟨h, eq⟩ := exists_unmasks_iff.1 copy
  exact le_trans (by norm_num : (2 / 3 : ℝ) ≤ 1) (ite_eq_left (unmasks_toMatrix.2 (unmasks x' h eq.symm))).ge

variable [Faithful F]

/-- A code that is harder than `S / γ²` times a polynomial in `2^m` has a false symmetry. -/
theorem falseSymmetry_of_hard [DecidableEq F] :
    ∃ C : ℕ, ∀ {n ℓ d m S r : ℕ} (_ : SolverParameters (Point F n) (Fintype.card Fˣ) n ℓ d m) {x : Mat F n} {T : ℝ},
      0 < r → r ≤ 2 ^ m → n + 2 ≤ 2 ^ m → Hard x T → ((S + 1) * 4 ^ r * (2 ^ m) ^ C : ℕ) ≤ T →
      Nonempty (FalseSymmetry (ofGenerator x : Code F n) ℓ d S (1 / 2 ^ r)) := by
  let e (a : SolverBudget F) : Tree := enc (a.Q, a.n, a.k)
  have hQ : PTime e fun a => a.Q := (PTree.self (e := e)).fst
  have hn : PTime e fun a => a.n := (PTree.self (e := e)).snd.fst
  have hk : PTime e fun a => a.k := (PTree.self (e := e)).snd.snd
  have points : Listed e fun a => Point F a.n := (Listed.fin hn).prod (.const Fˣ)
  have maps : Listed e fun a => FewPairs (Point F a.n) a.k :=
    Listed.card_le (points.prod points) hk (hQ.pbound.of_le fun a => a.table)
  have plans : PBound e fun a => a.n * (a.n + 2) + a.Q ^ 3 * 2 ^ Fintype.card F ^ 2 := by ptime [PBound.pow]
  obtain ⟨s₁, hs₁, tests⟩ := exists_testsSymmetries F hn
  obtain ⟨s₂, hs₂, table⟩ := exists_table_circuit F hn maps (hQ.pbound.of_le fun a => a.gap)
  obtain ⟨s₃, hs₃, solver⟩ := exists_solver_circuit F hn hk maps plans hQ.pbound
  have small : PBound (fun a : SolverBudget F => enc a.Q) fun a => (e a).size := (PBound.size.mul (.const 5)).of_le fun a => by
    have := a.length
    have := a.short
    show (enc a.Q).size + ((enc a.n).size + (enc a.k).size + 1) + 1 ≤ (enc a.Q).size * 5
    simp only [size_enc_nat]
    omega
  obtain ⟨C, total⟩ := ((((hs₁.add (.const 1)).mul hs₂).add hs₃).pull_of_size (fun a => a) small).exists_le_pow
    fun a => (Nat.le_add_left 2 _).trans a.length
  refine ⟨C, fun {n ℓ d m S r} p x T pos gap length hard large => by_contra fun none => ?_⟩
  -- If it has none, then the table and the solver together unmask every copy.
  let a : SolverBudget F := ⟨n, p.k, r, 2 ^ m, length, p.short, gap, p.table⟩
  obtain ⟨L, contains, unrefuted, lists, hlists, right⟩ := table a (ofGenerator x) (S + s₁ a)
  obtain ⟨plan, scripts, size, few, short, unmasks⟩ := exists_advice_of_isEmpty F p (by grind)
    ⟨fun φ => none ⟨φ.mono (Nat.le_add_right S (s₁ a)) le_rfl⟩⟩
    (tests a _ _ (Nat.le_add_left _ _) ((div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two pos.ne'))) contains unrefuted
  refine (hard.lt_size (hlists.share (solver a (ofGenerator x) plan scripts size few short)) fun x' h copy => ?_).not_ge ?_
  · rw [right x' h copy, copy]
    exact unmasks h
  · grw [← large, Nat.cast_le, ← show _ ≤ (2 ^ m) ^ C from total a, mul_add _ _ (s₃ a),
      ← Nat.le_mul_of_pos_left (s₃ a) (by positivity), show S + s₁ a + 1 ≤ (S + 1) * (s₁ a + 1) by nlinarith]
    exact le_of_eq (by ring)

/-- Rounding a gap down to a power of two costs a factor 4 in `1 / γ²`. -/
theorem exists_dyadic_gap {γ : ℝ} (pos : 0 < γ) (le : γ ≤ 1) : ∃ r : ℕ, 0 < r ∧ 1 / 2 ^ r ≤ γ ∧ 4 ^ r ≤ 4 / γ ^ 2 := by
  obtain ⟨r, lower, upper⟩ := exists_nat_pow_near (one_le_one_div pos le) one_lt_two
  refine ⟨r + 1, r.succ_pos, (one_div_le (by positivity) pos).2 upper.le, ?_⟩
  calc _ = (4 : ℝ) * (2 ^ r) ^ 2 := by rw [pow_right_comm]; ring
    _ ≤ _ := by grw [lower, one_div_pow, mul_one_div]

/-- **An exponentially hard code has a false symmetry,** on a small multiple of `n / log n` columns, against circuits whose
size `S` and gap `γ` keep `S / γ²` below the hardness. -/
theorem eventually_falseSymmetry {c c' : ℝ} (less : c' < c) :
    ∃ (ℓ : ℕ) (α : ℝ), 0 < α ∧ ∀ᶠ n : ℕ in atTop, ∀ x : Mat F n, Hard x (2 ^ (c * n)) →
      ∀ (d S : ℕ) (γ : ℝ), d * Real.logb 2 n ≤ α * n → 0 < γ → γ ≤ 1 → (S + 1) / γ ^ 2 ≤ 2 ^ (c' * n) →
        Nonempty (FalseSymmetry (ofGenerator x : Code F n) ℓ d S γ) := by
  classical
  obtain ⟨C, symmetry⟩ := falseSymmetry_of_hard F
  -- The last classes have `n / A` points, so few that the polynomial in `2^(n/A)` fits between the two exponents.
  obtain ⟨δ, δ_pos, rfl⟩ : ∃ δ : ℝ, 0 < δ ∧ c = c' + 2 * δ := ⟨(c - c') / 2, by linarith, by ring⟩
  obtain ⟨A, hA⟩ := exists_nat_gt (C / δ)
  have A_pos : 0 < A := Nat.cast_pos.1 (hA.trans_le' (by positivity))
  have polynomial (n : ℕ) : ((2 : ℝ) ^ (n / A)) ^ C ≤ 2 ^ (δ * n) := by
    grw [← pow_mul, ← Real.rpow_natCast, Real.rpow_le_rpow_left_iff one_lt_two, Nat.cast_mul, Nat.cast_div_le,
      (div_lt_iff₀ δ_pos).1 hA]
    exact le_of_eq (by field)
  have large : ∀ᶠ n : ℕ in atTop, 2 ≤ δ * n ∧ n + 2 ≤ 2 ^ (n / A) ∧ c' * n + 2 ≤ 2 ^ (n / A) := by growth
  obtain ⟨ℓ, α, α_pos, parameters⟩ := eventually_solverParameters (Fintype.card_pos (α := Fˣ)) A_pos
  refine ⟨ℓ, α, α_pos, ?_⟩
  filter_upwards [parameters, large] with n parameters ⟨spare, length, room⟩ x hard d S γ hd γ_pos γ_le budget
  obtain ⟨p⟩ := parameters d hd (Point F n) (by simp)
  obtain ⟨r, r_pos, below, cost⟩ := exists_dyadic_gap γ_pos γ_le
  have rounded : (S + 1 : ℝ) * 4 ^ r ≤ 2 ^ (c' * n + 2) := by
    grw [cost, Real.rpow_add two_pos, ← budget, Real.rpow_two]
    exact le_of_eq (by ring)
  have exponent : r ≤ c' * n + 2 := by
    grw [← Real.rpow_le_rpow_left_iff one_lt_two, ← rounded, ← S.cast_nonneg (α := ℝ), Real.rpow_natCast, zero_add, one_mul]
    bound
  obtain ⟨φ⟩ := symmetry (S := S) p r_pos (mod_cast exponent.trans room) length hard <| by
    push_cast
    grw [rounded, polynomial, ← Real.rpow_add two_pos, Real.rpow_le_rpow_left_iff one_lt_two]
    linarith
  exact ⟨φ.mono le_rfl below⟩

end AnyHardCode
