import RandomWiring.Comparison.SignClasses

/-!
# A long path can produce every pair (Step 3 of Lemma 11.2)

Each node on a path applies a translation of our choice to the pair, and then a fixed bijection. So the set of the pairs
that can be obtained grows, until it stays the same size for two nodes. It is then invariant under the even permutations
before and after a shear, and hence a whole sign class.
-/

noncomputable section
namespace RandomWiring
open Equiv Equiv.Perm Pointwise

variable {F : Type} [Words F] {a : ℕ} (S : Perm F) (M : Matrix (Fin a) (Fin a) F) (i j : Fin a)

/-- The paper's `λ`, for a node that is passed from input `j` to output `i`. -/
def shearFactor : F := 1 + (M i j * M⁻¹ j i)⁻¹

/-- The pair at the next input on the path, if the pair at input `j` is `P` and there is no translation. -/
def passNode (P : Pair F) : Pair F := (S * scaling (M i j)) • Pair.shear (shearFactor M i j) P

/-- A node that is passed from input `j` to output `i` can turn the pair `P` into `Q`. -/
def Passes (P Q : Pair F) : Prop := ∃ d : F, Q = passNode S M i j (Equiv.addRight d • P)

/-- The pairs into which one node can turn those of `A`. -/
def nextPairs (A : Set (Pair F)) : Set (Pair F) := {Q | ∃ P ∈ A, Passes S M i j P Q}

variable {S M i j} {A : Set (Pair F)} {ε : ℤˣ} {P Q : Pair F}

theorem shearFactor_ne_one (mds : IsMDS M) : shearFactor M i j ≠ 1 := by
  simp [shearFactor, mds.ne_zero i j, mds.inv_ne_zero j i]

theorem passNode_injective (mds : IsMDS M) : Function.Injective (passNode S M i j) :=
  (MulAction.injective _).comp (Pair.shear_injective (shearFactor_ne_one mds))

theorem inClass_passNode (admissible : Admissible S M) : (passNode S M i j P).InClass (sign S * ε) ↔ P.InClass ε := by
  rw [← Pair.inClass_shear (ε := ε) admissible (shearFactor_ne_one (i := i) (j := j) admissible.mds),
    ← Pair.inClass_smul (ε := ε) (g := S * scaling (M i j)), Perm.sign_mul, sign_scaling, mul_one, passNode]

theorem passes_passNode (P : Pair F) : Passes S M i j P (passNode S M i j P) :=
  ⟨0, by rw [addRight_zero, one_smul]⟩

theorem image_subset_nextPairs : passNode S M i j '' A ⊆ nextPairs S M i j A := by
  rintro _ ⟨P, mem, rfl⟩
  exact ⟨P, mem, passes_passNode P⟩

theorem ncard_le_nextPairs (mds : IsMDS M) (A : Set (Pair F)) : A.ncard ≤ (nextPairs S M i j A).ncard :=
  (Set.ncard_image_of_injective A (passNode_injective mds)).ge.trans (Set.ncard_le_ncard image_subset_nextPairs)

/-- If the set does not grow, then the choice of the translation makes no difference. -/
theorem nextPairs_eq_image (mds : IsMDS M) (stalls : (nextPairs S M i j A).ncard ≤ A.ncard) :
    passNode S M i j '' A = nextPairs S M i j A :=
  Set.eq_of_subset_of_ncard_le image_subset_nextPairs
    (stalls.trans (Set.ncard_image_of_injective A (passNode_injective mds)).ge)

/-- The choice of the translation makes the next set invariant under the conjugates of the translations. -/
theorem conjugate_mem_nextPairs (mds : IsMDS M) (e : F) (mem : Q ∈ nextPairs S M i j A) :
    (S * Equiv.addRight e * S⁻¹) • Q ∈ nextPairs S M i j A := by
  obtain ⟨P, mem, d, rfl⟩ := mem
  refine ⟨P, mem, d + (M i j)⁻¹ * e, funext fun B => Equiv.ext fun u => ?_⟩
  have nonzero := mds.ne_zero i j
  simp only [passNode, Pi.smul_apply, smul_eq_mul, Perm.mul_apply, Pair.shear_apply, coe_addRight, Perm.coe_inv,
    symm_apply_apply, scaling_apply nonzero]
  congr 1
  grind

/-- If the set after a node does not grow at the next one, then it is invariant under the even permutations. -/
theorem evenInvariant_of_stalls (admissible : Admissible S M)
    (stalls : (nextPairs S M i j (nextPairs S M i j A)).ncard ≤ (nextPairs S M i j A).ncard) :
    EvenInvariant (nextPairs S M i j A) := by
  rw [EvenInvariant, ← admissible.alternating, Subgroup.closure_le]
  refine fun g generator => (MulAction.mem_stabilizer_set' (Set.toFinite _)).2 fun P mem => ?_
  obtain ⟨d, rfl⟩ | ⟨d, rfl⟩ := generator
  · obtain ⟨Q, mem, same⟩ := (nextPairs_eq_image admissible.mds stalls).superset ⟨P, mem, d, rfl⟩
    exact passNode_injective admissible.mds same ▸ mem
  · exact conjugate_mem_nextPairs admissible.mds d mem

/-- After enough non-reciprocal nodes, one pair has spread over a whole sign class. -/
theorem exists_nodes_fill (admissible : Admissible S M) (nonReciprocal : M i j * M⁻¹ j i ≠ 1) :
    ∃ n, ∀ ε (P Q : Pair F), P.InClass ε → Q.InClass (sign S ^ n * ε) → Q ∈ (nextPairs S M i j)^[n] {P} := by
  refine ⟨2 * (Nat.card (Pair F) + 1) + 1, fun ε P Q hP => ?_⟩
  let A (n : ℕ) := (nextPairs S M i j)^[n] {P}
  have succ (n) : A (n + 1) = nextPairs S M i j (A n) := Function.iterate_succ_apply' ..
  let Full (n : ℕ) := ∀ Q : Pair F, Q.InClass (sign S ^ n * ε) → Q ∈ A n
  have class_succ (n) (R : Pair F) : (passNode S M i j R).InClass (sign S ^ (n + 1) * ε) ↔
      R.InClass (sign S ^ n * ε) := by rw [pow_succ', mul_assoc, inClass_passNode admissible]
  have stays_full (n) (full : Full n) : Full (n + 1) := fun R hR => by
    obtain ⟨R, rfl⟩ :=
      Finite.injective_iff_surjective.1 (passNode_injective (S := S) (i := i) (j := j) admissible.mds) R
    exact (succ n).superset ⟨R, full R ((class_succ n R).1 hR), passes_passNode R⟩
  have meets (n) : ∃ R ∈ A n, R.InClass (sign S ^ n * ε) := by
    induction n with
    | zero => exact ⟨P, rfl, by simpa using hP⟩
    | succ n ih =>
      obtain ⟨R, mem, hR⟩ := ih
      exact ⟨_, (succ n).superset ⟨R, mem, passes_passNode R⟩, (class_succ n R).2 hR⟩
  -- If the set stays the same size for two nodes, then Lemma 11.3 applies.
  have full_of_stalls (n) (stalls : (A (n + 3)).ncard ≤ (A (n + 1)).ncard) : Full (n + 1) := by
    rw [succ (n + 2), succ (n + 1), succ n] at stalls
    have first := (ncard_le_nextPairs admissible.mds _).trans stalls
    have second := evenInvariant_of_stalls admissible (stalls.trans (ncard_le_nextPairs admissible.mds _))
    rw [← nextPairs_eq_image admissible.mds first] at second
    have twice : TwiceInvariant (shearFactor M i j) (nextPairs S M i j (A n)) :=
      { eight_le := admissible.eight_le
        ne_zero := fun zero => nonReciprocal (inv_eq_one.1 (CharTwo.add_eq_zero.1 zero).symm)
        ne_one := shearFactor_ne_one admissible.mds
        before := evenInvariant_of_stalls admissible first
        after := .of_smul (g := S * scaling (M i j)) (by rwa [← Set.image_smul, Set.image_image]) }
    obtain ⟨R, mem, hR⟩ := meets (n + 1)
    rw [← succ] at twice
    exact fun _ => twice.mem_of_inClass mem hR
  have progress (k) : Full (2 * k + 1) ∨ k ≤ (A (2 * k + 1)).ncard := by
    induction k with
    | zero => exact .inr (Nat.zero_le _)
    | succ k ih =>
      by_cases full : Full (2 * k + 1)
      · exact .inl (stays_full _ (stays_full _ full))
      · exact .inr ((ih.resolve_left full).trans_lt (not_le.1 (mt (full_of_stalls _) full)))
  exact (progress _).resolve_right (not_le.2 (Nat.lt_succ_of_le (Set.ncard_le_card _))) Q

/-- A path whose last `n` nodes are non-reciprocal can turn a pair into any pair of the right sign. Its node number
`k = 1, …, K - 1` is passed from `input k` to `output k`, and has the pair `pairs k` at that input. -/
theorem long_path_reaches_all (admissible : Admissible S M) (nonReciprocal : M i j * M⁻¹ j i ≠ 1) :
    ∃ n, ∀ (K : ℕ) (input output : ℕ → Fin a), n < K → (∀ k, K ≤ k + n → k < K → input k = j ∧ output k = i) →
      ∀ P Q : Pair F, P.InClass (sign S) → Q.InClass (sign S ^ K) → ∃ pairs : ℕ → Pair F,
        pairs 1 = P ∧ pairs K = Q ∧ ∀ k, 0 < k → k < K → Passes S M (output k) (input k) (pairs k) (pairs (k + 1)) := by
  obtain ⟨n, fills⟩ := exists_nodes_fill admissible nonReciprocal
  refine ⟨n, fun K input output long route P Q hP hQ => ?_⟩
  let Reached (K : ℕ) (Q : Pair F) := ∃ pairs : ℕ → Pair F,
    pairs 1 = P ∧ pairs K = Q ∧ ∀ k, 0 < k → k < K → Passes S M (output k) (input k) (pairs k) (pairs (k + 1))
  have extend {k R R'} (pos : 0 < k) (reached : Reached k R) (passes : Passes S M (output k) (input k) R R') :
      Reached (k + 1) R' := by
    obtain ⟨pairs, first, rfl, steps⟩ := reached
    refine ⟨fun l => if l ≤ k then pairs l else R', (ite_eq_left pos).trans first, ite_eq_right (by omega), fun l pos lt => ?_⟩
    obtain earlier | rfl : l < k ∨ l = k := by omega
    · simpa only [ite_eq_left earlier.le, ite_eq_left (show l + 1 ≤ k from earlier)] using steps l pos earlier
    · simpa using passes
  -- The first nodes are passed in any way.
  have start (k) : ∃ R, Reached (k + 1) R ∧ R.InClass (sign S ^ (k + 1)) := by
    induction k with
    | zero => exact ⟨P, ⟨fun _ => P, rfl, rfl, by omega⟩, by simpa using hP⟩
    | succ k ih =>
      obtain ⟨R, reached, hR⟩ := ih
      exact ⟨_, extend k.succ_pos reached (passes_passNode R), by rwa [pow_succ', inClass_passNode admissible]⟩
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 + n := ⟨K - n - 1, by omega⟩
  obtain ⟨R, reached, hR⟩ := start k
  have rest (l) (le : l ≤ n) : ∀ R' ∈ (nextPairs S M i j)^[l] {R}, Reached (k + 1 + l) R' := by
    induction l with
    | zero => rintro _ rfl; exact reached
    | succ l ih =>
      rw [Function.iterate_succ_apply']
      rintro R'' ⟨R', mem, passes⟩
      obtain ⟨enters, leaves⟩ := route (k + 1 + l) (by omega) (by omega)
      exact extend (k := k + 1 + l) (by omega) (ih (by omega) R' mem) (by rwa [enters, leaves])
  exact rest n le_rfl Q (fills _ R Q hR (by rwa [← pow_add, add_comm n]))

end RandomWiring
