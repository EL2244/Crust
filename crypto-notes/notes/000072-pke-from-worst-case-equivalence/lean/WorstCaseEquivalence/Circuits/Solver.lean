import WorstCaseEquivalence.Circuits.Calculus
import WorstCaseEquivalence.Scheme.Efficiency
import WorstCaseEquivalence.Solver.Round

/-!
# The solver as a circuit (Section 10)

Each round has one block that calls the test, followed by one block for each guess of the search. The blocks of the search do not
call the test, and they pass on only a coset and two subspaces. So `B(n, q)` is added to the cost of the attacker, and does not
multiply it.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography Equiv PermGroups

/-! ## Permutations on wires -/

instance {n : ℕ} : Coded (Idx (Perm (Fin n))) := inferInstanceAs (Coded (Idx (Fin n → Fin n)))

theorem pspace_perm {α : Type} {e : α → Tree} {n : α → ℕ} (hn : PTime e n) : PSpace e fun a => Perm (Fin (n a)) :=
  have tables : PSpace e fun a => Fin (n a) → Fin (n a) := .arrow (.fin hn) (pspace_fin hn)
  ⟨tables.idx, PTime.pull tables.read (fun p : Σ a, Perm (Fin (n a)) × Idx (Perm (Fin (n a))) => ⟨p.1, p.2.1, p.2.2⟩) .self,
    PTime.pull tables.write (fun p : Σ a, Perm (Fin (n a)) => ⟨p.1, p.2⟩) .self⟩

/-! ## The circuit -/

/-- The input of the circuit: two codes, and generators of a group. -/
abbrev CodesAndGroup (K : GivenField) (n : ℕ) : Type := TwoCodes K n × (Fin (n ^ 2) → Perm (Fin n))

section Blocks
variable {α : Type} {e : α → Tree} {n S u : α → ℕ} {K : α → GivenField} {M : α → CircuitModel} {T : ∀ a, Test (n a)}

theorem pspace_codesAndGroup (hn : PTime e n) (hK : PTime e K) : PSpace e fun a => CodesAndGroup (K a) (n a) :=
  have matrices := pspace_matrix (.fin hn) (.fin hn) (pspace_givenField hK)
  (matrices.prod matrices).prod (.arrow (by ptime) (pspace_perm hn))

section Wires
variable [∀ a, Bits (Coset (n a))] [∀ a, Coded (Idx (Coset (n a)))] [∀ a, Bits (LinearCode (𝔽 (K a).q) (Fin (n a)))]
  [∀ a, Coded (Idx (LinearCode (𝔽 (K a).q) (Fin (n a))))]

/-- The block that calls the test. -/
theorem exists_test_block (iso : PIsomorphisms e n) (hn : PTime e n) (hu : PTime e u) (hK : PTime e K)
    (hT : PCircuit e M (fun _ => 0) T) (cosets : PSpace e fun a => Coset (n a))
    (tasks : PSpace e fun a => SearchTask (𝔽 (K a).q) (n a)) :
    ∃ (n₀ : ℕ) (prepare : ∀ a, CodesAndGroup (K a) (n a) × Coset (n a) → Law (SearchTask (𝔽 (K a).q) (n a))),
      PCircuit e M (fun _ => 0) prepare ∧ ∀ a, Standing n₀ (K a).q (u a) (T a) → ∀ x G,
        1 - 1 / 2 ^ n a ≤ (solveBy (fun 𝒞 => (prepare a (x, 𝒞)).map (search (κ₀ (n a) (K a).q))) x.1 G).pr (x.1.IsAnswer G) := by
  have field := pfield_givenField hK
  have short := field.add.bounded
  obtain ⟨ideal, n₀, hideal, progress⟩ := exists_round (e := ext e fun a => CodesAndGroup (K a) (n a) × Coset (n a))
    (𝒞 := fun p => p.2.2) (C := fun p => .ofGenerator p.2.1.1.1) (C' := fun p => .ofGenerator p.2.1.1.2)
    (iso.pull _ ptree_ext) hn.weaken hu.weaken hK.weaken (by ptime) (by ptime) (by ptime)
  obtain ⟨prepare, hprepare, close⟩ := hideal.exists_circuit (ι := fun a => Trial (n a) (u a)) (precision := fun a => 3 * n a)
    (Y := fun a => SearchTask (𝔽 (K a).q) (n a)) hT (by ptime) (by polytime)
    (pspace_matrix (by polytime) (by polytime) (pspace_zmod (Scheme.ptime_modulus hn))) (.prod (by polytime) (.cosets (.fin hn)))
    ((pspace_codesAndGroup hn hK).prod cosets) tasks
  exact ⟨n₀, prepare, hprepare, fun a standing x G => solveBy_correct_of_close
    (fun 𝒞 => (close a (x, 𝒞)).map _) fun 𝒞 => progress ⟨a, x, 𝒞⟩ (T a) standing⟩

/-- The search has one block for each guess. -/
theorem pcircuit_search (iso : PIsomorphisms e n) (hn : PTime e n) (hK : PTime e K) (cosets : PSpace e fun a => Coset (n a))
    (tasks : PSpace e fun a => SearchTask (𝔽 (K a).q) (n a)) : PCircuit e M (fun a => searchSize (n a) (K a).q)
      fun a (task : SearchTask (𝔽 (K a).q) (n a)) => .pure (search (κ₀ (n a) (K a).q) task) :=
  have hF := pfield_primeField (btime_characteristic hK)
  (PCircuit.loop (fun a => sorted (guesses (n a) (κ₀ (n a) (K a).q))) (step := fun _ => tryGuess)
    (.subtypeMk (.emptyCoset (.fin hn)))
    (ptime_tryGuess (by ptime) (by ptime) (by ptime) (by ptime) (by ptime) (by ptime)) tasks cosets (by ptime)).mono
    fun _ => ((length_sorted _).trans (card_guesses _ _)).le

omit [∀ a, Bits (LinearCode (𝔽 (K a).q) (Fin (n a)))] [∀ a, Coded (Idx (LinearCode (𝔽 (K a).q) (Fin (n a))))] in
/-- The solver is `n²` rounds and a check. -/
theorem pcircuit_solveBy {w : α → ℕ} {round : ∀ a, CodesAndGroup (K a) (n a) × Coset (n a) → Law (Coset (n a))} (hn : PTime e n)
    (hK : PTime e K) (cosets : PSpace e fun a => Coset (n a)) (hround : PCircuit e M w round) :
    PCircuit e M w fun a (x : CodesAndGroup (K a) (n a)) => solveBy (fun 𝒞 => round a (x, 𝒞)) x.1 (.closure (Set.range x.2)) := by
  have inputs := pspace_codesAndGroup hn hK
  have group : PTime (ext e fun a => CodesAndGroup (K a) (n a)) fun p => Subgroup.closure (Set.range p.2.2) :=
    .congr (f := fun p => Subgroup.closure ↑(Finset.univ.image p.2.2)) (by ptime) (by simp)
  have group' : PTime (ext e fun a => CodesAndGroup (K a) (n a) × Coset (n a)) fun p => Subgroup.closure (Set.range p.2.1.2) :=
    group⟪fun p => ⟨p.1, p.2.1⟩⟫
  have check := PCircuit.pure (e := e) (M := M) (w := w)
    (fun a (p : CodesAndGroup (K a) (n a) × Coset (n a)) => finalAnswer p.1.1 (.closure (Set.range p.1.2)) p.2)
    (by have := pfield_givenField hK; ptime) (inputs.prod cosets) (pspace_option (pspace_perm hn))
  have rounds := PCircuit.rounds
    (start := fun a (x : CodesAndGroup (K a) (n a)) => ⟨Subgroup.closure (Set.range x.2), isCoset_coe _⟩)
    (hn.pbound.pow 2) (.subtypeMk group.coeSubgroup) hround inputs cosets
  exact (rounds.andThen check inputs cosets).congr fun _ _ => by rw [solveBy, Law.map]

end Wires

/-- The size of the solver is `(S + 1) * (u ^ c + 1) + B(n, q)` times a polynomial in any code `e` that is long enough for Babai's
algorithm. -/
theorem exists_solver_pcircuit (iso : PIsomorphisms e n) (hn : PTime e n) (hK : PTime e K) (hT : ∀ a, (M a).Has (T a) (S a)) :
    ∃ (c n₀ : ℕ) (solver : ∀ a, CodesAndGroup (K a) (n a) → Law (Option (Perm (Fin (n a))))),
      PCircuit e M (fun a => (S a + 1) * (u a ^ c + 1) + searchSize (n a) (K a).q) solver ∧ ∀ a, Standing n₀ (K a).q (u a) (T a) →
        ∀ x, 1 - 1 / 2 ^ n a ≤ (solver a x).pr (x.1.IsAnswer (.closure (Set.range x.2))) := by
  -- What the blocks pass on is short, whatever the size of the test.
  obtain ⟨_, _, cosets⟩ := exists_wires (Bounded.cosets (.fin hn))
  obtain ⟨_, _, subspaces⟩ := exists_wires (bounded_subspaces (pfield_primeField (btime_characteristic hK)) (.fin hn))
  have tasks := cosets.prod (subspaces.prod subspaces)
  -- Only the block that calls the test is given time polynomial in `u`. It is counted in units of the size of the test.
  have longer : PTree (fun a => .node (e a) (enc (u a, 0))) e := PTree.self.fst
  have sizes : PTime (fun a => .node (e a) (enc (u a, 0))) fun a => (u a, 0) := PTree.self.snd
  obtain ⟨n₀, prepare, hprepare, correct⟩ := exists_test_block (n := n) (K := K) (M := fun a => (M a).inUnits (S a)) (T := T)
    (iso.pull id longer) (hn.pull id longer) sizes.fst (hK.pull id longer)
    ⟨_, .const 1, fun a => (M a).mono (hT a) (by simp)⟩ (cosets.pull id longer) (tasks.pull id longer)
  obtain ⟨c, s, hs, has⟩ := hprepare.exists_weight
  have hprepare : PCircuit e M (fun a => (S a + 1) * (u a ^ c + 1)) prepare :=
    ⟨s, hs, fun a => (M a).mono (has a) (by dsimp only; rw [add_zero]; nlinarith [Nat.zero_le (s a)])⟩
  exact ⟨c, n₀, _, pcircuit_solveBy hn hK cosets <| (hprepare.mono fun _ => Nat.le_add_right ..).bind
    ((pcircuit_search iso hn hK cosets tasks).mono fun _ => Nat.le_add_left ..) tasks, fun a standing x => correct a standing x _⟩

end Blocks

/-! ## Its size -/

/-- The circuits that can be built in every model in which the test `T` has size `S`. -/
def CircuitModel.withTest {n : ℕ} (T : Test n) (S : ℕ) : CircuitModel where
  Has f s := ∀ M : CircuitModel, M.Has T S → M.Has f s
  mono h le M hT := M.mono (h M hT) le
  ofClassical h M _ := M.ofClassical h
  bind hf hg M hT := M.bind (hf M hT) (hg M hT)
  andThen hf hg M hT := M.andThen (hf M hT) (hg M hT)
  copies ι _ h M hT := M.copies ι (h M hT)

/-- Everything that the circuit depends on. -/
private structure Setting where
  (n S u : ℕ)
  K : GivenField
  T : Test n

/-- **The counterpart of Theorem 5.1 for circuits.** A test of size `S` with bias `1 / u` gives a solver whose size is `S` times
a polynomial in `u`, plus `B(n, q)`, up to a factor that is quasi-polynomial in `n` and polynomial in `log |K|`. -/
theorem exists_solver_circuit (babai : Babai) : ∃ c n₀ : ℕ, ∀ (M : CircuitModel) (n : ℕ) (K : GivenField) (T : Test n) (S u : ℕ),
    n₀ ≤ n → n < K.q → 0 < u → u ≤ 2 ^ n → Separates T (1 / u) → M.Has T S →
    ∃ solver : TwoCodes K n × (Fin (n ^ 2) → Perm (Fin n)) → Law (Option (Perm (Fin n))),
      M.Has solver (((S + 1) * u ^ c + searchSize n K.q) * (2 ^ Nat.log 2 n ^ c + Nat.log 2 (Nat.card K)) ^ c) ∧
      ∀ I generators, 1 - 1 / 2 ^ n ≤ (solver (I, generators)).pr (I.IsAnswer (.closure (Set.range generators))) := by
  obtain ⟨c₁, pos, iso⟩ := babai.matches_features
  -- The code consists of the length, the field and the time for Babai's algorithm. It is polynomial in `unit`.
  let e (a : Setting) := enc (a.n, a.K, 2 ^ Nat.log 2 a.n ^ c₁)
  let unit (a : Setting) := 2 ^ Nat.log 2 a.n ^ c₁ + Nat.log 2 (Nat.card a.K)
  have all : PTime e fun a => (a.n, a.K, 2 ^ Nat.log 2 a.n ^ c₁) := PTree.self
  obtain ⟨c₂, n₀, solver, ⟨s, hs, has⟩, correct⟩ := exists_solver_pcircuit (M := fun a : Setting => .withTest a.T a.S) (T := (·.T))
    (S := (·.S)) (u := (·.u)) (iso all.fst all.snd.snd.pbound) all.fst all.snd.fst fun _ _ h => h
  have short : PBound (fun a => enc (unit a)) fun a => (e a).size := by
    obtain ⟨c, field⟩ := GivenField.exists_size_le
    have self : PBound (fun a => enc (unit a)) unit := PTime.pbound PTree.self
    refine (((self.add (.const 2)).pow c).add ((PBound.const 10).mul self)).of_le fun a => ?_
    have := (field a.K).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_left _ (2 ^ Nat.log 2 a.n ^ c₁)) 2) c)
    have := Nat.lt_pow_succ_log_self one_lt_two a.n
    have := Nat.pow_le_pow_right two_pos (Nat.le_self_pow pos.ne' (Nat.log 2 a.n))
    show (enc a.n).size + ((enc a.K).size + (enc (2 ^ Nat.log 2 a.n ^ c₁)).size + 1) + 1 ≤ _
    simp only [size_enc_nat, unit]
    omega
  obtain ⟨c₃, le⟩ := ((PBound.const 3).mul (hs.pull_of_size id short)).exists_le_pow fun a =>
    Nat.add_le_add Nat.one_le_two_pow <| Nat.log_pos one_lt_two <|
      a.K.prime.out.two_le.trans ((Nat.le_self_pow a.K.natDegree_pos.ne' _).trans_eq a.K.card.symm)
  refine ⟨c₁ + c₂ + c₃, max n₀ 2, fun M n K T S u large characteristic u_pos u_le separates hT => ⟨solver ⟨n, S, u, K, T⟩,
    M.mono (has _ M hT) ?_, fun I generators =>
      correct ⟨n, S, u, K, T⟩ ⟨le_of_max_le_left large, characteristic, u_pos, u_le, separates⟩ (I, generators)⟩⟩
  have log_pos := Nat.log_pos one_lt_two (le_of_max_le_right large)
  have := Nat.le_mul_of_pos_right (S + 1) (Nat.pow_pos (n := c₂) u_pos)
  calc ((S + 1) * (u ^ c₂ + 1) + searchSize n K.q + 1) * s ⟨n, S, u, K, T⟩
      ≤ ((S + 1) * u ^ c₂ + searchSize n K.q) * (3 * s ⟨n, S, u, K, T⟩) := by
        rw [← mul_assoc, mul_add_one]
        exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := Nat.mul_le_mul (by gcongr <;> omega) <| (le _).trans <|
      (Nat.pow_le_pow_right (Nat.add_pos_left (Nat.two_pow_pos _) _) (Nat.le_add_left c₃ (c₁ + c₂))).trans <|
        Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right log_pos (by omega))) _) _

end WorstCaseEquivalence
