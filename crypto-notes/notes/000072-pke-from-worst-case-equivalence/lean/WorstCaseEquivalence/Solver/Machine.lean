import WorstCaseEquivalence.Statements
import WorstCaseEquivalence.Background.Threshold
import WorstCaseEquivalence.Solver.Round

/-!
# The solver as a Turing machine (Theorem 5.1)

The input is padded to the length of the time for Babai's algorithm plus the number of guesses. Then every step takes polynomial
time.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography Equiv Filter Finset PermGroups Shared

variable {α : Type} {e : α → Tree} {n q κ : α → ℕ}

theorem guesses_succ (n κ : ℕ) : guesses n (κ + 1) = insert ∅ ((guesses n κ).biUnion fun I => univ.image fun i => insert i I) := by
  ext I
  simp only [guesses, mem_filter, mem_univ, true_and, mem_insert, mem_biUnion, mem_image]
  refine ⟨fun le => I.eq_empty_or_nonempty.imp_right fun ⟨i, hi⟩ => ⟨I.erase i, by simpa [hi] using le, i, insert_erase hi⟩, ?_⟩
  rintro (rfl | ⟨J, le, i, rfl⟩)
  · simp
  · exact (card_insert_le i J).trans (Nat.succ_le_succ le)

/-- The guesses can be listed in time polynomial in their number. -/
theorem ptime_guesses (hn : PTime e n) (hκ : PTime e κ) (few : PBound e fun a => #(guesses (n a) (κ a))) :
    PTime e fun a => guesses (n a) (κ a) :=
  PTime.recursion (σ := fun a => guesses (n a)) (fun _ _ s => insert ∅ (s.biUnion fun I => univ.image fun i => insert i I))
    (fun a => guesses_succ (n a)) (.finset_card_le few (by ptime))
    (fun a i le => card_le_card fun I hI => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hI).2.trans le⟩) hκ
    (.congr (f := fun _ => {∅}) (by ptime) fun a => by ext; simp [guesses]) (by ptime)

theorem ptime_κ₀ [∀ a, Fact (q a).Prime] (hn : PTime e n) (hq : BTime e q) : PTime e fun a => κ₀ (n a) (q a) := by
  refine .congr (f := fun a => Nat.log (q a) (n a ^ (34 * n a))) (hq.log (by polytime)) fun a => eq_of_forall_le_iff fun κ => ?_
  have one_lt := (Fact.out : (q a).Prime).one_lt
  rw [le_κ₀_iff one_lt, Nat.le_log_iff_pow_le one_lt (by simp)]

/-- A machine that takes polynomial time on padded inputs can do the padding itself. It tosses at least `T x` coins, which gives it
the time to do so. -/
theorem randomizedTimeIn_of_padded {X : Type} [Coded X] {Y : X → Type} [∀ x, Coded (Y x)] {T : X → ℕ} {f : ∀ x, Law (Y x)}
    (hT : BTime enc T) (h : PSample (paddedBy T) f) : RandomizedTimeIn T f := by
  obtain ⟨r, run, hr, hrun, eq⟩ := h
  have bound := PTime.paddedBy_bound T
  refine ⟨fun x => r x + T x, fun x ρ => run x fun i => ρ ⟨i, Nat.lt_add_right _ i.2⟩,
    (polyTimeIn_iff_ptime (.leBinary (hT.pull Prod.fst PTree.self.fst) (by polytime))).2 (by ptime), PTime.polyTime ?_, fun x => ?_⟩
  · have input : PTime enc fun p : Σ x, Str (r x + T x) => p.1 := by ptime
    have coins : PTime enc fun p : Σ x, Str (r x + T x) => p.2 := by ptime
    have padded : PTree enc fun p : Σ x, Str (r x + T x) => paddedBy T p.1 :=
      input.pair ((hT.pull _ input).ptime ((PTime.of_listed_fin coins.listed).pbound.of_le fun _ => Nat.le_add_left ..))
    have := hr.pull _ padded
    exact hrun.substAlong _ padded (by ptime)
  · rw [eq, law, ← law_coordinates (Ω := F2) (Fin.castAdd_injective (r x) (T x))]
    rfl

/-- **The solver as a Turing machine,** for a test that takes time polynomial in `n` and in a string `z`. -/
theorem exists_solver_machine (babai : Babai) : ∃ (time : ℕ → ℕ) (n₀ : ℕ), QuasiPolyBounded time ∧
    ∀ T : ∀ p : ℕ × List Bool, Test p.1, (PApprox (ext enc fun p : ℕ × List Bool => KeyMatrix p.1) fun p => T p.1 p.2) →
    ∃ solver : ∀ x : SolverInput, Law (Option (Perm (Fin x.1))),
      RandomizedTimeIn (fun ⟨n, K, _⟩ => time n + searchSize n K.q) solver ∧
      ∀ (n u : ℕ) (K : GivenField) z, Standing n₀ K.q u (T (n, z)) → ∀ I generators,
        1 - 1 / 2 ^ n ≤ (solver ⟨n, K, I, generators, u, z⟩).pr (I.IsAnswer (.closure {g | g ∈ generators})) := by
  obtain ⟨c, -, iso⟩ := babai.matches_features
  obtain ⟨e, eq⟩ : ∃ e, e = paddedBy fun x : SolverInput => 2 ^ Nat.log 2 x.1 ^ c + searchSize x.1 x.2.1.q := ⟨_, rfl⟩
  have input : PTime e fun x => x := eq ▸ PTime.paddedBy_self
  have time : PBound e fun x => 2 ^ Nat.log 2 x.1 ^ c + searchSize x.1 x.2.1.q := eq ▸ (PTime.paddedBy_bound _).pbound
  have hn := input.sigmaFst
  have hK := input.sigmaSnd.sigmaFst
  have rest := input.sigmaSnd.sigmaSnd
  have hu := rest.snd.snd.fst
  have field := pfield_givenField hK
  have hF := pfield_primeField (btime_characteristic hK)
  have cosets : Bounded e fun x => Coset x.1 := .cosets (.fin hn)
  replace iso := iso hn (time.of_le fun _ => Nat.le_add_right ..)
  have hguesses := ptime_guesses hn (ptime_κ₀ hn (btime_characteristic hK))
    (time.of_le fun _ => (card_guesses _ _).trans_le (Nat.le_add_left ..))
  obtain ⟨ideal, n₀, hideal, progress⟩ := exists_round (e := ext e fun x => Coset x.1) (𝒞 := fun p => p.2)
    (C := fun p => .ofGenerator p.1.2.2.1.1) (C' := fun p => .ofGenerator p.1.2.2.1.2) (iso.pull _ ptree_ext) hn.weaken
    hu.weaken hK.weaken PTime.var (ptime_ofGenerator field rest.fst.fst).weaken (ptime_ofGenerator field rest.fst.snd).weaken
  refine ⟨fun n => 2 ^ Nat.log 2 n ^ c, n₀, ⟨c, fun _ => Nat.pow_le_pow_right two_pos (Nat.le_add_right ..)⟩, fun T hT => ?_⟩
  have withTest : PApprox (ext e fun x => Coset x.1) fun p => ideal p (T (p.1.1, p.1.2.2.2.2.2)) :=
    hideal.approx (by polytime) <|
      hT.pull (fun p : Σ p : Σ x : SolverInput, Coset x.1, KeyMatrix p.1.1 => ⟨(p.1.1.1, p.1.1.2.2.2.2.2), p.2⟩)
        (.node (hn.pair rest.snd.snd.snd).weaken.weaken PTime.var)
  obtain ⟨prepare, hprepare, close⟩ := withTest.exists_sample (k := fun p => 3 * p.1.1) (by ptime)
  have hsearch : PTime (ext e fun x => SearchTask (𝔽 x.2.1.q) x.1) fun p => search (κ₀ p.1.1 p.1.2.1.q) p.2 :=
    PTime.foldl (cosets.pull _ ptree_ext) hguesses.sorted.weaken (.subtypeMk (.emptyCoset (.fin hn.weaken)))
      (ptime_tryGuess (by ptime) (by ptime) (by ptime) (by ptime) (by ptime) (by ptime))
  refine ⟨fun x => solveBy (fun 𝒞 => (prepare ⟨x, 𝒞⟩).map (search (κ₀ x.1 x.2.1.q))) x.2.2.1 (.closure {g | g ∈ x.2.2.2.1}),
    randomizedTimeIn_of_padded (T := fun x : SolverInput => 2 ^ Nat.log 2 x.1 ^ c + searchSize x.1 x.2.1.q) ?_ ?_, ?_⟩
  · have : PTime enc fun x : SolverInput => κ₀ x.1 x.2.1.q := ptime_κ₀ (by ptime) (btime_characteristic (by ptime))
    polytime
  · have group := (PTime.permsOfList (.fin hn) rest.snd.fst).subgroupClosure
    rw [← eq]
    exact (PSample.randomSteps cosets (by ptime) (by ptime) (.subtypeMk group.coeSubgroup) (by ptime)).map
      (ptime_finalAnswer (by ptime) rest.fst.weaken group.weaken PTime.var)
  · intro n u K z standing I generators
    exact solveBy_correct_of_close (fun 𝒞 => (close ⟨⟨n, K, I, generators, u, z⟩, 𝒞⟩).map _)
      fun 𝒞 => progress ⟨⟨n, K, I, generators, u, z⟩, 𝒞⟩ _ standing

end WorstCaseEquivalence
