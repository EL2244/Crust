import CollisionNP.Corollaries

/-!
# The definitions mean what they should

The theorems say that certain reductions cannot exist, so they would be worthless if the model of reductions were too weak.
Here we check that it is not: it contains the algorithms without an oracle and the deterministic adaptive ones, and with Sam
or an attacker it decides problems that seem to need the oracle. We also compute the law of Sam, show that
attackers exist and that the conclusion can fail, and give examples of hash families and of problems in PWPP. Nothing in
this file is used in the proofs.
-/

noncomputable section

namespace CollisionNP.Sanity

open Complexity Finset PromiseProblem

/-! ## The law of Sam -/

theorem mass_sibling {n m : ℕ} (f : Str n → Str m) (x y : Str n) :
    (sibling f x).mass y = if f y = f x then 1 / (#{x' | f x' = f x} : ℝ) else 0 :=
  (mass_unifOn _ _ y).trans (by simp)

/-- Sam returns `(x, x₁, …, x_w)` with probability `1 / 2 ^ n` times `1 / N_i(x)` for each `i`, if every `x_i` collides with
`x`. -/
theorem mass_sam {n m w : ℕ} (C : Fin w → Netlist (Fin n) (Fin m)) (x : Str n) (xs : Fin w → Str n) :
    (Sam ⟨n, m, w, C⟩).mass (answer (x :: List.ofFn xs)) =
      1 / 2 ^ n * ∏ i, if (C i).run (xs i) = (C i).run x then 1 / (#{x' | (C i).run x' = (C i).run x} : ℝ) else 0 := by
  have same (y : Str n) (ys : Fin w → Str n) :
      answer (y :: List.ofFn ys) = answer (x :: List.ofFn xs) ↔ y = x ∧ ys = xs := by
    rw [answer, answer, (List.map_injective_iff.2 List.ofFn_injective).eq_iff, List.cons.injEq, List.ofFn_injective.eq_iff]
  show ((unif (Str n)).ex fun y => (Law.pi fun i => sibling (C i).run y).pr fun ys => answer (y :: List.ofFn ys) = _) = _
  simp only [same]
  rw [ex_unif, sum_eq_single x (fun y _ ne => by simp [ne]) (by simp)]
  simp [← Law.mass_def, Law.mass_pi, mass_sibling, div_eq_inv_mul]

/-- If the function compresses, a random collision consists of two different points at least half the time. -/
theorem pr_trivial_collision_le {n m : ℕ} (f : Str n → Str m) (compresses : m < n) :
    ((randomCollision f).pr fun a => a[1]? = a[0]?) ≤ 1 / 2 := by
  have chance : ((randomCollision f).pr fun a => a[1]? = a[0]?) = (unif (Str n)).ex fun x => 1 / Entropy.size f (f x) :=
    (unif (Str n)).ex_congr fun x => ((sibling f x).pr_congr (F := (· = x)) fun x' => by
      simp [answer, List.ofFn_injective.eq_iff]).trans ((mass_sibling f x x).trans (ite_eq_left rfl))
  have values : 2 ^ n * ((unif (Str n)).ex fun x => 1 / Entropy.size f (f x)) ≤ 2 ^ m := calc
    _ = ∑ y, Entropy.size f y * (1 / Entropy.size f y : ℝ) := (Entropy.sum_size_mul f fun y => 1 / Entropy.size f y).symm
    _ ≤ ∑ _y : Str m, (1 : ℝ) := sum_le_sum fun y _ => (mul_one_div _ _).trans_le (div_self_le_one _)
    _ = 2 ^ m := by simp
  have half : (2 : ℝ) ^ (m + 1) ≤ 2 ^ n := pow_le_pow_right₀ one_le_two compresses
  rw [pow_succ] at half
  rw [chance]
  exact le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < 2 ^ n)

/-! ## The attackers -/

/-- A collision of two points is the usual notion. -/
theorem isCollision_two {n m : ℕ} {f : Str n → Str m} {a : Answer} :
    IsCollision f 2 a ↔ ∃ x y, a = answer [x, y] ∧ x ≠ y ∧ f x = f y := by
  constructor
  · rintro ⟨xs, rfl, two, distinct, v, same⟩
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 two
    exact ⟨x, y, rfl, by simpa using distinct, (same x (by simp)).trans (same y (by simp)).symm⟩
  · rintro ⟨x, y, rfl, ne, same⟩
    exact ⟨[x, y], rfl, rfl, by simpa using ne, f y, by simpa using same⟩

theorem exists_collisionFinder : ∃ O, IsCollisionFinder O := isCollisionFinder_eq ▸ samSolves_collision.exists_solver

theorem exists_multicollisionFinder : ∃ O, IsMulticollisionFinder O :=
  isMulticollisionFinder_eq ▸ samSolves_multicollision.exists_solver

theorem exists_collisionSampler : ∃ O, IsCollisionSampler O := imitable_collisionSampler.exists_attacker

theorem exists_brokenBy {K : Type} [Coded K] (H : HashFamily K) : ∃ O, H.BrokenBy O := H.samSolves.exists_solver

/-- A sampler that returns one point twice is no attacker on a compressing function. -/
theorem not_samplesCollisions_of_equal {n m r : ℕ} {f : Str n → Str m} {ε : ℝ} {sample : Str r → Answer} (compresses : m < n)
    (close : ε < 1 / 2) (equal : ∀ ξ, ∃ x : Str n, sample ξ = answer [x, x]) : ¬SamplesCollisions f ε sample := by
  rintro ⟨-, near⟩
  have always : ((law sample).pr fun a => a[1]? = a[0]?) = 1 :=
    (pr_law _ _).trans (Law.pr_eq_one _ fun ξ => let ⟨_, eq⟩ := equal ξ; eq ▸ rfl)
  have gap := (abs_le.1 (statDist_le_iff.1 near fun a => a[1]? = a[0]?)).2
  linarith [pr_trivial_collision_le f compresses]

/-! ## The conclusion -/

/-- For a language, the conclusion is the usual one. -/
theorem inAMAndCoAM_ofSet (L : Lang) : InAMAndCoAM (ofSet L) ↔ L ∈ AM ∧ L ∈ co AM := by
  rw [InAMAndCoAM, show (ofSet L).compl = ofSet Lᶜ by simp [ofSet, PromiseProblem.compl]]
  rfl

/-- The collapse is exactly the statement that NP is contained in coAM. -/
theorem collapse_iff : Collapse ↔ NP ⊆ co AM := ⟨And.left, fun h => ⟨h, boppana_hastad_zachos h⟩⟩

/-- The conclusion can fail: there are countably many verifiers and uncountably many languages. -/
theorem exists_notMem_AM : ∃ L : Lang, L ∉ AM := by
  have : Finite Move := Finite.of_surjective (fun m : Option Bool => m.elim Move.stay (cond · .left .right))
    fun | .stay => ⟨none, rfl⟩ | .left => ⟨some true, rfl⟩ | .right => ⟨some false, rfl⟩
  have (s t : ℕ) : Finite (TuringMachine.Action s t) :=
    Finite.of_injective (fun a => (a.next, a.inputMove, a.write, a.move, a.print)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
  have : Countable TuringMachine := Function.Surjective.countable
    (f := fun M : Σ s t, Fin s × (Fin s → Option Bool → (Fin t → Option Bool) → TuringMachine.Action s t) =>
      ⟨M.1, M.2.1, M.2.2.1, M.2.2.2⟩) fun M => ⟨⟨_, _, M.start, M.action⟩, rfl⟩
  by_contra! all
  choose V c decidable yes no using all
  choose M _ computes using decidable
  have determines (L L' : Lang) (machine : M L = M L') (degree : c L = c L') : L ⊆ L' := fun x hx => not_not.1 fun hx' => by
    have verifier : V L = V L' := Set.ext fun a =>
      decide_eq_decide.1 (encode_injective ((computes L a).unique (machine ▸ computes L' a)))
    have often := yes L x hx
    rw [verifier, degree] at often
    linarith [no L' x hx']
  have : Countable Lang := Function.Injective.countable (f := fun L => (M L, c L)) fun L L' same =>
    have ⟨machine, degree⟩ := Prod.mk.inj same
    (determines L L' machine degree).antisymm (determines L' L machine.symm degree.symm)
  obtain ⟨f, injective⟩ := Countable.exists_injective_nat Lang
  exact Function.cantor_injective (fun L : Lang => List.replicate (f L) false) fun _ _ same =>
    injective (by simpa using congrArg List.length same)

/-- The protocol of Goldwasser and Sipser, as a promise problem: does a circuit accept `c` inputs, or fewer by a factor
`1 + 1 / J`? -/
def manyAccepted : PromiseProblem ((Σ n, Netlist (Fin n) Unit) × Binary ℕ × ℕ) where
  yes := {p | p.2.1.val ≤ #{x | p.1.2.run x () = 1}}
  no := {p | (p.2.2 + 1) * #{x | p.1.2.run x () = 1} < p.2.2 * p.2.1.val}
  disjoint p many few := absurd (lt_of_lt_of_le few (Nat.mul_le_mul (Nat.le_succ _) many)) (lt_irrefl _)

theorem manyAccepted_inAM : manyAccepted.InAM :=
  AMProvable.inAM (goldwasser_sipser (β := fun p : (Σ n, Netlist (Fin n) Unit) × Binary ℕ × ℕ => Str p.1.1)
    (S := fun p => {x | p.1.2.run x () = 1})
    (Provable.congr (p := fun x => x.1.1.2.run x.2 () = 1) (.of_pdec (by ptime)) fun _ => by simp)
    (by ptime) (by ptime) (by ptime) (by ptime))

/-! ## What reductions can do -/

variable {α Q A : Type} [Coded α] [Coded Q] [Coded A] {L : PromiseProblem α}

/-- The two ways of running a reduction agree on an oracle without randomness. -/
theorem verdictFresh_pure (R : Reduction α Q A) (O : Q → A) : R.verdictFresh (fun q => .pure (O q)) = R.verdict O := by
  have same (x k) : process (fun l => .pure (O (R.algorithm.query x l))) k = .pure (R.algorithm.answers O x k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [process_succ, ih]; rfl
  funext x
  simp only [Reduction.verdictFresh, same]
  rfl

/-- A problem in promise-BPP has a reduction that works with every oracle. -/
theorem decides_of_inBPP [Inhabited Q] (h : L.InBPP) :
    ∃ R : Reduction α Q A, (∀ O, Decides (R.verdict O) L (1 / 3)) ∧ ∀ O, Decides (R.verdictFresh O) L (1 / 3) := by
  classical
  obtain ⟨V, c, hV, yes, no⟩ := h
  have decides : Decides (fun x => law fun ρ : Fin (poly c (codeLength x)) → Bool => decide ((x, List.ofFn ρ) ∈ V)) L
      (1 / 3) := by
    simp only [coinProb_eq_pr] at yes no
    simp only [Decides, pr_law, decide_eq_false_iff_not, decide_eq_true_eq, Law.pr_not]
    exact ⟨fun x hx => by linarith [yes x hx], no⟩
  exact ⟨⟨fun x => poly c (codeLength x), ⟨fun _ => 0, fun _ _ => default, fun x _ => decide (x ∈ V)⟩, by polytime,
    by polytime, by polytime, by polytime, 0, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩,
    fun _ => decides, fun _ => decides⟩

/-- So the hypothesis of the title holds if NP is contained in BPP. -/
theorem reduces_of_subset_BPP (h : NP ⊆ BPP) : ∀ L ∈ NP, BlackBoxReduces (ofSet L) IsCollisionFinder := fun _ hL =>
  have : Inhabited Circ := ⟨⟨0, 0, 0, ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩⟩⟩
  let ⟨R, every, _⟩ := decides_of_inBPP (Q := Circ) (A := Answer) (h hL)
  ⟨R, fun O _ => every O⟩

/-- Every deterministic adaptive oracle algorithm of the library is a reduction. -/
theorem exists_reduction_of_deterministic {M : OracleAlgorithm α Q A Bool} (h : M.IsPolyTime) :
    ∃ R : Reduction α Q A, ∀ x, (∀ O, R.verdict O x = .pure (M.run O x)) ∧
      ∀ O, R.verdictFresh O x = (process (fun l => O (M.query x l)) (M.rounds x)).map (M.output x) := by
  obtain ⟨rounds, query, output, c, short⟩ := h
  let M' : OracleAlgorithm (α × List Bool) Q A Bool := ⟨(M.rounds ·.1), (M.query ·.1), (M.output ·.1)⟩
  have drop : PTime enc fun p : (α × List Bool) × List A => (p.1.1, p.2) := by ptime
  have same (O x k) : M'.answers O x k = M.answers O x.1 k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [OracleAlgorithm.answers, ih]; rfl
  refine ⟨⟨fun _ => 0, M', by polytime, (rounds.call PTime.self.fst).polyTime, (query.call drop).polyTime,
    (output.call drop).polyTime, c, fun x l hl => (short x.1 l hl).trans (Nat.pow_le_pow_left ?_ c)⟩,
    fun x => ⟨fun O => ?_, fun O => ?_⟩⟩
  · simp only [codeLength_eq]
    exact Nat.succ_le_succ (Nat.le_add_right _ (_ + 1))
  · simp only [Reduction.verdict, OracleAlgorithm.run, same]
    exact (unif (Fin 0 → Bool)).bind_const (.pure (M.run O x))
  · exact (unif (Fin 0 → Bool)).bind_const ((process (fun l => O (M.query x l)) (M.rounds x)).map (M.output x))

open Classical in
/-- So a Turing reduction is a black-box reduction. -/
theorem blackBoxReduces_of_cookReduces {S : Set α} {T : Set Q} (h : CookReduces S T) :
    BlackBoxReduces (ofSet S) fun O : Q → Bool => O = fun q => decide (q ∈ T) := by
  obtain ⟨M, hM, right, -⟩ := h
  obtain ⟨R, hR⟩ := exists_reduction_of_deterministic hM
  refine ⟨R, fun O hO => ⟨fun x (hx : x ∈ S) => ?_, fun x (hx : x ∉ S) => ?_⟩⟩ <;>
    simp [(hR x).1, hO, right, hx, Law.pr_pure]

/-- A reduction that asks one query and tests the answer. -/
theorem exists_reduction_of_query {query : α → Q} {test : A → Bool} (hquery : PolyTime query) (htest : PolyTime test) :
    ∃ R : Reduction α Q A, ∀ x, (∀ O, R.verdict O x = .pure (test (O (query x)))) ∧
      ∀ O, R.verdictFresh O x = (O (query x)).map test := by
  obtain ⟨c, short⟩ := hquery.ptime.size
  obtain ⟨R, hR⟩ := exists_reduction_of_deterministic (M := ⟨fun _ => 1, fun x _ => query x, fun _ l => l.any test⟩)
    ⟨by polytime, by polytime, by polytime, c, fun x _ _ => by simpa only [codeLength_eq] using short x⟩
  refine ⟨R, fun x => ⟨fun O => ?_, fun O => ?_⟩⟩
  · simp [(hR x).1, OracleAlgorithm.run, OracleAlgorithm.answers]
  · simp [(hR x).2, process, Law.bind_pure_comp]

/-- The barrier is about collisions, and not about reductions as such: satisfiability does reduce to an attacker who decides
it. -/
theorem sat_reduces_to_solvers : BlackBoxReduces (ofSet SAT) fun O : _ → Bool => ∀ Φ, O Φ = true ↔ Φ ∈ SAT := by
  obtain ⟨R, hR⟩ := exists_reduction_of_query (query := fun Φ : ProofSystems.CNF ℕ => Φ) (test := fun b => b)
    (by polytime) (by polytime)
  refine ⟨R, fun O hO => ⟨fun Φ (h : Φ ∈ SAT) => ?_, fun Φ (h : Φ ∉ SAT) => ?_⟩⟩
  · simp [(hR Φ).1, (hO Φ).2 h, Law.pr_pure]
  · simp [(hR Φ).1, mt (hO Φ).1 h, Law.pr_pure]

/-- Some class of attackers is no barrier: those who decide a language outside AM. -/
theorem exists_not_barrier : ∃ T : Lang, ¬Barrier fun O : List Bool → Bool => ∀ x, O x = true ↔ x ∈ T := by
  obtain ⟨T, hT⟩ := exists_notMem_AM
  obtain ⟨R, hR⟩ := exists_reduction_of_query (query := fun x : List Bool => x) (test := fun b : Bool => b)
    (by polytime) (by polytime)
  refine ⟨T, fun barrier => hT (barrier _ (ofSet T) ⟨R, fun O hO => ⟨fun x (h : x ∈ T) => ?_, fun x (h : x ∉ T) => ?_⟩⟩).1.1⟩
  · simp [(hR x).1, (hO x).2 h, Law.pr_pure]
  · simp [(hR x).1, mt (hO x).1 h, Law.pr_pure]

/-- Behind every barrier there is an attacker. -/
theorem exists_attacker_of_barrier [Inhabited Q] {IsAttacker : (Q → A) → Prop} (h : Barrier IsAttacker) :
    ∃ O, IsAttacker O := by
  by_contra! none
  obtain ⟨T, hT⟩ := exists_notMem_AM
  obtain ⟨R, -⟩ := exists_reduction_of_deterministic (α := List Bool) (Q := Q) (A := A)
    (M := ⟨fun _ => 0, fun _ _ => default, fun _ _ => false⟩)
    ⟨by polytime, by polytime, by polytime, 0, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  exact hT (h _ (ofSet T) ⟨R, fun O hO => absurd hO (none O)⟩).1.1

/-- Is a circuit injective, or has every fiber at least three points? -/
def injectiveOrLossy : PromiseProblem Circ where
  yes := {C | Function.Injective C.2.2.run}
  no := {C | ∀ x, 3 ≤ #{x' | C.2.2.run x' = C.2.2.run x}}
  disjoint C injective lossy := absurd ((lossy 0).trans (card_le_one.2 fun _ h _ h' =>
    injective ((mem_filter.1 h).2.trans (mem_filter.1 h').2.symm))) (by decide)

/-- One query to Sam tells which: accept if it returns the same point twice. -/
theorem sam_decides_injectiveOrLossy :
    ∃ R : Reduction Circ Query Answer, Decides (R.verdictFresh Sam) injectiveOrLossy (1 / 3) := by
  obtain ⟨R, hR⟩ := exists_reduction_of_query (query := fun C : Circ => (⟨C.1, C.2.1, 1, fun _ => C.2.2⟩ : Query))
    (test := fun a : Answer => decide (a[1]? = a[0]?)) (by polytime) (by polytime)
  have chance (C : Circ) (b : Bool) : (R.verdictFresh Sam C).pr (· = b) =
      (unif (Str C.1)).ex fun x => (sibling C.2.2.run x).pr fun x' => decide (x' = x) = b := by
    rw [(hR C).2]
    refine Law.ex_congr (unif (Str C.1)) fun x => Eq.trans (Law.pr_congr (Law.pi fun _ : Fin 1 => sibling C.2.2.run x) ?_)
      (Law.pr_pi_apply (fun _ : Fin 1 => sibling C.2.2.run x) 0 fun x' => decide (x' = x) = b)
    simp [answer, List.ofFn_injective.eq_iff]
  refine ⟨R, fun C injective => ?_, fun C lossy => ?_⟩ <;> refine (chance C _).trans_le (Law.ex_le_const _ fun x => ?_)
  · refine (Law.pr_eq_zero_iff.2 fun x' h => ?_).trans_le (by norm_num)
    simpa using injective (not_not.1 fun ne => Law.mem_support.1 h ((mass_sibling _ x x').trans (ite_eq_right ne)))
  · have large : (3 : ℝ) ≤ #{x' | C.2.2.run x' = C.2.2.run x} := by exact_mod_cast lossy x
    simpa [← Law.mass_def, mass_sibling] using one_div_le_one_div_of_le (by norm_num) large

/-- The circuit of Section 2, for a given circuit with two unused inputs added: the fiber of 0 consists of 0 and the accepted
inputs. -/
def marked : Family (Σ n, Netlist (Fin n) Unit) where
  inputs C := C.1 + 2
  outputs _ := 1
  hash C x _ := if x = 0 ∨ C.2.run (fun i => x i.succ.succ) () = 1 then 1 else 0
  inputs_polyTime := by polytime
  hash_polyTime := by
    have value : PTime enc fun p : Σ C : Σ n, Netlist (Fin n) Unit, Str (C.1 + 2) => p.1.2.run fun i => p.2 i.succ.succ := by
      polytime
    exact (PTime.pi_const fun _ =>
      .ite (.or (by polytime) (.eq (.app _ _ value (.const ())) (.const 1))) (.const 1) (.const 0)).polyTime

/-- Theorem 1.2 needs the random `x`: an oracle that samples from the fiber of a fixed point decides satisfiability. -/
theorem fixed_fiber_decides_circuitSAT : ∃ R : Reduction (Σ n, Netlist (Fin n) Unit) Circ Answer,
    Decides (R.verdictFresh fun C => (sibling C.2.2.run 0).map fun x' => answer [0, x']) (ofSet CircuitSAT) (1 / 3) := by
  obtain ⟨D, hD, run⟩ := marked.exists_circuit
  obtain ⟨R, hR⟩ := exists_reduction_of_query (query := fun C => (⟨_, _, D C⟩ : Circ))
    (test := fun a : Answer => decide (a[1]? ≠ a[0]?)) hD.polyTime (by polytime)
  have chance (C) (b : Bool) : (R.verdictFresh (fun C => (sibling C.2.2.run 0).map fun x' => answer [0, x']) C).pr (· = b) =
      (sibling (marked.hash C) 0).pr fun x' => decide (x' ≠ 0) = b := by
    rw [(hR C).2, Law.map_map, Law.pr_map, run]
    exact Law.pr_congr _ fun x' => by simp [answer, List.ofFn_injective.eq_iff]
  have fiber (C x) : marked.hash C x = marked.hash C 0 ↔ x = 0 ∨ C.2.run (fun i => x i.succ.succ) () = 1 := by
    refine ⟨fun h => not_not.1 fun no => ?_, fun h => funext fun _ => (ite_eq_left h).trans (ite_eq_left (.inl rfl)).symm⟩
    exact zero_ne_one (((ite_eq_right no).symm.trans (congrFun h ⟨0, Nat.one_pos⟩)).trans (ite_eq_left (.inl rfl)))
  refine ⟨R, fun C ⟨y, accepted⟩ => (chance C _).trans_le ?_, fun C (none : ¬∃ _, _) => (chance C _).trans_le ?_⟩
  · have large : 3 ≤ #{x' | marked.hash C x' = marked.hash C 0} := by
      refine le_trans (by simp) (card_le_card_of_injOn (s := (univ : Finset (F2 × F2)))
        (fun p => (Fin.cons p.1 (Fin.cons p.2 y) : Str (C.1 + 2))) (fun p _ => ?_) fun p _ q _ same => ?_)
      · exact mem_filter.2 ⟨mem_univ _, (fiber C _).2 (.inr accepted)⟩
      · exact Prod.ext (congrFun same (0 : Fin (C.1 + 2))) (congrFun same (1 : Fin (C.1 + 2)))
    simpa [← Law.mass_def, mass_sibling] using
      one_div_le_one_div_of_le (by norm_num) (show (3 : ℝ) ≤ _ by exact_mod_cast large)
  · refine (Law.pr_eq_zero_iff.2 fun x' h => ?_).trans_le (by norm_num)
    have same := not_not.1 fun ne => Law.mem_support.1 h ((mass_sibling _ 0 x').trans (ite_eq_right ne))
    simpa using ((fiber C x').1 same).resolve_right fun accepted => none ⟨_, accepted⟩

/-- Is a circuit injective, or has every fiber at least four points? -/
def injectiveOrVeryLossy : PromiseProblem Circ where
  yes := injectiveOrLossy.yes
  no := {C | ∀ x, 4 ≤ #{x' | C.2.2.run x' = C.2.2.run x}}
  disjoint C injective lossy := injectiveOrLossy.disjoint C injective fun x => (Nat.le_succ 3).trans (lossy x)

/-- One query to any collision sampler tells which, if the reduction hands over its coins as the sampler's random bits. -/
theorem injectiveOrVeryLossy_reduces : BlackBoxReduces injectiveOrVeryLossy IsCollisionSampler := by
  let query (p : Circ × List Bool) : Σ C : Circ, Str (8 * codeLength C + 8) :=
    ⟨p.1, fun i => if p.2.getD i false then 1 else 0⟩
  have hquery : PolyTime query := by unfold query; polytime
  obtain ⟨c, short⟩ := hquery.ptime.size
  let R : Reduction Circ (Σ C : Circ, Str (8 * codeLength C + 8)) Answer :=
    ⟨fun C => 8 * codeLength C + 8, ⟨fun _ => 1, fun p _ => query p, fun _ l => l.any fun a => decide (a[1]? = a[0]?)⟩,
      by polytime, by polytime, by polytime, by polytime, c, fun x _ _ => by simpa only [codeLength_eq] using short x⟩
  refine ⟨R, fun O sampler => ?_⟩
  have near (C : Circ) (b : Bool) : (R.verdict O C).pr (· = b) ≤
      ((unif (Str C.1)).ex fun x => (sibling C.2.2.run x).pr fun x' => decide (x' = x) = b) + 1 / 2 ^ 4 := by
    have seeds : (R.verdict O C).pr (· = b) = (law fun ξ => O ⟨C, ξ⟩).pr fun a => decide (a[1]? = a[0]?) = b := by
      rw [pr_law, ← pr_unif_equiv (Equiv.piCongrRight fun _ : Fin (8 * codeLength C + 8) => bitEquiv)]
      refine Law.pr_congr (unif (Fin (8 * codeLength C + 8) → Bool)) fun ρ => ?_
      have same : query (C, List.ofFn ρ) = ⟨C, Equiv.piCongrRight (fun _ => bitEquiv) ρ⟩ :=
        congrArg (Sigma.mk C) (funext fun i => by simp [bitEquiv, F2.ofBool, -List.ofFn_succ])
      simp [R, OracleAlgorithm.run, OracleAlgorithm.answers, same, -List.ofFn_succ]
    have ideal : ((randomCollision C.2.2.run).pr fun a => decide (a[1]? = a[0]?) = b) =
        (unif (Str C.1)).ex fun x => (sibling C.2.2.run x).pr fun x' => decide (x' = x) = b :=
      (unif (Str C.1)).ex_congr fun x => (sibling C.2.2.run x).pr_congr fun x' => by
        simp [answer, List.ofFn_injective.eq_iff]
    have long : 4 ≤ codeLength C := by
      have size : codeLength C = (enc C.1).size + ((enc C.2.1).size + (enc C.2.2).size + 1) + 1 := codeLength_eq C
      rw [size, size_enc_nat, size_enc_nat]
      omega
    have small : (1 : ℝ) / 2 ^ codeLength C ≤ 1 / 2 ^ 4 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two long)
    linarith [(abs_le.1 (statDist_le_iff.1 (sampler C).2 fun a => decide (a[1]? = a[0]?) = b)).2]
  refine ⟨fun C injective => (near C _).trans ?_, fun C lossy => (near C _).trans ?_⟩ <;>
    refine (add_le_add (Law.ex_le_const (c := 1 / 4) _ fun x => ?_) le_rfl).trans (by norm_num)
  · refine (Law.pr_eq_zero_iff.2 fun x' h => ?_).trans_le (by norm_num)
    simpa using injective (not_not.1 fun ne => Law.mem_support.1 h ((mass_sibling _ x x').trans (ite_eq_right ne)))
  · have large : (4 : ℝ) ≤ #{x' | C.2.2.run x' = C.2.2.run x} := by exact_mod_cast lossy x
    simpa [← Law.mass_def, mass_sibling] using one_div_le_one_div_of_le (by norm_num) large

/-- Do all collisions of a compressing circuit agree in their first bit, or do they all differ in it? -/
def firstBitsAgree : PromiseProblem Circ where
  yes := {C | C.2.1 < C.1 ∧ ∀ x y, x ≠ y → C.2.2.run x = C.2.2.run y → (List.ofFn x).head? = (List.ofFn y).head?}
  no := {C | C.2.1 < C.1 ∧ ∀ x y, x ≠ y → C.2.2.run x = C.2.2.run y → (List.ofFn x).head? ≠ (List.ofFn y).head?}
  disjoint C agree differ :=
    let ⟨x, y, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt C.2.2.run
      (by simpa using Nat.pow_lt_pow_right Nat.one_lt_two agree.1)
    differ.2 x y ne eq (agree.2 x y ne eq)

/-- One query to any collision finder tells which. -/
theorem firstBitsAgree_reduces : BlackBoxReduces firstBitsAgree IsCollisionFinder := by
  obtain ⟨R, hR⟩ := exists_reduction_of_query (query := fun C : Circ => C)
    (test := fun a : Answer => decide ((a.getD 0 []).head? = (a.getD 1 []).head?)) (by polytime) (by polytime)
  refine ⟨R, fun O finder => ?_⟩
  have collision (C : Circ) (h : C.2.1 < C.1) : ∃ x y, x ≠ y ∧ C.2.2.run x = C.2.2.run y ∧
      R.verdict O C = .pure (decide ((List.ofFn x).head? = (List.ofFn y).head?)) := by
    obtain ⟨x, y, eq : O C = _, ne, same⟩ := isCollision_two.1 ((ite_eq_left h).mp (finder C.1 C.2.1 C.2.2))
    exact ⟨x, y, ne, same, by rw [(hR C).1, eq]; rfl⟩
  constructor <;> rintro C ⟨compresses, all⟩ <;> obtain ⟨x, y, ne, eq, verdict⟩ := collision C compresses <;>
    simp [verdict, all x y ne eq, Law.pr_pure]

/-! ## Hash families and PWPP -/

/-- An example of a hash family: the key gives the antidiagonals of a matrix, which multiplies the input. -/
def hankelFamily : HashFamily (List Bool) where
  inputs k := k.length / 2 + 1
  outputs k := k.length / 2
  hash k x i := ∑ j, if k.getD (i.val + j.val) false then x j else 0
  compresses _ := Nat.lt_succ_self _
  inputs_polyTime := by polytime
  hash_polyTime := by polytime

/-- Finding a collision under a given key is a problem in PWPP, for every hash family. -/
theorem inPWPP_collisions (H : HashFamily (List Bool)) :
    InPWPP fun k y => ∃ a, IsCollision (H.hash k) 2 a ∧ y = encode a := by
  obtain ⟨C, hC, run⟩ := H.exists_circuit
  refine ⟨fun k => ⟨H.inputs k, H.outputs k, C k⟩, fun p => encode p.2, hC.polyTime, by polytime, ?_⟩
  rintro k _ _ _ ⟨⟩
  exact ⟨H.compresses k, fun a h => ⟨a, run k ▸ h, rfl⟩⟩

end CollisionNP.Sanity
