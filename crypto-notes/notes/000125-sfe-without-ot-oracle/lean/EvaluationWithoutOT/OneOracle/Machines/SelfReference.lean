import EvaluationWithoutOT.OneOracle.Machines.Security

/-!
# An oracle that attacks the protocols that use it

We list an attack on every protocol. A protocol may itself use this listing, so its attack depends on the listing. There
is no circle, because a protocol reads only strings that are shorter than its own padded description, and a call to its
attack contains that description.
-/

noncomputable section
namespace EvaluationWithoutOT
open Complexity Shared RandomOracle

variable {Ω Q R γ : Type} {W : RandomOracle Ω Q R} {ok : Set Q}

/-! ## A listing that refers to itself -/

/-- Definition by recursion on a size. -/
theorem exists_fixedPoint {X Y : Type} [Nonempty Y] (size : X → ℕ) (Φ : (X → Y) → X → Y)
    (smaller : ∀ f g x, (∀ y, size y < size x → f y = g y) → Φ f x = Φ g x) : ∃ f, ∀ x, f x = Φ f x := by
  refine ⟨(InvImage.wf size wellFounded_lt).fix fun x rec =>
    Φ (fun y => if h : size y < size x then rec y h else Classical.ofNonempty) x, fun x => ?_⟩
  rw [WellFounded.fix_eq]
  exact smaller _ _ x fun y h => dite_eq_left h

/-- The part of `F` that concerns strings of fewer than `n` bits. -/
def below (n : ℕ) (F : (Q → R) → Oracle) (o : Q → R) : Oracle := fun z => if z.length < n then F o z else false

theorem RandomOracle.Thrifty.below {F : (Q → R) → Oracle} (h : W.Thrifty ok F) (n : ℕ) : W.Thrifty ok (below n F) := by
  intro z
  unfold EvaluationWithoutOT.below
  split_ifs
  exacts [h z, Queryable.const _]

/-- The program that a listing runs on a call may depend on what the listing does on shorter calls. -/
theorem exists_self_listing {C : Type} [Coded C] (W : RandomOracle Ω Q R) (n : C → ℕ)
    (shorter : ∀ c, n c ≤ codeLength c) (program : ((Q → R) → Oracle) → C → (Q → R) → Bool) :
    ∃ F, W.Thrifty Set.univ F ∧ ∀ c, W.Affords Set.univ (codeLength c) (program (below (n c) F) c) →
      ∀ o, F o (encode c) = program (below (n c) F) c o := by
  obtain ⟨f, fixed⟩ :=
    exists_fixedPoint (X := C) codeLength (fun f c => program (below (n c) (W.listing Set.univ f)) c) <| by
      intro f f' c same
      refine congrArg (program · c) (funext fun o => funext fun z => ?_)
      refine ite_congr rfl (fun short => listing_congr (fun c' e => same c' ?_) o) fun _ => rfl
      exact (congrArg List.length e).trans_lt (short.trans_le (shorter c))
  refine ⟨W.listing Set.univ f, thrifty_listing f, fun c affords o => ?_⟩
  rw [← fixed c] at affords ⊢
  exact listing_encode affords o

/-! ## The protocols to be attacked -/

/-- A protocol with its numbers of rounds and of bits, and the goal of the attack. The first bits of the table of advice
also serve as padding: there are as many of them as the protocol reads of its oracle. -/
structure Job (γ : Type) where
  table : BitString
  goal : γ
  description : Description
  (rounds length : ℕ)

/-- The job of attacking the protocol that `d` describes relative to `O`. -/
def Job.of (τ : BitString) (g : γ) (d : Description) (O : Oracle) : Job γ :=
  ⟨τ, g, d, (d.protocol O).rounds, (d.protocol O).length⟩

namespace Job
variable {τ : BitString} {d : Description} {O O' : Oracle}

theorem of_congr (g : γ) (size : d.HasSize (d.protocol O) τ.length) (agree : AgreeUpTo τ.length O' O) :
    of τ g d O' = of τ g d O :=
  congrArg₂ (Job.mk τ g d) (size.rounds.eq agree) (size.length.eq agree)

variable [Coded γ]

instance : Coded (Job γ) :=
  .comap (fun j : Job γ => (j.table, j.goal, j.description, j.rounds, j.length)) (by rintro ⟨⟩ ⟨⟩ h; simpa using h)

theorem size_eq (j : Job γ) : codeLength j =
    codeLength j.table + codeLength j.goal + codeLength j.description + 2 * j.rounds + 2 * j.length + 6 := by
  change codeLength (j.table, j.goal, j.description, j.rounds, j.length) = _
  rw [codeLength_mk j.table, codeLength_mk j.goal, codeLength_mk j.description, codeLength_mk j.rounds,
    codeLength_unary, codeLength_unary]
  omega

theorem length_table_le (j : Job γ) : j.table.length ≤ codeLength j := by
  have := length_lt_codeLength j.table
  rw [size_eq]; omega

theorem size_of (g : γ) (size : d.HasSize (d.protocol O) τ.length) :
    codeLength (of τ g d O) + 1 ≤ 9 * τ.length + codeLength g + 8 := by
  rw [size_eq]
  dsimp only [of]
  linarith [codeLength_bitString (le_refl τ.length), size.short, size.rounds_le, size.length_le]

variable (W ok) in
/-- If the parties' oracle is made from the random oracle by `B`, then the job is a protocol with few queries. -/
def protocol (B : (Q → R) → Oracle) (j : Job γ) : QueryProtocol Q R Bool where
  rounds := j.rounds
  length := j.length
  say p v := W.algorithm ok (budget j) fun o => (j.description.protocol (B o)).say p v
  output p v := W.algorithm ok (budget j) fun o => (j.description.protocol (B o)).output p v

theorem within (B : (Q → R) → Oracle) (j : Job γ) :
    (j.protocol W ok B).Within (ok ∩ W.cheap (budget j)) (budget j) where
  rounds := (le_budget (n := j.rounds) (by rw [size_eq]; omega)).1
  length := (le_budget (n := j.length) (by rw [size_eq]; omega)).1
  say _ _ := algorithm_within _
  output _ _ := algorithm_within _

/-- This is the protocol that was described, since it reads only the part of the oracle that `B` gets right. -/
theorem agrees {B : (Q → R) → Oracle} {o : Q → R} (thrifty : W.Thrifty ok B) (g : γ)
    (size : d.HasSize (d.protocol O) τ.length) (agree : AgreeUpTo τ.length (B o) O) :
    (((of τ g d O).protocol W ok B).run o).Agrees (d.protocol O) := by
  have same {β : Type} [Nonempty β] {part : Oracle → β} (reads : Reads τ.length part) :
      (W.algorithm ok (budget (of τ g d O)) fun o => part (B o)).run o = part O :=
    ((thrifty.affords reads (le_budget (of τ g d O).length_table_le).2).run_algorithm _).trans (reads.eq agree)
  have fits {v : View} (h : v.Fits (((of τ g d O).protocol W ok B).run o)) : v.Fits (d.protocol O) :=
    ⟨h.input, h.tape, h.rounds, h.messages⟩
  exact ⟨rfl, rfl, fun p v h => same (size.say p v (fits h)), fun p v h => same (size.output p v (fits h))⟩

end Job

/-! ## The listing of the attacks -/

/-- With short advice, one query to `F` attacks any described protocol whose oracle begins like some `B τ`. -/
def Goal.Listed (G : Goal) (B : BitString → Oracle) (F : Oracle) : Prop :=
  ∃ (advice : Description → BitString → Complexity.Tree) (q : ℕ → ℕ), PolyBounded q ∧
    ∀ (d : Description) τ O, AgreeUpTo τ.length (B τ) O → d.HasSize (d.protocol O) τ.length →
      codeLength (advice d τ) ≤ q τ.length ∧ G.Met (d.protocol O) fun x => F (encode (advice d τ, x))

variable [Coded γ] {G : γ → Goal}

/-- Let the parties' oracle be made in any way from a listing `F` and a table. There is an `F` such that, for most
random oracles, every job is done by a call to `F` with short advice. -/
theorem exists_job_listing (covered : ∀ g, (G g).Covered W ok)
    (parties : ((Q → R) → Oracle) → BitString → (Q → R) → Oracle) :
    ∃ (F : (Q → R) → Oracle) (q : γ → ℕ → ℕ), W.Thrifty Set.univ F ∧ (∀ g, PolyBounded (q g)) ∧
      W.Mostly fun ω => ∀ j : Job γ, ∃ advice : Complexity.Tree,
        codeLength advice ≤ codeLength j + 6 * q j.goal (budget j) + 4 ∧
        (G j.goal).Met ((j.protocol W ok (parties (below j.table.length F) j.table)).run (W.answer ω))
          fun x => F (W.answer ω) (encode (advice, x)) := by
  choose q hq attack cheap rare using covered
  let attackOn (F : (Q → R) → Oracle) (j : Job γ) := attack j.goal _ _ (j.within (parties F j.table))
  -- A call has a job, the number of an attack in binary, its cost in unary, and the input of the attack.
  obtain ⟨F, hF, runs⟩ := exists_self_listing (C := (Job γ × BitString × ℕ) × ℕ × View) W
    (fun ((j, _), _) => j.table.length)
    (fun ((j, h), x) => by rw [codeLength_mk _ x, codeLength_mk j]; exact j.length_table_le.trans (by omega))
    fun F ((j, number, cost), x) o => (attackOn F j (readNumber cost number) x).run o
  -- By a union bound, every job has an attack that works.
  have works : W.Mostly fun ω => ∀ j : Job γ, ∃ h < 2 ^ q j.goal (budget j),
      (G j.goal).Met ((j.protocol W ok (parties (below j.table.length F) j.table)).run (W.answer ω))
        fun x => (attackOn (below j.table.length F) j h x).run (W.answer ω) :=
    mostly_forall fun j => W.rare_mono (rare j.goal _ _ (j.within (parties (below j.table.length F) j.table))) le_rfl
      fun ω no h lt met => no ⟨h, lt, met⟩
  refine ⟨F, q, hF, hq, works.mono fun ω works j => ?_⟩
  obtain ⟨h, lt, met⟩ := works j
  have cheap := cheap j.goal _ _ (j.within (parties (below j.table.length F) j.table)) h
  generalize q j.goal (budget j) = cost at lt cheap
  have size : codeLength (j, writeNumber cost h, cost) =
      codeLength j + codeLength (writeNumber cost h) + 2 * cost + 3 := by
    rw [codeLength_mk j, codeLength_mk (writeNumber _ _), codeLength_unary]; omega
  refine ⟨enc (j, writeNumber cost h, cost), ?_, (congrArg _ (funext fun x => Eq.symm ?_)).mp met⟩
  · have := codeLength_bitString (length_writeNumber cost h).le
    change codeLength (j, writeNumber cost h, cost) ≤ _
    omega
  · have runs := runs ((j, writeNumber cost h, cost), x)
    simp only [readNumber_writeNumber lt] at runs
    refine runs (Affords.mono (Queryable.run ((cheap x).mono (fun _ h => ⟨trivial, h⟩) le_rfl)) ?_) _
    rw [codeLength_mk _ x, size]; omega

/-- If the parties' oracle is made thriftily, then this `F` lists an attack on each of their protocols. -/
theorem exists_attack_listing (covered : ∀ g, (G g).Covered W ok)
    (parties : ((Q → R) → Oracle) → BitString → (Q → R) → Oracle)
    (thrifty : ∀ F τ, W.Thrifty Set.univ F → W.Thrifty ok (parties F τ)) :
    ∃ F, W.Thrifty Set.univ F ∧ W.Mostly fun ω =>
      ∀ g, (G g).Listed (fun τ => parties (below τ.length F) τ (W.answer ω)) (F (W.answer ω)) := by
  obtain ⟨F, q, hF, hq, jobs⟩ := exists_job_listing covered parties
  refine ⟨F, hF, jobs.mono fun ω jobs g => ?_⟩
  choose advice short met using jobs
  obtain ⟨p, hp, mono, above⟩ := (hq g).exists_monotone
  let ℓ (n : ℕ) := 9 * n + codeLength g + 8
  refine ⟨fun d τ => advice (.of τ g d (parties (below τ.length F) τ (W.answer ω))),
    fun n => ℓ n + 6 * p (ℓ n * ℓ n) + 4, by dsimp only [ℓ]; fun_prop, fun d τ O agree size => ?_⟩
  simp only [Job.of_congr g size agree]
  refine ⟨(short _).trans ?_, (G g).congr (Job.agrees (thrifty _ τ (hF.below _)) g size agree) (met (.of τ g d O))⟩
  have job : codeLength (Job.of τ g d O) + 1 ≤ ℓ τ.length := Job.size_of g size
  have cost : q (Job.of τ g d O).goal (budget (Job.of τ g d O)) ≤ _ := (above _).trans (mono (Nat.mul_le_mul job job))
  omega

end EvaluationWithoutOT
