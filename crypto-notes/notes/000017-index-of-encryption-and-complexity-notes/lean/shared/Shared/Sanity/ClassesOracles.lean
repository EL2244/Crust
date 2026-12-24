import Shared.Sanity.ClassesLanguages

/-!
# Oracles

Tests of `OracleAlgorithm`, `IsPolyTime`, `PolyTimeWith` and `PWith`. An algorithm learns only the answers to its questions,
oracles give the polynomial hierarchy, no oracle decides everything, and every polynomial-time machine with a query tape is
covered. Three examples show where the definitions ask more or less than such a machine.
-/

noncomputable section

namespace Complexity.Sanity.ClassesOracles

open TuringMachine PromiseProblem ProofSystems Filter ClassesTime ClassesLanguages

section
variable {X Y Q A : Type}

/-- An algorithm learns nothing about its oracle but the answers to its questions. -/
theorem run_congr (M : OracleAlgorithm X Q A Y) {O O' : Q → A} (x : X)
    (same : ∀ k < M.rounds x, O' (M.query x (M.answers O x k)) = O (M.query x (M.answers O x k))) :
    M.run O' x = M.run O x := by
  have (k : ℕ) (le : k ≤ M.rounds x) : M.answers O' x k = M.answers O x k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [OracleAlgorithm.answers, OracleAlgorithm.answers, ih (by omega), same k (by omega)]
  rw [OracleAlgorithm.run, this _ le_rfl, OracleAlgorithm.run]

/-- A list is the list of the true answers exactly if each entry answers the question that the earlier ones lead to. -/
theorem eq_answers_iff (M : OracleAlgorithm X Q Bool Y) (O : Q → Bool) (x : X) (l : List Bool) :
    l = M.answers O x l.length ↔ ∀ i < l.length, l.getD i false = O (M.query x (l.take i)) := by
  induction l using List.reverseRecOn with
  | nil => simp [OracleAlgorithm.answers]
  | append_singleton l b ih =>
    have old (i) (hi : i < l.length) : (l ++ [b]).getD i false = l.getD i false ∧ (l ++ [b]).take i = l.take i :=
      ⟨by simp [List.getElem?_append_left hi], List.take_append_of_le_length hi.le⟩
    rw [List.length_append, List.length_singleton, OracleAlgorithm.answers, Nat.forall_lt_succ_right]
    constructor
    · intro h
      obtain ⟨front, last⟩ := List.append_inj' h rfl
      refine ⟨fun i hi => by rw [(old i hi).1, (old i hi).2]; exact ih.1 front i hi, ?_⟩
      simpa [← front] using last
    · rintro ⟨front, last⟩
      have eq := ih.2 fun i hi => by simpa only [(old i hi).1, (old i hi).2] using front i hi
      rw [← eq]
      simpa using last

variable {C D : Set Lang}

/-- An algorithm with an oracle can be replaced by guessing the answers and checking each of them. -/
theorem PWith_subset_withWitness [Robust D] (yes : C ⊆ D) (no : co C ⊆ D) : PWith C ⊆ withWitness D := by
  classical
  rintro L ⟨O, hO, M, hM, run, -⟩
  have rounds := hM.rounds
  have query := hM.query
  have output := hM.output
  have ask : PTime (ext (ext enc fun _ : List Bool => List Bool) fun _ => ℕ) fun p => M.query p.1.1 (p.1.2.take p.2) := by
    polytime
  have inO := PIn.of_mem hO ask
  have each : PIn (ext (ext enc fun _ : List Bool => List Bool) fun _ => ℕ)
      (fun p => p.1.2.getD p.2 false = decide (M.query p.1.1 (p.1.2.take p.2) ∈ O)) D :=
    (Robust.cases (c := fun p => p.1.2.getD p.2 false = true) (by polytime) (inO.mono yes) (inO.not.mono no)).congr
      fun p => by cases p.1.2.getD p.2 false <;> simp
  have all := Robust.all (e := ext enc fun _ : List Bool => List Bool) (n := fun p => p.2.length)
    (r := fun p i => p.2.getD i false = decide (M.query p.1 (p.2.take i) ∈ O)) (by polytime) each
  refine Robust.mem ((PIn.exists_length_le (b := M.rounds)
    (q := fun x l => (l.length = M.rounds x ∧ M.output x l = true) ∧
      ∀ i < l.length, l.getD i false = decide (M.query x (l.take i) ∈ O)) rounds.ptime
    (.guard (by polytime) all)).congr fun x => ?_)
  have verdict : M.output x (M.answers (fun q => decide (q ∈ O)) x (M.rounds x)) = true ↔ x ∈ L := by
    rw [show M.output x _ = _ from congrFun run x, decide_eq_true_iff]
  refine ⟨fun mem => ⟨M.answers (fun q => decide (q ∈ O)) x (M.rounds x), by simp,
    ⟨by simp, verdict.2 mem⟩, (eq_answers_iff M (fun q => decide (q ∈ O)) x _).1 (by rw [M.length_answers])⟩, ?_⟩
  rintro ⟨l, -, ⟨length, accepts⟩, right⟩
  rw [(eq_answers_iff M (fun q => decide (q ∈ O)) x l).2 right, length] at accepts
  exact verdict.1 accepts

/-- An oracle from one level of the hierarchy leads no further than the next level. So `P ^ NP` is inside `Σ₂ ∩ Π₂`. -/
theorem PWith_SigmaP_subset (k : ℕ) : PWith (SigmaP k) ⊆ SigmaP (k + 1) ∩ PiP (k + 1) := by
  have sub : PWith (SigmaP k) ⊆ SigmaP (k + 1) := fun L h => by
    have := PWith_subset_withWitness (D := SigmaP (k + 1)) (SigmaP_mono k.le_succ) (PiP_subset_SigmaP_succ k) h
    rwa [SigmaP_succ, withWitness_withWitness] at this
  exact Set.subset_inter sub (co_subset_comm.1 ((co_PWith (C := SigmaP k)).trans_subset sub))

/-- The definitions of the hierarchy by quantifiers and by oracles agree. -/
theorem withWitness_PWith_SigmaP (k : ℕ) : withWitness (PWith (SigmaP k)) = SigmaP (k + 1) := by
  refine Set.Subset.antisymm (fun L h => ?_) (withWitness_mono fun L h => ?_)
  · have := withWitness_mono ((PWith_SigmaP_subset k).trans Set.inter_subset_left) h
    rwa [SigmaP_succ, withWitness_withWitness] at this
  · rw [← co_PWith]
    exact subset_PWith h

/-- `NP ^ NP = Σ₂`. -/
theorem withWitness_PWith_NP : withWitness (PWith NP) = SigmaP 2 := SigmaP_one ▸ withWitness_PWith_SigmaP 1

end

/-- An oracle in `P`, such as the empty one, adds nothing. -/
theorem PWith_P : PWith P = P := by
  classical
  refine Set.Subset.antisymm (fun L ⟨O, hO, h⟩ => mem_P_iff.2 (PTime.polyTime ?_)) subset_PWith
  exact (PolyTimeWith.oTime h).ptime ((mem_P_iff.1 hO).pdec.pull _ (PTime.var (ι := fun _ => List Bool)))

/-- An oracle for NP decides the languages of NP and their complements. -/
theorem NP_union_coNP_subset : NP ∪ coNP ⊆ PWith NP :=
  Set.union_subset subset_PWith ((co_mono subset_PWith).trans co_PWith.subset)

/-- With no oracle to choose from, `P ^ C` is empty. -/
theorem PWith_empty : PWith ∅ = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨_, h, _⟩ => h

/-- No algorithm of polynomial time finds out, for every oracle, whether the oracle accepts a string as long as the input. -/
theorem not_search_every_oracle {M : OracleAlgorithm (List Bool) (List Bool) Bool Bool} (h : M.IsPolyTime) :
    ¬∀ O x, M.run O x = true ↔ ∃ q, q.length = x.length ∧ O q = true := by
  classical
  intro right
  obtain ⟨c, few⟩ := PBound.le_poly_length (x := fun x => x) h.rounds.ptime.pbound
  obtain ⟨n, large⟩ : ∃ n, poly c n < 2 ^ n := (eventually_poly_lt c).exists.imp fun _ h => by omega
  let x := List.replicate n true
  let asked := (Finset.range (M.rounds x)).image fun k => M.query x (M.answers (fun _ => false) x k)
  obtain ⟨q, fresh⟩ : ∃ q : Fin n → Bool, List.ofFn q ∉ asked := by
    by_contra! all
    have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := asked) (fun q : Fin n → Bool => List.ofFn q)
      (fun q _ => all q) List.ofFn_injective.injOn
    have many : 2 ^ n ≤ M.rounds x := by simpa using this.trans Finset.card_image_le
    have : M.rounds x ≤ poly c n := by simpa [x] using few x
    omega
  have same := run_congr M (O := fun _ => false) (O' := fun s => decide (s = List.ofFn q)) x fun k lt =>
    decide_eq_false fun eq => fresh (eq ▸ Finset.mem_image_of_mem _ (Finset.mem_range.2 lt))
  obtain ⟨_, -, no⟩ := (right _ x).1 (same ▸ (right _ x).2 ⟨List.ofFn q, by simp [x], by simp⟩)
  exact Bool.false_ne_true no

section Oracles

variable {α Q A β : Type}

/-- The first answers are the beginning of the list of all answers. -/
theorem take_answers (M : OracleAlgorithm α Q A β) (O : Q → A) (x : α) {i k : ℕ} (le : i ≤ k) :
    (M.answers O x k).take i = M.answers O x i := by
  induction k, le using Nat.le_induction with
  | base => exact List.take_of_length_le (by simp)
  | succ k le ih => rw [OracleAlgorithm.answers, List.take_append_of_le_length (by simpa), ih]

variable [Coded α] [Coded Q] [Coded A] [Coded β]

/-- A polynomial-time algorithm asks polynomially many questions. -/
theorem rounds_le {M : OracleAlgorithm α Q A β} (h : M.IsPolyTime) : ∃ c, ∀ x, M.rounds x ≤ poly c (codeLength x) :=
  h.rounds.ptime.pbound.le_poly_size

/-- A machine computes at most one function. -/
theorem eq_of_computesIn {M : TuringMachine} {f g : α → β} {T T' : α → ℕ} (hf : M.ComputesIn f T) (hg : M.ComputesIn g T') :
    f = g := funext fun a => encode_injective ((hf a).unique (hg a))

/-- Countably many functions take polynomial time. -/
theorem countable_polyTime : {f : α → β | PolyTime f}.Countable := by
  have all (f : {f : α → β | PolyTime f}) :
      ∃ (M : TuringMachine) (c : ℕ), M.ComputesIn f.val fun a => (codeLength a + 1) ^ c := f.2
  choose M c h using all
  exact Set.countable_coe_iff.1 (Function.Injective.countable (f := M) fun f g same =>
    Subtype.ext (eq_of_computesIn (h f) (same ▸ h g)))

/-- No oracle decides everything: with a fixed oracle, countably many functions take polynomial time. -/
theorem countable_polyTimeWith (O : Q → A) : {f : α → β | PolyTimeWith O f}.Countable := by
  refine (((countable_polyTime (α := α) (β := ℕ)).prod ((countable_polyTime (α := α × List A) (β := Q)).prod
    (countable_polyTime (α := α × List A) (β := β)))).image fun p =>
      OracleAlgorithm.run ⟨p.1, Function.curry p.2.1, Function.curry p.2.2⟩ O).mono ?_
  rintro _ ⟨M, hM, rfl, -⟩
  exact ⟨(M.rounds, fun p => M.query p.1 p.2, fun p => M.output p.1 p.2), ⟨hM.rounds, hM.query, hM.output⟩, rfl⟩

/-- For every oracle `O`, some language is outside `P ^ O`. -/
theorem exists_notMem_PWith (O : Lang) : ∃ L, L ∉ PWith {O} := by
  classical
  have : (PWith {O}).Countable := by
    refine ((countable_polyTimeWith (α := List Bool) (β := Bool) fun q => decide (q ∈ O)).image
      fun f => {x | f x = true}).mono ?_
    rintro L ⟨_, rfl, h⟩
    exact ⟨_, h, by simp⟩
  exact (exists_ofLengths_notMem this).elim fun _ h => ⟨_, h⟩

/-- A function of polynomial time needs no question, as long as there is one that could be asked. -/
theorem PolyTime.polyTimeWith [Nonempty Q] (O : Q → A) {f : α → β} (h : PolyTime f) : PolyTimeWith O f := by
  refine ⟨⟨fun _ => 0, fun _ _ => Classical.arbitrary Q, fun x _ => f x⟩,
    ⟨by polytime, (PTime.const _).polyTime, by polytime, 0, fun _ _ lt => absurd lt (Nat.not_lt_zero _)⟩, rfl, 0, fun x => ?_⟩
  rw [pow_zero]
  exact le_rfl

/-- An algorithm has to name a question, so the type of questions must not be empty. -/
theorem not_polyTimeWith_of_isEmpty [Nonempty α] [IsEmpty Q] (O : Q → A) (f : α → β) : ¬PolyTimeWith O f :=
  fun ⟨M, _⟩ => isEmptyElim (M.query Classical.ofNonempty [])

end Oracles

/-- Questions and outputs must be well formed whatever the answers are. So a value that is copied from the
oracle is computed as a pair, but not always as a member of a type whose codes cannot be recognized. -/
theorem typed_output : ∃ h : ℕ → Bool,
    PolyTimeWith h (fun n => (n, h n)) ∧ ¬PolyTimeWith h fun n => (⟨(n, h n), rfl⟩ : Graph h) := by
  by_contra! all
  replace all (h : ℕ → Bool) :=
    all h ((OTime.ask (O := fun _ => h) PTime.self).apply fun n b => (n, b)).polyTimeWith
  choose M fast run _ using all
  choose T c computes using fun h => (fast h).output
  refine not_injective T fun h h' same => funext fun n => ?_
  let l := (M h).answers h n ((M h).rounds n)
  have first : (M h).output n l = ⟨(n, h n), rfl⟩ := congrFun (run h) n
  have code := (computes h (n, l)).unique (same ▸ computes h' (n, l))
  have pair : (n, h n) = ((M h').output n l).val := encode_injective (β := ℕ × Bool) (by
    rw [show encode (n, h n) = encode ((M h).output n l) by rw [first]; rfl]; exact code)
  simpa [← pair] using ((M h').output n l).2

/-- `IsPolyTime` counts time in the input and the answers together. An oracle that only gives long answers
then buys time: every language in `E` is decided. `PolyTimeWith` excludes this, since it bounds the answers. -/
theorem long_answers {L : Lang} (h : L ∈ E) : ∃ M : OracleAlgorithm (List Bool) ℕ ℕ Bool, M.IsPolyTime ∧
    ∀ x, M.run (fun n => 2 ^ n) x = true ↔ x ∈ L := by
  classical
  obtain ⟨F, hF, same⟩ := PTime.exists_on_trees (PTime.decide (mem_E_iff.1 h)) false
  refine ⟨⟨fun _ => 1, fun x _ => x.length, fun x l => F (enc (x, l.headD 0))⟩,
    ⟨(PTime.const 1).polyTime, PTime.self.fst.length.polyTime, PTime.polyTime ?_, 2, fun x _ _ => ?_⟩, fun x => ?_⟩
  · exact hF.pull (fun p : List Bool × List ℕ => enc (p.1, p.2.headD 0))
      (PTime.self.fst.pair (PTime.self.snd.headD (.const 0)))
  · have := length_lt_size_enc x
    simp only [codeLength_eq, size_enc_nat]
    nlinarith
  · exact Iff.trans (by rw [← same x]; rfl) (decide_eq_true_iff (p := x ∈ L))

/-- No oracle lets `PolyTimeWith` compute `2 ^ n` in unary: answers of that length are too long to be read. -/
theorem not_polyTimeWith_two_pow (O : ℕ → ℕ) : ¬PolyTimeWith O fun n : ℕ => 2 ^ n := fun h => by
  obtain ⟨c, le⟩ := PBound.le_poly_of_size_le (m := fun n => n) h.oTime.size 2 fun n => by rw [size_enc_nat]; omega
  obtain ⟨n, lt⟩ := (eventually_poly_lt c).exists
  have := le n
  simp only [size_enc_nat] at this
  omega

/-! ## Machines with a query tape -/

/-- The oracle machine of the textbooks. It writes its questions on the output tape, and some of its states are query states,
each with a next state for either answer. -/
structure QueryMachine extends TuringMachine where
  ask : Fin states → Option (Bool → Fin states)

namespace QueryMachine

variable (M : QueryMachine)

/-- One step, where `b` is the oracle's answer to the string on the query tape. A query erases that tape. -/
def answered (b : Bool) (x : List Bool) (c : M.Config) : M.Config :=
  match c.state.bind M.ask with
  | some next => { c with state := some (next b), output := [] }
  | none => M.step x c

/-- The configuration after some steps with the oracle `O`. -/
def runWith (O : List Bool → Bool) (x : List Bool) : ℕ → M.Config
  | 0 => M.run x 0
  | t + 1 => M.answered (O (runWith O x t).output) x (runWith O x t)

variable {M}

/-- After `t` steps the work heads, the written cells and the output lie within distance `t`, and the input head is on its tape. -/
theorem fits (O : List Bool → Bool) (x : List Bool) (t : ℕ) : (M.runWith O x t).inputHead ≤ x.length + 1 ∧
    (∀ k, ((M.runWith O x t).head k).natAbs ≤ t) ∧ (∀ k (i : ℤ), t < i.natAbs → (M.runWith O x t).tape k i = none) ∧
    (M.runWith O x t).output.length ≤ t := by
  induction t with
  | zero => exact ⟨Nat.le_add_left .., fun _ => le_rfl, fun _ _ _ => rfl, le_rfl⟩
  | succ t ih =>
    obtain ⟨input, heads, blank, short⟩ := ih
    rw [runWith, answered]
    generalize M.runWith O x t = c at *
    split
    · exact ⟨input, fun k => (heads k).trans t.le_succ, fun k i far => blank k i (by omega), Nat.zero_le _⟩
    · cases state : c.state with
      | none =>
        rw [step_of_halted state]
        exact ⟨input, fun k => (heads k).trans t.le_succ, fun k i far => blank k i (by omega), by omega⟩
      | some q =>
        rw [step_of_running state]
        refine ⟨min_le_right .., fun k => ?_, fun k i far => ?_, ?_⟩
        · have := ((M.act x c q).move k).natAbs_offset_le
          have := heads k
          dsimp only
          omega
        · have := heads k
          dsimp only
          rw [ite_eq_right (by omega), blank k i (by omega)]
        · cases (M.act x c q).print <;> simp <;> omega

/-- A snapshot of that size loses nothing. -/
theorem config_snapshot (O : List Bool → Bool) (x : List Bool) {t s : ℕ} (le : t ≤ s) :
    ((M.runWith O x t).snapshot x.length s s).config = M.runWith O x t := by
  obtain ⟨input, heads, blank, short⟩ := fits (M := M) O x t
  generalize M.runWith O x t = c at *
  obtain ⟨q, j, tape, head, out⟩ := c
  simp only [Config.snapshot, Snapshot.config, Config.mk.injEq] at *
  refine ⟨trivial, by omega, ?_, ?_, List.take_of_length_le (by omega)⟩
  · funext k i
    split
    · exact congrArg _ (by omega)
    · exact (blank k i (by omega)).symm
  · funext k
    have := heads k
    omega

/-- One step takes polynomial time once the answer is known. -/
theorem pConfig_answered {α : Type} {e : α → Tree} {c : α → M.Config} {x : α → List Bool} {b : α → Bool} (h : PConfig e c)
    (hx : PTime e x) (hb : PTime e b) (le : ∀ a, (c a).inputHead ≤ (x a).length + 1) :
    PConfig e fun a => M.answered (b a) (x a) (c a) := by
  classical
  have step := h.step hx le
  have plain : PDec e fun a => (c a).state.bind M.ask = none :=
    (PDec.eq (PTime.app (fun _ (q : Option (Fin M.states)) => (q.bind M.ask).isNone) _ (.const _) h.state)
      (.const true)).congr fun _ => by simp
  have next : PTime e fun a => ((c a).state.bind M.ask).map fun next => next (b a) :=
    PTime.app (fun _ (v : Option (Fin M.states) × Bool) => (v.1.bind M.ask).map fun next => next v.2) _ (.const _)
      (h.state.pair hb)
  refine ⟨(PTime.ite plain step.state next).congr fun a => ?_, (PTime.ite plain step.inputHead h.inputHead).congr fun a => ?_,
    fun k => (PTime.ite plain.weaken (step.tape k) (h.tape k)).congr fun a => ?_,
    fun k => (PTime.ite plain (step.head k) (h.head k)).congr fun a => ?_,
    (PTime.ite plain step.output .nil).congr fun a => ?_⟩ <;> unfold answered <;> split <;> simp only [*, ↓reduceIte, reduceCtorEq, Option.map_some]

/-- `PolyTimeWith` covers the oracle machines. What such a machine prints in polynomial time, on an input that is
computed from the argument, is computed in polynomial time with the oracle. -/
theorem polyTimeWith {α : Type} [Coded α] {O : List Bool → Bool} {x y : α → List Bool} (hx : PolyTime x) (k c : ℕ)
    (prints : ∀ a, (M.runWith O (x a) (c * (x a).length ^ k + c)).output = y a) : PolyTimeWith O y := by
  replace hx := hx.ptime
  let T (a : α) : ℕ := c * (x a).length ^ k + c
  have hT : PTime enc T := by unfold T; ptime
  obtain ⟨b, hb, small⟩ := M.bounded_snapshot hx.length hT hT
  let e := ext (ext (enc : α → Tree) fun _ => ℕ) fun p => M.Snapshot (x p.1).length (T p.1) (T p.1)
  have back : PTree e fun p => enc p.1.1 := PTree.self.fst.fst
  have now : PConfig e fun p => p.2.config := pConfig_config PTime.var (hT.pull _ back)
  have back' : PTree (ext e fun _ => Bool) fun p => enc p.1.1.1 := PTree.self.fst.fst.fst
  have now' : PConfig (ext e fun _ => Bool) fun p => p.1.2.config := pConfig_config PTime.var.weaken (hT.pull _ back')
  have next : PTime (ext e fun _ => Bool) fun p =>
      (M.answered p.2 (x p.1.1.1) p.1.2.config).snapshot (x p.1.1.1).length (T p.1.1.1) (T p.1.1.1) :=
    (pConfig_answered now' (hx.pull _ back') .var fun p => Nat.le_of_lt_succ p.1.2.1.2.1.2).snapshot
      (hx.pull _ back').length (hT.pull _ back') (hT.pull _ back')
  have step : OTime e (fun p => (M.answered (O p.2.config.output) (x p.1.1) p.2.config).snapshot
      (x p.1.1).length (T p.1.1) (T p.1.1)) fun _ => O :=
    (OTime.ask (O := fun _ => O) now.output).apply
      (fun p b => (M.answered b (x p.1.1) p.2.config).snapshot (x p.1.1).length (T p.1.1) (T p.1.1)) next
  have start : PTime enc fun a => (M.runWith O (x a) 0).snapshot (x a).length (T a) (T a) :=
    PConfig.snapshot ⟨.const _, .const _, fun _ => .const _, fun _ => .const _, .const _⟩ hx.length hT hT
  have final : OTime enc (fun a => (M.runWith O (x a) (T a)).snapshot (x a).length (T a) (T a)) fun _ => O :=
    OTime.recurrence_of_small (O := fun _ => O)
      (σ := fun a i => (M.runWith O (x a) i).snapshot (x a).length (T a) (T a))
      (fun a _ p => (M.answered (O p.config.output) (x a) p.config).snapshot (x a).length (T a) (T a))
      (fun a i hi => by rw [config_snapshot _ _ hi.le]; rfl) hT start step hb fun a _ _ => small a _
  refine OTime.polyTimeWith ((final.apply (fun _ p => p.config.output) (pConfig_config .var hT.weaken).output).congr
    fun a => ?_)
  rw [config_snapshot _ _ le_rfl, prints a]

open Classical in
/-- What an oracle machine decides in polynomial time with the oracle `O` is in `P ^ O`. -/
theorem mem_PWith {O L : Lang} (k c : ℕ) (decides : ∀ x,
    (M.runWith (fun q => decide (q ∈ O)) x (c * x.length ^ k + c)).output = [decide (x ∈ L)]) : L ∈ PWith {O} :=
  ⟨O, rfl, OTime.polyTimeWith (((polyTimeWith (x := fun x => x) PTime.self.polyTime k c decides).oTime.apply
    fun _ y => decide (y = [true])).congr fun x => by simp)⟩

end QueryMachine

end Complexity.Sanity.ClassesOracles
