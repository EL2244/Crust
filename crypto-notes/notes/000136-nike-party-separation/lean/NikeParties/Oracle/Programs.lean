import NikeParties.Oracle.Runs
import Shared.Complexity.Machines.Universal

/-!
# Descriptions of efficient algorithms

The union bounds of Section 7 are over descriptions. At one value of the security parameter, an efficient algorithm is
described by its machine and its advice. A description, with a budget `N`, gives an algorithm that makes at most `N`
queries to any table, with at most `N` steps between them. On the true table it does what the efficient algorithm does,
once the budget is a large enough polynomial.
-/

noncomputable section

namespace NikeParties

open Complexity Filter
open Cryptography.QueryAlg

variable {X Y : Type} [Coded X] [Coded Y] {k : ℕ} {T : Table} {O H : Oracle} {u : Uniformity}

/-! ## Polynomial budgets -/

/-- `∀ᶠ (n, N) in padded, …` says that something holds whenever `N` exceeds a certain polynomial in `n`. -/
def padded : Filter (ℕ × ℕ) where
  sets := {s | ∃ b : ℕ → ℕ, PBound enc b ∧ ∀ n N, b n ≤ N → (n, N) ∈ s}
  univ_sets := ⟨_, .const 0, fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨b, hb, h⟩ sub => ⟨b, hb, fun n N le => sub (h n N le)⟩
  inter_sets := fun ⟨_, hb, h⟩ ⟨_, hb', h'⟩ =>
    ⟨_, hb.add hb', fun n N le => ⟨h n N (le_of_add_le_left le), h' n N (le_of_add_le_right le)⟩⟩

theorem padded_ge {b : ℕ → ℕ} (h : PBound enc b) : ∀ᶠ p in padded, b p.1 ≤ p.2 := ⟨b, h, fun _ _ => id⟩

theorem exists_budget {q : ℕ × ℕ → Prop} (h : ∀ᶠ p in padded, q p) :
    ∃ N : ℕ → ℕ, PTime enc N ∧ Tendsto N atTop atTop ∧ ∀ n, q (n, N n) := by
  obtain ⟨b, hb, h⟩ := h
  obtain ⟨N, hN, le⟩ := (hb.add PTime.self.pbound).exists_ptime
  exact ⟨N, hN, tendsto_atTop_mono (fun n => le_of_add_le_right (le n)) tendsto_id,
    fun n => h n _ (le_of_add_le_left (le n))⟩

/-- The values `x` with `S n x` have length polynomial in `n`. -/
def Short (S : ℕ → X → Prop) : Prop := ∀ᶠ p in padded, ∀ x, S p.1 x → codeLength x ≤ p.2

theorem Short.bound {S : ℕ → X → Prop} (h : Short S) {b : ℕ × X → ℕ} (hb : PBound enc b) :
    ∀ᶠ p in padded, ∀ x, S p.1 x → b (p.1, x) ≤ p.2 := by
  obtain ⟨m, hm, short⟩ := h
  obtain ⟨b', hb', le⟩ := PBound.uniform (β := fun _ => X) (m := fun n x => b (n, x))
    (hb.pull (fun p : Σ _ : ℕ, X => (p.1, p.2)) .self) hm
  exact ⟨b', hb', fun n N big x hx => (le n x ((codeLength_eq x).ge.trans (short n _ le_rfl x hx))).trans big⟩

theorem Short.withWord {S : ℕ → X → Prop} (h : Short S) {b : ℕ × X → ℕ} (hb : PBound enc b) :
    Short fun n (p : X × Word) => S n p.1 ∧ p.2.length ≤ b (n, p.1) := by
  refine (h.bound ((PTime.self.snd.codeLength.pbound.add ((PBound.const 4).mul hb)).add (.const 2))).mono
    fun p le (x, w) ⟨hx, length⟩ => le_trans ?_ (le x hx)
  linarith [codeLength_pair x w, codeLength_word_le w]

theorem Short.withTape {S : ℕ → X → Prop} (h : Short S) (c : ℕ) :
    Short fun n (p : X × Word) => S n p.1 ∧ p.2.length ≤ poly c (n + codeLength p.1) :=
  h.withWord (b := fun p => poly c (p.1 + codeLength p.2)) (PTime.pbound (by polytime))

theorem Efficient.short {f : ℕ → X → Y} (h : Efficient O u f) {S : ℕ → X → Prop} (hS : Short S) :
    ∀ᶠ p in padded, ∀ x, S p.1 x → codeLength (f p.1 x) ≤ p.2 := by
  simpa only [codeLength_eq] using hS.bound h.size

theorem short_unit : Short fun _ (_ : Unit) => True := (padded_ge (.const 1)).mono fun _ le _ _ => le

theorem PPT.short {μ : ℕ → Unit → Law Y} (h : PPT O u μ) : Short fun n y => y ∈ (μ n ()).support := by
  obtain ⟨g, c, hg, eq⟩ := h
  refine (hg.short (short_unit.withTape c)).mono fun p le y hy => ?_
  simp only [eq, Law.mem_support_map] at hy
  obtain ⟨tape, mem, rfl⟩ := hy
  exact le _ ⟨trivial, (mem_support_randomWord.1 mem).le⟩

/-! ## Programs -/

section
variable [Data Y] [Inhabited Y]

/-- The output of the Turing machine with the description `w`, when it has `N` steps and room for `N` bits. -/
def interpret (N : ℕ) (w : Word) (x : X) : Y :=
  let y := decode Y (((TuringMachine.ofString w).result (encode x) N).getD [])
  if codeLength y ≤ N then y else default

theorem interpret_short (N : ℕ) (w : Word) (x : X) :
    (enc (interpret N w x : Y)).size ≤ N ∨ (interpret N w x : Y) = default := by
  rw [← codeLength_eq, interpret]
  split_ifs with h
  exacts [.inl h, .inr rfl]

@[ptime] theorem ptime_interpret {α : Type} {e : α → Complexity.Tree} {N : α → ℕ} {w : α → Word} {x : α → X}
    (hN : PTime e N) (hw : PTime e w) (hx : PTime e x) : PTime e fun a => (interpret (N a) (w a) (x a) : Y) :=
  have output := ptime_decode (Y := Y) ((TuringMachine.ptime_ofString_result hw hx.encode hN).optionGetD .nil)
  .ite (.leNat output.codeLength hN) output (.const _)

theorem exists_interpret {f : X → Y} (h : PolyTime f) :
    ∃ (w : Word) (b : X → ℕ), PBound enc b ∧ ∀ x N, b x ≤ N → interpret N w x = f x := by
  obtain ⟨M, c, computes⟩ := h
  obtain ⟨w, eq⟩ := M.exists_description
  refine ⟨w ++ [], _, (PTime.self.codeLength.pbound.add (.const 1)).pow c, fun x N le => ?_⟩
  have outputs := (computes x).mono le
  rw [interpret, eq, TuringMachine.result_eq_some.2 outputs, Option.getD_some, decode_encode]
  exact ite_eq_left outputs.length_le

end

/-- An efficient algorithm at one value of the security parameter. -/
structure Program where
  /-- Three machines: for the number of questions, for the next question, and for the output. -/
  machines : Word × Word × Word
  advice : Tree
  /-- The security parameter. -/
  n : ℕ
  /-- The degree of the polynomial that gives the number of coins. -/
  degree : ℕ

instance : Coded Program :=
  .comap (fun p : Program => (p.machines, p.advice, p.n, p.degree)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

instance : Data Program where
  nonempty := ⟨([], [], []), .nil, 0, 0⟩
  recognized := Data.recognized.of_codes (fun _ (p : Program) => (p.machines, p.advice, p.n, p.degree))
    (fun _ _ => rfl) fun _ (a, b, c, d) => ⟨⟨a, b, c, d⟩, rfl⟩

namespace Program

variable [Data Y] [Inhabited Y] (p : Program) (H : Oracle) (N : ℕ)

/-- Run the program on `x`, and let it ask at most `N` questions. -/
def alg (x : X) : Alg Y :=
  let input := (p.advice, p.n, x)
  (questions H (fun l => interpret N p.machines.2.1 (input, l)) (min (interpret N p.machines.1 input) N)).map fun l =>
    interpret N p.machines.2.2 (input, l)

/-- Run the program on `x`, with as much of the tape as it needs. -/
def randomAlg (x : X) (tape : Word) : Alg Y := p.alg H N (x, tape.take (poly p.degree (p.n + codeLength x)))

theorem atMost_alg (x : X) : (p.alg H N x : Alg Y).AtMost N := ((atMost_questions ..).map _).mono (min_le_right ..)

theorem asksShort_alg (x : X) : AsksShort (p.alg H N x : Alg Y) N := by
  refine (asksShort_questions (fun l w eq => ?_) _).map _
  have short := (eq ▸ interpret_short (Y := Word) N p.machines.2.1 ((p.advice, p.n, x), l)).resolve_right nofun
  exact (Nat.le_of_succ_le (length_lt_size_enc (false :: w)).le).trans short

theorem runs_alg : Runs H fun x : ℕ × Program × X => (x.2.1.alg H x.1 x.2.2 : Alg Y) :=
  (Runs.questions (fun (x : ℕ × Program × X) l => interpret x.1 x.2.1.machines.2.1 ((x.2.1.advice, x.2.1.n, x.2.2), l))
    fun x => min (interpret x.1 x.2.1.machines.1 (x.2.1.advice, x.2.1.n, x.2.2)) x.1).map
      fun x l => interpret x.1 x.2.1.machines.2.2 ((x.2.1.advice, x.2.1.n, x.2.2), l)

theorem runs_randomAlg : Runs H fun x : ℕ × Program × X × Word => (x.2.1.randomAlg H x.1 x.2.2.1 x.2.2.2 : Alg Y) := by
  -- The degree is part of the input, so the polynomial is evaluated in binary.
  have used : PolyTime fun x : ℕ × Program × X × Word =>
      min (poly x.2.1.degree (x.2.1.n + codeLength x.2.2.1)) x.2.2.2.length :=
    (PTime.minBinary (by unfold poly; polytime) (by polytime)).polyTime
  simpa only [randomAlg, ← List.take_eq_take_min] using (runs_alg (Y := Y) H).pull fun x : ℕ × Program × X × Word =>
    (x.1, x.2.1, x.2.2.1, x.2.2.2.take (min (poly x.2.1.degree (x.2.1.n + codeLength x.2.2.1)) x.2.2.2.length))

end Program

/-- An efficient algorithm has programs, which need only a polynomial part of the table on short inputs. -/
theorem Efficient.exists_programs [Data Y] [Inhabited Y] {f : ℕ → X → Y} (h : Efficient (world T H) u f)
    (hT : T.IsFull k) {S : ℕ → X → Prop} (hS : Short S) (c : ℕ) :
    ∃ program : ℕ → Program, (Efficient (world T H) u fun n (_ : Unit) => program n) ∧
      (∀ n, (program n).n = n ∧ (program n).degree = c) ∧
      ∀ᶠ p in padded, ∀ x, S p.1 x → ((program p.1).alg H p.2 x).run (T.upTo k p.2).answer = f p.1 x := by
  obtain ⟨advice, allowed, h⟩ := h.exists_oTime
  obtain ⟨M, hM, computes⟩ :=
    OTime.exists_algorithm (x := fun p : ℕ × X => (advice p.1, p)) h Data.recognized Data.recognized
  obtain ⟨w₁, b₁, hb₁, rounds⟩ := exists_interpret hM.rounds
  obtain ⟨w₂, b₂, hb₂, next⟩ := exists_interpret hM.query
  obtain ⟨w₃, b₃, hb₃, output⟩ := exists_interpret hM.output
  obtain ⟨a, short⟩ := hM.short
  have input : Efficient (world T H) u fun n (x : X) => (.node (advice n) (enc (n, x)) : Complexity.Tree) :=
    .of_advice allowed (PTime.oTime PTree.self)
  have write : PTime (fun p : ℕ × Unit => .node (advice p.1) (enc p)) fun p => ((w₁, w₂, w₃), advice p.1, p.1, c) :=
    (PTime.const _).pair (.pair PTree.self.fst (.pair PTree.self.snd.fst (.const c)))
  refine ⟨fun n => ⟨(w₁, w₂, w₃), advice n, n, c⟩, .of_advice allowed write.oTime, fun _ => ⟨rfl, rfl⟩, ?_⟩
  have count := hM.rounds.ptime.pbound.pull_of_size (fun p : ℕ × X => (advice p.1, p)) input.size
  filter_upwards [hS.bound count, hS.bound ((PBound.add input.size (.const 1)).pow a),
    hS.bound (hb₁.pull_of_size (fun p : ℕ × X => (advice p.1, p)) input.size),
    (hS.withWord count).bound ((hb₂.add hb₃).pull_of_size (fun p : ℕ × X × Word => ((advice p.1, p.1, p.2.1), p.2.2))
      ((input.pull fun _ (p : X × Word) => p.1).map fun _ p t => (t, p.2)).size)]
    with ⟨n, N⟩ few brief start time x hx
  have answers (j : ℕ) (hj : j ≤ M.rounds (advice n, n, x)) :
      (questions H (fun l => interpret N w₂ ((advice n, n, x), l)) j).run (T.upTo k N).answer =
        M.answers (world T H) (advice n, n, x) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [run_questions_succ, ih (by omega), OracleAlgorithm.answers,
        next _ N (le_of_add_le_left (time (x, M.answers (world T H) (advice n, n, x) j) ⟨hx, by simp; omega⟩)),
        hT.world_upTo]
      have := short (advice n, n, x) (M.answers (world T H) (advice n, n, x) j) (by simpa using Nat.lt_of_succ_le hj)
      rw [codeLength_eq, codeLength_eq] at this
      exact (length_lt_size_enc _).le.trans (this.trans (brief x hx))
  simp only [Program.alg, run_map, rounds _ N (start x hx), min_eq_left (few x hx), answers _ le_rfl]
  exact (output _ N (le_of_add_le_right (time (x, _) ⟨hx, by simp⟩))).trans (computes (n, x))

theorem PPT.exists_programs [Data Y] [Inhabited Y] {f : ℕ → X → Law Y} (h : PPT (world T H) u f) (hT : T.IsFull k)
    {S : ℕ → X → Prop} (hS : Short S) :
    ∃ program : ℕ → Program, (Efficient (world T H) u fun n (_ : Unit) => program n) ∧
      ∀ᶠ p in padded, ∀ x, S p.1 x → ((randomWord p.2).map fun tape =>
        ((program p.1).randomAlg H p.2 x tape).run (T.upTo k p.2).answer) = f p.1 x := by
  obtain ⟨g, c, hg, eq⟩ := h
  obtain ⟨program, efficient, fields, runs⟩ := hg.exists_programs hT (hS.withTape c) c
  have coins : PTime enc fun p : ℕ × X => poly c (p.1 + codeLength p.2) := by polytime
  refine ⟨program, efficient, ?_⟩
  filter_upwards [runs, hS.bound coins.pbound] with p runs enough x hx
  rw [eq, ← randomWord_map_take (enough x hx), Law.map_map]
  refine Law.map_congr _ fun tape => ?_
  rw [Program.randomAlg, (fields _).1, (fields _).2]
  exact runs _ ⟨hx, List.length_take_le ..⟩

/-! ## Protocols -/

variable {m : ℕ}

/-- The programs of a protocol's algorithms. -/
abbrev Description (m : ℕ) : Type := Program × (Fin m → Program) × (Fin m → Program)

/-- The protocol with the description `D`, in which each algorithm gets `N` coins and `N` questions. -/
def Description.protocol (D : Description m) (H : Oracle) (N : ℕ) : OracleProtocol m where
  coins := N
  setup := D.1.randomAlg H N ()
  gen i := (D.2.1 i).randomAlg H N
  derive i state τ := (D.2.2 i).alg H N (state, τ)

theorem Description.asksAtMost (D : Description m) (H : Oracle) {N N' : ℕ} (h : N + m * (N + N) ≤ N') :
    (D.protocol H N).AsksAtMost N' :=
  ⟨N, fun _ => N, fun _ => N, by simpa using h, fun _ => Program.atMost_alg .., fun _ _ _ => Program.atMost_alg ..,
    fun _ _ _ => Program.atMost_alg ..⟩

theorem Description.asksShort (D : Description m) (H : Oracle) (N : ℕ) (tapes : Word × (Fin m → Word)) :
    AsksShort (execute (D.protocol H N) tapes) N :=
  (D.1.asksShort_alg H N _).bind fun _ => (AsksShort.each fun i => (D.2.1 i).asksShort_alg H N _).bind fun _ =>
    (AsksShort.each fun i => (D.2.2 i).asksShort_alg H N _).map _

/-- No key has more than `N` bits. -/
theorem Description.length_key_le {D : Description m} {N : ℕ} {tapes : Word × (Fin m → Word)} {i : Fin m} {z : Word}
    (h : z ∈ ((execute (D.protocol H N) tapes).run T.answer).2 i) : z.length ≤ N := by
  have short {X : Type} [Coded X] {w : Word} {x : X} (h : z ∈ (interpret N w x : List Word)) : z.length ≤ N :=
    (length_lt_size_enc z).le.trans
      ((size_enc_le_of_mem h).trans ((interpret_short N w x).resolve_right (List.ne_nil_of_mem h)))
  simp only [execute, run_bind, run_map, run_each, Description.protocol, Program.alg] at h
  exact short h

theorem psample_allTapes (H : Oracle) (m : ℕ) :
    Cryptography.PSample enc fun x : ℕ × Description m => allTapes (x.2.protocol H x.1) :=
  have one := psample_randomWord (PTime.self (α := ℕ × Description m)).fst
  one.prod (one.iid (.const (Fin m)))

/-- One machine executes all protocols. -/
theorem runs_execute (H : Oracle) (m : ℕ) :
    Runs H fun x : (ℕ × Description m) × Word × (Fin m → Word) => execute (x.1.2.protocol H x.1.1) x.2 := by
  have setup := (Program.runs_randomAlg (Y := Word) H).pull
    fun p : (ℕ × Description m) × Word => (p.1.1, p.1.2.1, (), p.2)
  have gen (i) := (Program.runs_randomAlg (Y := Word × Word) H).pull
    fun p : (ℕ × Description m) × Word × Word => (p.1.1, p.1.2.2.1 i, p.2)
  have derive (i) := (Program.runs_alg (Y := List Word) H).pull
    fun p : (ℕ × Description m) × Word × Transcript m => (p.1.1, p.1.2.2.2 i, p.2)
  exact .execute (fun x : ℕ × Description m => x.2.protocol H x.1) setup gen derive

/-- An efficient protocol has descriptions, which give the same executions once the budget is large enough. -/
theorem Protocol.IsEfficient.exists_descriptions {P : ℕ → Protocol m (List Word)} (h : IsEfficient (world T H) u P)
    (hT : T.IsFull k) : ∃ D : ℕ → Description m, (Efficient (world T H) u fun n (_ : Unit) => D n) ∧
      ∀ᶠ p in padded, (((D p.1).protocol H p.2).withTable (T.upTo k p.2)).execution = (P p.1).execution := by
  have inputs (i : Fin m) := (h.setup.bind (((PPT.pi h.gen).map fun _ crs first =>
    ((first i).2, crs, fun j => (first j).1)).pull fun _ (p : Unit × Word) => p.2)).short
  obtain ⟨setup, hsetup, sameSetup⟩ := h.setup.exists_programs hT short_unit
  choose gen hgen sameGen using fun i => (h.gen i).exists_programs hT h.setup.short
  choose derive hderive _ sameDerive using fun i => (h.derive i).exists_programs hT (inputs i) 0
  refine ⟨fun n => (setup n, (gen · n), (derive · n)), hsetup.pair ((Efficient.pi hgen).pair (.pi hderive)), ?_⟩
  filter_upwards [sameSetup, eventually_all.2 sameGen, eventually_all.2 sameDerive] with p sameSetup sameGen sameDerive
  simp only [Protocol.execution, OracleProtocol.withTable, Description.protocol, sameSetup () trivial]
  refine Law.bind_congr_support _ fun crs hcrs => ?_
  simp only [sameGen _ crs hcrs]
  exact Law.map_congr_support _ fun first hfirst => congrArg _ <| funext fun i =>
    sameDerive i _ (Law.mem_support_bind.2 ⟨crs, hcrs, Law.mem_support_map.2 ⟨first, hfirst, rfl⟩⟩)

end NikeParties
