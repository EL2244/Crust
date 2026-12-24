import EKEM.Machine.Probability
import EKEM.Hashing.Oracle
import EKEM.Scheme.Sizes
import EKEM.Correctness

/-! # Exhaustive search wins the game against eKEM

An attacker that asks for one challenge and reads the whole random oracle can choose the best secret key for the public
key and decapsulate. It is written as a decision tree, with one line for each node. -/

noncomputable section
namespace EKEM
open Shared.Quantum Function

namespace Exhaustive

/-- The instructions of the attacker. Array 0 holds the challenge, array 1 a question and array 2 its answer. -/
inductive Op
  | flip (c : Cell (Fin 3)) | clear (c : Cell (Fin 3)) | jump (c : Cell (Fin 3))
  | input (r : Register (Fin 3)) (c : Cell (Fin 3)) | hash (question answer : Register (Fin 3))
  | challenge (answer : Register (Fin 3))

def Op.instr {Line : Type} (target : Option Line) : Op → Instr Query Line (Fin 3) Empty
  | .flip c => .not c
  | .clear c => .cnot c c
  | .jump c => .jump c target
  | .input r c => .input r c
  | .hash question answer => .hash question answer
  | .challenge answer => .ask .challenge ⟨0, 0, 0⟩ answer

def Op.Fits (o : Op) : Prop :=
  ∀ s a b, (o.instr (Line := Empty) none).operation = .query s a b → a ≤ maxQuery ∧ b ≤ maxQuery

/-- After a jump the attacker goes on with `next true`, and otherwise with `next false`. -/
inductive Tree
  | halt
  | node (o : Op) (next : Bool → Tree)

namespace Tree

def nodes : Tree → List (Op × (Bool → Tree))
  | halt => []
  | node o next => (o, next) :: ((next true).nodes ++ (next false).nodes)

def Fits : Tree → Prop
  | halt => True
  | node o next => o.Fits ∧ ∀ b, (next b).Fits

theorem nodes_subset {t : Tree} {p} (h : p ∈ t.nodes) (b : Bool) : (p.2 b).nodes ⊆ t.nodes := by
  induction t with
  | halt => cases h
  | node o next ih =>
    simp only [nodes, List.mem_cons, List.mem_append] at h ⊢
    rcases h with rfl | h | h
    · cases b <;> simp
    all_goals exact fun q hq => by simp [ih _ h hq]

theorem Fits.op {t : Tree} (fits : t.Fits) {p} (h : p ∈ t.nodes) : p.1.Fits := by
  induction t with
  | halt => cases h
  | node o next ih =>
    simp only [nodes, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    exacts [fits.1, ih _ (fits.2 _) h, ih _ (fits.2 _) h]

variable (t : Tree)

def entry : (s : Tree) → s.nodes ⊆ t.nodes → Option {p // p ∈ t.nodes}
  | halt, _ => none
  | node o next, h => some ⟨(o, next), h List.mem_cons_self⟩

open Classical in
abbrev program : Program Query where
  Line := {p // p ∈ t.nodes}
  Array := Fin 3
  Qubit := Empty
  instr l := l.1.1.instr (t.entry _ (nodes_subset l.2 true))
  start := t.entry t fun _ => id
  next l := t.entry _ (nodes_subset l.2 false)
  output := 2

theorem after_program (l M) :
    t.program.after l M = t.entry _ (nodes_subset l.2 ((l.1.1.instr (Line := Empty) none).jumps M)) := by
  rw [Program.after_eq]
  obtain ⟨⟨o, next⟩, h⟩ := l
  cases o with
  | jump c => cases eq : M c <;> simp only [Op.instr, Instr.jumps, Instr.target, eq, cond]
  | _ => rfl

theorem halts (s : Tree) (h) : ∃ u, ∀ input M, t.program.HaltsWithin attackerSteps input (t.entry s h) M u := by
  induction s with
  | halt => exact ⟨0, fun _ _ => .halt⟩
  | node o next ih =>
    choose u hu using fun b => ih b (nodes_subset (h List.mem_cons_self) b)
    refine ⟨_ + (u true + u false), fun input M => .step fun y => ?_⟩
    rw [after_program]
    generalize Instr.jumps M _ = b
    exact (hu b _ _).mono (by cases b <;> omega)

variable {State : Type} (H : Hash) (game : Game Query State) (input : ℕ → Bool)

/-- The probability of the result 1. -/
def value : Tree → Memory (Fin 3) → State → ℝ
  | halt, M, _ => if M (2, 0) then 1 else 0
  | node (.challenge answer) next, M, s =>
    (game .challenge [] s).ex fun r => r.elim 0 fun r => (next false).value (answer.write (padded r.1) M) r.2
  | node o next, M, s =>
    let i := o.instr (Line := Empty) none
    (next (i.jumps M)).value (i.effect input (i.outcome H M false) M) s

theorem probFrom_entry (s : Tree) (h) : ∃ u, ∀ v ≥ u, ∀ M st,
    t.program.probFrom H game input (· 0 = true) v (t.entry s h) M st zeros = s.value H game input M st := by
  induction s with
  | halt => exact ⟨0, fun _ _ M _ => (Program.probFrom_none _).trans (by simp [value, zeros, normSq_ket])⟩
  | node o next ih =>
    choose u hu using fun b => ih b (nodes_subset (h List.mem_cons_self) b)
    refine ⟨u true + u false + 1, fun v le M st => ?_⟩
    obtain ⟨v, rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
    have rest (b M st) := hu b v (by cases b <;> omega) M st
    rw [entry, Program.probFrom, after_program]
    cases o with
    | challenge answer => exact Law.ex_congr _ fun r => by cases r; exacts [rfl, rest _ _ _]
    | _ => exact rest _ _ _

theorem exists_program (fits : t.Fits) : ∃ (A : Program Query) (T : ℕ), A.IsClassical ∧ A.QueriesFit maxQuery ∧
    A.CostsAtMost attackerSteps T ∧ ∀ H (game : Game Query State) s input,
      A.probIn H game s input (· 0 = true) = t.value H game (padded input) (fun _ => false) s := by
  obtain ⟨u, halts⟩ := t.halts t fun _ => id
  refine ⟨t.program, _, inferInstanceAs (IsEmpty Empty), fun l s a b eq => fits.op l.2 s a b ?_, ⟨u, le_rfl, (halts · _)⟩,
    fun H game s input => ?_⟩
  · obtain ⟨⟨o, _⟩, _⟩ := l
    cases o <;> exact eq
  · obtain ⟨v, eq⟩ := t.probFrom_entry H game (padded input) t fun _ => id
    exact t.program.probIn_eq fun v le => eq v le _ s

end Tree

/-! ## Reading bits -/

def set (c : Cell (Fin 3)) (b : Bool) (t : Tree) : Tree :=
  .node (.clear c) fun _ => if b then .node (.flip c) fun _ => t else t

/-- Writes the first `k` bits of `x` as a question. -/
def write (x : ℕ → Bool) : (k : ℕ) → Tree → Tree
  | 0, t => t
  | k + 1, t => write x k (set (1, k) (x k) t)

/-- A bit that the attacker can see. -/
inductive Probe
  | key (i : ℕ) | challenge (i : ℕ) | hash (x : List Bool) (i : ℕ)

def Probe.read : Probe → (Bool → Tree) → Tree
  | .key i, next => write i.testBit 64 (.node (.input ⟨1, 0, 64⟩ (2, 0)) fun _ => .node (.jump (2, 0)) next)
  | .challenge i, next => .node (.jump (0, i)) next
  | .hash x i, next =>
    write (padded x) x.length (.node (.hash ⟨1, 0, x.length⟩ ⟨2, 0, i + 1⟩) fun _ => .node (.jump (2, i)) next)

def Probe.bit (H : Hash) (input challenge : ℕ → Bool) : Probe → Bool
  | .key i => input (i % 2 ^ 64)
  | .challenge i => challenge i
  | .hash x i => H x i

open Classical in
/-- Reads the bits on a list, and outputs a function of them. -/
def decision (f : (Probe → Bool) → Bool) : List Probe → (Probe → Bool) → Tree
  | [], seen => set (2, 0) (f seen) .halt
  | p :: ps, seen => p.read fun b => decision f ps (update seen p b)

section
variable {State : Type} {H : Hash} {game : Game Query State} {input : ℕ → Bool} {t : Tree} {M : Memory (Fin 3)} {s : State}

theorem value_set {c b} : (set c b t).value H game input M s = t.value H game input (update M c b) s := by
  cases b <;> simp [set, Tree.value, Op.instr, Instr.effect, Instr.jumps] <;> congr <;> exact Subsingleton.elim ..

theorem value_write {x k} :
    (write x k t).value H game input M s = t.value H game input (Register.write ⟨1, 0, k⟩ x M) s := by
  induction k generalizing t with
  | zero => exact congrArg (t.value H game input · s) (funext fun c => by simp [Register.write])
  | succ k ih =>
    rw [write, ih, value_set]
    refine congrArg (t.value H game input · s) (funext fun ⟨a, i⟩ => ?_)
    simp only [Register.write, update_apply, Prod.mk.injEq]
    grind

theorem read_write {x k} : Register.read ⟨1, 0, k⟩ (Register.write ⟨1, 0, k⟩ x M) = first k x :=
  first_eq_first.2 fun i lt => by simp [Register.write, lt]

theorem value_read (p : Probe) (next : Bool → Tree) : ∃ M' : Memory (Fin 3), (∀ i, M' (0, i) = M (0, i)) ∧
    (p.read next).value H game input M s = (next (p.bit H input fun i => M (0, i))).value H game input M' s := by
  cases p with
  | key i =>
    simp only [Probe.read, value_write, Tree.value, Op.instr, Instr.effect, Instr.jumps, update_self, Register.address,
      read_write, Probe.bit]
    rw [List.take_of_length_le (by simp), ← binary, number_binary_eq_mod]
    exact ⟨_, by simp [Register.write], rfl⟩
  | challenge i => exact ⟨M, fun _ => rfl, rfl⟩
  | hash x i =>
    simp only [Probe.read, value_write, Tree.value, Op.instr, Instr.effect, Instr.jumps, Instr.outcome, read_write,
      first_padded rfl, Probe.bit]
    rw [show Register.write (Array := Fin 3) ⟨2, 0, i + 1⟩ (H x) _ (2, i) = H x i by simp [Register.write]]
    exact ⟨_, by simp [Register.write], rfl⟩

open Classical in
theorem value_decision {f ps seen} : (decision f ps seen).value H game input M s =
    if f fun p => if p ∈ ps then p.bit H input fun i => M (0, i) else seen p then 1 else 0 := by
  induction ps generalizing seen M with
  | nil => simp [decision, value_set, Tree.value]
  | cons p ps ih =>
    obtain ⟨M', same, eq⟩ := value_read (H := H) (game := game) (input := input) (M := M) (s := s) p
      fun b => decision f ps (update seen p b)
    rw [decision, eq, ih, funext same]
    congr 4 with q
    by_cases q = p <;> simp [*]

theorem fits_set {c b} (h : t.Fits) : (set c b t).Fits := ⟨nofun, fun _ => by cases b; exacts [h, ⟨nofun, fun _ => h⟩]⟩

theorem fits_write {x k} (h : t.Fits) : (write x k t).Fits := by
  induction k generalizing t with
  | zero => exact h
  | succ k ih => exact ih (fits_set h)

theorem fits_decision {f ps seen} (short : ∀ x i, .hash x i ∈ ps → x.length ≤ maxQuery ∧ i < maxQuery) :
    (decision f ps seen).Fits := by
  induction ps generalizing seen with
  | nil => exact fits_set trivial
  | cons p ps ih =>
    have rest (seen) := ih (seen := seen) fun x i h => short x i (List.mem_cons_of_mem _ h)
    cases p with
    | key i => rw [decision, Probe.read]; exact fits_write ⟨nofun, fun _ => ⟨nofun, fun _ => rest _⟩⟩
    | challenge i => exact ⟨nofun, fun _ => rest _⟩
    | hash x i =>
      exact fits_write ⟨by rintro _ _ _ ⟨⟩; exact short x i List.mem_cons_self, fun _ => ⟨nofun, fun _ => rest _⟩⟩

/-- Some classical attacker asks for one challenge and outputs any given function of the hash function, the first `a` bits
of the public keys and the first `c` bits of the challenge. -/
theorem exists_attacker (f : Hash → List Bool → List Bool → Bool) {a c : ℕ} (ha : a ≤ 2 ^ 64) (hc : c ≤ maxQuery) :
    ∃ (A : Program Query) (T : ℕ), A.IsClassical ∧ A.QueriesFit maxQuery ∧ A.CostsAtMost attackerSteps T ∧
      ∀ H ∈ (randomOracle maxQuery).support, ∀ (game : Game Query State) s keys,
        A.probIn H game s keys (· 0 = true) = (game .challenge [] s).ex fun r => r.elim 0 fun r =>
          if f H (first a (padded keys)) (first c (padded r.1)) then 1 else 0 := by
  classical
  have finite : {p : List Bool × ℕ | p.1.length ≤ maxQuery ∧ p.2 < maxQuery}.Finite :=
    (List.finite_length_le Bool _).prod (Set.finite_lt_nat _)
  let ps : List Probe := (List.range a).map .key ++ (List.range c).map .challenge ++
    finite.toFinset.toList.map fun p => .hash p.1 p.2
  let g (seen : Probe → Bool) := f (fun x i => seen (.hash x i)) (first a fun i => seen (.key i))
    (first c fun i => seen (.challenge i))
  obtain ⟨A, T, classical, fits, cost, prob⟩ :=
    (Tree.node (.challenge ⟨0, 0, c⟩) fun _ => decision g ps fun _ => false).exists_program (State := State)
      ⟨by rintro _ _ _ ⟨⟩; exact ⟨Nat.zero_le _, hc⟩, fun _ => fits_decision (by simp [ps])⟩
  refine ⟨A, T, classical, fits, cost, fun H hH game s keys => (prob ..).trans (Law.ex_congr _ ?_)⟩
  rintro (_ | r)
  · rfl
  obtain ⟨table, rfl⟩ := mem_support_law.1 hH
  refine value_decision.trans ?_
  simp only [g, Option.elim]
  congr 3
  · funext x i
    by_cases h : x.length ≤ maxQuery ∧ i < maxQuery <;> simp [ps, Probe.bit, Nat.lt_succ_iff, h]
  · exact first_eq_first.2 fun i lt => by
      simpa [ps, Probe.bit, lt] using congrArg (padded keys) (Nat.mod_eq_of_lt (lt.trans_le ha))
  · exact first_eq_first.2 fun i lt => by simp [ps, Probe.bit, lt, Register.write]

end
end Exhaustive

/-- A scheme whose public keys and challenges have lengths that the game admits loses to exhaustive search whenever it is
correct. -/
theorem HashedKEM.search_wins (E : HashedKEM) {a c : ℕ} (ha : a ≤ 2 ^ 64) (hc : c + 512 ≤ maxQuery)
    (keys : ∀ H pk sk, some (pk, sk) ∈ (E.keyGen H).support → pk.length = a)
    (challenges : ∀ H pk ct key, some (ct, key) ∈ (E.encaps H pk).support → ct.length = c ∧ key.length = 512) :
    ∃ (A : Program Query) (T : ℕ), A.IsClassical ∧ A.QueriesFit maxQuery ∧ A.CostsAtMost attackerSteps T ∧
      E.success - 1 / 2 ^ 512 ≤ E.advantage A 1 := by
  classical
  let works (H pk) (d : List Bool → Option (List Bool)) : ℝ :=
    (E.encaps H pk).pr fun r => ∃ ct key, r = some (ct, key) ∧ d ct = some key
  have best (H pk) : ∃ d, ∀ sk, some (pk, sk) ∈ (E.keyGen H).support → works H pk (E.decaps H sk) ≤ works H pk d := by
    obtain ⟨r, -, max⟩ := (insert none (E.keyGen H).support).exists_max_image
      (fun r => works H pk (r.elim (fun _ => none) fun r => E.decaps H r.2)) (Finset.insert_nonempty ..)
    exact ⟨_, fun sk h => max _ (Finset.mem_insert_of_mem h)⟩
  choose d best using best
  obtain ⟨A, T, classical, fits, cost, prob⟩ := Exhaustive.exists_attacker (State := List (ℕ × List Bool))
    (fun H pk x => d H pk (x.take c) = some (x.drop c)) ha hc
  have accept (b) : E.acceptance A 1 b = (randomOracle maxQuery).ex fun H => (E.keyGen H).ex fun r => r.elim 0 fun r =>
      (E.encaps H r.1).ex fun e => (randomString 512).ex fun x => e.elim 0 fun e =>
        if d H r.1 e.1 = some (if b then e.2 else x) then 1 else 0 := by
    refine Law.ex_congr_support _ fun H hH => Eq.trans (Law.ex_congr_support _ fun results h => ?_)
      (Law.ex_pi_apply (fun _ : Fin 1 => E.keyGen H) 0 _)
    have mem : results 0 ∈ (E.keyGen H).support := by
      rw [← Law.pi_map_apply (fun _ : Fin 1 => E.keyGen H) 0]
      exact Law.mem_support_map.2 ⟨_, h, rfl⟩
    rcases eq : results 0 with _ | ⟨pk, sk⟩
    · simp [eq]
    simp only [List.ofFn_succ, List.ofFn_zero, eq, List.mapM_cons, List.mapM_nil, id, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some, prob H hH, Option.elim_some]
    have game : E.game H [(pk, sk)] b .challenge [] [] = (E.encaps H pk).bind fun r => (randomString 512).map fun x =>
        r.map fun (ct, key) => (ct ++ if b then key else x, [(0, ct)]) := by
      simp [HashedKEM.game, maxChallenges_def]
    simp only [game, Law.ex_bind, Law.ex_map]
    refine Law.ex_congr_support _ fun e he => Law.ex_congr_support _ fun x hx => ?_
    obtain _ | ⟨ct, key⟩ := e
    · rfl
    obtain ⟨rfl, hkey⟩ := challenges H pk ct key he
    have length : (if b then key else x).length = 512 := by cases b; exacts [length_of_mem_randomString hx, hkey]
    simp [first_padded (keys H pk sk (eq ▸ mem)), first_padded (x := ct ++ _) (List.length_append.trans (by rw [length]))]
  refine ⟨A, T, classical, fits, cost, le_trans (sub_le_sub ?_ ?_) (le_abs_self _)⟩
  · rw [accept]
    refine Law.ex_mono _ fun H => Law.ex_mono_support _ ?_
    rintro (_ | ⟨pk, sk⟩) h
    · rfl
    refine (best H pk sk h).trans_eq (Law.ex_congr _ ?_)
    rintro (_ | ⟨ct, key⟩) <;> simp
  · rw [accept]
    refine Law.ex_le_const _ fun H => Law.ex_le_const _ ?_
    rintro (_ | r)
    · positivity
    refine Law.ex_le_const _ ?_
    rintro (_ | e)
    · simp
    rw [ex_randomString, ← Chunk.pr_eq (Chunk.of (padded ((d H r.1 e.1).getD [])))]
    refine Law.ex_mono _ fun x => ?_
    by_cases eq : d H r.1 e.1 = some x.toList <;> simp [eq]
    positivity

set_option exponentiation.threshold 512 in
/-- Exhaustive search breaks eKEM: the game shows the attacker the public key, the whole challenge and the scheme's hash
function. -/
theorem search_wins : ∃ (A : Program Query) (T : ℕ), A.IsClassical ∧ A.QueriesFit maxQuery ∧
    A.CostsAtMost attackerSteps T ∧ 1 - 1 / 2 ^ 369 ≤ eKEM.advantage A 1 := by
  obtain ⟨A, T, classical, fits, cost, wins⟩ := eKEM.search_wins (a := 8 * 26764026) (c := 8 * 10248940) (by norm_num)
    (by norm_num [maxQuery_def]) (fun H pk sk h => by
      obtain ⟨seed, -, h⟩ := Law.mem_support_bind.1 h
      obtain ⟨g, h⟩ := mem_support_law.1 h
      obtain ⟨_, key, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
      exact sizes.1 H seed g _ key)
    fun H pk ct key h => (mem_support_law.1 h).elim fun K h => sizes.2 H pk K ct key h
  refine ⟨A, T, classical, fits, cost, le_trans ?_ ((sub_le_sub_right correctness _).trans wins)⟩
  norm_num

end EKEM
