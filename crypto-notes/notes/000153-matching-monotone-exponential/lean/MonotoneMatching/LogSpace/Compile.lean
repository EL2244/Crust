import MonotoneMatching.LogSpace.Calculus
import MonotoneMatching.LogSpace.Registers

/-!
# From bounded loops to Turing machines

Each function of the class `LogFun` becomes a program on a fixed number of registers. All numbers on the way are polynomially
bounded, so their stacks have logarithmic height.
-/

namespace MonotoneMatching

open Complexity Function Program

/-- For `i < k` the variable `i` is in the register `place i`, and the registers from `t` on are zero. -/
structure Holds (reg : ℕ → ℕ) (e : Env) (k : ℕ) (place : ℕ → ℕ) (t : ℕ) : Prop where
  var : ∀ i < k, place i < t ∧ reg (place i) = e.var i
  free : ∀ r, t ≤ r → reg r = 0

/-- The program puts `f` into the register `t`. If the input and the variables are at most `B`, it needs no number above
`B ^ c`. -/
def Computes (program : Program (Option ℕ)) (f : Env → ℕ) (k : ℕ) (place : ℕ → ℕ) (t c : ℕ) : Prop :=
  ∀ e B h reg, e.Below k B → B ^ c < 2 ^ h → Holds reg e k place t → Changes e.input h program reg (update reg t (f e))

variable {k t : ℕ} {reg place : ℕ → ℕ} {e : Env} {f : Env → ℕ}

theorem Holds.push (holds : Holds reg e k place t) (v : ℕ) : Holds (update reg t v) e k place (t + 1) :=
  ⟨fun i hi => by have := holds.var i hi; bookkeeping, fun r hr => by have := holds.free r (by omega); bookkeeping⟩

/-- Inside a loop, the number of the round is in the register `t + 2` and the present value is in `t`. -/
theorem Holds.bind (holds : Holds reg e k place t) (i value left : ℕ) :
    Holds (update (update (update reg t value) (t + 2) i) (t + 1) left) (e.bind k i value) (k + 2)
      (update (update place k (t + 2)) (k + 1) t) (t + 3) where
  var j hj := by have := holds.var j; simp only [Env.bind]; bookkeeping
  free r hr := by have := holds.free r (by omega); bookkeeping

theorem Env.Below.bind {B B' i v : ℕ} (below : e.Below k B) (le : B ≤ B') (hi : i ≤ B') (hv : v ≤ B') :
    (e.bind k i v).Below (k + 2) B' := by
  refine ⟨below.two_le.trans le, below.input.trans le, fun j hj => ?_⟩
  have := below.var j
  simp only [Env.bind]
  split_ifs <;> omega

theorem Env.Below.le_pow {B : ℕ} (below : e.Below k B) (c : ℕ) : B ≤ B ^ (c + 1) := by
  simpa using below.pow_le_pow (Nat.le_add_left 1 c)

theorem Computes.mono {program : Program (Option ℕ)} {c c' : ℕ} (computes : Computes program f k place t c) (le : c ≤ c') :
    Computes program f k place t c' :=
  fun e B h reg below room => computes e B h reg below ((below.pow_le_pow le).trans_lt room)

/-- A bounded loop is computed if its start, its number of rounds and its step are. -/
theorem Computes.loop {start n step b : Env → ℕ} {p₁ p₂ p₃ : Program (Option ℕ)} {c₁ c₂ c₃ : ℕ}
    (hstart : Computes p₁ start k place t c₁) (hn : Computes p₂ n k place (t + 1) c₂)
    (hstep : Computes p₃ step (k + 2) (update (update place k (t + 2)) (k + 1) t) (t + 3) c₃)
    (poly : Env.PolyBounded k fun e => n e + b e)
    (small : ∀ e, ∀ i ≤ n e, loop (start e) (fun i v => step (e.bind k i v)) i ≤ b e) :
    ∃ c, Computes (p₁ ⨾ p₂ ⨾ forLoop t p₃) (fun e => loop (start e) (fun i v => step (e.bind k i v)) (n e)) k place t c := by
  obtain ⟨d, poly⟩ := poly
  refine ⟨c₁ + c₂ + (d + 1) + (d + 1) * c₃, fun e B h reg below room holds => ?_⟩
  -- The rounds and the values are at most `B ^ (d + 1)`, and this is the bound with which the step is called.
  have bound : n e + b e ≤ B ^ (d + 1) := (poly e B below).trans (below.pow_le_pow d.le_succ)
  have fits : B ^ (d + 1) < 2 ^ h := (below.pow_le_pow (by omega)).trans_lt room
  refine (hstart.mono (by omega) e B h reg below room holds).seq ((hn.mono (by omega) e B h _ below room (holds.push _)).seq ?_)
  refine changes_forLoop (MonotoneMatching.loop (start e) fun i v => step (e.bind k i v)) (n e) holds.free (by omega)
    (fun i hi => by have := small e i hi; omega) ?_
  rintro i hi v _ rfl
  have := small e i hi.le
  exact hstep (e.bind k i _) (B ^ (d + 1)) h _ (below.bind (below.le_pow d) (by omega) (by omega))
    (by rw [← pow_mul]; exact (below.pow_le_pow (by omega)).trans_lt room) (holds.bind i _ v)

/-- Every function of the class is computed by a program, wherever its variables are kept. -/
theorem LogFun.exists_program (hf : LogFun k f) (place : ℕ → ℕ) (t : ℕ) : ∃ program c, Computes program f k place t c := by
  induction hf generalizing place t with
  | zero =>
    exact ⟨clear t, 0, fun e B h reg _ _ holds => changes_clear (by simp [holds.free t le_rfl])⟩
  | var k =>
    refine ⟨copy (place k) t, 1, fun e B h reg below room holds => ?_⟩
    obtain ⟨lt, eq⟩ := holds.var k k.lt_succ_self
    have small : reg (place k) < 2 ^ h := eq ▸ (below.var k k.lt_succ_self).trans_lt (by simpa using room)
    simpa only [eq] using changes_copy lt (holds.free t le_rfl) (holds.free _ t.le_succ) small
  | length =>
    exact ⟨readLength t, 1, fun e B h reg below room holds =>
      changes_readLength (holds.free t le_rfl) (below.input.trans_lt (by simpa using room))⟩
  | mono _ le ih =>
    obtain ⟨program, c, computes⟩ := ih place t
    exact ⟨program, c, fun e B h reg below room holds => computes e B h reg
      ⟨below.two_le, below.input, fun i hi => below.var i (hi.trans_le le)⟩ room
      ⟨fun i hi => holds.var i (hi.trans_le le), holds.free⟩⟩
  | succ hf ih =>
    obtain ⟨program, c, computes⟩ := ih place t
    obtain ⟨d, poly⟩ := hf.succ.polyBounded
    refine ⟨program ⨾ increment t, c + d, fun e B h reg below room holds => ?_⟩
    have small := ((poly e B below).trans (below.pow_le_pow (Nat.le_add_left d c))).trans_lt room
    simpa using (computes.mono (Nat.le_add_right c d) e B h reg below room holds).seq
      (changes_increment (r := t) (by rwa [update_self]))
  | bit hf ih =>
    obtain ⟨program, c, computes⟩ := ih place t
    obtain ⟨d, poly⟩ := hf.succ.polyBounded
    refine ⟨program ⨾ readBit t, c + d, fun e B h reg below room holds => ?_⟩
    have small := ((poly e B below).trans (below.pow_le_pow (Nat.le_add_left d c))).trans_lt room
    dsimp only at small
    simpa using (computes.mono (Nat.le_add_right c d) e B h reg below room holds).seq
      (changes_readBit (t := t) (by rw [update_self]; omega) (by omega))
  | bounded_loop _ _ hn poly small start_ih step_ih n_ih =>
    obtain ⟨_, _, hstart⟩ := start_ih place t
    obtain ⟨_, _, hrounds⟩ := n_ih place (t + 1)
    obtain ⟨_, _, hstep⟩ := step_ih _ (t + 3)
    exact ⟨_, hstart.loop hrounds hstep (hn.polyBounded.add poly) small⟩

open Classical in
/-- **The Turing machine.** In logarithmic space it tests `p i` for each `i < n`, prints a word that tells the outcome, and
ends with the word `last`. -/
theorem exists_logSpace_machine {n : List Bool → ℕ} {p : List Bool → ℕ → Prop} (hn : LogFun 0 fun e => n e.input)
    (hp : LogPred₁ 0 fun e => p e.input) (word : Bool → List Bool) (last : List Bool) : ∃ (M : TuringMachine) (c : ℕ), ∀ x,
      (∃ t, M.Outputs x (((List.range (n x)).flatMap fun i => word (p x i)) ++ last) t) ∧
        M.UsesSpace x (c * x.length.log2 + c) := by
  obtain ⟨count, c₁, hcount⟩ := hn.exists_program id 0
  obtain ⟨test, c₂, htest⟩ := (hp 1 _ zero_le_one (.var 0)).indicator.exists_program (fun _ => 1) 2
  obtain ⟨d, poly⟩ := hn.polyBounded
  obtain ⟨M, hM⟩ := (count ⨾ printLoop test word ⨾ print last).exists_machine
  let c := c₁ + (d + 1) + (d + 1) * c₂ + 1
  refine ⟨M, c, fun x => ?_⟩
  let B := 2 ^ (x.length.log2 + 1)
  have below : Env.Below ⟨x, fun _ => 0⟩ 0 B := ⟨Nat.le_self_pow (by omega) 2, Nat.lt_log2_self.le, by simp⟩
  have room {c' : ℕ} (lt : c' < c) : B ^ c' < 2 ^ (c * x.length.log2 + c) :=
    (Nat.pow_lt_pow_right below.two_le lt).trans_eq (by rw [← pow_mul]; congr 1; ring)
  have bound : n x ≤ B ^ (d + 1) := (poly _ B below).trans (below.pow_le_pow d.le_succ)
  obtain ⟨reg, printed⟩ := runs_printLoop (x := x) (c := test) word (fun i => p x i) (n x)
      (bound.trans_lt (room (by omega))) <| by
    rintro i hi v _ rfl
    have run := htest ⟨x, fun _ => i⟩ (B ^ (d + 1)) _ (update (update (fun _ => 0) 1 i) 0 v)
      ⟨below.two_le.trans (below.le_pow d), below.input.trans (below.le_pow d), fun _ _ => hi.le.trans bound⟩
      (by rw [← pow_mul]; exact room (by omega)) ⟨by simp, by bookkeeping⟩
    by_cases yes : p x i <;> simpa [yes] using run
  have start : registers 1 (fun _ => 0) [] = ⟨1, fun _ => [], []⟩ := State.ext rfl (funext fun k => by cases k <;> rfl) rfl
  have counted := hcount _ B _ (fun _ => 0) below (room (by omega)) ⟨by simp, by simp⟩ []
  exact hM x _ _ (start ▸ counted.seq (printed.seq (runs_print last)))

end MonotoneMatching
