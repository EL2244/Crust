import Shared.Complexity.WordRAM.Fast.Term
import Shared.Complexity.WordRAM.Compile

/-! # Running terms on the word RAM

The number `n` is the word `2 * n`, and a pair is an odd word that indexes the two arrays of components. Cells are never freed. -/

namespace Complexity.WordRAM

/-- The value that stands for a list of numbers. -/
def Val.ofNats (l : List ℕ) : Val := l.foldr (fun n v => .pair (.num n) v) (.num 0)

namespace Heap

/-- The current value, the stack, the number of cells, and the two arrays. -/
inductive Name | cur | stack | top | left | right
deriving DecidableEq

/-- The word `q` stands for the value, in a heap with `top` cells. -/
def Points (B top : ℕ) (L R : ℕ → ℕ) : Val → ℕ → Prop
  | .num n, q => q = 2 * n ∧ n ≤ B
  | .pair a b, q => q % 2 = 1 ∧ q < 2 * top ∧ Points B top L R a (L q) ∧ Points B top L R b (R q)

variable {B top q : ℕ} {L R L' R' : ℕ → ℕ} {v u : Val} {x : List ℕ}

theorem Points.le (h : Points B top L R v q) (le : top ≤ B) : q ≤ 2 * B := by
  cases v <;> simp only [Points] at h <;> omega

theorem Points.eq_zero (h : Points B top L R v q) : q = 0 ↔ v = .num 0 := by
  cases v <;> simp only [Points] at h <;> simp <;> omega

theorem Points.grow (h : Points B top L R v q) (same : ∀ j < 2 * top, L' j = L j ∧ R' j = R j) :
    Points B (top + 1) L' R' v q := by
  induction v generalizing q with
  | num => exact h
  | pair _ _ a b => exact ⟨h.1, by have := h.2.1; omega, (same q h.2.1).1 ▸ a h.2.2.1, (same q h.2.1).2 ▸ b h.2.2.2⟩

/-- A state in terms of values. -/
structure Abs where
  (cur stack : Val)
  (stream output : List ℕ)
  cost : ℕ

abbrev At (B : ℕ) (s : State Name) : Val → ℕ → Prop := Points B (s.var .top) (s.arr .left) (s.arr .right)

structure Models (B : ℕ) (x : List ℕ) (A : Abs) (s : State Name) : Prop where
  cur : At B s A.cur (s.var .cur)
  stack : At B s A.stack (s.var .stack)
  input : s.input = x
  stream : s.stream = A.stream
  output : s.output = A.output
  top : s.var .top ≤ A.cost
  time : s.time ≤ A.cost

def Sim (B : ℕ) (x : List ℕ) (c : Cmd Name) (A A' : Abs) : Prop :=
  A.cost ≤ A'.cost ∧ (A'.cost ≤ B → ∀ s, Models B x A s → c.Ends (2 * B) s (Models B x A'))

def Denotes (B : ℕ) (x : List ℕ) (A : Abs) (e : Expr Name) (v : Val) : Prop := ∀ s, Models B x A s → At B s v (e.eval s)

def fst (e : Expr Name) : Expr Name := e % .const 2 * .get .left e
def snd (e : Expr Name) : Expr Name := e % .const 2 * .get .right e
def arith (o : NatOp) (a b : Expr Name) : Expr Name := .const 2 * .op o (a / .const 2) (b / .const 2)

/-- `d := (e, d)` -/
def cons (d : Name) (e : Expr Name) : Cmd Name :=
  let new : Expr Name := .const 2 * .var .top + .const 1
  .put .left new e ;; .put .right new (.var d) ;; .set d new ;; .set .top (.var .top + .const 1)

variable {A A' A'' : Abs} {e e' : Expr Name} {c d : Cmd Name}

theorem denotes_cur : Denotes B x A (.var .cur) A.cur := fun _ h => h.cur
theorem denotes_stack : Denotes B x A (.var .stack) A.stack := fun _ h => h.stack
theorem denotes_const {n : ℕ} (le : n ≤ B) : Denotes B x A (.const (2 * n)) (.num n) := fun _ _ => ⟨rfl, le⟩

theorem Denotes.fst (h : Denotes B x A e v) : Denotes B x A (fst e) v.fst := fun s m => by
  have p := h s m
  cases v
  · simp [Heap.fst, p.1, Points]
  · simpa [Heap.fst, p.1] using p.2.2.1

theorem Denotes.snd (h : Denotes B x A e v) : Denotes B x A (snd e) v.snd := fun s m => by
  have p := h s m
  cases v
  · simp [Heap.snd, p.1, Points]
  · simpa [Heap.snd, p.1] using p.2.2.2

theorem Denotes.arith {a b : ℕ} {o : NatOp} (h : Denotes B x A e (.num a)) (h' : Denotes B x A e' (.num b))
    (le : o.eval a b ≤ B) : Denotes B x A (arith o e e') (.num (o.eval a b)) := fun s m =>
  ⟨by simp [Heap.arith, (h s m).1, (h' s m).1, -NatOp.eval], le⟩

theorem Sim.seq (h : Sim B x c A A') (h' : Sim B x d A' A'') : Sim B x (c ;; d) A A'' :=
  ⟨h.1.trans h'.1, fun le s m => Cmd.ends_seq.2 ((h.2 (h'.1.trans le) s m).mono (h'.2 le))⟩

theorem Sim.slack {r o : List ℕ} {m n : ℕ} (h : Sim B x c A ⟨v, u, r, o, m⟩) (le : m ≤ n) : Sim B x c A ⟨v, u, r, o, n⟩ :=
  ⟨h.1.trans le, fun le' s m => (h.2 (le.trans le') s m).mono fun _ m =>
    { m with top := m.top.trans le, time := m.time.trans le }⟩

theorem Denotes.setCur (h : Denotes B x A e v) : Sim B x (.set .cur e) A { A with cur := v } :=
  ⟨le_rfl, fun le s m => Cmd.ends_set.2 ⟨(h s m).le (m.top.trans le), { m with cur := h s m }⟩⟩

theorem Denotes.setStack (h : Denotes B x A e v) : Sim B x (.set .stack e) A { A with stack := v } :=
  ⟨le_rfl, fun le s m => Cmd.ends_set.2 ⟨(h s m).le (m.top.trans le), { m with stack := h s m }⟩⟩

theorem Denotes.consCur (h : Denotes B x A e v) :
    Sim B x (cons .cur e) A { A with cur := .pair v A.cur, cost := A.cost + 1 } := by
  refine ⟨Nat.le_succ _, fun (le : A.cost + 1 ≤ B) s m => ?_⟩
  have top := m.top
  have ne (j) (lt : j < 2 * s.var .top) : j ≠ 2 * s.var .top + 1 := by omega
  simp only [cons, Cmd.ends_seq, Cmd.ends_put, Cmd.ends_set]
  refine ⟨(h s m).le (by omega), m.cur.le (by omega), by simp; omega, by simp; omega, ?_, m.stack.grow ?_, m.input, m.stream,
    m.output, Nat.succ_le_succ top, m.time.trans (Nat.le_succ _)⟩
  · simp [At, Points]
    exact ⟨by omega, (h s m).grow (by simp +contextual [ne]), m.cur.grow (by simp +contextual [ne])⟩
  · simp +contextual [ne]

theorem Denotes.consStack (h : Denotes B x A e v) :
    Sim B x (cons .stack e) A { A with stack := .pair v A.stack, cost := A.cost + 1 } := by
  refine ⟨Nat.le_succ _, fun (le : A.cost + 1 ≤ B) s m => ?_⟩
  have top := m.top
  have ne (j) (lt : j < 2 * s.var .top) : j ≠ 2 * s.var .top + 1 := by omega
  simp only [cons, Cmd.ends_seq, Cmd.ends_put, Cmd.ends_set]
  refine ⟨(h s m).le (by omega), m.stack.le (by omega), by simp; omega, by simp; omega, m.cur.grow ?_, ?_, m.input, m.stream,
    m.output, Nat.succ_le_succ top, m.time.trans (Nat.le_succ _)⟩
  · simp +contextual [ne]
  · simp [At, Points]
    exact ⟨by omega, (h s m).grow (by simp +contextual [ne]), m.stack.grow (by simp +contextual [ne])⟩

theorem Denotes.print {n : ℕ} (h : Denotes B x A e (.num n)) :
    Sim B x (.print (e / .const 2)) A { A with output := A.output ++ [n] } :=
  ⟨le_rfl, fun _ s m => Cmd.ends_print.2 { m with output := by simp [(h s m).1, m.output] }⟩

theorem Denotes.yes (h : Denotes B x A e v) (ne : v ≠ .num 0) (run : Sim B x c A A') : Sim B x (.ite e c d) A A' :=
  ⟨run.1, fun le s m => Cmd.ends_ite.2 ⟨fun _ => run.2 le s m, fun eq => absurd ((h s m).eq_zero.1 eq) ne⟩⟩

theorem Denotes.no (h : Denotes B x A e v) (eq : v = .num 0) (run : Sim B x d A A') : Sim B x (.ite e c d) A A' :=
  ⟨run.1, fun le s m => Cmd.ends_ite.2 ⟨fun ne => absurd ((h s m).eq_zero.2 eq) ne, fun _ => run.2 le s m⟩⟩

theorem Denotes.done (h : Denotes B x A e v) (eq : v = .num 0) : Sim B x (.while e c) A A :=
  ⟨le_rfl, fun _ s m => ⟨s, .done ((h s m).eq_zero.2 eq), m⟩⟩

theorem Denotes.again (h : Denotes B x A e v) (ne : v ≠ .num 0) (body : Sim B x c { A with cost := A.cost + 1 } A')
    (rest : Sim B x (.while e c) A' A'') : Sim B x (.while e c) A A'' := by
  refine ⟨(Nat.le_succ _).trans (body.1.trans rest.1), fun le s m => ?_⟩
  obtain ⟨s', run, m'⟩ := body.2 (rest.1.trans le) s.tick
    { m with top := m.top.trans (Nat.le_succ _), time := Nat.succ_le_succ m.time }
  obtain ⟨s'', run', m''⟩ := rest.2 le s' m'
  exact ⟨s'', .again (mt (h s m).eq_zero.1 ne) run run', m''⟩

/-- The command that replaces the current value by the result of the term. -/
def command : Term → Cmd Name
  | .id => .skip
  | .const n => .set .cur (.const (2 * n))
  | .fst => .set .cur (fst (.var .cur))
  | .snd => .set .cur (snd (.var .cur))
  | .op o => .set .cur (arith o (fst (.var .cur)) (snd (.var .cur)))
  | .coin => .draw .cur (.const 2) ;; .set .cur (.const 2 * .var .cur)
  | .pair f g => cons .stack (.var .cur) ;; command f ;; cons .stack (.var .cur) ;; .set .cur (fst (snd (.var .stack))) ;;
    command g ;; cons .cur (fst (.var .stack)) ;; .set .stack (snd (snd (.var .stack)))
  | .comp f g => command g ;; command f
  | .ite f g => .ite (fst (.var .cur)) (command f) (command g)
  | .loop f => .while (fst (.var .cur)) (command f)

theorem sim_command {t : Term} {r r' : List ℕ} {n : ℕ} (h : t.Eval B v r u r' n) (k : Val) (o : List ℕ) (m : ℕ) :
    Sim B x (command t) ⟨v, k, r, o, m⟩ ⟨u, k, r', o, m + n⟩ := by
  induction h generalizing k m with
  | id => exact ⟨le_rfl, fun _ _ m => Cmd.ends_skip.2 m⟩
  | const le => exact (denotes_const le).setCur
  | fst => exact denotes_cur.fst.setCur
  | snd => exact denotes_cur.snd.setCur
  | op a b le => exact (Denotes.arith (by rw [← a]; exact denotes_cur.fst) (by rw [← b]; exact denotes_cur.snd) le).setCur
  | @coin _ r one =>
    refine Sim.slack (m := m) ⟨le_rfl, fun _ s m => ?_⟩ (Nat.le_succ _)
    simp only [command, Cmd.ends_seq, Cmd.ends_draw, Cmd.ends_set]
    obtain rfl : s.stream = r := m.stream
    exact ⟨by simp only [Expr.eval]; omega, by simp; omega, ⟨rfl, by omega⟩, m.stack, m.input, rfl, m.output, m.top, m.time⟩
  | pair _ _ a b =>
    exact Sim.slack (denotes_cur.consStack.seq <| (a ..).seq <| denotes_cur.consStack.seq <|
      denotes_stack.snd.fst.setCur.seq <| (b ..).seq <| denotes_stack.fst.consCur.seq denotes_stack.snd.snd.setStack)
      (by dsimp only; omega)
  | comp _ _ a b => exact ((a ..).seq (b ..)).slack (by omega)
  | yes ne _ a => exact denotes_cur.fst.yes ne (a ..)
  | no eq _ a => exact denotes_cur.fst.no eq (a ..)
  | done eq => exact denotes_cur.fst.done eq
  | again ne _ _ a b => exact Sim.slack (denotes_cur.fst.again ne (a ..) (b ..)) (by dsimp only; omega)
  | slack _ le a => exact (a ..).slack (by omega)

/-- Make the input into a list, from its end, with the stack as a counter. -/
def read : Cmd Name := .set .stack (.const 2 * .length) ;; .while (.var .stack)
  (.set .stack (.var .stack - .const 2) ;; cons .cur (.const 2 * .input (.var .stack / .const 2)))

theorem sim_read (length : x.length ≤ B) (entries : ∀ n ∈ x, n ≤ B) (r : List ℕ) :
    Sim B x read ⟨.num 0, .num 0, r, [], 0⟩ ⟨.ofNats x, .num 0, r, [], 2 * x.length⟩ := by
  refine Sim.seq (Denotes.setStack (v := .num x.length) fun s m => ⟨by simp [m.input], length⟩) ?_
  suffices ∀ i ≤ x.length, ∀ m, Sim B x _ ⟨.ofNats (x.drop i), .num i, r, [], m⟩ ⟨.ofNats x, .num 0, r, [], m + 2 * i⟩ by
    have := this _ le_rfl 0
    rw [List.drop_length, Nat.zero_add] at this
    exact this
  intro i
  induction i with
  | zero => exact fun _ _ => denotes_stack.done rfl
  | succ i ih =>
    intro (lt : i < x.length) m
    have rest := ih lt.le (m + 1 + 1)
    rw [List.drop_eq_getElem_cons lt] at rest
    refine Sim.slack (denotes_stack.again (by simp) (Sim.seq (Denotes.setStack (v := .num i) fun s m => ?_)
      (Denotes.consCur (v := .num x[i]) fun s m => ?_)) rest) (by omega)
    · exact ⟨by simp [m.stack.1]; omega, by omega⟩
    · exact ⟨by simp [m.stack.1, m.input, lt], entries _ (List.getElem_mem lt)⟩

def write : Cmd Name := .while (.var .cur) (.print (fst (.var .cur) / .const 2) ;; .set .cur (snd (.var .cur)))

theorem sim_write (y : List ℕ) (k : Val) (r o : List ℕ) (m : ℕ) :
    Sim B x write ⟨.ofNats y, k, r, o, m⟩ ⟨.num 0, k, r, o ++ y, m + y.length⟩ := by
  induction y generalizing o m with
  | nil => rw [List.append_nil]; exact denotes_cur.done rfl
  | cons n y ih =>
    rw [List.append_cons]
    exact Sim.slack (denotes_cur.again (by simp [Val.ofNats])
      (Sim.seq (Denotes.print (n := n) denotes_cur.fst) denotes_cur.snd.setCur) (ih ..)) (by simp; omega)

end Heap

/-- A term that maps lists of numbers to lists of numbers is a program of the word RAM, with constant overhead. -/
theorem Term.exists_program (t : Term) : ∃ (p : Program) (K : ℕ), ∀ {B w n : ℕ} {x y r r' : List ℕ}, 2 ≤ B → B ^ K ≤ 2 ^ w →
    (∀ a ∈ x, a ≤ B) → 2 * x.length + n + y.length ≤ B → t.Eval B (.ofNats x) (r.map (· % 2 ^ w)) (.ofNats y) r' n →
    p.Outputs w x r y (K * (2 * x.length + n + y.length + 1)) := by
  obtain ⟨p, K, h⟩ := (Heap.read ;; Heap.command t ;; Heap.write).exists_program (ν := Heap.Name.ctorIdx)
    (by rintro (_ | _) (_ | _) h <;> first | rfl | cases h)
  refine ⟨p, 2 * K, fun {B w n x y r r'} two fits entries le eval => ?_⟩
  have sim := (Heap.sim_read (by omega) entries _).seq ((Heap.sim_command eval _ _ _).seq (Heap.sim_write ..))
  obtain ⟨_, out, rfl⟩ := h (B := 2 * B) (w := w) (x := x) (r := r) (Q := (· = y)) (by omega)
    ((Nat.pow_le_pow_left (by nlinarith) K).trans ((pow_mul B 2 K).ge.trans fits)) (by omega)
    (fun a ha => (entries a ha).trans (by omega))
    ((sim.2 le _ ⟨⟨rfl, by omega⟩, ⟨rfl, by omega⟩, rfl, rfl, rfl, le_rfl, le_rfl⟩).mono fun s m => ⟨m.output, m.time⟩)
  exact out.mono (Nat.mul_le_mul_right _ (by omega))

end Complexity.WordRAM
