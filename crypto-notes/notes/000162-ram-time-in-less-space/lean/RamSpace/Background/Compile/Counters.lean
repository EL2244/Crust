import RamSpace.Background.Compile.Stacks
import RamSpace.Background.Terms

/-!
# Counters

The counter `k` is kept on the stack `k + 1`, in base two with the digits 1 and 2, and the stack 0 holds carries. Time is
free, so all other operations are made of counting up and down.
-/

namespace RamSpace.Compile

open Complexity Function List

/-! ## Digits -/

/-- The string with the next number. -/
def next : List Bool → List Bool
  | [] => [false]
  | false :: l => true :: l
  | true :: l => false :: next l

/-- The string with a given number. -/
def digits : ℕ → List Bool
  | 0 => []
  | n + 1 => next (digits n)

theorem digits_odd (n : ℕ) : digits (2 * n + 1) = false :: digits n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun l => next (next l)) ih

theorem digits_stringNumber : ∀ l, digits (stringNumber l) = l
  | [] => rfl
  | false :: l => (digits_odd _).trans (by rw [digits_stringNumber l])
  | true :: l => (congrArg next (digits_odd _)).trans (by rw [digits_stringNumber l, next])

theorem stringNumber_digits (n : ℕ) : stringNumber (digits n) = n := by
  have succ (l) : stringNumber (next l) = stringNumber l + 1 := by fun_induction next l <;> grind [stringNumber]
  induction n <;> simp [digits, stringNumber, *]

theorem length_digits_le {n s : ℕ} (h : n < 2 ^ s) : (digits n).length ≤ s := by
  have large (l : List Bool) : 2 ^ l.length ≤ stringNumber l + 1 := by induction l <;> grind [stringNumber]
  exact (Nat.pow_le_pow_iff_right (by decide)).1 ((large _).trans (by rwa [stringNumber_digits]))

/-- The carry runs through all digits, or stops at one. -/
theorem next_cases : ∀ l, ∃ n, l = replicate n true ∧ next l = replicate (n + 1) false ∨
    ∃ r, l = replicate n true ++ false :: r ∧ next l = replicate n false ++ true :: r
  | [] => ⟨0, .inl ⟨rfl, rfl⟩⟩
  | false :: r => ⟨0, .inr ⟨r, rfl, rfl⟩⟩
  | true :: l => by
    obtain ⟨n, ⟨h, h'⟩ | ⟨r, h, h'⟩⟩ := next_cases l
    · exact ⟨n + 1, .inl ⟨congrArg (true :: ·) h, congrArg (false :: ·) h'⟩⟩
    · exact ⟨n + 1, .inr ⟨r, congrArg (true :: ·) h, congrArg (false :: ·) h'⟩⟩

/-! ## Counting up and down -/

def nonzero (k : ℕ) : Test := .top (k + 1) Option.isSome

/-- Each low digit `b` of the counter becomes a carry. -/
def takeDigits (k : ℕ) (b : Bool) : Cmd := .loop (.top (k + 1) (· == some b)) (pop (k + 1) ;; push 0 true)

/-- Each carry becomes a low digit `b` of the counter. -/
def putDigits (k : ℕ) (b : Bool) : Cmd := .loop (.top 0 Option.isSome) (pop 0 ;; push (k + 1) b)

def inc (k : ℕ) : Cmd :=
  takeDigits k true ;; .ite (nonzero k) (pop (k + 1) ;; push (k + 1) true) (push 0 true) ;; putDigits k false

def dec (k : ℕ) : Cmd :=
  takeDigits k false ;; .ite (nonzero k) (pop (k + 1) ;; push (k + 1) false) (pop 0) ;; putDigits k true

/-- The state with `n` carries and the digits `l` in the counter `k`. -/
def State.focus (σ : State) (k n : ℕ) (l : List Bool) : State :=
  { σ with stack := fun j => if j = 0 then replicate n true else if j = k + 1 then l else σ.stack j }

variable {x l r : List Bool} {s i j k n n' : ℕ} {b : Bool} {σ τ υ : State} {c : Cmd} {v : ℕ → ℕ}

theorem runs_carry (o : StackOp) (eq : o.apply (replicate n true) = replicate n' true) (le : n' ≤ s) :
    Runs x s (.atom (.op 0 o)) (σ.focus k n l) (σ.focus k n' l) :=
  (Runs.atom _ (by simp only [Atom.apply, State.focus]; grind)).cast (by simp only [Atom.apply, State.focus]; grind)

theorem runs_digit (o : StackOp) (le : l.length ≤ s → (o.apply l).length ≤ s) :
    Runs x s (.atom (.op (k + 1) o)) (σ.focus k n l) (σ.focus k n (o.apply l)) :=
  (Runs.atom _ (by simp only [Atom.apply, State.focus]; grind)).cast (by simp only [Atom.apply, State.focus]; grind)

theorem runs_pop : Runs x s (pop (k + 1)) (σ.focus k n (b :: l)) (σ.focus k n l) := runs_digit .pop Nat.le_of_succ_le

theorem runs_push (lt : l.length < s) : Runs x s (push (k + 1) b) (σ.focus k n l) (σ.focus k n (b :: l)) :=
  runs_digit (.push b) fun _ => lt

theorem holds_focus {p} : (Test.top (k + 1) p).holds x (σ.focus k n l) = p l.head? := by
  simp [Test.holds, Test.eval, State.focus]

theorem runs_takeDigits (stop : r.head? ≠ some b) (le : n' + n ≤ s) :
    Runs x s (takeDigits k b) (σ.focus k n (replicate n' b ++ r)) (σ.focus k (n' + n) r) := by
  induction n' generalizing n with
  | zero => exact (Runs.done (holds_focus.trans (by simpa using stop))).cast (by simp)
  | succ n' ih =>
    exact .again (holds_focus.trans (beq_self_eq_true _)) (runs_pop.seq (runs_carry (n' := n + 1) _ rfl (by omega)))
      ((ih (by omega)).cast (by congr 1; omega))

theorem runs_putDigits (le : n + r.length ≤ s) :
    Runs x s (putDigits k b) (σ.focus k n r) (σ.focus k 0 (replicate n b ++ r)) := by
  induction n generalizing r with
  | zero => exact .done rfl
  | succ n ih =>
    exact .again rfl ((runs_carry (n' := n) _ rfl (by omega)).seq (runs_push (by omega)))
      ((ih (by rw [length_cons]; omega)).cast (by simp [replicate_succ']))

theorem runs_next (le : (next l).length ≤ s) : Runs x s (inc k) (σ.focus k 0 l) (σ.focus k 0 (next l)) ∧
    Runs x s (dec k) (σ.focus k 0 (next l)) (σ.focus k 0 l) := by
  obtain ⟨n, ⟨rfl, h⟩ | ⟨r, rfl, h⟩⟩ := next_cases l <;> rw [h] at le ⊢
  · rw [length_replicate] at le
    rw [← append_nil (replicate n true), ← append_nil (replicate (n + 1) false)]
    have le' : n ≤ s := by omega
    exact ⟨(runs_takeDigits (by simp) le').seq ((Runs.no holds_focus (runs_carry _ rfl le)).seq (runs_putDigits le)),
      (runs_takeDigits (n := 0) (r := []) (by simp) le).seq
        ((Runs.no holds_focus (runs_carry _ rfl le')).seq (runs_putDigits (r := []) le'))⟩
  · rw [length_append, length_replicate, length_cons] at le
    constructor <;> exact (runs_takeDigits (by simp) (by omega)).seq
      ((Runs.yes holds_focus (runs_pop.seq (runs_push (by omega)))).seq (runs_putDigits le))

/-- The state with the input head at `i` and the values `v` in the counters. -/
def counters (i : ℕ) (v : ℕ → ℕ) : State := ⟨i, fun | 0 => [] | k + 1 => digits (v k), []⟩

theorem focus_counters : (counters i v).focus k 0 (digits n) = counters i (update v k n) := by
  refine congrArg (State.mk i · []) (funext fun | 0 => rfl | j + 1 => ?_)
  by_cases h : j = k <;> simp [counters, h]

theorem focus_self (h : v k = n) : (counters i v).focus k 0 (digits n) = counters i v := by
  rw [focus_counters, ← h, update_eq_self]

theorem runs_inc (h : v k = n) (lt : n + 1 < 2 ^ s) : Runs x s (inc k) (counters i v) (counters i (update v k (n + 1))) := by
  rw [← focus_counters]
  nth_rewrite 1 [← focus_self h]
  exact (runs_next (length_digits_le lt)).1

theorem runs_dec (h : v k = n + 1) (lt : n + 1 < 2 ^ s) : Runs x s (dec k) (counters i v) (counters i (update v k n)) := by
  rw [← focus_counters]
  nth_rewrite 1 [← focus_self h]
  exact (runs_next (length_digits_le lt)).2

theorem nonzero_zero (h : v k = 0) : (nonzero k).holds x (counters i v) = false := by
  rw [← focus_self h, nonzero, holds_focus]
  rfl

theorem nonzero_succ (h : v k = n + 1) : (nonzero k).holds x (counters i v) = true := by
  rw [← focus_self h, nonzero, holds_focus, digits]
  rcases digits n with _ | ⟨_ | _, _⟩ <;> rfl

/-! ## Clearing, moving and copying -/

def clear (k : ℕ) : Cmd := .loop (nonzero k) (pop (k + 1))

/-- Runs `c` while counting `k` down to zero. -/
def times (k : ℕ) (c : Cmd) : Cmd := .loop (nonzero k) (dec k ;; c)

def move (j k : ℕ) : Cmd := clear k ;; times j (inc k)

/-- Copies `j` to a later counter `k`, by way of `k + 1`. -/
def copy (j k : ℕ) : Cmd := move j (k + 1) ;; clear k ;; times (k + 1) (inc j ;; inc k)

theorem runs_clear : Runs x s (clear k) (counters i v) (counters i (update v k 0)) := by
  have empty (σ : State) (l) : Runs x s (clear k) (σ.focus k 0 l) (σ.focus k 0 (digits 0)) := by
    induction l with
    | nil => exact .done holds_focus
    | cons b l ih => exact .again holds_focus runs_pop ih
  simpa only [focus_counters, update_eq_self] using empty (counters i v) (digits (v k))

/-- The rule for `times`. After `j` rounds the input head is at `head j` and the counters satisfy `I j`. -/
theorem runs_times (head : ℕ → ℕ) (I : ℕ → (ℕ → ℕ) → Prop) (lt : n < 2 ^ s) (count : ∀ j v, I j v → v k + j = n)
    (round : ∀ j v r, I j v → v k = r + 1 →
      ∃ v', Runs x s c (counters (head j) (update v k r)) (counters (head (j + 1)) v') ∧ I (j + 1) v')
    (start : I j v) : ∃ v', Runs x s (times k c) (counters (head j) v) (counters (head n) v') ∧ I n v' := by
  have sum := count j v start
  induction h : v k generalizing j v with
  | zero =>
    obtain rfl : j = n := by omega
    exact ⟨v, .done (nonzero_zero h), start⟩
  | succ r ih =>
    obtain ⟨v₁, first, h₁⟩ := round j v r start h
    obtain ⟨v₂, rest, h₂⟩ := ih h₁ (count _ _ h₁) (by have := count _ _ h₁; omega)
    exact ⟨v₂, .again (nonzero_succ h) ((runs_dec h (by omega)).seq first) rest, h₂⟩

theorem runs_move (ne : j ≠ k) (h : v j = n) (lt : n < 2 ^ s) :
    Runs x s (move j k) (counters i v) (counters i (update (update v j 0) k n)) := by
  obtain ⟨_, run, _⟩ := runs_times (x := x) (k := j) (c := inc k) (j := 0) (v := update v k 0) (fun _ => i)
    (fun d u => u j + d = n ∧ u k = d ∧ ∀ a, a ≠ j → a ≠ k → u a = v a) lt (fun _ _ h => h.1)
    (fun d u r _ _ => ⟨_, runs_inc (n := d) (by grind) (by omega), by grind⟩) (by grind)
  exact runs_clear.seq (run.cast (congrArg _ (funext (by grind))))

theorem runs_copy (x : List Bool) (later : j < k) (h : v j = n) (lt : n < 2 ^ s) :
    ∃ v', Runs x s (copy j k) (counters 1 v) (counters 1 v') ∧ v' k = n ∧ ∀ a < k, v' a = v a := by
  obtain ⟨v', run, _⟩ := runs_times (x := x) (k := k + 1) (c := inc j ;; inc k) (j := 0)
    (v := update (update (update v j 0) (k + 1) n) k 0) (fun _ => 1)
    (fun d u => u (k + 1) + d = n ∧ u j = d ∧ u k = d ∧ ∀ a < k, a ≠ j → u a = v a) lt (fun _ _ h => h.1)
    (fun d u r _ _ => ⟨_, (runs_inc (n := d) (by grind) (by omega)).seq
      (runs_inc (n := d) (by grind) (by omega)), by grind⟩) (by grind)
  exact ⟨v', (runs_move (by omega) h lt).seq (runs_clear.seq run), by grind⟩

/-! ## Input and output -/

/-- Brings the input head back to the first cell. -/
def rewind : Cmd := walk .left ;; .loop (.input Option.isSome) (walk .left) ;; walk .right

/-- Replaces a position in the counter `k` by the number of the input cell at that position. -/
def readCell (k : ℕ) : Cmd :=
  times k (walk .right) ;;
    .ite (.input Option.isSome) (.ite (.input (· == some true)) (inc k ;; inc k) (inc k)) (clear k) ;; rewind

/-- Prints the digits of the counter `k`. -/
def printDigits (k : ℕ) : Cmd :=
  .loop (nonzero k) (.ite (.top (k + 1) (· == some true)) (.atom (.print true)) (.atom (.print false)) ;; pop (k + 1))

theorem runs_walk (m : Move) (eq : min (i + m.offset).toNat (x.length + 1) = j := by simp only [Move.offset]; omega) :
    Runs x s (walk m) (counters i v) (counters j v) := eq ▸ Runs.walk m

theorem runs_rewind (le : i ≤ x.length) : Runs x s rewind (counters (i + 1) v) (counters 1 v) := by
  refine (runs_walk (j := i) .left).seq (.seq ?_ (runs_walk (i := 0) .right))
  induction i with
  | zero => exact .done rfl
  | succ i ih => exact .again (congrArg Option.isSome (getElem?_eq_getElem le)) (runs_walk .left) (ih (by omega))

theorem runs_readCell (h : v k = n) (lt : n < 2 ^ s) (two : 2 ≤ s) :
    Runs x s (readCell k) (counters 1 v) (counters 1 (update v k (cellNumber x[n]?))) := by
  obtain ⟨u, seek, _⟩ := runs_times (x := x) (k := k) (c := walk .right) (j := 0) (v := v)
    (fun d => min d x.length + 1) (fun d u => u k + d = n ∧ ∀ a ≠ k, u a = v a) lt (fun _ _ h => h.1)
    (fun d u r _ _ => ⟨_, runs_walk .right, by grind⟩) ⟨h, fun _ _ => rfl⟩
  rw [Nat.zero_min, show u = update v k 0 from funext (by grind)] at seek
  refine seek.seq (.seq ?_ (runs_rewind (min_le_right n _)))
  have cell (p u) : (Test.input p).holds x (counters (min n x.length + 1) u) = p x[n]? :=
    congrArg p (show x[min n x.length]? = x[n]? by grind)
  have four : 2 ^ 2 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) two
  have up (d) (le : d ≤ 1) {i} : Runs x s (inc k) (counters i (update v k d)) (counters i (update v k (d + 1))) :=
    (runs_inc (update_self ..) (by omega)).cast (by simp)
  generalize x[n]? = o at cell
  rcases o with _ | _ | _
  · exact .no (cell ..) (runs_clear.cast (by simp [cellNumber]))
  · exact .yes (cell ..) (.no (cell ..) (up 0 (by decide)))
  · exact .yes (cell ..) (.yes (cell ..) ((up 0 (by decide)).seq (up 1 le_rfl)))

theorem runs_printDigits (x : List Bool) (s : ℕ) (h : v k = stringNumber l) :
    ∃ τ, Runs x s (printDigits k) (counters 1 v) τ ∧ τ.output = l := by
  suffices all : ∀ σ : State, ∃ τ, Runs x s (printDigits k) (σ.focus k 0 l) τ ∧ τ.output = σ.output ++ l by
    rw [← focus_self h, digits_stringNumber]
    exact all _
  clear h
  induction l with
  | nil => exact fun σ => ⟨_, .done holds_focus, (append_nil _).symm⟩
  | cons b l ih =>
    intro σ
    obtain ⟨τ, rest, out⟩ := ih ((Atom.print b).apply x σ)
    refine ⟨τ, .again holds_focus (.seq ?_ (runs_pop (b := b))) rest, out.trans (append_assoc ..)⟩
    cases b
    exacts [.no holds_focus (.atom _ fun _ h => h), .yes holds_focus (.atom _ fun _ h => h)]

end RamSpace.Compile
