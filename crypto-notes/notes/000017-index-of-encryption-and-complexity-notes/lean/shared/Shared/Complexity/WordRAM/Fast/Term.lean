import Shared.Complexity.WordRAM.Language

/-! # A functional language on pairs and numbers

Values are never changed, so they can be shared and a pair is made in constant time. Arrays are binary tries, at a
logarithmic cost for each access. -/

namespace Complexity.WordRAM

inductive Val
  | num (n : ℕ)
  | pair (a b : Val)
deriving DecidableEq

namespace Val

def fst : Val → Val
  | num _ => num 0
  | pair a _ => a
def snd : Val → Val
  | num _ => num 0
  | pair _ b => b
def toNat : Val → ℕ
  | num n => n
  | pair .. => 0

@[simp] theorem fst_pair (a b : Val) : (pair a b).fst = a := rfl
@[simp] theorem snd_pair (a b : Val) : (pair a b).snd = b := rfl
@[simp] theorem fst_num (n : ℕ) : (num n).fst = num 0 := rfl
@[simp] theorem snd_num (n : ℕ) : (num n).snd = num 0 := rfl
@[simp] theorem toNat_num (n : ℕ) : (num n).toNat = n := rfl

end Val

/-- A term maps a value to a value. Both `ite` and `loop` test whether the first component of the argument differs from the
number 0. -/
inductive Term
  | id | const (n : ℕ) | fst | snd | op (o : NatOp) | coin
  | pair (f g : Term) | comp (f g : Term) | ite (f g : Term) | loop (f : Term)

/-- `Eval B t x r y r' n`: on the argument `x` and the stream `r`, the term gives `y` and leaves the stream `r'`, at a cost of at
most `n` and computing no number above `B`. -/
inductive Term.Eval (B : ℕ) : Term → Val → List ℕ → Val → List ℕ → ℕ → Prop
  | id {x r} : Eval B .id x r x r 0
  | const {n x r} : n ≤ B → Eval B (.const n) x r (.num n) r 0
  | fst {x r} : Eval B .fst x r x.fst r 0
  | snd {x r} : Eval B .snd x r x.snd r 0
  | op {o a b r} {x : Val} : x.fst = .num a → x.snd = .num b → o.eval a b ≤ B → Eval B (.op o) x r (.num (o.eval a b)) r 0
  | coin {x r} : 1 ≤ B → Eval B .coin x r (.num (r.headD 0 % 2)) r.tail 1
  | pair {f g x y z r r' r'' m n} : Eval B f x r y r' m → Eval B g x r' z r'' n →
      Eval B (.pair f g) x r (.pair y z) r'' (m + n + 3)
  | comp {f g x y z r r' r'' m n} : Eval B g x r y r' m → Eval B f y r' z r'' n → Eval B (.comp f g) x r z r'' (m + n)
  | yes {f g y r r' n} {x : Val} : x.fst ≠ .num 0 → Eval B f x r y r' n → Eval B (.ite f g) x r y r' n
  | no {f g y r r' n} {x : Val} : x.fst = .num 0 → Eval B g x r y r' n → Eval B (.ite f g) x r y r' n
  | done {f r} {x : Val} : x.fst = .num 0 → Eval B (.loop f) x r x r 0
  | again {f y z r r' r'' m n} {x : Val} : x.fst ≠ .num 0 → Eval B f x r y r' m → Eval B (.loop f) y r' z r'' n →
      Eval B (.loop f) x r z r'' (m + n + 1)
  | slack {t x y r r' m n} : Eval B t x r y r' m → m ≤ n → Eval B t x r y r' n

namespace Term

variable {B B' n : ℕ} {t : Term} {x y : Val} {r r' : List ℕ}

theorem Eval.mono (h : Eval B t x r y r' n) (le : B ≤ B') : Eval B' t x r y r' n := by
  induction h with
  | id => exact .id
  | const h => exact .const (h.trans le)
  | fst => exact .fst
  | snd => exact .snd
  | op a b h => exact .op a b (h.trans le)
  | coin h => exact .coin (h.trans le)
  | pair _ _ a b => exact .pair a b
  | comp _ _ a b => exact .comp a b
  | yes h _ a => exact .yes h a
  | no h _ a => exact .no h a
  | done h => exact .done h
  | again h _ _ a b => exact .again h a b
  | slack _ h a => exact a.slack h

/-- The cost bounds the number of coins. -/
theorem Eval.length_le (h : Eval B t x r y r' n) : r.length ≤ r'.length + n := by
  induction h with
  | coin => rw [List.length_tail]; omega
  | _ => omega

/-! ## Terms without loops or coins -/

@[simp] def value : Term → Val → Val
  | .const n, _ => .num n
  | .fst, x => x.fst
  | .snd, x => x.snd
  | .op o, x => .num (o.eval x.fst.toNat x.snd.toNat)
  | .pair f g, x => .pair (f.value x) (g.value x)
  | .comp f g, x => f.value (g.value x)
  | .ite f g, x => if x.fst = .num 0 then g.value x else f.value x
  | _, x => x

@[simp] def Safe (B : ℕ) : Term → Val → Prop
  | .const n, _ => n ≤ B
  | .op o, x => x.fst = .num x.fst.toNat ∧ x.snd = .num x.snd.toNat ∧ o.eval x.fst.toNat x.snd.toNat ≤ B
  | .pair f g, x => f.Safe B x ∧ g.Safe B x
  | .comp f g, x => g.Safe B x ∧ f.Safe B (g.value x)
  | .ite f g, x => (x.fst = .num 0 → g.Safe B x) ∧ (x.fst ≠ .num 0 → f.Safe B x)
  | .coin, _ | .loop _, _ => False
  | _, _ => True

def cost : Term → ℕ
  | .pair f g => f.cost + g.cost + 3
  | .comp f g | .ite f g => g.cost + f.cost
  | _ => 0

theorem Safe.eval (h : t.Safe B x) : Eval B t x r (t.value x) r t.cost := by
  induction t generalizing x with
  | id => exact .id
  | const => exact .const h
  | fst => exact .fst
  | snd => exact .snd
  | op => exact .op h.1 h.2.1 h.2.2
  | coin | loop => exact h.elim
  | pair _ _ a b => exact .pair (a h.1) (b h.2)
  | comp _ _ a b => exact .comp (b h.1) (a h.2)
  | ite _ _ a b =>
    by_cases zero : x.fst = .num 0
    · rw [value, ite_eq_left zero]; exact (Eval.no zero (b (h.1 zero))).slack (Nat.le_add_right ..)
    · rw [value, ite_eq_right zero]; exact (Eval.yes zero (a (h.2 zero))).slack (Nat.le_add_left ..)

theorem eval_of (t : Term) (h : t.Safe B x ∧ t.value x = y) : Eval B t x r y r t.cost := h.2 ▸ h.1.eval

/-- An operation on the results of two terms. -/
@[simp] def arith (o : NatOp) (f g : Term) : Term := .comp (.op o) (.pair f g)

end Term

/-! ## Tries -/

namespace Val

/-- The subtree that holds the entry `i + 1`. -/
def child (v : Val) (i : ℕ) : Val := if i % 2 = 0 then v.snd.fst else v.snd.snd

def withChild (v : Val) (i : ℕ) (c : Val) : Val := pair v.fst (if i % 2 = 0 then pair c v.snd.snd else pair v.snd.fst c)

def get (v : Val) : ℕ → Val
  | 0 => v.fst
  | i + 1 => (v.child i).get (i / 2)

def set (v : Val) (new : Val) : ℕ → Val
  | 0 => pair new v.snd
  | i + 1 => v.withChild i ((v.child i).set new (i / 2))

@[simp] theorem get_zero (i : ℕ) : (num 0).get i = num 0 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    cases i with
    | zero => simp [get]
    | succ i => simpa [get, child] using ih (i / 2) (by omega)

theorem get_set (v new : Val) (i j : ℕ) : (v.set new i).get j = if j = i then new else v.get j := by
  induction i using Nat.strong_induction_on generalizing v j with
  | _ i ih =>
    rcases i with _ | i <;> rcases j with _ | j
    · simp [get, set]
    · simp [get, set, child]
    · simp [get, set, withChild]
    · have child (c : Val) : (v.withChild i c).child j = if j % 2 = i % 2 then c else v.child j := by
        rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
          simp [child, withChild, hi, hj]
      rw [set, get, get, child]
      by_cases same : j % 2 = i % 2
      · rw [ite_eq_left same, ih _ (by omega), show v.child i = v.child j by rw [Val.child, Val.child, same]]
        exact if_congr (by omega) rfl rfl
      · rw [ite_eq_right same, ite_eq_right (by omega)]

end Val

namespace Term

variable {B : ℕ} {r : List ℕ}

/-- From `(i + 1, v, path)` to `(i / 2, v.child i, (i % 2, v) :: path)`. -/
def descend : Term :=
  let index := arith .sub .fst (.const 1)
  let node := pair (arith .mod index (.const 2)) (.comp .fst .snd)
  pair (arith .div index (.const 2))
    (pair (.comp (.ite (.comp .snd (.comp .snd .snd)) (.comp .fst (.comp .snd .snd))) node) (pair node (.comp .snd .snd)))

/-- From `((i % 2, v) :: path, c)` to `(path, v.withChild i c)`. -/
def ascend : Term :=
  let v := comp .snd (.comp .fst .fst)
  pair (.comp .snd .fst) (pair (.comp .fst v) (.comp
    (.ite (.comp (pair (.comp .fst (.comp .snd v)) .snd) .snd) (.comp (pair .snd (.comp .snd (.comp .snd v))) .snd))
    (pair (.comp .fst (.comp .fst .fst)) .id)))

theorem eval_descend (two : 2 ≤ B) {k i : ℕ} (lt : i < 2 ^ k) (le : i ≤ B) (v path : Val) : ∃ leaf path',
    Eval B (.loop descend) (.pair (.num i) (.pair v path)) r (.pair (.num 0) (.pair leaf path')) r (50 * k) ∧
    leaf.fst = v.get i ∧ ∀ new z n, Eval B (.loop ascend) (.pair path (v.set new i)) r z r n →
      Eval B (.loop ascend) (.pair path' (.pair new leaf.snd)) r z r (n + 50 * k) := by
  induction i using Nat.strong_induction_on generalizing k v path with
  | _ i ih =>
    rcases i with _ | i
    · exact ⟨v, path, (Eval.done rfl).slack (by omega), by rw [Val.get], fun _ _ _ h => by
        rw [Val.set] at h; exact h.slack (by omega)⟩
    rcases k with _ | k
    · omega
    obtain ⟨leaf, path', down, get, up⟩ :=
      ih (i / 2) (by omega) (k := k) (by omega) (by omega) (v.child i) (.pair (.pair (.num (i % 2)) v) path)
    have : descend.cost < 50 := by decide
    have : ascend.cost < 50 := by decide
    refine ⟨leaf, path', (Eval.again (by simp) (descend.eval_of ?_) down).slack (by omega), by rw [Val.get, get],
      fun new z n h => (up new z _ (Eval.again (by simp) (ascend.eval_of ?_) h)).slack (by omega)⟩
    · simp [descend, Val.child]
      omega
    · simp [ascend, Val.set, Val.withChild]

/-- From `(v, i)` to `v.get i`. -/
def get : Term := .comp (.comp .fst (.comp .fst .snd)) (.comp (.loop descend) (pair .snd (pair .fst .id)))

theorem eval_get (two : 2 ≤ B) {x : Val} {i : ℕ} (hi : x.snd = .num i) (le : i ≤ B) :
    Eval B get x r (x.fst.get i) r (200 * (B.log2 + 1)) := by
  obtain ⟨leaf, path, down, eq, -⟩ := eval_descend (r := r) two (le.trans_lt Nat.lt_log2_self) le x.fst x
  exact (((eval_of _ (by simp [hi])).comp down).comp (eval_of _ (by simpa using eq))).slack (by simp only [cost]; omega)

/-- From `((v, i), new)` to `v.set new i`. -/
def set : Term :=
  .comp .snd (.comp (.loop ascend) (.comp
    (pair (.comp .snd (.comp .snd .fst)) (pair .snd (.comp .snd (.comp .fst (.comp .snd .fst)))))
    (pair (.comp (.loop descend) (.comp (pair .snd (pair .fst (.const 0))) .fst)) .snd)))

theorem eval_set (two : 2 ≤ B) {x : Val} {i : ℕ} (hi : x.fst.snd = .num i) (le : i ≤ B) :
    Eval B set x r (x.fst.fst.set x.snd i) r (200 * (B.log2 + 1)) := by
  obtain ⟨leaf, path, down, -, up⟩ := eval_descend (r := r) two (le.trans_lt Nat.lt_log2_self) le x.fst.fst (.num 0)
  exact ((((((eval_of _ (by simp [hi])).comp down).pair .snd).comp (eval_of _ (by simp))).comp
    (up x.snd _ _ (.done rfl))).comp .snd).slack (by simp only [cost]; omega)

end Term

end Complexity.WordRAM
