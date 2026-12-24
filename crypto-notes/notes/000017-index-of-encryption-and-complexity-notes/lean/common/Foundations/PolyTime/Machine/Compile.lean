import Mathlib
import Foundations.Machines
import Foundations.PolyTime.Calculus.Term

noncomputable section

/-! Terms are compiled to commands acting on four stacks of bits, with trees stored on the main stack as
preorder words. Hence a string function of the calculus runs in polynomial time on a Turing machine. -/

namespace Pke.Unif

open Crypto.Complexity Stacks

universe u

/-- The bit string that a tree gives when it is read in preorder. -/
def Tree.bits : Tree → List Bool
  | .nil => [false]
  | .node l r => true :: (l.bits ++ r.bits)

theorem Tree.length_bits (x : Tree) : x.bits.length = x.size := by
  induction x with
  | nil => rfl
  | node l r hl hr => simp only [bits, size, List.length_cons, List.length_append, hl, hr]

/-- Pushes a bit onto the stack `k` when `p` holds. -/
def put (p : Bool) (k : Name) (b : Bool) : Cmd := bif p then .push k b else .skip

/-- The list `r`, with `l` prepended when `p` holds. -/
def sel (p : Bool) (l r : List Bool) : List Bool := bif p then l ++ r else r

theorem run_put {p q b : Bool} {m a a' c} :
    Run (put p A b ;; put q B b) ⟨m, a, a', c⟩ ⟨m, sel p [b] a, sel q [b] a', c⟩ 2 := by
  cases p <;> cases q
  · exact .seq .skip .skip
  · exact .seq .skip .push
  · exact .seq .push .skip
  · exact .seq .push .push

/-- Pops one bit of a tree from the main stack. -/
def takeBit (p q : Bool) : Cmd :=
  .ite M ((put p A true ;; put q B true) ;; .push C true ;; .push C true) (put p A false ;; put q B false)

/-- Pops from the main stack the number of trees given by the counter. -/
def takeLoop (p q : Bool) : Cmd := .loop .skip C (takeBit p q) .skip

theorem run_takeLoop {p q : Bool} (x : Tree) {R a a' c s n}
    (h : Run (takeLoop p q) ⟨R, sel p x.bits.reverse a, sel q x.bits.reverse a', c⟩ s n) :
    Run (takeLoop p q) ⟨x.bits ++ R, a, a', true :: c⟩ s (n + 7 * x.size) := by
  induction x generalizing R a a' c n with
  | nil => exact .mono (Run.again true .skip rfl (.no rfl run_put) h) (by simp only [Tree.size]; omega)
  | node l r hl hr =>
    have join (p : Bool) (a) : sel p (Tree.node l r).bits.reverse a =
        sel p r.bits.reverse (sel p l.bits.reverse (sel p [true] a)) := by cases p <;> simp [sel, Tree.bits]
    rw [join, join] at h
    have rest := hl (hr h)
    rw [← List.append_assoc] at rest
    exact .mono (Run.again true .skip rfl (.yes rfl (.seq run_put (.seq .push .push))) rest)
      (by simp only [Tree.size]; omega)

/-- Pops a tree from the main stack and writes it in reverse to none, one or both of the auxiliary stacks. -/
def take (p q : Bool) : Cmd := .push C true ;; takeLoop p q

theorem run_take (p q : Bool) (x : Tree) (R a a') :
    Run (take p q) ⟨x.bits ++ R, a, a', []⟩ ⟨R, sel p x.bits.reverse a, sel q x.bits.reverse a', []⟩ (10 * x.size) :=
  .mono (Run.seq .push (run_takeLoop x (.done .skip rfl))) (by have := x.size_pos; omega)

/-- Transfers the contents of the stack `k` onto the stack `k'` in reverse order. -/
def move (k k' : Name) : Cmd := .loop .skip k (.push k' true) (.push k' false)

theorem run_moveAM (a m b c) : Run (move A M) ⟨m, a, b, c⟩ ⟨a.reverse ++ m, [], b, c⟩ (3 * a.length + 2) := by
  induction a generalizing m with
  | nil => exact .done .skip rfl
  | cons x a ih =>
    rw [List.reverse_cons, List.append_assoc]
    exact .mono (Run.again (n := 1) x .skip rfl (by cases x <;> exact .push) (ih _))
      (by simp only [List.length_cons]; omega)

theorem run_moveBM (b m a c) : Run (move B M) ⟨m, a, b, c⟩ ⟨b.reverse ++ m, a, [], c⟩ (3 * b.length + 2) := by
  induction b generalizing m with
  | nil => exact .done .skip rfl
  | cons x b ih =>
    rw [List.reverse_cons, List.append_assoc]
    exact .mono (Run.again (n := 1) x .skip rfl (by cases x <;> exact .push) (ih _))
      (by simp only [List.length_cons]; omega)

theorem run_moveAB (a m b c) : Run (move A B) ⟨m, a, b, c⟩ ⟨m, [], a.reverse ++ b, c⟩ (3 * a.length + 2) := by
  induction a generalizing b with
  | nil => exact .done .skip rfl
  | cons x a ih =>
    rw [List.reverse_cons, List.append_assoc]
    exact .mono (Run.again (n := 1) x .skip rfl (by cases x <;> exact .push) (ih _))
      (by simp only [List.length_cons]; omega)

theorem run_moveBA (b m a c) : Run (move B A) ⟨m, a, b, c⟩ ⟨m, b.reverse ++ a, [], c⟩ (3 * b.length + 2) := by
  induction b generalizing a with
  | nil => exact .done .skip rfl
  | cons x b ih =>
    rw [List.reverse_cons, List.append_assoc]
    exact .mono (Run.again (n := 1) x .skip rfl (by cases x <;> exact .push) (ih _))
      (by simp only [List.length_cons]; omega)

/-- A run described on the main stack alone, with all other stacks empty at the start and at the end. -/
abbrev On (c : Cmd) (m m' : List Bool) (n : ℕ) : Prop := Run c ⟨m, [], [], []⟩ ⟨m', [], [], []⟩ n

/-- Deletes the tree on top of the main stack. -/
def drop : Cmd := take false false
/-- Duplicates the tree on top of the main stack. -/
def dup : Cmd := take true true ;; move A M ;; move B M
/-- Swaps the two topmost trees. -/
def swap : Cmd := take true false ;; take false true ;; move A M ;; move B M

theorem run_drop (x : Tree) (R) : On drop (x.bits ++ R) R (10 * x.size) := run_take false false x R [] []

theorem run_dup (x : Tree) (R) : On dup (x.bits ++ R) (x.bits ++ (x.bits ++ R)) (20 * x.size) := by
  have := (run_take true true x R [] []).seq ((run_moveAM ..).seq (run_moveBM ..))
  simp only [sel, Bool.cond_true, List.append_nil, List.reverse_reverse, List.length_reverse, Tree.length_bits] at this
  exact this.mono (by have := x.size_pos; omega)

theorem run_swap (x y : Tree) (R) :
    On swap (x.bits ++ (y.bits ++ R)) (y.bits ++ (x.bits ++ R)) (15 * x.size + 15 * y.size) := by
  have := (run_take true false x (y.bits ++ R) [] []).seq
    ((run_take false true y R _ _).seq ((run_moveAM ..).seq (run_moveBM ..)))
  simp only [sel, Bool.cond_true, Bool.cond_false, List.append_nil, List.reverse_reverse, List.length_reverse,
    Tree.length_bits] at this
  exact this.mono (by have := x.size_pos; have := y.size_pos; omega)

/-- Removes the topmost tree, then runs `t` if that tree was nonempty and `f` otherwise. -/
def test (t f : Cmd) : Cmd := .ite M (drop ;; drop ;; t) f

theorem run_test_yes {t f b R s n} (ne : b ≠ Tree.nil) (h : Run t ⟨R, [], [], []⟩ s n) :
    Run (test t f) ⟨b.bits ++ R, [], [], []⟩ s (n + 10 * b.size) := by
  cases b with
  | nil => exact absurd rfl ne
  | node l r =>
    refine .mono (Run.yes (l := l.bits ++ (r.bits ++ R)) ?_ ((run_drop ..).seq ((run_drop ..).seq h)))
      (by simp only [Tree.size]; omega)
    simp [St.get, Tree.bits]

theorem run_test_no {t f R s n} (h : Run f ⟨R, [], [], []⟩ s n) :
    Run (test t f) ⟨Tree.nil.bits ++ R, [], [], []⟩ s (n + 1) := .no rfl h

/-- The command for a term: the argument on top of the main stack is replaced by the value of the term. -/
def Term.code : Term → Cmd
  | .id => .skip
  | .nil => drop ;; .push M false
  | .fst => .ite M (swap ;; drop) (.push M false)
  | .snd => .ite M drop (.push M false)
  | .pair f g => dup ;; g.code ;; swap ;; f.code ;; .push M true
  | .comp f g => g.code ;; f.code
  | .ite c f g => dup ;; c.code ;; test f.code g.code
  | .loop c f => .loop (dup ;; c.code ;; test (.push C true) .skip) C f.code .skip

theorem Eval.on {t x y m} (h : Eval t x y m) {N : ℕ} (le : x.size + m ≤ N) (R) :
    On t.code (x.bits ++ R) (y.bits ++ R) (m * (60 * N)) := by
  induction h generalizing R with
  | id => exact Run.skip.mono (by omega)
  | nil => exact .mono ((run_drop ..).seq .push) (by omega)
  | @fst x =>
    cases x with
    | nil => exact .mono (Run.no rfl .push) (by omega)
    | node l r =>
      refine .mono (Run.yes (l := l.bits ++ (r.bits ++ R)) ?_ ((run_swap ..).seq (run_drop ..)))
        (by simp only [Tree.size] at le; omega)
      simp [St.get, Tree.bits]
  | @snd x =>
    cases x with
    | nil => exact .mono (Run.no rfl .push) (by omega)
    | node l r =>
      refine .mono (Run.yes (l := l.bits ++ (r.bits ++ R)) ?_ (run_drop ..))
        (by simp only [Tree.size] at le; omega)
      simp [St.get, Tree.bits]
  | @pair f g x y z m n _ hg ihf ihg =>
    have := hg.size_le
    rw [Tree.bits, List.cons_append, List.append_assoc]
    refine .mono ((run_dup ..).seq ((ihg (by omega) _).seq ((run_swap ..).seq ((ihf (by omega) _).seq .push)))) ?_
    simp only [Nat.add_mul]
    omega
  | comp hg _ ihg ihf =>
    have := hg.size_le
    refine .mono ((ihg (by omega) _).seq (ihf (by omega) _)) ?_
    simp only [Nat.add_mul]
    omega
  | yes hc ne _ ihc ihf =>
    have := hc.size_le
    refine .mono ((run_dup ..).seq ((ihc (by omega) _).seq (run_test_yes ne (ihf (by omega) _)))) ?_
    simp only [Nat.add_mul]
    omega
  | no hc _ ihc ihg =>
    refine .mono ((run_dup ..).seq ((ihc (by omega) _).seq (run_test_no (ihg (by omega) _)))) ?_
    simp only [Nat.add_mul]
    omega
  | done hc ihc =>
    refine .mono (Run.done ((run_dup ..).seq ((ihc (by omega) _).seq (run_test_no .skip))) rfl) ?_
    simp only [Nat.add_mul]
    omega
  | again hc ne hf _ ihc ihf ihl =>
    have := hc.size_le
    have := hf.size_le
    refine .mono (Run.again true ((run_dup ..).seq ((ihc (by omega) _).seq (run_test_yes ne .push))) rfl
      (ihf (by omega) _) (ihl (by omega) _)) ?_
    simp only [Nat.add_mul]
    omega

/-! ## Input and output of strings -/

theorem Tree.size_ofBits_le (x : List Bool) : (Tree.ofBits x).size ≤ 4 * x.length + 1 := by
  induction x with
  | nil => exact Nat.le_refl _
  | cons b x ih =>
    have : (Tree.ofBits (b :: x)).size = (Tree.ofBool b).size + (Tree.ofBits x).size + 1 := rfl
    have : (Tree.ofBool b).size ≤ 3 := by cases b <;> decide
    simp only [List.length_cons]
    omega

/-- Prepends the bits of the stack `A` to the list on the main stack. -/
def readAll : Cmd :=
  .loop .skip A (.push M false ;; .push M false ;; .push M true ;; .push M true) (.push M false ;; .push M true)

theorem run_readAll (x y : List Bool) : Run readAll ⟨(Tree.ofBits y).bits, x, [], []⟩
    ⟨(Tree.ofBits (x.reverse ++ y)).bits, [], [], []⟩ (6 * x.length + 2) := by
  induction x generalizing y with
  | nil => exact .done .skip rfl
  | cons b x ih =>
    rw [List.reverse_cons, List.append_assoc]
    cases b
    · exact .mono (Run.again false .skip rfl (.seq .push .push) (ih (false :: y)))
        (by simp only [List.length_cons]; omega)
    · exact .mono (Run.again true .skip rfl (.seq .push (.seq .push (.seq .push .push))) (ih (true :: y)))
        (by simp only [List.length_cons]; omega)

/-- Removes one bit from the main stack. -/
def pop : Cmd := .ite M .skip .skip

/-- Moves the list on the main stack to the stack `A`, in reverse order. -/
def writeAll : Cmd :=
  .loop (.ite M (.push C true) .skip) C (.ite M (pop ;; pop ;; .push A true) (.push A false)) .skip

theorem run_writeAll (y a : List Bool) :
    Run writeAll ⟨(Tree.ofBits y).bits, a, [], []⟩ ⟨[], y.reverse ++ a, [], []⟩ (9 * y.length + 3) := by
  induction y generalizing a with
  | nil => exact .done (.no rfl .skip) rfl
  | cons b y ih =>
    rw [List.reverse_cons, List.append_assoc]
    cases b
    · exact .mono (Run.again true (.yes rfl .push) rfl (.no rfl .push) (ih _))
        (by simp only [List.length_cons]; omega)
    · exact .mono (Run.again true (.yes rfl .push) rfl (.yes rfl (.seq (.no rfl .skip) (.seq (.no rfl .skip) .push)))
        (ih _)) (by simp only [List.length_cons]; omega)

/-- Reads the input, evaluates the term and writes the result. -/
def main (t : Term) : Cmd := move B A ;; .push M false ;; readAll ;; t.code ;; writeAll ;; move A B

theorem run_main {t : Term} {x y : List Bool} {m N : ℕ} (ev : Eval t (.ofBits x) (.ofBits y) m)
    (le : 4 * x.length + 1 + m ≤ N) :
    Run (main t) ⟨[], [], x, []⟩ ⟨[], [], y, []⟩ (9 * x.length + 12 * y.length + 10 + m * (60 * N)) := by
  have size := Tree.size_ofBits_le x
  have r₁ := run_moveBA x [] [] []
  have r₂ := run_readAll x.reverse []
  have r₃ := ev.on (N := N) (by omega) []
  have r₄ := run_writeAll y []
  have r₅ := run_moveAB y.reverse [] [] []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r₁ r₂ r₃ r₄ r₅
  exact .mono (r₁.seq (.seq .push (r₂.seq (r₃.seq (r₄.seq r₅))))) (by omega)

/-- A single Turing machine outputs the string `out a` on input `inp a` in polynomial time, for every `a`. -/
def TM2PolyOn {α : Type u} (inp out : α → List Bool) : Prop :=
  ∃ (A : Turing.TM2ComputableAux Bool Bool) (time : ℕ → ℕ), Crypto.PolyBd time ∧
    ∀ a, Nonempty (Turing.TM2OutputsInTime A.tm
    ((inp a).map A.inputAlphabet.symm) (some ((out a).map A.outputAlphabet.symm)) (time (inp a).length))

open scoped Crypto.PolyBd in
theorem PTree.tm2PolyOn {α : Type u} {inp out : α → List Bool}
    (h : PTree (fun a => .ofBits (inp a)) fun a => .ofBits (out a)) : TM2PolyOn inp out := by
  obtain ⟨t, s, ⟨c, hc⟩, ev⟩ := h
  refine ⟨(main t).machine, fun n => 9 * n + 12 * (4 * n + 1 + (4 * n + 2) ^ c) + 10 +
    (4 * n + 2) ^ c * (60 * (4 * n + 1 + (4 * n + 2) ^ c)), by poly_bd, fun a => Run.outputsInTime ?_⟩
  have size := Tree.size_ofBits_le (inp a)
  have steps : s a ≤ (4 * (inp a).length + 2) ^ c :=
    Nat.le_trans (hc a) (Nat.pow_le_pow_left (Nat.succ_le_succ size) c)
  have short : (out a).length < (Tree.ofBits (inp a)).size + s a := by
    have := Nat.lt_of_lt_of_le (Tree.length_lt_size_ofList _) (ev a).size_le
    rwa [List.length_map] at this
  dsimp only
  generalize (4 * (inp a).length + 2) ^ c = S at steps ⊢
  have := Nat.mul_le_mul_right (60 * (4 * (inp a).length + 1 + S)) steps
  exact (run_main (N := 4 * (inp a).length + 1 + S) (ev a) (by omega)).mono (by omega)

theorem PTree.polyComputableStr {f : List Bool → List Bool} (h : PTree Tree.ofBits fun x => .ofBits (f x)) :
    PolyComputableStr f := PTree.tm2PolyOn (inp := fun x => x) h

end Pke.Unif
