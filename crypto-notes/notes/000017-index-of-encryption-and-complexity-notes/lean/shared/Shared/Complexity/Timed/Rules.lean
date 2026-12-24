import Shared.Complexity.Timed.Counting
import Shared.Complexity.PolyTime.Binary.Digits

/-! Building Turing machines whose running time is known up to a constant factor. Long strings are handled in linear time,
and everything else is done in polynomial time on short data. -/

namespace Complexity

open Timed

variable {α : Type} {e e' : α → Tree} {i y : α → List Bool} {T n : α → ℕ}

/-- The code of a pair. -/
theorem InTime.node {f g : α → Tree} (hf : InTime i (fun a => (f a).word) T) (hg : InTime i (fun a => (g a).word) T) :
    InTime i (fun a => (Tree.node (f a) (g a)).word) T := (hf.append hg).cons true

/-! ## Polynomial time -/

/-- A string that is computed in polynomial time from short data. Every large enough power bounds both the time and the
length of the string. -/
theorem PTime.inTime (h : PTime e y) (short : PBound e' fun a => (e a).size) : ∃ k₀, ∀ k ≥ k₀,
    InTime (fun a => (e a).word) y (fun a => ((e' a).size + 1) ^ k) ∧ ∀ a, (y a).length ≤ ((e' a).size + 1) ^ k := by
  obtain ⟨M, c, outputs⟩ := PTime.exists_machine (x := fun a => (e a).word) (y := y)
    (h.pull id (PTime.of_encode (f := e) PTree.self))
  obtain ⟨k₀, le⟩ := (short.add (.const 2)).pow c
  refine ⟨k₀, fun k hk => ?_⟩
  have outputs (a) : M.Outputs (e a).word (y a) (((e' a).size + 1) ^ k) :=
    (outputs a).mono (by rw [Tree.length_word]; exact (le a).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hk))
  exact ⟨⟨M, 1, fun a => (outputs a).mono (by dsimp only; omega)⟩, fun a => (outputs a).length_le⟩

/-- One power serves for finitely many strings. -/
theorem PTime.inTime_all {J : Type} [Finite J] {y : J → α → List Bool} (h : ∀ j, PTime e (y j))
    (short : PBound e' fun a => (e a).size) : ∃ k₀, ∀ k ≥ k₀, ∀ j,
    InTime (fun a => (e a).word) (y j) (fun a => ((e' a).size + 1) ^ k) ∧ ∀ a, (y j a).length ≤ ((e' a).size + 1) ^ k := by
  choose k₀ spec using fun j => (h j).inTime short
  exact (Finite.exists_le k₀).imp fun _ le k hk j => spec j k ((le j).trans hk)

theorem Tree.size_succ_pow_le (x : Tree) (k : ℕ) : (x.size + 1) ^ k ≤ 2 ^ k * x.size ^ k :=
  Nat.mul_pow .. ▸ Nat.pow_le_pow_left (by have := x.size_pos; omega) k

/-- Polynomial time, with its exponent named. -/
theorem PTree.inTime {e g : α → Tree} (h : PTree e g) :
    ∃ k : ℕ, InTime (fun a => (e a).word) (fun a => (g a).word) fun a => (e a).size ^ k :=
  (PTime.inTime (y := fun a => (g a).word) h.word .size).imp fun k spec =>
    (spec k le_rfl).1.mono ⟨2 ^ k, fun a => Nat.le_add_right_of_le ((e a).size_succ_pow_le k)⟩

/-! ## Counting -/

theorem Timed.testBit_ofDigits (l : List Bool) (j : ℕ) : (ofDigits l).testBit j = l.getD j false := by
  induction l generalizing j with
  | nil => simp [ofDigits]
  | cons b l ih =>
    cases j
    · cases b <;> simp [ofDigits]
    · rw [ofDigits, Nat.testBit_succ, List.getD_cons_succ, ← ih]
      exact congrArg (Nat.testBit · _) (by have := b.toNat_le; omega)

theorem Timed.ofDigits_lt (l : List Bool) : ofDigits l < 2 ^ l.length := by
  induction l with
  | nil => exact Nat.one_pos
  | cons b l ih => have := b.toNat_le; rw [ofDigits, List.length_cons, Nat.pow_succ]; omega

theorem BTime.exists_digits (h : BTime e n) : ∃ l : α → List Bool, PTime e l ∧ ∀ a, ofDigits (l a) = n a := by
  obtain ⟨k, hk, lt⟩ := h.exists_length
  refine ⟨fun a => (List.range (k a)).map fun j => (n a).testBit j, by polytime, fun a => Nat.eq_of_testBit_eq fun j => ?_⟩
  rw [testBit_ofDigits]
  by_cases hj : j < k a
  · simp [hj]
  · simp [hj, Nat.testBit_lt_two_pow ((lt a).trans_le (Nat.pow_le_pow_right Nat.two_pos (not_lt.1 hj)))]

theorem Timed.add_two_pow_le (c k : ℕ) : (k + 2) ^ c ≤ (c + 2) ^ c * 2 ^ k :=
  calc (k + 2) ^ c ≤ ((c + 2) * 2 ^ (k / (c + 1))) ^ c := by
        refine Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)) c
        have := Nat.lt_mul_div_succ k c.succ_pos
        grind
    _ ≤ (c + 2) ^ c * 2 ^ k := by
        rw [Nat.mul_pow, ← Nat.pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.two_pos
          ((Nat.mul_le_mul_left _ c.le_succ).trans (Nat.div_mul_le_self ..)))

/-- The length of the input is counted in binary in linear time. -/
theorem InTime.length : InTime i (fun a => encode (Binary.mk (i a).length)) fun a => (i a).length := by
  obtain ⟨digits, spec, count⟩ := exists_inTime_digits
  have given : PTime (fun x => enc (digits x).reverse) digits :=
    (PTime.reverse (l := fun x => (digits x).reverse) PTree.self).congr (by simp)
  have number : BTime (fun x => enc (digits x).reverse) fun x => ofDigits (digits x) :=
    .of_testBit given.length (fun _ => ofDigits_lt _) (by simp only [testBit_ofDigits]; ptime)
  obtain ⟨M, c, outputs⟩ := PTime.exists_machine (PTime.encode (number.congr fun x => (spec x).1.symm))
  have format : InTime (fun x => (digits x).reverse) (fun x => encode (Binary.mk x.length)) fun x => 2 ^ (digits x).length :=
    ⟨M, (c + 2) ^ c, fun x => (outputs x).mono (by simpa using Nat.le_add_right_of_le (Timed.add_two_pow_le ..))⟩
  exact ((count.comp format).mono (T' := List.length) ⟨3, fun x => by have := (spec x).2; dsimp only; omega⟩).pull i

/-- The length of the input in unary. -/
theorem InTime.unaryLength : InTime i (fun a => encode (i a).length) fun a => (i a).length := by
  have result (x : List Bool) (n : ℕ) : x.foldl (fun y _ => true :: false :: y) (encode n) = encode (n + x.length) := by
    induction x generalizing n with
    | nil => rfl
    | cons b x ih => exact (ih (n + 1)).trans (congrArg encode (by simp; omega))
  refine (((InTime.foldl (fun y _ => true :: false :: y) (encode 0) (fun _ => .push .output false ;; .push .output true) 0
    fun _ s t => .seq (.push (.push (by simp; omega)))).pull i).congr (by simp only [result]; simp)).mono ⟨3, fun a => ?_⟩
  simp only [result]
  rw [encode, Tree.length_word, size_enc_nat]
  omega

/-! ## Long outputs -/

/-- The loop behind `InTime.stream`. Its state `name a j` is short, and is empty when `j = N a`. -/
theorem InTime.stream_of_steps {N B : α → ℕ} {name : α → ℕ → List Bool} {piece : α → ℕ → Option Bool → List Bool}
    (start : InTime i (fun a => name a 0) T) (stop : ∀ a j, name a j = [] ↔ N a ≤ j)
    (next : InTime (fun p : Σ a, Fin (N a) => name p.1 p.2) (fun p => name p.1 (p.2 + 1)) fun p => B p.1)
    (print : ∀ bit, InTime (fun p : Σ a, Fin (N a) => name p.1 p.2) (fun p => (piece p.1 p.2 bit).reverse) fun p => B p.1)
    (short : ∀ a, ∀ j < N a, (name a j).length ≤ B a) :
    InTime i (fun a => (List.range (N a)).flatMap fun j => piece a j (i a)[j]?) fun a => T a + N a * (B a + 1) := by
  let p : Prog Slot := .loop .work
    (.peek .input (fun bit => .prepend (print bit) .work .output) ;; .pop .input ;; .assign next .work .work)
  have loop (a r j) (s : Store Slot) (t) (sum : j + r = N a) (input : s .input = (i a).drop j) (work : s .work = name a j) :
      Ends p s t fun s' t' => s' .output = ((List.range' j r).flatMap fun j => piece a j (i a)[j]?).reverse ++ s .output ∧
        t' ≤ t + 5 * (r * (B a + 1)) + 1 := by
    induction r generalizing j s t with
    | zero => exact .exit (work.trans ((stop a j).2 sum.ge)) ⟨rfl, by omega⟩
    | succ r ih =>
      have lt : j < N a := by omega
      refine .again (by simpa [work, stop] using lt) <| .seq <| .peek <| .prepend ⟨a, j, lt⟩ work <| .seq <| .pop <|
        .assign ⟨a, j, lt⟩ work <| (ih (j + 1) _ _ (by omega) (by simp [input]) rfl).mono
          fun s' t' ⟨result, time⟩ => ⟨by simpa [input, List.range'_succ] using result, ?_⟩
      have := short a j lt
      simp [work] at time
      rw [Nat.succ_mul r]
      omega
  have reversed : InTime i (fun a => ((List.range (N a)).flatMap fun j => piece a j (i a)[j]?).reverse)
      fun a => T a + N a * (B a + 1) :=
    .of_prog (.assign start .input .work ;; p) 5 fun a => .seq <| .assign a rfl <|
      (loop a (N a) 0 _ _ (Nat.zero_add _) rfl rfl).mono fun s t ⟨result, time⟩ =>
        ⟨by simpa [initial, List.range_eq_range'] using result, by simp [initial] at time; omega⟩
  exact ((reversed.comp .reverse).congr fun _ => (List.reverse_reverse _).symm).mono (BigO.rfl.add reversed.bigO_length)

/-- **Printing a long string piece by piece.** The piece number `j` is computed in polynomial time from some short data
`e a`, from `j` in binary, and from the bit number `j` of the input, if there is one. -/
theorem InTime.stream {e : α → Tree} {N : α → ℕ} {piece : α → ℕ → Option Bool → List Bool}
    (h : InTime i (fun a => (e a).word) T) (hN : BTime e N)
    (hp : PTime (ext (ext e fun _ => Binary ℕ) fun _ => Option Bool) fun p => piece p.1.1 p.1.2.val p.2) :
    ∃ k : ℕ, InTime i (fun a => (List.range (N a)).flatMap fun j => piece a j (i a)[j]?)
      fun a => T a + (i a).length + (N a + 1) * (e a).size ^ k := by
  let code (a : α) (j : ℕ) : Tree := .node (e a) (enc (Binary.mk j))
  let name (a : α) (j : ℕ) : List Bool := if j < N a then (code a j).word else []
  let state (p : Σ a, Fin (N a)) : Tree := code p.1 p.2
  have data : PTree state fun p => e p.1 := (PTree.self (e := state)).fst
  have counter : BTime state fun p => p.2.val := (PTree.self (e := state)).snd
  have hname : PTime (ext e fun _ => Binary ℕ) fun p => name p.1 p.2.val :=
    .ite (.ltBinary (.val .var) hN.weaken) (PTree.self (e := ext e fun _ => Binary ℕ)).word .nil
  have short : PBound (fun p : Σ a, Fin (N a) => e p.1) fun p => (state p).size := by
    obtain ⟨b, hb, le⟩ := SmallIf.le_binary hN
    exact (((PBound.size.add hb).add (.const 1)).pull Sigma.fst .self).of_le fun p =>
      Nat.succ_le_succ (Nat.add_le_add_left (le p.1 ⟨p.2⟩ p.2.2.le) _)
  obtain ⟨k₁, start⟩ := PTime.inTime (y := fun a => name a 0)
    (hname.pull (fun a => ⟨a, ⟨0⟩⟩) (PTime.const (e := e) (Binary.mk 0)).ptree_ext) (.size (e := e))
  obtain ⟨k₂, next⟩ := PTime.inTime (y := fun p => name p.1 (p.2 + 1))
    (hname.pull (fun p : Σ a, Fin (N a) => ⟨p.1, ⟨p.2 + 1⟩⟩) (data.node (counter.addNat (.const 1)))) short
  obtain ⟨k₃, print⟩ := PTime.inTime_all (y := fun bit p => (piece p.1 p.2 bit).reverse)
    (fun bit => hp.reverse.pull (fun p : Σ a, Fin (N a) => ⟨⟨p.1, ⟨p.2⟩⟩, bit⟩)
      ((PTree.self (e := state)).node (PTree.const (enc bit)))) short
  obtain ⟨k₄, size⟩ := PTime.inTime (y := fun p => (state p).word) PTree.self.word short
  obtain ⟨k, le₁, le₂, le₃, le₄⟩ : ∃ k, k₁ ≤ k ∧ k₂ ≤ k ∧ k₃ ≤ k ∧ k₄ ≤ k := ⟨k₁ + k₂ + k₃ + k₄, by omega⟩
  have same : (fun p => (state p).word) = fun p : Σ a, Fin (N a) => name p.1 p.2 := funext fun p => (ite_eq_left p.2.2).symm
  refine ⟨k, (InTime.stream_of_steps (name := name) (B := fun a => ((e a).size + 1) ^ k) (h.comp (start k le₁).1)
    (by simp [name, code, Tree.word]) (same ▸ (next k le₂).1) (fun bit => same ▸ (print k le₃ bit).1)
    fun a j lt => by simpa only [name, lt, ite_true] using (size k le₄).2 ⟨a, j, lt⟩).mono ?_⟩
  refine (BigO.of_le (f := T) fun a => by omega).add (BigO.const_mul (2 * 2 ^ k)
    (.of_le (f := fun a => (N a + 1) * (e a).size ^ k) fun a => by omega)) |>.mono_left fun a => ?_
  have le := (e a).size_succ_pow_le k
  have pos : 1 ≤ ((e a).size + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
  nlinarith [Nat.mul_le_mul_left (N a) le, Nat.mul_le_mul_left (N a) pos]

end Complexity
