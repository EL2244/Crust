import RangeAvoidance.Oracles.Circuits
import RangeAvoidance.Oracles.Verifiers

/-!
# Arthur as an oracle circuit (Lemma 6.4(b), relative to an oracle)

A procedure that asks an oracle is written as a circuit with oracle gates, and the circuit does not depend on the oracle.
It has one block of gates for each question. A block reads the answers so far from the block before, computes the next
question, and has one oracle gate for each length that the question may have.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

namespace Compile

variable {A : Lang} {ι : Type} {s K : ℕ}

/-- The wires `w`, followed by the values of the gates. -/
def exec (A : Lang) (gates : List OracleGate) (w : List F2) : List F2 := gates.foldl (fun w g => w ++ [g.value A w]) w

theorem exec_append (g g' : List OracleGate) (w : List F2) : exec A (g ++ g') w = exec A g' (exec A g w) := List.foldl_append

theorem exec_ofFn {k : ℕ} (gate : Fin k → OracleGate) (v : Fin k → F2) (w : List F2)
    (h : ∀ i, (gate i).value A (w ++ (List.ofFn v).take i.val) = v i) : exec A (List.ofFn gate) w = w ++ List.ofFn v := by
  induction k generalizing w with
  | zero => simp [exec]
  | succ k ih =>
    have first : (gate 0).value A w = v 0 := by simpa using h 0
    have rest := ih (fun i => gate i.succ) (fun i => v i.succ) (w ++ [v 0]) fun i => by
      simpa [List.ofFn_succ] using h i.succ
    rw [List.ofFn_succ, List.ofFn_succ, exec, List.foldl_cons, first]
    exact rest.trans (by simp)

/-! ## An ordinary circuit among the gates -/

/-- The number of a wire, if the input `i` stands at `src i` and the gates start at `L`. -/
def place (src : ι → ℕ) (L : ℕ) (v : ι ⊕ F2 ⊕ Fin s) : ℕ := v.elim src (Sum.elim (fun _ => 0) fun g => L + g.val)

/-- A constant is built into the gate that reads it. -/
def fix (v : ι ⊕ F2 ⊕ Fin s) (c : F2) : F2 := v.elim (fun _ => c) (Sum.elim (fun b => b) fun _ => c)

/-- The gates of the circuit, and then a copy of each output. -/
def gatesOf (C : Netlist ι (Fin K)) (src : ι → ℕ) (L : ℕ) : List OracleGate :=
  List.ofFn (fun g => .inl (fun x y => C.2.op g (fix (C.2.left g) x) (fix (C.2.right g) y),
    place src L (C.2.left g), place src L (C.2.right g))) ++
  List.ofFn fun k => .inl (fun x _ => fix (C.2.out k) x, place src L (C.2.out k), 0)

theorem exec_gatesOf (C : Netlist ι (Fin K)) {src : ι → ℕ} {w : List F2} (inside : ∀ i, src i < w.length) :
    exec A (gatesOf C src w.length) w =
      w ++ List.ofFn (C.2.value fun i => w.getD (src i) 0) ++ List.ofFn (C.run fun i => w.getD (src i) 0) := by
  have input (i : ι) (rest : List F2) : (w ++ rest).getD (src i) 0 = w.getD (src i) 0 := List.getD_append _ _ _ _ (inside i)
  have gate (g : ℕ) (rest : List F2) : (w ++ rest).getD (w.length + g) 0 = rest.getD g 0 := by
    rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rw [gatesOf, exec_append, exec_ofFn _ (C.2.value fun i => w.getD (src i) 0) w fun g => ?_, exec_ofFn _ _ _ fun k => ?_]
  · rw [List.append_assoc]
    change fix (C.2.out k) (List.getD _ (place src w.length (C.2.out k)) 0) = (C.2.out k).elim _ _
    rcases C.2.out k with i | b | g
    · exact input i _
    · rfl
    · refine (gate g.val _).trans ?_
      rw [List.getD_append _ _ _ _ (by simp)]
      simp
  · have read (v : ι ⊕ F2 ⊕ Fin C.1) :
        fix v ((w ++ (List.ofFn (C.2.value fun i => w.getD (src i) 0)).take g.val).getD (place src w.length v) 0) =
          v.elim (fun i => w.getD (src i) 0)
            (Sum.elim id fun g' => if g' < g then C.2.value (fun i => w.getD (src i) 0) g' else 0) := by
      rcases v with i | b | g'
      · exact input i _
      · rfl
      · refine (gate g'.val _).trans ?_
        by_cases lt : g' < g
        · simp [lt, List.getElem?_take, Fin.lt_def.1 lt]
        · simp [lt, List.getElem?_take, mt Fin.lt_def.2 lt]
    rw [Gates.value]
    exact congrArg₂ (C.2.op g) (read _) (read _)

/-! ## Asking the oracle -/

/-- One oracle gate for each prefix of the `b` wires from `P` on. -/
def questions (P b : ℕ) : List OracleGate := List.ofFn fun k : Fin (b + 1) => .inr ((List.range k.val).map (P + ·))

/-- Their values, when the wires hold `q`. -/
def replies (A : Lang) (b : ℕ) (q : Str b) : List F2 :=
  List.ofFn fun k : Fin (b + 1) => if A.boolIndicator ((toBits q).take k.val) then 1 else 0

theorem exec_questions {b : ℕ} (w : List F2) (q : Str b) (rest : List F2) :
    exec A (questions w.length b) (w ++ (List.ofFn q ++ rest)) = w ++ (List.ofFn q ++ rest) ++ replies A b q := by
  refine exec_ofFn _ _ _ fun k => congrArg (fun l => if A.boolIndicator l then (1 : F2) else 0) ?_
  have le : k.val ≤ b := Nat.le_of_lt_succ k.2
  refine List.ext_getElem (by simp [le]) fun i lt _ => ?_
  have lt : i < b := by simp at lt; omega
  simp [toBits, F2.toBool, List.getElem?_append_right, List.getElem?_append_left, lt]

/-! ## The blocks -/

section
variable (r b : ℕ) (q : List Bool → List Bool) (out : List Bool → Bool)

/-- What a block computes after the answers `l`: the next question, these answers, the output, and a 1. -/
def record (l : List Bool) : List F2 := List.ofFn (ofBits b (q l)) ++ (List.ofFn (pad (r + 1) l) ++ [F2.ofBool (out l), 1])

/-- The answers that a block reads from the last wires `t` of the block before. The first block sees only zeros. -/
def readBack (t : List F2) : List Bool :=
  if t.getD (b + r + 2) 0 = 1 then
    unpad (ofList (r + 1) (t.drop b)) ++ [F2.toBool (t.getD (b + r + 3 + (q (unpad (ofList (r + 1) (t.drop b)))).length) 0)]
  else []

theorem length_record (l : List Bool) : (record r b q out l).length = b + r + 3 := by simp [record]; omega

theorem readBack_record {l : List Bool} (few : l.length ≤ r) (short : (q l).length ≤ b) :
    readBack r b q (record r b q out l ++ replies A b (ofBits b (q l))) = l ++ [A.boolIndicator (q l)] := by
  have flag : (record r b q out l ++ replies A b (ofBits b (q l))).getD (b + r + 2) 0 = 1 := by
    rw [List.getD_append _ _ _ _ (by rw [length_record]; omega), record, List.getD_append_right _ _ _ _ (by simp; omega),
      List.getD_append_right _ _ _ _ (by simp; omega)]
    simp [show b + r + 2 - b - (r + 1) = 1 by omega]
  have answers : unpad (ofList (r + 1) ((record r b q out l ++ replies A b (ofBits b (q l))).drop b)) = l := by
    rw [record, List.append_assoc, List.drop_left' List.length_ofFn, List.append_assoc, ofList_ofFn_append,
      unpad_pad (Nat.lt_succ_of_le few)]
  have asked : (toBits (ofBits b (q l))).take (q l).length = q l :=
    List.ext_getElem (by simp [short]) fun i _ lt => by simp [toBits, ofBits, lt]
  rw [readBack, ite_eq_left flag, answers, ← length_record r b q out l,
    List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left, replies,
    List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn, asked]
  cases A.boolIndicator (q l) <;> rfl

end

/-- The block number `j`, for `n` inputs and `D` wires that the next block reads. -/
def block {n D : ℕ} (C : Netlist (Fin n ⊕ Fin D) (Fin K)) (b j : ℕ) : List OracleGate :=
  gatesOf C (Sum.elim (fun i => i.val) fun i => n + j * (D + C.1) + i.val) (n + j * (D + C.1) + D) ++
    questions (n + j * (D + C.1) + D + C.1) b

/-- Zeros for the first block to read, and then `j` blocks. -/
def blocks {n D : ℕ} (C : Netlist (Fin n ⊕ Fin D) (Fin K)) (b j : ℕ) : List OracleGate :=
  List.replicate D (.inl (fun _ _ => 0, 0, 0)) ++ (List.range j).flatMap fun i => block C b i

theorem exec_block {n r b j : ℕ} {q : List Bool → List Bool} {out : List Bool → Bool}
    {C : Netlist (Fin n ⊕ Fin (b + r + 3 + (b + 1))) (Fin (b + r + 3))} {x : Str n} {junk t : List F2}
    (run : ∀ z, List.ofFn (C.run (Sum.elim x z)) = record r b q out (readBack r b q (List.ofFn z)))
    (before : junk.length = j * (b + r + 3 + (b + 1) + C.1)) (len : t.length = b + r + 3 + (b + 1)) :
    ∃ junk' : List F2, junk'.length = (j + 1) * (b + r + 3 + (b + 1) + C.1) ∧
      exec A (block C b j) (List.ofFn x ++ junk ++ t) = List.ofFn x ++ junk' ++
        (record r b q out (readBack r b q t) ++ replies A b (ofBits b (q (readBack r b q t)))) := by
  let src : Fin n ⊕ Fin (b + r + 3 + (b + 1)) → ℕ :=
    Sum.elim (fun i => i.val) fun i => n + j * (b + r + 3 + (b + 1) + C.1) + i.val
  have total : (List.ofFn x ++ junk ++ t).length = n + j * (b + r + 3 + (b + 1) + C.1) + (b + r + 3 + (b + 1)) := by
    rw [List.length_append, List.length_append, List.length_ofFn, before, len]
  have inputs : (fun i => (List.ofFn x ++ junk ++ t).getD (src i) 0) = Sum.elim x (ofList _ t) := by
    funext i
    rcases i with i | i
    · simp [src, List.getElem?_append_left]
    · have : (List.ofFn x ++ junk).length = n + j * (b + r + 3 + (b + 1) + C.1) := by
        rw [List.length_append, List.length_ofFn, before]
      exact (List.getD_append_right _ _ _ _ (this.trans_le (Nat.le_add_right _ _))).trans
        (by rw [this]; exact congrArg (t.getD · 0) (Nat.add_sub_cancel_left _ _))
  have gates := exec_gatesOf (A := A) C (src := src) (w := List.ofFn x ++ junk ++ t) (by
    rw [total]
    rintro (i | i) <;> have := i.2 <;> simp only [src, Sum.elim_inl, Sum.elim_inr] <;> omega)
  rw [inputs, run, ofFn_ofList len, total] at gates
  refine ⟨junk ++ t ++ List.ofFn (C.2.value (Sum.elim x (ofList _ t))), ?_, ?_⟩
  · rw [List.length_append, List.length_append, List.length_ofFn, before, len]
    ring
  · have asks := exec_questions (A := A) (List.ofFn x ++ junk ++ t ++ List.ofFn (C.2.value (Sum.elim x (ofList _ t))))
      (ofBits b (q (readBack r b q t))) (List.ofFn (pad (r + 1) (readBack r b q t)) ++ [F2.ofBool (out (readBack r b q t)), 1])
    rw [List.length_append, total, List.length_ofFn] at asks
    rw [block, exec_append, gates]
    exact asks.trans (by simp only [record, List.append_assoc])

/-- After the block number `j`, the last wires record the first `j` answers. -/
theorem exec_blocks {n r b : ℕ} {M : OracleAlgorithm Unit (List Bool) Bool Bool}
    {C : Netlist (Fin n ⊕ Fin (b + r + 3 + (b + 1))) (Fin (b + r + 3))} {x : Str n}
    (run : ∀ z, List.ofFn (C.run (Sum.elim x z)) = record r b (M.query ()) (M.output ()) (readBack r b (M.query ()) (List.ofFn z)))
    (short : ∀ l, l.length ≤ r → (M.query () l).length ≤ b) (j : ℕ) (le : j ≤ r) :
    ∃ junk : List F2, junk.length = (j + 1) * (b + r + 3 + (b + 1) + C.1) ∧
      exec A (blocks C b (j + 1)) (List.ofFn x) = List.ofFn x ++ junk ++
        (record r b (M.query ()) (M.output ()) (M.answers A.boolIndicator () j) ++
          replies A b (ofBits b (M.query () (M.answers A.boolIndicator () j)))) := by
  rw [blocks, List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc, exec_append]
  induction j with
  | zero =>
    have zeros (k : ℕ) (w : List F2) : exec A (List.replicate k (.inl (fun _ _ => 0, 0, 0))) w = w ++ List.replicate k 0 := by
      simpa using exec_ofFn (A := A) (k := k) (fun _ => .inl (fun _ _ => 0, 0, 0)) (fun _ => 0) w fun _ => rfl
    have start : readBack r b (M.query ()) (List.replicate (b + r + 3 + (b + 1)) 0) = [] := ite_eq_right (by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
      exact zero_ne_one)
    have := exec_block (A := A) (j := 0) (junk := []) run (Nat.zero_mul _).symm (List.length_replicate (a := 0))
    rw [start] at this
    simpa [zeros, OracleAlgorithm.answers] using this
  | succ j ih =>
    obtain ⟨junk, before, eq⟩ := ih (by omega)
    have few : (M.answers A.boolIndicator () j).length ≤ r := by rw [M.length_answers]; omega
    have := exec_block (A := A) run before (t := record r b (M.query ()) (M.output ()) (M.answers A.boolIndicator () j) ++
      replies A b (ofBits b (M.query () (M.answers A.boolIndicator () j)))) (by simp [length_record, replies])
    rw [readBack_record r b _ _ few (short _ few)] at this
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc, exec_append, eq]
    exact this

variable {α : Type} {e : α → Tree}

theorem ptime_record {n D r b : α → ℕ} {q : (Σ _ : Σ a, Str (n a), List Bool) → List Bool}
    {out : (Σ a, Str (n a)) → List Bool → Bool} (hn : PTime e n) (hD : PTime e D) (hr : PTime e r) (hb : PTime e b)
    (hq : PTime (ext (ext e fun a => Str (n a)) fun _ => List Bool) q)
    (hout : PTime (ext (ext e fun a => Str (n a)) fun _ => List Bool) fun p => out p.1 p.2) :
    PTime (ext e fun a => Fin (n a) ⊕ Fin (D a) → F2) fun p =>
      record (r p.1) (b p.1) (fun l => q ⟨⟨p.1, fun i => p.2 (.inl i)⟩, l⟩) (out ⟨p.1, fun i => p.2 (.inl i)⟩)
        (readBack (r p.1) (b p.1) (fun l => q ⟨⟨p.1, fun i => p.2 (.inl i)⟩, l⟩) (List.ofFn fun i => p.2 (.inr i))) := by
  have hx : PTree (ext e fun a => Fin (n a) ⊕ Fin (D a) → F2) fun p =>
      ext e (fun a => Str (n a)) ⟨p.1, fun i => p.2 (.inl i)⟩ := by ptree
  have query {l} (hl : PTime (ext e fun a => Fin (n a) ⊕ Fin (D a) → F2) l) :=
    hq.pull (fun p => ⟨⟨p.1, fun i => p.2 (.inl i)⟩, l p⟩) (hx.node hl)
  have output {l} (hl : PTime (ext e fun a => Fin (n a) ⊕ Fin (D a) → F2) l) :=
    hout.pull (fun p => ⟨⟨p.1, fun i => p.2 (.inl i)⟩, l p⟩) (hx.node hl)
  have tail : PTime (ext e fun a => Fin (n a) ⊕ Fin (D a) → F2) fun p => List.ofFn fun i => p.2 (.inr i) := by ptime
  have old := ptime_unpad (ptime_ofList hr.weaken.succ (hb.weaken.drop tail))
  have answers : PTime (ext e fun a => Fin (n a) ⊕ Fin (D a) → F2) fun p =>
      readBack (r p.1) (b p.1) (fun l => q ⟨⟨p.1, fun i => p.2 (.inl i)⟩, l⟩) (List.ofFn fun i => p.2 (.inr i)) :=
    .ite (.eq (tail.getD (by ptime) (.const _)) (.const _))
      (old.append ((tail.getD (PTime.addNat (by ptime) (query old).length) (.const _)).f2ToBool.cons .nil)) .nil
  exact (PTime.ofFn hb.weaken (ptime_ofBits hb.weaken (query answers)).unlam).append
    ((PTime.ofFn hr.weaken.succ (ptime_pad hr.weaken.succ answers).unlam).append ((output answers).f2OfBool.cons (.const _)))

theorem ptime_blocks {n D K b j : α → ℕ} {C : ∀ a, Netlist (Fin (n a) ⊕ Fin (D a)) (Fin (K a))} (hn : PTime e n)
    (hD : PTime e D) (hK : PTime e K) (hb : PTime e b) (hj : PTime e j) (hC : PTime e C) :
    PTime e fun a => blocks (C a) (b a) (j a) := by
  have := hC.sigmaFst
  have := hC.sigmaSnd
  unfold blocks block questions gatesOf place fix
  ptime

end Compile

open Compile

variable {α Ω : Type} {e : α → Tree} {A : Ω → Lang}

/-- A procedure on strings of `n` bits is computed by circuits with oracle gates, the same for all oracles. -/
theorem Computes.exists_gates {n : α → ℕ} {f : α → Ω → List F2 → Bool} (hn : PTime e n)
    (h : Computes (ext e fun _ => List F2) (.oracle fun ω => (A ω).boolIndicator) fun p ω => f p.1 ω p.2) :
    ∃ (gates : α → List OracleGate) (out : α → ℕ), PTime e gates ∧ PTime e out ∧
      ∀ a ω (x : Str (n a)), (exec (A ω) (gates a) (List.ofFn x)).getD (out a) 0 = F2.ofBool (f a ω (List.ofFn x)) := by
  obtain ⟨rounds, ok, out, hrounds, ⟨q, hq, asked⟩, hout, right⟩ :=
    h.pull (e' := ext e fun a => Str (n a)) (fun p => ⟨p.1, List.ofFn p.2⟩) (by ptree)
  obtain ⟨r, hr, enough⟩ := exists_bound hrounds (by ptime)
  obtain ⟨b', hb', short'⟩ := exists_bound_on_lists (fun p l => (q ⟨p, l⟩).length) hq.length hr.weaken
  obtain ⟨b, hb, le⟩ := exists_bound hb' (by ptime)
  have short (a x l) (few : List.length l ≤ r a) : (q ⟨⟨a, x⟩, l⟩).length ≤ b a := (short' ⟨a, x⟩ l few).trans (le a x)
  obtain ⟨C, hC, run⟩ := PTime.exists_netlist (e := e) (ι := fun a => Fin (n a) ⊕ Fin (b a + r a + 3 + (b a + 1)))
    (κ := fun a => Fin (b a + r a + 3)) (f := fun a z => ofList _ (record (r a) (b a)
      (fun l => q ⟨⟨a, fun i => z (.inl i)⟩, l⟩) (out ⟨a, fun i => z (.inl i)⟩)
      (readBack (r a) (b a) (fun l => q ⟨⟨a, fun i => z (.inl i)⟩, l⟩) (List.ofFn fun i => z (.inr i)))))
    (ptime_ofList (by ptime) (ptime_record hn (by ptime) hr hb hq hout))
  refine ⟨fun a => blocks (C a) (b a) (r a + 1),
    fun a => n a + (r a + 1) * (b a + r a + 3 + (b a + 1) + (C a).1) + (b a + r a + 1),
    ptime_blocks hn (by ptime) (by ptime) hb hr.succ hC, by have := hC.sigmaFst; ptime, fun a ω x => ?_⟩
  let M : OracleAlgorithm Unit (List Bool) Bool Bool := ⟨fun _ => r a, fun _ l => q ⟨⟨a, x⟩, l⟩, fun _ => out ⟨a, x⟩⟩
  obtain ⟨junk, before, eq⟩ := exec_blocks (A := A ω) (M := M) (C := C a) (x := x)
    (fun z => by rw [run]; exact ofFn_ofList (length_record ..)) (short a x) (r a) le_rfl
  have result := right ⟨a, x⟩ ω _ ((enough a x).trans (M.length_answers (A ω).boolIndicator () (r a)).ge)
    (dialogue_answers M _ () (fun l => asked ⟨⟨a, x⟩, l⟩ ω) _)
  have start : (List.ofFn x ++ junk).length = n a + (r a + 1) * (b a + r a + 3 + (b a + 1) + (C a).1) := by
    rw [List.length_append, List.length_ofFn, before]
  dsimp only at result ⊢
  rw [eq, ← start, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ (by rw [length_record]; omega), record, List.getD_append_right _ _ _ _ (by simp; omega),
    List.getD_append_right _ _ _ _ (by simp; omega), ← result]
  simp [show b a + r a + 1 - b a - (r a + 1) = 0 by omega, M]

/-- A Merlin–Arthur question in which Arthur asks the oracle is an instance of the paper's problem. -/
theorem exists_oracleVerifier {ok : α → Ω → Bool → Prop}
    (h : (Questions.oracle fun ω => (A ω).boolIndicator).merlin.Askable e ok) :
    ∃ V : α → OracleVerifier, PTime e V ∧ ∀ ω O, (oracleCircuitProblem (A ω)).SolvedBy O → ∀ a, ok a ω (O (V a)) := by
  obtain ⟨n, m, V, hn, hm, hV, right⟩ := h
  obtain ⟨gates, out, hgates, hout, run⟩ := Computes.exists_gates (n := fun a => n a + m a)
    (f := fun a ω w => V a ω (w.take (n a)) (w.drop (n a))) (hn.addNat hm)
    (hV.pull (e' := ext e fun _ => List F2) (fun p => ⟨p.1, p.2.take (n p.1), p.2.drop (n p.1)⟩) (by ptree))
  have same (a ω τ r) : OracleVerifier.Accepts (A ω) (n a, m a, gates a, out a) τ r ↔
      V a ω (List.ofFn τ) (List.ofFn r) = true := by
    have := run a ω (Fin.append τ r)
    rw [List.ofFn_fin_append, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn] at this
    exact (iff_of_eq (congrArg (· = 1) this)).trans F2.ofBool_eq_one
  refine ⟨fun a => (n a, m a, gates a, out a), by ptime, fun ω O ⟨yes, no⟩ a => right a ω _ ?_⟩
  have accept (τ) : (unif (Str (m a))).pr (OracleVerifier.Accepts (A ω) (n a, m a, gates a, out a) τ) =
      (unif (Str (m a))).pr fun r => V a ω (List.ofFn τ) (List.ofFn r) = true := Law.pr_congr _ (same a ω τ)
  cases answer : O (n a, m a, gates a, out a)
  · refine fun τ => not_le.1 fun le => ?_
    have := yes (n a, m a, gates a, out a) ⟨τ, le.trans_eq (accept τ).symm⟩
    simp [answer] at this
  · by_contra none
    have := no (n a, m a, gates a, out a) fun τ => (accept τ).trans_le (not_lt.1 fun lt => none ⟨τ, lt⟩)
    simp [answer] at this

/-- Conversely, Arthur can run an oracle circuit. -/
theorem oracleCircuitProblem_reduces (A : Lang) : ∃ Q ∈ prMAWith A, (oracleCircuitProblem A).ReducesTo Q := by
  have wires := computes_gates (fun _ : Unit => A) (e := ext enc fun V : OracleVerifier => Str V.1 × Str V.2.1)
    (gates := fun p => p.1.2.2.1) (wires := fun p => List.ofFn p.2.1 ++ List.ofFn p.2.2) (by ptime) (by ptime)
  exact exists_reducesTo_of_decides (OracleVerifier.Accepts A) (wires.test (fun p w => w.getD p.1.2.2.2 0 = 1) (by ptime))
    (by ptime) (by ptime) (fun _ yes => yes) fun _ no => no

/-- What is computed with such questions is computed by one machine, with loose access to the paper's problem. -/
theorem Computes.exists_machine {X Y : Type} [Coded X] [Coded Y] {f : X → Ω → Y}
    (h : Computes enc (Questions.oracle fun ω => (A ω).boolIndicator).merlin f) :
    ∃ M : OracleAlgorithm X OracleVerifier Bool Y, M.IsPolyTime ∧
      ∀ ω O, (oracleCircuitProblem (A ω)).SolvedBy O → ∀ x, M.run O x = f x ω := by
  obtain ⟨r, ok, out, hr, hok, hout, right⟩ := h
  obtain ⟨V, hV, asks⟩ := exists_oracleVerifier hok
  let M : OracleAlgorithm X OracleVerifier Bool Y := ⟨r, fun x l => V ⟨x, l⟩, out⟩
  exact ⟨M, isPolyTime_of_ptime hr hV hout, fun ω O hO x =>
    right x ω _ (M.length_answers ..).ge (dialogue_answers M O x (fun l => asks ω O hO ⟨x, l⟩) _)⟩

end RangeAvoidance
