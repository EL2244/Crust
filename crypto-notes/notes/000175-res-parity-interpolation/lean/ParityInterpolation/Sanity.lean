import ParityInterpolation.KeyExchange
import Shared.Complexity.Boolean.Counting
import Shared.Complexity.Boolean.GateSets
import Shared.Cryptography.OneWay.Transcripts

/-!
# Checks on the definitions

Nothing else depends on this file. It shows that the definitions behave as the paper says, that the way in which inputs are
written gives nothing away, and that the hypotheses of the theorems can be met.
-/

namespace ParityInterpolation

open Finset Complexity ProofSystems Cryptography

/-! ## Exactly one player has a winning strategy -/

namespace Game

variable {V : Type} {G : Game V} {b b' : Bool} {S S' : Finset V}

/-- Backward induction. -/
theorem induction {P : V → Prop} (step : ∀ p ∈ G.positions, (∀ q ∈ (G.node p).children, P q) → P p) :
    ∀ p ∈ G.positions, P p := by
  obtain ⟨height, falls⟩ := G.exists_height Subset.rfl
  intro p
  induction p using (measure height).wf.induction with | _ p ih
  exact fun hp => step p hp fun q hq => ih q ((falls p hp).2 q hq (G.children_mem p hp q hq)) (G.children_mem p hp q hq)

theorem WinningStrategy.unique (h : G.WinningStrategy b S) (h' : G.WinningStrategy b' S') : b = b' := by
  by_contra ne
  refine G.induction (P := fun p => p ∈ S → p ∉ S') (fun p _ ih inS inS' => ?_) _ G.root_mem h.root h'.root
  cases eq : G.node p with
  | terminal winner => exact ne ((h.terminal p inS _ eq).symm.trans (h'.terminal p inS' _ eq))
  | move owner l r =>
    simp only [eq, Node.children, List.forall_mem_cons] at ih
    obtain rfl := Bool.eq_not_of_ne (Ne.symm ne)
    obtain rfl | rfl := Bool.eq_or_eq_not owner b
    · have := h.own p inS l r eq
      have := h'.other p inS' l r (by simpa using eq)
      tauto
    · have := h.other p inS l r eq
      have := h'.own p inS' l r eq
      tauto

/-- Player `b` can force a win from the position. -/
inductive Wins (G : Game V) (b : Bool) : V → Prop
  | terminal {p} : G.node p = .terminal b → Wins G b p
  | left {p l r} : G.node p = .move b l r → Wins G b l → Wins G b p
  | right {p l r} : G.node p = .move b l r → Wins G b r → Wins G b p
  | other {p l r} : G.node p = .move (!b) l r → Wins G b l → Wins G b r → Wins G b p

theorem existsUnique_winner (G : Game V) : ∃! b, ∃ S, G.WinningStrategy b S := by
  classical
  obtain ⟨b, wins⟩ : ∃ b, G.Wins b G.root := G.induction (P := fun p => ∃ b, G.Wins b p) (fun p _ ih => by
    cases eq : G.node p with
    | terminal winner => exact ⟨winner, .terminal eq⟩
    | move owner l r =>
      obtain ⟨bl, left⟩ := ih l (by simp [eq, Node.children])
      obtain ⟨br, right⟩ := ih r (by simp [eq, Node.children])
      obtain rfl | rfl := Bool.eq_or_eq_not bl owner
      · exact ⟨_, .left eq left⟩
      obtain rfl | rfl := Bool.eq_or_eq_not br owner
      · exact ⟨_, .right eq right⟩
      · exact ⟨_, .other (by simpa using eq) left right⟩) _ G.root_mem
  have strategy : G.WinningStrategy b {p ∈ G.positions | G.Wins b p} := by
    refine ⟨filter_subset .., mem_filter.2 ⟨G.root_mem, wins⟩, ?_, ?_, ?_⟩
    all_goals
      intro p hp
      obtain ⟨position, wins⟩ := mem_filter.1 hp
      have := G.children_mem p position
      cases wins <;> simp_all [Node.children]
  exact ⟨b, ⟨_, strategy⟩, fun _ ⟨_, h⟩ => h.unique strategy⟩

end Game

/-- If the winner has a winning strategy of size at most `s`, then the machine of Theorem 1.2 names the loser. -/
theorem names_the_loser (V : Type) [Coded V] : ∃ (M : TuringMachine) (c : ℕ), ∀ (s ℓ : ℕ) (G : Game V) winner S,
    (∀ p ∈ G.positions, codeLength p ≤ ℓ) → G.WinningStrategy winner S → #S ≤ s →
    OutputsWith M G.oracle (Binary.mk s, G.root) (!winner) [] (quasipoly c s ℓ) := by
  obtain ⟨M, c, solves⟩ := small_strategies V
  refine ⟨M, c, fun s ℓ G winner S names wins small => ?_⟩
  obtain ⟨player, outputs, loses⟩ := solves s ℓ G names
  rwa [← Bool.eq_not.2 fun eq : player = winner => loses ⟨S, eq ▸ wins, small⟩]

/-! ## A large game in which only one player has a small strategy -/

/-- Alice makes `n` moves in a row down a binary tree, and `winner` tells who wins at each leaf. A position is the list of her
moves, newest first. -/
noncomputable def tree (n : ℕ) (winner : List Bool → Bool) : Game (List Bool) where
  positions := (List.finite_length_le Bool n).toFinset
  root := []
  node p := if p.length < n then .move true (false :: p) (true :: p) else .terminal (winner p)
  root_mem := by simp
  children_mem p _ q hq := by
    split_ifs at hq with lt
    · simp only [Node.children, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simpa using lt
    · cases hq
  acyclic p _ cycle := by
    suffices ∀ q, Relation.TransGen _ p q → p.length < q.length from (this p cycle).false
    have longer {p q : List Bool} (hq : q ∈ (if p.length < n then Node.move true (false :: p) (true :: p)
        else .terminal (winner p)).children) : p.length < q.length := by
      split_ifs at hq
      · simp only [Node.children, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> simp
      · cases hq
    intro q path
    induction path with
    | single move => exact longer move
    | tail _ move ih => exact ih.trans (longer move)

/-- If a leaf wins for Alice, then the path to it is a winning strategy of size `n + 1`. -/
theorem tree_alice {n : ℕ} {winner : List Bool → Bool} {leaf : List Bool} (length : leaf.length = n) (wins : winner leaf = true) :
    ∃ S, (tree n winner).WinningStrategy true S ∧ #S ≤ n + 1 := by
  refine ⟨leaf.tails.toFinset, ⟨fun p hp => ?_, by simp [tree], fun p hp w eq => ?_, fun p hp l r eq => ?_,
    fun p hp l r eq => ?_⟩, (List.toFinset_card_le _).trans_eq (by simp [length])⟩
  all_goals
    replace hp : p <:+ leaf := by simpa using hp
    have le := hp.length_le
    simp only [tree] at *
  · simpa [length] using le
  · split_ifs at eq with lt
    obtain rfl := hp.eq_of_length (by omega)
    exact (Node.terminal.inj eq).symm.trans wins
  · split_ifs at eq with lt
    obtain ⟨-, rfl, rfl⟩ := Node.move.inj eq
    obtain ⟨before, rfl⟩ := hp
    obtain rfl | ⟨before, b, rfl⟩ := before.eq_nil_or_concat
    · simp at length; omega
    · cases b <;> simp
  · split_ifs at eq
    cases eq

/-- Bob wins if all the leaves win for him, but he has to be ready for all of them. -/
theorem tree_bob {n : ℕ} {winner : List Bool → Bool} :
    ((∀ leaf, winner leaf = false) → ∃ S, (tree n winner).WinningStrategy false S) ∧
      ∀ S, (tree n winner).WinningStrategy false S → 2 ^ n ≤ #S := by
  refine ⟨fun loses => ?_, fun S h => ?_⟩
  · obtain ⟨b, ⟨S, h⟩, -⟩ := (tree n winner).existsUnique_winner
    cases b
    · exact ⟨S, h⟩
    refine absurd h.root ((tree n winner).induction (P := (· ∉ S)) (fun p _ ih hp => ?_) _ (tree n winner).root_mem)
    by_cases lt : p.length < n
    · have eq : (tree n winner).node p = .move true (false :: p) (true :: p) := ite_eq_left lt
      simp only [eq, Node.children, List.forall_mem_cons] at ih
      exact (h.own p hp _ _ eq).elim ih.1 ih.2.1
    · simpa [loses] using h.terminal p hp _ (ite_eq_right lt)
  · have all (p : List Bool) (le : p.length ≤ n) : p ∈ S := by
      induction p with
      | nil => exact h.root
      | cons b p ih =>
        have := h.other p (ih (Nat.le_of_succ_le le)) _ _ (ite_eq_left (Nat.lt_of_succ_le le))
        cases b
        exacts [this.1, this.2]
    simpa using card_le_card_of_injOn (s := univ) (List.ofFn : (Fin n → Bool) → List Bool)
      (fun x _ => all _ List.length_ofFn.le) List.ofFn_injective.injOn

/-! ## A machine learns about its oracle only by asking -/

/-- In `t` steps a machine asks at most `t` questions, and its output depends only on their answers. (The output is unique by
`OutputsWith.unique`, and `ptime_of_outputsWith` compares the model with machines that have no oracle.) -/
theorem OutputsWith.few_questions {X Y Q A : Type} [Coded X] [Coded Y] [Coded Q] [Coded A]
    {M : TuringMachine} {O : Q → Option A} {x : X} {y : Y} {known : List (Q × A)} {t : ℕ} (h : OutputsWith M O x y known t) :
    ∃ asked : List Q, asked.length ≤ t ∧ ∀ O', (∀ q ∈ asked, O' q = O q) → OutputsWith M O' x y known t := by
  induction h with
  | stop out => exact ⟨[], Nat.zero_le _, fun _ _ => .stop out⟩
  | @ask _ q _ t _ out answer _ ih =>
    obtain ⟨asked, few, same⟩ := ih
    have : 0 < t := (codeLength_pos _).trans_le out.length_le
    exact ⟨q :: asked, by rw [List.length_cons]; omega, fun O' agree =>
      .ask out ((agree q (.head _)).trans answer) (same O' fun q hq => agree q (.tail _ hq))⟩

/-- Without a bound on the size of the strategies, naming the loser takes exponential time: all the leaves must be looked at. -/
theorem tree_needs_questions {X : Type} [Coded X] {M : TuringMachine} {x : X} {n t : ℕ}
    (h : ∀ winner, ∃ player : Bool, OutputsWith M (tree n winner).oracle x player [] t ∧
      ¬∃ S, (tree n winner).WinningStrategy player S) : 2 ^ n ≤ t := by
  by_contra fast
  obtain ⟨player, outputs, loses⟩ := h fun _ => false
  obtain ⟨asked, few, same⟩ := outputs.few_questions
  obtain ⟨_, isLeaf, new⟩ := exists_mem_notMem_of_card_lt_card (s := asked.toFinset)
    (t := univ.image (List.ofFn : (Fin n → Bool) → List Bool)) <| by
      rw [card_image_of_injective _ List.ofFn_injective]
      simpa using ((List.toFinset_card_le _).trans few).trans_lt (not_le.1 fast)
  obtain ⟨leaf, -, rfl⟩ := mem_image.1 isLeaf
  -- Let Alice win at a leaf about which the machine does not ask.
  obtain ⟨player', outputs', loses'⟩ := h (· = List.ofFn leaf)
  obtain rfl := outputs'.unique <| same _ fun q hq => by
    have ne : q ≠ List.ofFn leaf := fun eq => new (List.mem_toFinset.2 (eq ▸ hq))
    simp [Game.oracle, tree, ne]
  cases player'
  exacts [loses (tree_bob.1 fun _ => rfl),
    loses' ((tree_alice (leaf := .ofFn leaf) List.length_ofFn (decide_eq_true rfl)).imp fun _ => And.left)]

/-! ## The way in which names are written gives nothing away -/

/-- Theorem 1.2 for names that are strings of at most `ℓ` bits. -/
theorem small_strategies_with_bits : ∃ (M : TuringMachine) (c : ℕ), ∀ (s ℓ : ℕ) (G : Game (List Bool)),
    (∀ p ∈ G.positions, p.length ≤ ℓ) → ∃ player : Bool,
      OutputsWith M G.oracle (Binary.mk s, G.root) player [] (quasipoly c s ℓ) ∧ ¬∃ S, G.WinningStrategy player S ∧ #S ≤ s := by
  obtain ⟨M, c, solves⟩ := small_strategies (List Bool)
  refine ⟨M, 2 * c, fun s ℓ G names => (solves s (ℓ * 4 + 1) G fun p hp => ?_).imp fun _ => And.imp_left (·.mono ?_)⟩
  · grw [codeLength_eq, size_enc_list_le (k := 3) fun b _ => by cases b <;> decide, names p hp]
  · rw [quasipoly, quasipoly, pow_mul (ℓ + 2)]
    gcongr 2 ^ (?_ * _) * ?_ ^ c <;> nlinarith

/-- Theorem 1.1 for variables with any names, such as numbers in binary. Here `x` lists the shared variables with their values. -/
theorem interpolation_with_names (V : Type) [Coded V] [DecidableEq V] : ∃ (M : TuringMachine) (c : ℕ),
    ∀ (A B : CNF V) (lines : List (LinearClause V)) (x : List (V × Bool)), (∀ v ∈ A.vars ∩ B.vars, v ∈ x.map Prod.fst) →
      ParityResolution.Refutation (CNF.toLinear (A ++ B)) lines → ∃ side : Bool,
        let input := encode (A, B, lines, x)
        M.Outputs input (encode side) (quasipoly c lines.length input.length) ∧
          ¬∃ a : V → Bool, (∀ l ∈ x, a l.1 = l.2) ∧ (if side then A else B).Holds a := by
  obtain ⟨M, c, names⟩ := exists_machine_naming_liar (X := CNF V × CNF V × List (LinearClause V) × List (V × Bool))
    (fun (A, B, lines, x) =>
      numbered (x.map Prod.fst ++ (variablesOf A.toLinear ++ variablesOf B.toLinear)) A B lines (x.map Prod.snd)) (by polytime)
  refine ⟨M, c, fun A B lines x shared refutation => ?_⟩
  have listed (v) (hv : v ∈ A.vars ∪ B.vars) : v ∈ x.map Prod.fst ++ (variablesOf A.toLinear ++ variablesOf B.toLinear) :=
    List.mem_append_right _ (by simpa [mem_variablesOf_toLinear] using hv)
  obtain ⟨side, outputs, lies⟩ := names (A, B, lines, x) (numbered_valid listed shared refutation (by simp))
  refine ⟨side, by simpa only [numbered, List.length_map, codeLength] using outputs, fun ⟨a, ha, solution⟩ => lies ?_⟩
  have values : (x.map Prod.fst).map a = x.map Prod.snd := List.map_map.trans (List.map_congr_left ha)
  simpa only [values] using numbered_honest (lines := lines) listed solution

/-! ## Refutations -/

/-- The rule of Definition 5.1 can be checked in polynomial time. -/
theorem polyDecidable_follows : PolyDecidable {t : LinearClause ℕ × LinearClause ℕ × LinearClause ℕ |
    ∀ a, t.1.Holds a → t.2.1.Holds a → t.2.2.Holds a} :=
  PDec.polyDecidable <| .congr (p := fun t : LinearClause ℕ × LinearClause ℕ × LinearClause ℕ =>
      ∃ h ∈ [] :: t.1.map Prod.fst, ∀ b, Leads t.2.2 h b t.1 ∨ Leads t.2.2 h b t.2.1) (by polytime) fun _ =>
    ⟨exists_splitting_form, fun ⟨h, _, splits⟩ a hP hQ => by_contra fun hC =>
      (splits (parity a h)).elim (· a hC rfl hP) (· a hC rfl hQ)⟩

/-- At no value of `x` do both sides have a solution. -/
theorem Refutes.not_both {n : ℕ} {A B : CNF ℕ} {lines : List (LinearClause ℕ)} (h : Refutes n A B lines) (x : Fin n → Bool) :
    ¬(SatisfiableAt A x ∧ SatisfiableAt B x) := fun ⟨hA, hB⟩ =>
  let ⟨_, circuit⟩ := interpolants
  let ⟨_, _, separates⟩ := circuit n A B lines h
  Bool.false_ne_true (((separates x).2 hB).symm.trans ((separates x).1 hA))

/-- The variables 0 and 1 are shared, 2 is Alice's `y` and 3 is Bob's `z`. She claims `x₀ = y = x₁`, and he claims
`x₀ = z ≠ x₁`. The refutation derives `y + z = 0` and `y + z = 1`. -/
theorem refutes_example : ∃ lines, [([2, 3], false)] ∈ lines ∧ [([2, 3], true)] ∈ lines ∧ Refutes 2
    [[(0, true), (2, false)], [(0, false), (2, true)], [(1, true), (2, false)], [(1, false), (2, true)]]
    [[(0, true), (3, false)], [(0, false), (3, true)], [(1, true), (3, true)], [(1, false), (3, false)]] lines := by
  let equation (u v : ℕ) (b : Bool) : LinearClause ℕ := [([u, v], b)]
  let derive (u v : ℕ) (b : Bool) (earlier : List (LinearClause ℕ)) :=
    equation u v b :: Clause.toLinear [(u, true), (v, b)] :: Clause.toLinear [(u, false), (v, !b)] :: earlier
  have derives {Φ earlier} (u v b) (h : Derivation (ParityResolution.Infers Φ) earlier)
      (clauses : Clause.toLinear [(u, true), (v, b)] ∈ Φ ∧ Clause.toLinear [(u, false), (v, !b)] ∈ Φ) :
      Derivation (ParityResolution.Infers Φ) (derive u v b earlier) :=
    ((h.cons (.clause clauses.2) (by simp)).cons (.clause clauses.1) (by simp)).cons
      (.implied (A := Clause.toLinear [(u, true), (v, b)]) (B := Clause.toLinear [(u, false), (v, !b)]) fun a => by
        simp only [equation, Clause.toLinear, List.map, LinearClause.holds_cons, parity]
        cases a u <;> cases a v <;> cases b <;> simp) (by simp)
  have adds {Φ} (u : ℕ) (b : Bool) : ParityResolution.Infers Φ [equation u 2 false, equation u 3 b] (equation 2 3 b) :=
    .implied fun a => by
      simp only [equation, LinearClause.holds_cons, parity]
      cases a u <;> cases a 2 <;> simp
  refine ⟨[] :: equation 2 3 false :: equation 2 3 true ::
    derive 0 2 false (derive 1 2 false (derive 0 3 false (derive 1 3 true []))),
    by decide, by decide, by decide, ?_, .head _⟩
  refine .cons (.cons (.cons ?_ (adds 1 true) (by decide)) (adds 0 false) (by decide))
    (.implied (A := equation 2 3 false) (B := equation 2 3 true) fun a => by simp [equation]) (by decide)
  exact derives _ _ _ (derives _ _ _ (derives _ _ _ (derives _ _ _ .nil (by decide)) (by decide)) (by decide)) (by decide)

/-! ## Proofs of agreement -/

variable {CoinsA CoinsB Message : Type} {P : Protocol CoinsA CoinsB Message Bool} {n : ℕ}

/-- An exchange in which the first party can output 0 while the second outputs 1 has no proof of agreement. -/
theorem ProvesAgreement.not_zero_one {x : List Message → Fin n → Bool} {A B : CNF ℕ}
    {lines : List (LinearClause ℕ)} (h : ProvesAgreement P x A B lines) (a b) :
    ¬(P.keyA a (P.transcript a b) = false ∧ P.keyB b (P.transcript a b) = true) :=
  fun ⟨zero, one⟩ => h.refutes.not_both _ ⟨h.zero a b zero, h.one a b one⟩

/-- With the transcript `t`, the party who speaks at the turns that are `turn` modulo 2 could have been following `say`. -/
def Consistent (turn : ℕ) (say : List Message → Message) (t : Fin n → Message) : Prop :=
  ∀ i : Fin n, i.val % 2 = turn → say ((List.ofFn t).take i) = t i

/-- Running the parties gives the transcript `t` exactly when the coins of each are consistent with it. -/
theorem view_eq_iff {a : CoinsA} {b : CoinsB} {t : Fin P.messages → Message} :
    P.view a b = t ↔ Consistent 0 (P.sayA a) t ∧ Consistent 1 (P.sayB b) t := by
  trans ∀ i : Fin P.messages, P.next a b ((List.ofFn t).take i) = t i
  · refine ⟨by rintro rfl i; rw [← P.history_eq_take_view a b i.2.le]; rfl, fun said => ?_⟩
    have follows (i) (hi : i ≤ P.messages) : P.history a b i = (List.ofFn t).take i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [Protocol.history, ih (by omega), said ⟨i, hi⟩, ← List.take_append_getElem (by simpa using hi), List.getElem_ofFn]
    exact funext fun i => (congrArg (P.next a b) (follows i i.2.le)).trans (said i)
  · simp only [Consistent, ← forall_and, Protocol.next]
    refine forall_congr' fun i => ?_
    obtain turn | turn := Nat.mod_two_eq_zero_or_one i <;> simp [turn]

/-- Let the bits `x` determine the transcript, and let `A` and `B` be as in Section 4: each has a solution exactly when the bits
describe a transcript, and some coins of its party are consistent with it and lead to its output. If the exchange never errs,
then `A ∧ B` is unsatisfiable, and so there is a proof of agreement. -/
theorem exists_proof_of_agreement (agree : NeverErrs P) {x : List Message → Fin n → Bool} {A B : CNF ℕ}
    (determines : Function.Injective fun t : Fin P.messages → Message => x (.ofFn t)) (shared : ∀ v ∈ A.vars ∩ B.vars, v < n)
    (hA : ∀ bits, SatisfiableAt A bits ↔
      ∃ t : Fin P.messages → Message, x (.ofFn t) = bits ∧ ∃ a, Consistent 0 (P.sayA a) t ∧ P.keyA a (.ofFn t) = false)
    (hB : ∀ bits, SatisfiableAt B bits ↔
      ∃ t : Fin P.messages → Message, x (.ofFn t) = bits ∧ ∃ b, Consistent 1 (P.sayB b) t ∧ P.keyB b (.ofFn t) = true) :
    ∃ lines, ProvesAgreement P x A B lines := by
  obtain ⟨lines, refutation⟩ := (ParityResolution.refutable_iff (Φ := A ++ B)).2 fun ⟨y, solution⟩ => by
    obtain ⟨t, bits, a, fitsA, zero⟩ := (hA (y ·)).1 ⟨y, fun _ => rfl, (List.forall_mem_append.1 solution).1⟩
    obtain ⟨t', bits', b, fitsB, one⟩ := (hB (y ·)).1 ⟨y, fun _ => rfl, (List.forall_mem_append.1 solution).2⟩
    obtain rfl := determines (bits.trans bits'.symm)
    -- Run the parties on these coins.
    simpa [P.transcript_eq_ofFn_view, view_eq_iff.2 ⟨fitsA, fitsB⟩, zero, one] using agree a b
  refine ⟨lines, fun a b key => ?_, fun a b key => ?_, shared, refutation⟩ <;> rw [P.transcript_eq_ofFn_view] at key ⊢
  exacts [(hA _).2 ⟨_, rfl, a, (view_eq_iff.1 rfl).1, key⟩, (hB _).2 ⟨_, rfl, b, (view_eq_iff.1 rfl).2, key⟩]

/-- A circuit is written as a CNF with one variable for each input and each gate, and one for the constants. -/
theorem exists_cnf_of_circuit {ι : Type} {f : (ι → Bool) → Bool} {s : ℕ} (h : InSize .binary f s) :
    ∃ Φ : CNF (ι ⊕ Fin (s + 1)), Φ.size ≤ 12 * s + 2 ∧ ∀ x, (∃ w, Φ.Holds (Sum.elim x w)) ↔ f x = true := by
  obtain ⟨C, binary, size, computes⟩ := h
  let place (j : Fin C.size) : Fin (s + 1) := ⟨j.val + 1, by omega⟩
  let literal : Source ι C.size → Bool → Literal (ι ⊕ Fin (s + 1))
    | .input i, v => (.inl i, v)
    | .const b, v => (.inr 0, b == v)
    | .gate j, v => (.inr (place j), v)
  let wire (x : ι → Bool) (w : Fin (s + 1) → Bool) : Source ι C.size → Bool
    | .input i => x i
    | .const b => b
    | .gate j => w (place j)
  have reads {x w} (one : w 0 = true) (u v) : Sum.elim x w (literal u v).1 = (literal u v).2 ↔ wire x w u = v := by
    cases u <;> simp [literal, wire, one]
  let clauses (j : Fin C.size) : CNF (ι ⊕ Fin (s + 1)) := (univ : Finset (Fin (C.gate j).arity → Bool)).toList.map fun β =>
    literal (.gate j) ((C.gate j).fn β) :: List.ofFn fun i => literal (C.arg j i) !β i
  have holds {x w} (one : w 0 = true) (j) :
      (clauses j).Holds (Sum.elim x w) ↔ w (place j) = (C.gate j).fn fun i => wire x w (C.arg j i) := by
    simp only [clauses, CNF.Holds, List.forall_mem_map, mem_toList, mem_univ, true_imp_iff, Clause.Holds, List.mem_cons,
      exists_eq_or_imp, List.mem_ofFn, exists_exists_eq_and, reads one]
    refine ⟨fun h => (h fun i => wire x w (C.arg j i)).resolve_right (by simp), fun h β => or_iff_not_imp_right.2 fun no => ?_⟩
    exact h.trans (congrArg _ (funext fun i => by simpa using not_exists.1 no i))
  have output (x) {w} (right : ∀ j, w (place j) = C.value x j) : wire x w (C.out ()) = f x := by
    rw [← congrFun (congrFun computes x) (), Circuit.eval]
    cases C.out () <;> simp [wire, right]
  refine ⟨[(.inr 0, true)] :: [literal (C.out ()) true] :: (List.finRange C.size).flatMap clauses, ?_, fun x => ?_⟩
  · have each (j) : (clauses j).size ≤ 12 := by
      have arity : (C.gate j).arity ≤ 2 := binary j
      simp only [clauses, CNF.size, List.map_map, Function.comp_def, List.length_cons, List.length_ofFn, List.map_const',
        List.sum_replicate_nat, length_toList, card_univ, Fintype.card_pi, Fintype.card_bool, prod_const, Fintype.card_fin]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos arity) (Nat.succ_le_succ arity)
    have all (l : List (Fin C.size)) : CNF.size (l.flatMap clauses) ≤ 12 * l.length := by
      induction l with
      | nil => rfl
      | cons j l ih =>
        have := each j
        simp only [CNF.size, List.flatMap_cons, List.map_append, List.sum_append, List.length_cons] at *
        omega
    have := all (List.finRange C.size)
    simp only [CNF.size, List.map_cons, List.sum_cons, List.length_cons, List.length_nil, List.length_finRange] at *
    omega
  simp only [CNF.Holds, List.forall_mem_cons, List.forall_mem_flatMap, List.mem_finRange, true_imp_iff]
  constructor
  · rintro ⟨w, one, out, gates⟩
    replace one : w 0 = true := by simpa [Clause.Holds] using one
    rw [← output x (w := w) fun j => ?_, ← reads one]
    · simpa [Clause.Holds] using out
    induction j using (measure Fin.val).wf.induction with | _ j ih
    rw [(holds one j).1 (gates j), Circuit.value]
    refine congrArg _ (funext fun i => ?_)
    split <;> rename_i eq <;> simp only [eq, wire]
    exact ih _ (C.acyclic j i _ eq)
  · intro accepts
    let w : Fin (s + 1) → Bool := Fin.cases true fun j => if h : j.val < C.size then C.value x ⟨j, h⟩ else false
    have right (j) : w (place j) = C.value x j := dite_eq_left j.2
    refine ⟨w, ⟨_, .head _, rfl⟩, ⟨_, .head _, (reads rfl _ _).2 ((output x right).trans accepts)⟩, fun j => (holds rfl j).2 ?_⟩
    rw [right, Circuit.value]
    refine congrArg _ (funext fun i => ?_)
    split <;> rename_i eq <;> simp only [eq, wire, right]

/-- **The construction of Section 4.** Let circuits of size `s` check that `m` coins of a party fit the transcript `x` and
lead to its output. Then `A` and `B` can be written with `O(s)` literals, and share only the variables of `x`. -/
theorem exists_cnfs_of_circuits {m s : ℕ} {fitsA fitsB : (Fin n ⊕ Fin m → Bool) → Bool} (hA : InSize .binary fitsA s)
    (hB : InSize .binary fitsB s) : ∃ A B : CNF ℕ, (A ++ B).size ≤ 24 * s + 4 ∧ A.vars ∪ B.vars ⊆ range (n + 2 * (m + s + 1)) ∧
      (∀ v ∈ A.vars ∩ B.vars, v < n) ∧ ∀ x, (SatisfiableAt A x ↔ ∃ y, fitsA (Sum.elim x y) = true) ∧
        (SatisfiableAt B x ↔ ∃ z, fitsB (Sum.elim x z) = true) := by
  -- The variables of a party are numbered from `start` on.
  have one {f : (Fin n ⊕ Fin m → Bool) → Bool} (h : InSize .binary f s) (start : ℕ) (le : n ≤ start) : ∃ Φ : CNF ℕ,
      Φ.size ≤ 12 * s + 2 ∧ (∀ v ∈ Φ.vars, v < n ∨ start ≤ v ∧ v < start + (m + s + 1)) ∧
        ∀ x, SatisfiableAt Φ x ↔ ∃ y, f (Sum.elim x y) = true := by
    obtain ⟨Φ, size, spec⟩ := exists_cnf_of_circuit h
    let number : (Fin n ⊕ Fin m) ⊕ Fin (s + 1) → ℕ := Sum.elim (Sum.elim Fin.val (start + ·)) (start + m + ·)
    have injective : Function.Injective number := by
      rintro ((i | i) | i) ((j | j) | j) <;> simp only [number, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, Fin.ext_iff] <;> omega
    have holds (a : ℕ → Bool) : CNF.Holds (Φ.map (·.map (Prod.map number id))) a ↔ Φ.Holds (a ∘ number) := by
      simp only [CNF.Holds, Clause.Holds, List.forall_mem_map]
      simp only [List.mem_map, exists_exists_and_eq_and, Prod.map, Function.comp, id]
    refine ⟨Φ.map (·.map (Prod.map number id)), by simpa [CNF.size, Function.comp_def] using size, fun v hv => ?_, fun x => ?_⟩
    · obtain ⟨u, rfl⟩ : ∃ u, number u = v := by
        simp only [CNF.mem_vars, Clause.mem_vars, List.mem_map] at hv
        obtain ⟨_, ⟨_, -, rfl⟩, _, hl⟩ := hv
        obtain ⟨l, -, eq⟩ := List.mem_map.1 hl
        exact ⟨l.1, congrArg Prod.fst eq⟩
      rcases u with (i | i) | i <;> simp only [number, Sum.elim_inl, Sum.elim_inr] <;> omega
    simp only [SatisfiableAt, holds, ← spec]
    constructor
    · rintro ⟨a, ha, solution⟩
      refine ⟨fun i => a (start + i), fun i => a (start + m + i), ?_⟩
      rwa [show Sum.elim (Sum.elim x _) _ = a ∘ number by ext ((i | i) | i) <;> simp [number, ha]]
    · rintro ⟨y, w, solution⟩
      exact ⟨Function.extend number (Sum.elim (Sum.elim x y) w) default, fun i => injective.extend_apply _ _ (.inl (.inl i)),
        by rwa [Function.extend_comp injective]⟩
  obtain ⟨A, sizeA, varsA, specA⟩ := one hA n le_rfl
  obtain ⟨B, sizeB, varsB, specB⟩ := one hB (n + (m + s + 1)) (Nat.le_add_right ..)
  refine ⟨A, B, ?_, fun v hv => mem_range.2 ?_, fun v hv => ?_, fun x => ⟨specA x, specB x⟩⟩
  · simp only [CNF.size, List.map_append, List.sum_append] at *
    omega
  · obtain hv | hv := mem_union.1 hv
    exacts [by have := varsA v hv; omega, by have := varsB v hv; omega]
  · have := varsA v (mem_inter.1 hv).1
    have := varsB v (mem_inter.1 hv).2
    omega

/-- Circuits of size `s` compute, from the `m` coins of a party and the `n` bits of the transcript, each bit that the party sends
and its key. -/
def ComputedBy (n m s turn : ℕ) (say key : (Fin m → Bool) → List Bool → Bool) : Prop :=
  (∀ i : Fin n, i.val % 2 = turn →
    InSize .binary (fun u : Fin n ⊕ Fin m → Bool => say (u ∘ .inr) ((List.ofFn (u ∘ .inl)).take i)) s) ∧
  InSize .binary (fun u : Fin n ⊕ Fin m → Bool => key (u ∘ .inr) (.ofFn (u ∘ .inl))) s

/-- To check the coins of such a party, recompute its messages and its key. -/
theorem ComputedBy.exists_check {m s turn : ℕ} {say key : (Fin m → Bool) → List Bool → Bool} (h : ComputedBy n m s turn say key)
    (b : Bool) : ∃ fits : (Fin n ⊕ Fin m → Bool) → Bool, InSize .binary fits ((n + 1) * (s + 2)) ∧
      ∀ t a, fits (Sum.elim t a) = true ↔ Consistent turn (say a) t ∧ key a (.ofFn t) = b := by
  have upTo (l : List (Fin n)) : ∃ fits : (Fin n ⊕ Fin m → Bool) → Bool, InSize .binary fits ((l.length + 1) * (s + 2)) ∧
      ∀ t a, fits (Sum.elim t a) = true ↔
        (∀ i ∈ l, i.val % 2 = turn → say a ((List.ofFn t).take i) = t i) ∧ key a (.ofFn t) = b := by
    induction l with
    | nil => exact ⟨_, (InSize.op (· == ·) h.2 (.const (s := 0) b)).mono (by simp), by simp⟩
    | cons i l ih =>
      obtain ⟨fits, size, spec⟩ := ih
      by_cases own : i.val % 2 = turn
      · refine ⟨_, (InSize.op (· && ·) (InSize.op (· == ·) (h.1 i own) (.input (s := 0) (.inl i))) size).mono ?_, fun t a => ?_⟩
        · rw [List.length_cons, Nat.succ_mul (l.length + 1)]
          omega
        · simp [spec, own, and_assoc]
      · exact ⟨fits, size.mono (by rw [List.length_cons]; gcongr; omega), fun t a => by simp [spec, own]⟩
  simpa [Consistent] using upTo (List.finRange n)

/-- **Section 4 from end to end.** Let the parties send `n` bits in all, have `m` coins each, and be computed by circuits of size
`s`. Then the `A` and `B` of the paper have `O(n s)` literals and can be refuted, and every refutation gives a circuit that computes
the key from the transcript itself. -/
theorem circuit_from_transcript : ∃ c : ℕ, ∀ (m s : ℕ) (P : Protocol (Fin m → Bool) (Fin m → Bool) Bool Bool), NeverErrs P →
    ComputedBy P.messages m s 0 P.sayA P.keyA → ComputedBy P.messages m s 1 P.sayB P.keyB →
    ∃ A B : CNF ℕ, (A ++ B).size ≤ 24 * ((P.messages + 1) * (s + 2)) + 4 ∧
      (∀ t, SatisfiableAt A t ↔ ∃ a, Consistent (n := P.messages) 0 (P.sayA a) t ∧ P.keyA a (.ofFn t) = false) ∧
      (∀ t, SatisfiableAt B t ↔ ∃ b, Consistent (n := P.messages) 1 (P.sayB b) t ∧ P.keyB b (.ofFn t) = true) ∧
      (∃ lines, Refutes P.messages A B lines) ∧ ∀ lines, Refutes P.messages A B lines →
        ∃ f, InSize .binary f (quasipoly c lines.length (24 * ((P.messages + 1) * (s + 2)) + 4)) ∧
          ∀ a b, f (P.view a b) = P.keyA a (P.transcript a b) := by
  obtain ⟨c, circuit⟩ := eavesdropper_circuit
  refine ⟨c, fun m s P agree hA hB => ?_⟩
  obtain ⟨fitsA, sizeA, specA⟩ := hA.exists_check false
  obtain ⟨fitsB, sizeB, specB⟩ := hB.exists_check true
  obtain ⟨A, B, size, -, shared, spec⟩ := exists_cnfs_of_circuits sizeA sizeB
  let x (t : List Bool) (i : Fin P.messages) := t.getD i false
  have read (t : Fin P.messages → Bool) : x (.ofFn t) = t := funext fun i => by simp [x]
  obtain ⟨lines, proof⟩ := exists_proof_of_agreement agree (x := x) (A := A) (B := B) (fun t t' eq => by simpa only [read] using eq)
    shared (fun t => by simp [(spec t).1, specA, read]) fun t => by simp [(spec t).2, specB, read]
  refine ⟨A, B, size, fun t => by simp only [(spec t).1, specA], fun t => by simp only [(spec t).2, specB],
    ⟨lines, proof.refutes⟩, fun lines refutes => ?_⟩
  obtain ⟨f, small, computes⟩ := circuit _ _ _ P _ x A B lines agree ⟨proof.zero, proof.one, refutes⟩
  have vars (Φ : CNF ℕ) : #Φ.vars ≤ Φ.size := by
    induction Φ with
    | nil => rfl
    | cons C Φ ih =>
      rw [CNF.vars, List.toFinset_cons, biUnion_insert]
      exact (card_union_le ..).trans (Nat.add_le_add ((List.toFinset_card_le _).trans_eq (List.length_map _)) ih)
  have few : #(A.vars ∪ B.vars) ≤ (A ++ B).size := (card_union_le ..).trans <| by
    simpa only [CNF.size, List.map_append, List.sum_append] using Nat.add_le_add (vars A) (vars B)
  refine ⟨f, small.mono (by unfold quasipoly; gcongr; exact few.trans size), fun a b => ?_⟩
  rw [← computes a b, P.transcript_eq_ofFn_view, read]

/-- The hypotheses can be met: each party sends a random bit, and the key is their sum. -/
theorem exists_exchange_of_circuits : ∃ P : Protocol (Fin 1 → Bool) (Fin 1 → Bool) Bool Bool, P.messages = 2 ∧ NeverErrs P ∧
    ComputedBy P.messages 1 1 0 P.sayA P.keyA ∧ ComputedBy P.messages 1 1 1 P.sayB P.keyB ∧
    ∀ a b, P.keyA a (P.transcript a b) = (a 0 ^^ b 0) :=
  have coin : InSize .binary (fun u : Fin 2 ⊕ Fin 1 → Bool => u (.inr 0)) 1 := .input _
  have sum (i j) : InSize .binary (fun u : Fin 2 ⊕ Fin 1 → Bool => u i ^^ u j) 1 :=
    InSize.op (· ^^ ·) (.input (s := 0) i) (.input (s := 0) j)
  ⟨⟨unif _, unif _, 2, fun a _ => a 0, fun b _ => b 0, fun a t => a 0 ^^ t.getD 1 false, fun b t => t.getD 0 false ^^ b 0⟩,
    rfl, fun _ _ => rfl, ⟨fun _ _ => coin, sum (.inr 0) (.inl 1)⟩, ⟨fun _ _ => coin, sum (.inl 0) (.inr 0)⟩, fun _ _ => rfl⟩

/-! ## An exchange with a short proof, and one that no small circuit breaks -/

/-- Any condition on the first `n` variables is a CNF, with one clause for each assignment that it excludes. -/
theorem exists_cnf (p : (Fin n → Bool) → Prop) : ∃ Φ : CNF ℕ, Φ.vars ⊆ range n ∧ ∀ a, Φ.Holds a ↔ p (a ·) := by
  classical
  refine ⟨(univ.filter (¬p ·)).toList.map fun y => List.ofFn fun i => (i.val, !y i), fun v hv => ?_, fun a => ?_⟩
  · obtain ⟨_, hC, hv⟩ := CNF.mem_vars.1 hv
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hC
    obtain ⟨i, rfl⟩ : ∃ i : Fin n, i.val = v := by simpa [Clause.vars] using hv
    exact mem_range.2 i.2
  · have excludes (y : Fin n → Bool) : Clause.Holds (List.ofFn fun i => (i.val, !y i)) a ↔ ¬(fun i : Fin n => a i) = y := by
      simp only [Clause.Holds, List.mem_ofFn, exists_exists_eq_and, funext_iff, not_forall, Bool.eq_not]
    simp only [CNF.Holds, List.forall_mem_map, excludes, mem_toList, mem_filter_univ, not_imp_not, forall_eq']

/-- The first party sends `n` random bits, and the key is the function `f` of them. -/
noncomputable def announce (f : (Fin n → Bool) → Bool) : Protocol (Fin n → Bool) Unit (Fin n → Bool) Bool where
  secretA := unif _
  secretB := .pure ()
  messages := 1
  sayA bits _ := bits
  sayB _ _ := default
  keyA bits _ := f bits
  keyB _ t := f t.headI

/-- If the key itself is announced, then three lines prove agreement. -/
theorem short_proof_of_agreement : ProvesAgreement (announce fun bits : Fin 1 → Bool => bits 0) List.headI
    [[(0, false)]] [[(0, true)]] [[], [([0], false)], [([0], true)]] := by
  have satisfiable {b} (bits : Fin 1 → Bool) (key : bits 0 = b) : SatisfiableAt [[(0, b)]] bits :=
    ⟨fun _ => b, Fin.forall_fin_one.2 key.symm, by simp [CNF.Holds]⟩
  refine ⟨fun bits _ => satisfiable bits, fun bits _ => satisfiable bits, by decide, ?_, .head _⟩
  exact .cons (.cons (.cons .nil (.clause (by decide)) (by decide)) (.clause (by decide)) (by decide))
    (.implied (A := [([0], false)]) (B := [([0], true)]) fun a => by simp) (by decide)

/-- Sharing a variable outside `x` must be excluded: `y` and `¬y` have a refutation, and each has a solution. -/
theorem shared_is_needed : ParityResolution.Refutation (CNF.toLinear ([[(0, false)]] ++ [[(0, true)]]))
      [[], [([0], false)], [([0], true)]] ∧
    SatisfiableAt [[(0, false)]] (Fin.elim0 : Fin 0 → Bool) ∧ SatisfiableAt [[(0, true)]] (Fin.elim0 : Fin 0 → Bool) :=
  ⟨short_proof_of_agreement.refutes.refutation, ⟨fun _ => false, nofun, by simp [CNF.Holds]⟩,
    fun _ => true, nofun, by simp [CNF.Holds]⟩

/-- The hypotheses of `LongProofsOfAgreement` can be met, for `k = 2`. Nothing there asks the parties to be efficient, so the
key may be a function of `2 κ` public bits that has no small circuit. -/
theorem exists_secure_exchange {κ : ℕ} (large : 4 ≤ κ) :
    ∃ (CoinsA CoinsB Message : Type) (P : Protocol CoinsA CoinsB Message Bool) (n : ℕ) (x : List Message → Fin n → Bool)
      (A B : CNF ℕ) (lines : List (LinearClause ℕ)), NeverErrs P ∧ ProvesAgreement P x A B lines ∧ #(A.vars ∪ B.vars) ≤ κ ^ 2 ∧
        ¬∃ f, InSize .binary f (2 ^ κ) ∧ ∀ a b, f (x (P.transcript a b)) = P.keyA a (P.transcript a b) := by
  obtain ⟨f, hard⟩ := exists_hard_function (ι := Fin (2 * κ)) (by rw [Fintype.card_fin]; omega)
  obtain ⟨A, varsA, zero⟩ := exists_cnf (f · = false)
  obtain ⟨B, varsB, one⟩ := exists_cnf (f · = true)
  obtain ⟨lines, refutation⟩ := (ParityResolution.refutable_iff (Φ := A ++ B)).2 fun ⟨a, solution⟩ =>
    Bool.false_ne_true (((zero a).1 (List.forall_mem_append.1 solution).1).symm.trans
      ((one a).1 (List.forall_mem_append.1 solution).2))
  have satisfiable {Φ : CNF ℕ} {b} (spec : ∀ a, Φ.Holds a ↔ f (a ·) = b) (bits) (key : f bits = b) : SatisfiableAt Φ bits := by
    obtain ⟨a, rfl⟩ := Fin.val_injective.surjective_comp_right bits
    exact ⟨a, fun _ => rfl, (spec a).2 key⟩
  refine ⟨_, _, _, announce f, _, List.headI, A, B, lines, fun _ _ => rfl,
    ⟨fun bits _ => satisfiable zero bits, fun bits _ => satisfiable one bits,
      fun v hv => mem_range.1 (varsA (mem_inter.1 hv).1), refutation⟩,
    (card_le_card (union_subset varsA varsB)).trans (by rw [card_range]; nlinarith), fun ⟨g, size, computes⟩ => hard ?_⟩
  obtain rfl : g = f := funext fun bits => computes bits ()
  have : ∀ κ ≥ 4, 2 * (2 * κ) ≤ 2 ^ κ := fun κ large => by induction κ, large using Nat.le_induction <;> omega
  refine size.mono ?_
  rw [Fintype.card_fin, Nat.le_div_iff_mul_le (by omega), pow_mul', sq]
  exact Nat.mul_le_mul_left _ (this κ large)

end ParityInterpolation
