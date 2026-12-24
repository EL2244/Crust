import QuantumIdealCipher.Worlds.Servers
import QuantumIdealCipher.Chains.Cycles

/-! # Evaluating the network reversibly

This is Procedure 12.3 for a cipher point, with the answers in the work words where the paper has the coordinates. A
query to the network asks for the rounds one after another, keeps their answers in work words, adds the result to the
response, and erases the answers by asking again. Every value that it needs is a fixed sum of the words of the query and
of these answers. -/

noncomputable section
namespace QuantumIdealCipher.Evaluation
variable {net : Network} {V : Type} [AddCommGroup V] [Module F2 V]

/-! ## The circuit -/

/-- The port of the round functions, the distinguisher's query, and the answers of the rounds. -/
abbrev Words (net : Network) : Type := net.roundShape.Port ⊕ net.cipherShape.Port ⊕ Fin net.r

/-- A sum of words of the distinguisher's query point and of answers. -/
abbrev Value (net : Network) : Type := Form (net.cipherShape.Arg ⊕ Fin net.r)

/-- A circuit on these words, with queries to the round functions. -/
abbrev Circuit (net : Network) : Type :=
  OracleCircuit net.roundShape (Unit × net.roundShape.Request) (net.cipherShape.Port ⊕ Fin net.r)

/-- The port holds `request`, `point` and `answer`. The distinguisher's point is `z` and her response is `y`. The work
words hold `ξ`. -/
def state (request : net.roundShape.Request) (point : net.roundShape.Arg → V) (answer : Fin 1 → V)
    (z : net.cipherShape.Arg → V) (y : Fin net.d → V) (ξ : Fin net.r → V) :
    (net.roundShape.Request × Unit × net.roundShape.Request) × (Words net → V) :=
  ((request, (), default), Sum.elim (Sum.elim point answer) (Sum.elim (Sum.elim z y) ξ))

/-- Adds values to the point in the port and to the distinguisher's response. -/
def addWords (toPoint : net.roundShape.Arg → Value net) (toResponse : Fin net.d → Value net) (x : Words net → V) :
    Words net → V :=
  let value := combine fun i => x (.inr (Sum.map .inl id i))
  x + (Sum.elim (Sum.elim (fun a => value (toPoint a)) fun _ => 0)
    (Sum.elim (Sum.elim (fun _ => 0) fun l => value (toResponse l)) fun _ => 0) : Words net → V)

theorem combine_addWords (toPoint toResponse) (x : Words net → V) (i) :
    combine x (addWords toPoint toResponse Form.reg i) = addWords toPoint toResponse x i := by
  have linear (y : net.cipherShape.Arg ⊕ Fin net.r → Form (Words net)) := map_combine y (combine x)
  rcases i with (_ | _) | (_ | _) | _ <;> simp [addWords, linear]

theorem addWords_injective (toPoint toResponse) : (addWords (net := net) (V := V) toPoint toResponse).Injective := by
  intro x y same
  have read : (fun i => x (.inr (Sum.map .inl id i))) = fun i => y (.inr (Sum.map .inl id i)) := by
    funext i
    have here := congrFun same (.inr (Sum.map .inl id i))
    cases i <;> simpa [addWords] using here
  simp only [addWords, read] at same
  exact add_right_cancel same

/-- The same as a step, which also sets or clears the request. -/
def add (request : net.roundShape.Request) (toPoint : net.roundShape.Arg → Value net)
    (toResponse : Fin net.d → Value net) : Circuit net :=
  [some (.ofForms (.prodCongr (.swap default request) (.refl _)) (fun _ => addWords toPoint toResponse Form.reg)
    fun _ => by simpa only [combine_addWords] using addWords_injective (V := F2) toPoint toResponse)]

/-- Exchanges the response register of the port with a work word. -/
def exchange (j : Fin net.r) : Circuit net := [some (.ofPerms 1 fun _ => .swap (.inl (.inr 0)) (.inr (.inr j)))]

/-- Adds the answer at a round point to the work word `j`. -/
def fetch (p : Point net.roundShape (Value net)) (j : Fin net.r) : Circuit net :=
  add (p.back, p.tag) p.word 0 ++ exchange j ++ [none] ++ exchange j ++ add (p.back, p.tag) p.word 0

/-- The round that is next when `j + 1` rounds remain. -/
def nextRound (back : Bool) (j : Fin net.r) : Fin net.r := if back then j else j.rev

/-- The coordinates that are known after that round, whose answer is in the work word `j`. -/
def advance (back : Bool) (j : Fin net.r) (t : Trace net (Value net)) : Trace net (Value net) :=
  let i := nextRound back j
  { t with x := Function.update t.x (net.far back i) (.reg (.inr j) + t.offset i back) }

/-- Goes through the `j` remaining rounds from the vertex that `t` describes. -/
def rounds (back : Bool) : (j : ℕ) → j ≤ net.r → Trace net (Value net) → Circuit net
  | 0, _, t => add default 0 (t.cipher.answer back)
  | j + 1, h, t =>
    let ask := fetch ((t.round (nextRound back ⟨j, h⟩)).point back) ⟨j, h⟩
    ask ++ rounds back j (Nat.le_of_succ_le h) (advance back ⟨j, h⟩ t) ++ ask

/-- A query to the network. -/
def circuit (request : net.cipherShape.Request) : Circuit net :=
  rounds request.1 net.r le_rfl (.ofCipher (Point.entry ⟨request.1, request.2, fun a => .reg (.inl a)⟩ 0))

theorem queries_rounds (back : Bool) : ∀ j h t, (rounds (net := net) back j h t).queries = 2 * j
  | 0, _, _ => rfl
  | j + 1, h, t => by
    have inner := queries_rounds back j (Nat.le_of_succ_le h) (advance back ⟨j, h⟩ t)
    simp only [rounds, OracleCircuit.queries, List.countP_append] at inner ⊢
    rw [inner]
    show 1 + 2 * j + 1 = _
    omega

theorem queries_circuit (request : net.cipherShape.Request) : (circuit request).queries = 2 * net.r := queries_rounds ..

/-! ## What it computes -/

variable (F : Oracle net.roundShape V)

theorem add_computes (request r : net.roundShape.Request) (toPoint toResponse point answer z y ξ) :
    (add request toPoint toResponse).Computes F (state r point answer z y ξ)
      (state (Equiv.swap default request r) (fun a => point a + combine (Sum.elim z ξ) (toPoint a)) answer z
        (fun l => y l + combine (Sum.elim z ξ) (toResponse l)) ξ) := by
  refine .congr (.linear ..) (Prod.ext rfl ?_)
  have read : (fun i => Sum.elim (Sum.elim z y) ξ (Sum.map .inl id i)) = Sum.elim z ξ := by ext (_ | _) <;> rfl
  refine (funext (combine_addWords toPoint toResponse (state r point answer z y ξ).2)).trans ?_
  ext ((_ | _) | (_ | _) | _) <;> simp [addWords, state, read]

theorem exchange_computes (j : Fin net.r) (r point answer z y ξ) : (exchange j).Computes F (state r point answer z y ξ)
    (state r point (fun _ => ξ j) z y (Function.update ξ j (answer 0))) := by
  refine .congr (.linear ..) (Prod.ext rfl ?_)
  simp only [act_matrixOfPerm]
  ext ((_ | l) | (_ | _) | i) <;> dsimp only [state, Sum.elim_inl, Sum.elim_inr]
  case inl.inr => simp [Subsingleton.elim l 0]
  case inr.inr => by_cases same : i = j <;> simp [Equiv.swap_apply_def, same]
  all_goals simp [Equiv.swap_apply_def]

/-- The point `p` must have the same value before and after, so that it can be erased. -/
theorem fetch_computes {p : Point net.roundShape (Value net)} {j : Fin net.r} {z y} {ξ ξ' : Fin net.r → V}
    {w : Point net.roundShape V} (before : p.map (combine (Sum.elim z ξ)) = w)
    (after : p.map (combine (Sum.elim z ξ')) = w) (h : Function.update ξ j (ξ j + F.answer w 0) = ξ') :
    (fetch p j).Computes F (state default 0 0 z y ξ) (state default 0 0 z y ξ') := by
  have load := add_computes F (p.back, p.tag) default p.word 0 0 0 z y ξ
  simp only [Equiv.swap_apply_left, Pi.zero_apply, zero_add, map_zero, add_zero] at load
  have back := exchange_computes F j (p.back, p.tag) w.word (fun l => ξ j + F.answer w l) z y (Function.update ξ j 0)
  rw [Function.update_self, Function.update_idem, h] at back
  have unload := add_computes F (p.back, p.tag) (p.back, p.tag) p.word 0 (p.map (combine (Sum.elim z ξ'))).word 0 z y ξ'
  conv at unload =>
    arg 4
    simp only [Equiv.swap_apply_right, Point.map, ZModModule.add_self, Pi.zero_apply, map_zero, add_zero]
  rw [after] at unload
  subst before
  exact (((load.append (exchange_computes ..)).append (.query _)).append back).append unload

variable {F}

/-- With `j` rounds to go, the circuit has reached a vertex of the cycle `Z`. -/
structure Reached (back : Bool) (Z : Cycle F) (z : net.cipherShape.Arg → V) (j : ℕ) (t : Trace net (Value net))
    (ξ : Fin net.r → V) : Prop where
  /-- The first `j` work words are still blank. -/
  blank : ∀ i : Fin net.r, i < j → ξ i = 0
  /-- `t` describes the vertex, whatever is later put in those words. -/
  agrees : ∀ ξ' : Fin net.r → V, (∀ i : Fin net.r, j ≤ i → ξ' i = ξ i) →
    (t.map (combine (Sum.elim z ξ'))).AgreeAt Z.toTrace (if back then j else net.r - j)

namespace Reached
variable {back : Bool} {Z : Cycle F} {z : net.cipherShape.Arg → V} {j : Fin net.r} {t : Trace net (Value net)}
  {ξ ξ' : Fin net.r → V}

theorem agrees_near (h : Reached back Z z (j + 1) t ξ) (same : ∀ i : Fin net.r, j.val + 1 ≤ i → ξ' i = ξ i) :
    (t.map (combine (Sum.elim z ξ'))).AgreeAt Z.toTrace (Network.near back (nextRound back j)) := by
  cases back <;> exact h.agrees ξ' same

theorem point (h : Reached back Z z (j + 1) t ξ) (same : ∀ i : Fin net.r, j.val + 1 ≤ i → ξ' i = ξ i) :
    ((t.round (nextRound back j)).point back).map (combine (Sum.elim z ξ')) =
      (Z.round (nextRound back j)).point back := by
  rw [← Trace.round_point_congr (h.agrees_near same), ← Trace.map_round]
  rfl

/-- Fetching the answer of the next round leads to the next vertex. -/
theorem advance (h : Reached back Z z (j + 1) t ξ) :
    Reached back Z z j (advance back j t) (Function.update ξ j ((Z.round (nextRound back j)).answer back 0)) where
  blank i lt := by rw [Function.update_of_ne (Fin.ne_of_val_ne lt.ne), h.blank i (by omega)]
  agrees ξ' same := by
    have old := h.agrees_near fun i lt =>
      (same i (by omega)).trans (Function.update_of_ne (Fin.ne_of_val_ne (by omega)) _ _)
    refine ⟨old.key, old.mask, fun c lo hi => ?_⟩
    show combine _ (Function.update t.x (net.far back (nextRound back j)) _ c) = _
    by_cases far : c = net.far back (nextRound back j)
    · rw [far, Function.update_self, map_add, combine_reg, Sum.elim_inr, same _ le_rfl, Function.update_self,
        Trace.map_offset, Trace.offset_congr old]
      simp only [Trace.round_answer, add_add_cancel_right]
    · have round : (nextRound back j).val = if back then j.val else net.r - (j + 1) := by cases back <;> rfl
      have := j.2
      rw [Function.update_of_ne far]
      refine old.x c ?_ ?_ <;> cases back <;> simp [Network.near, Network.far] at far lo hi round ⊢ <;> omega

/-- After the last round, `t` describes the answer of the cipher. -/
theorem answer (h : Reached back Z z 0 t ξ) (l) :
    combine (Sum.elim z ξ) (t.cipher.answer back l) = Z.cipher.answer back l := by
  rw [Trace.cipher_answer, Trace.cipher_answer]
  refine (h.agrees ξ fun _ _ => rfl).x _ ?_ ?_ <;> cases back <;> simp [Network.outer]

end Reached

theorem rounds_computes {back : Bool} {Z : Cycle F} {z : net.cipherShape.Arg → V} (y : Fin net.d → V) {j : ℕ}
    (le : j ≤ net.r) {t : Trace net (Value net)} {ξ : Fin net.r → V} (h : Reached back Z z j t ξ) :
    (rounds back j le t).Computes F (state default 0 0 z y ξ) (state default 0 0 z (y + Z.cipher.answer back) ξ) := by
  induction j generalizing t ξ with
  | zero =>
    have run := add_computes F default default 0 (t.cipher.answer back) 0 0 z y ξ
    simp only [Equiv.swap_apply_left, Pi.zero_apply, map_zero, add_zero, h.answer] at run
    exact run
  | succ j ih =>
    have answer := Oracle.answer_point (Z.round_mem (nextRound back ⟨j, le⟩)) back
    have before := h.point (j := ⟨j, le⟩) fun _ _ => rfl
    have after := h.point (j := ⟨j, le⟩) fun i (lt : j < i) =>
      Function.update_of_ne (a' := ⟨j, le⟩) (Fin.ne_of_val_ne lt.ne')
        ((Z.round (nextRound back ⟨j, le⟩)).answer back 0) ξ
    refine ((fetch_computes F before after ?_).append (ih _ (h.advance (j := ⟨j, le⟩)))).append
      (fetch_computes F after before ?_)
    · rw [h.blank _ j.lt_succ_self, zero_add, answer]
    · rw [Function.update_self, answer, ZModModule.add_self, Function.update_idem, Function.update_eq_self_iff,
        h.blank _ j.lt_succ_self]

variable (F) in
/-- The circuit answers a query to the network, and leaves its work words clean. -/
theorem circuit_computes (request : net.cipherShape.Request) (x : net.cipherShape.Port → V) :
    (circuit request).Computes F (withCaller x (default, 0)) (withCaller (F.cipher.reply request x) (default, 0)) := by
  obtain ⟨Z, through⟩ := Cycle.exists_cipher_point F ⟨request.1, request.2, x ∘ .inl⟩
  have start : Reached request.1 Z (x ∘ .inl) net.r
      (.ofCipher (Point.entry ⟨request.1, request.2, fun a => .reg (.inl a)⟩ 0)) 0 := by
    refine ⟨fun _ _ => rfl, fun ξ' _ => ?_⟩
    rw [Nat.sub_self]
    refine Trace.cipher_point_eq_iff.1 (Eq.trans ?_ through.symm)
    rw [Trace.map_ofCipher, Trace.cipher_ofCipher, Point.map_entry]
    exact (Point.entry_point ..).trans (Point.ext rfl rfl (funext fun a => combine_reg (Sum.elim _ ξ') (.inl a)))
  have run := rounds_computes (x ∘ .inr) le_rfl start
  rw [← Oracle.answer_point Z.cipher_mem, through, state, Sum.elim_comp_inl_inr] at run
  rw [circuit]
  convert run using 1 <;> refine Prod.ext rfl ?_ <;> ext ((_ | _) | _) <;> rfl

end QuantumIdealCipher.Evaluation
