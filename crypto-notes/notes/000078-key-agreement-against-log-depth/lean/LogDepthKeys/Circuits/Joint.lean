import LogDepthKeys.Circuits.Conversation

/-!
# The joint circuit of a conversation

We take a gate for everything that a party could compute in a given turn and depth. Then we keep only the gates on which
the messages and the outputs depend. In logarithmic depth these are few.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Finset

section Graph
variable {Coin Bit V : Type} {arity : V → ℕ}

/-- Fewer than `2 ^ d` gates lie beneath a wire of depth `d`. -/
theorem exists_gates_beneath (arg : ∀ v, Fin (arity v) → Coin ⊕ V) (level : V → ℕ) (binary : ∀ v, arity v ≤ 2)
    (below : ∀ v a u, arg v a = .inr u → level u < level v) (d : ℕ) (w : Coin ⊕ V)
    (hw : ∀ v, w = .inr v → level v < d) : ∃ S : Finset V, #S ≤ 2 ^ d - 1 ∧ (∀ v, w = .inr v → v ∈ S) ∧
      ∀ v ∈ S, level v < d ∧ ∀ a u, arg v a = .inr u → u ∈ S := by
  classical
  induction d generalizing w with
  | zero => exact ⟨∅, by simp, fun v h => absurd (hw v h) (by omega), by simp⟩
  | succ d ih =>
    obtain c | v := w
    · exact ⟨∅, by simp, by simp, by simp⟩
    have top := hw v rfl
    choose S size mem closed using fun a => ih (arg v a) fun u h => by have := below v a u h; omega
    have sub (a) {u} (h : u ∈ S a) : u ∈ insert v (univ.biUnion S) :=
      mem_insert_of_mem (mem_biUnion.2 ⟨a, mem_univ a, h⟩)
    refine ⟨insert v (univ.biUnion S), (card_insert_le _ _).trans ?_, by simp, fun u hu => ?_⟩
    · have : #(univ.biUnion S) ≤ 2 * (2 ^ d - 1) :=
        (card_biUnion_le_card_mul _ _ _ fun a _ => size a).trans (Nat.mul_le_mul_right _ (by simpa using binary v))
      have := Nat.two_pow_pos d
      omega
    · obtain rfl | hu := mem_insert.1 hu
      · exact ⟨top, fun a u h => sub a (mem a u h)⟩
      · obtain ⟨a, -, hu⟩ := mem_biUnion.1 hu
        exact ⟨Nat.lt_succ_of_lt (closed a u hu).1, fun a' u' h => sub a ((closed a u hu).2 a' u' h)⟩

/-- The gates beneath several outputs. -/
theorem exists_gates_beneath_outputs {ι : Type} [Fintype ι] (arg : ∀ v, Fin (arity v) → Coin ⊕ V) (level : V → ℕ)
    (binary : ∀ v, arity v ≤ 2) (below : ∀ v a u, arg v a = .inr u → level u < level v) {d : ℕ} (out : ι → V)
    (depth : ∀ k, level (out k) < d) : ∃ S : Finset V, #S ≤ Fintype.card ι * 2 ^ d ∧ (∀ k, out k ∈ S) ∧
      ∀ v ∈ S, level v < d ∧ ∀ a u, arg v a = .inr u → u ∈ S := by
  classical
  choose S size mem closed using fun k =>
    exists_gates_beneath arg level binary below d (.inr (out k)) (by simpa using depth k)
  have sub (k) {u} (h : u ∈ S k) : u ∈ univ.biUnion S := mem_biUnion.2 ⟨k, mem_univ k, h⟩
  refine ⟨univ.biUnion S, card_biUnion_le_card_mul _ _ _ fun k _ => (size k).trans (Nat.sub_le _ _),
    fun k => sub k (mem k _ rfl), fun v hv => ?_⟩
  obtain ⟨k, -, hv⟩ := mem_biUnion.1 hv
  exact ⟨(closed k v hv).1, fun a u h => sub k ((closed k v hv).2 a u h)⟩

/-- A graph of gates that obeys the rules of a protocol gives a protocol, even if the graph is infinite. -/
theorem exists_protocol_of_graph [Fintype Coin] [Fintype Bit] (value : V → (Coin → F2) → F2) (level : V → ℕ)
    (turn : Coin ⊕ V → ℕ) (party : ℕ → Party) (out : Bit ⊕ Party → V) {M d : ℕ}
    (gates : ∀ v, ∃ n ≤ 2, ∃ (arg : Fin n → Coin ⊕ V) (op : Str n → F2),
      (∀ r, value v r = op fun a => (arg a).elim r (value · r)) ∧
      ∀ a, (∀ u, arg a = .inr u → level u < level v) ∧ turn (arg a) ≤ turn (.inr v) ∧
        (party (turn (arg a)) = party (turn (.inr v)) ∨ ∃ i, arg a = .inr (out (.inl i))))
    (depth : ∀ k, level (out k) < d) (turn_lt : ∀ i, turn (.inr (out (.inl i))) < M)
    (own : ∀ p, party (turn (.inr (out (.inr p)))) = p)
    (whole : ∀ i i', turn (.inr (out (.inl i))) ≤ turn (.inr (out (.inl i'))) →
      level (out (.inl i)) ≤ level (out (.inl i'))) :
    ∃ (P : Protocol) (coin : Coin ≃ Fin P.coins) (bit : Fin P.length ≃ Bit),
      P.size ≤ Fintype.card Coin + (Fintype.card Bit + 2) * 2 ^ d + Fintype.card Bit ∧ P.DepthAtMost d ∧
      P.messages = M ∧ P.party = party ∧ (∀ c, P.turn (.input (coin c)) = turn (.inl c)) ∧
      (∀ i, P.turn (P.sent i) = turn (.inr (out (.inl (bit i))))) ∧
      ∀ r k, run P.circuit r k = value (out (k.map bit id)) fun c => r (coin c) := by
  classical
  choose arity binary arg op computes reads using gates
  obtain ⟨S, size, outputs, closed⟩ :=
    exists_gates_beneath_outputs arg level binary (fun v a => (reads v a).1) out depth
  -- Number the gates in the order of their levels.
  obtain ⟨e, ordered⟩ := Circuit.exists_listing fun v : S => level v
  let coin := Fintype.equivFin Coin
  let bit := (Fintype.equivFin Bit).symm
  let name : Coin ⊕ V → Source (Fin (Fintype.card Coin)) (Fintype.card S) :=
    Sum.elim (fun c => .input (coin c)) fun v => if h : v ∈ S then .gate (e ⟨v, h⟩) else .const false
  let turn' : Source (Fin (Fintype.card Coin)) (Fintype.card S) → ℕ
    | .input c => turn (.inl (coin.symm c))
    | .const _ => 0
    | .gate j => turn (.inr (e.symm j))
  let values (r : Str (Fintype.card Coin)) (j) := F2.toBool (value (e.symm j) fun c => r (coin c))
  -- Under its new name, a wire that is kept has the same turn and the same value.
  have named (w : Coin ⊕ V) (hw : ∀ u, w = .inr u → u ∈ S) : turn' (name w) = turn w ∧
      (∀ j, name w = .gate j → w = .inr (e.symm j)) ∧
      ∀ r, F2.ofBool ((name w).value (fun c => F2.toBool (r c)) (values r)) =
        w.elim (fun c => r (coin c)) (value · fun c => r (coin c)) := by
    obtain c | v := w
    · simp [name, turn']
    · simp [name, turn', values, hw v rfl]
  have named_arg (j a) := named (arg (e.symm j) a) ((closed _ (e.symm j).2).2 a)
  have named_out (k) := named (.inr (out k)) (by simpa using outputs k)
  have below (j a i) (h : name (arg (e.symm j) a) = .gate i) : level (e.symm i) < level (e.symm j) :=
    (reads _ a).1 _ ((named_arg j a).2.1 i h)
  let C : Circuit (Fin (Fintype.card Coin)) (Fin (Fintype.card Bit) ⊕ Party) :=
    { size := Fintype.card S
      gate j := ⟨arity (e.symm j), fun x => F2.toBool (op _ fun a => F2.ofBool (x a))⟩
      arg j a := name (arg (e.symm j) a)
      out k := name (.inr (out (k.map bit id)))
      acyclic j a i h := by simpa using ordered _ _ (below j a i h) }
  let P : Protocol :=
    { coins := Fintype.card Coin
      length := Fintype.card Bit
      messages := M
      circuit := C
      binary _ := binary _
      turn := turn'
      party
      reads_past j a := (named_arg j a).1.trans_le (reads _ a).2.1
      reads_known j a := by
        obtain same | ⟨i, h⟩ := (reads (e.symm j) a).2.2
        · exact .inl ((congrArg party (named_arg j a).1).trans same)
        · obtain ⟨i, rfl⟩ := bit.surjective i
          exact .inr ⟨i, congrArg name h⟩
      turn_lt _ := (named_out _).1.trans_lt (turn_lt _)
      own_output p := (congrArg party (named_out _).1).trans (own p) }
  have fast : P.DepthAtMost d := by
    let time : Source (Fin (Fintype.card Coin)) (Fintype.card S) → ℕ
      | .gate j => level (e.symm j) + 1
      | _ => 0
    have time_out (k) : time (name (.inr (out k))) = level (out k) + 1 := by simp [time, name, outputs k]
    have earlier (w) (l : ℕ) (h : ∀ i, w = .gate i → level (e.symm i) < l) : time w ≤ l := by
      cases w
      exacts [l.zero_le, l.zero_le, h _ rfl]
    refine ⟨time, ⟨fun j => ⟨Nat.succ_pos _, fun a => Nat.lt_succ_of_le (earlier _ _ (below j a))⟩, fun i i' h => ?_⟩,
      fun w => Nat.cast_le.2 (earlier w d fun j _ => (closed _ (e.symm j).2).1)⟩
    have order := whole _ _ ((named_out _).1.ge.trans (h.trans (named_out _).1.le))
    exact (time_out _).trans_le ((Nat.succ_le_succ order).trans (time_out _).ge)
  refine ⟨P, coin, bit, by simpa [Protocol.size, P, C] using size, fast, rfl, rfl, fun c => (named (.inl c) nofun).1,
    fun _ => (named_out _).1, fun r k => ?_⟩
  have unique := C.value_unique (fun c => F2.toBool (r c)) (v := values r) fun j =>
    congrArg F2.toBool ((computes _ _).trans (congrArg _ (funext fun a => ((named_arg j a).2.2 r).symm)))
  refine (congrArg F2.ofBool (C.eval_eq (fun c => F2.toBool (r c)) k)).trans ?_
  rw [Circuit.wire, unique]
  exact (named_out _).2.2 r

end Graph

namespace Conversation

variable (C : Conversation)

/-- After the last message, Alice and then Bob have a turn in which they compute their outputs. -/
def party (t : ℕ) : Party := if t < C.messages then C.sender t else if t = C.messages then .alice else .bob

theorem exists_last_turn (p : Party) : ∃ t, C.party t = p ∧ C.messages ≤ t := by
  cases p
  exacts [⟨C.messages, by simp [party]⟩, ⟨C.messages + 1, by simp [party]⟩]

/-- `f` can be computed in the turn `t` at depth `d`, if the message `j` is sent at depth `time j`. -/
inductive Ready (time : ℕ → ℕ) (t : ℕ) : ℕ → ((C.Coin → F2) → F2) → Prop
  | coin {d : ℕ} {c : C.Coin} : C.owner c = C.party t → Ready time t d fun r => r c
  | heard {d : ℕ} {i : C.Bit} : C.turn i < t → time (C.turn i) < d → Ready time t d fun r => C.transcript r i
  | const {d : ℕ} (c : F2) : Ready time t d fun _ => c
  | gate {d : ℕ} {f g : (C.Coin → F2) → F2} (op : F2 → F2 → F2) :
      Ready time t d f → Ready time t d g → Ready time t (d + 1) fun r => op (f r) (g r)

variable {C} {time : ℕ → ℕ} {t d e D : ℕ} {f : (C.Coin → F2) → F2}

theorem Ready.of_hasDepth {S : Set ((C.Coin → F2) → F2)} (h : HasDepth S e f)
    (hS : ∀ g ∈ S, ∀ d' ≥ d, C.Ready time t d' g) : C.Ready time t (d + e) f := by
  induction h with
  | input hf => exact hS _ hf _ (by omega)
  | const c => exact .const c
  | gate op _ _ ihf ihg => exact .gate op ihf ihg

theorem Ready.of_prepared {j : ℕ} (h : HasDepth (C.prepared (C.party t) D ∪ C.heard j) e f) (hj : j ≤ t) (hD : D ≤ d)
    (sent : ∀ i < j, time i < d) : C.Ready time t (d + e) f := by
  refine .of_hasDepth h ?_
  rintro g (hg | ⟨i, hi, rfl⟩) d' hd'
  · obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' (hD.trans hd')
    refine .of_hasDepth hg ?_
    rintro _ ⟨c, hc, rfl⟩ _ _
    exact .coin hc
  · exact .heard (lt_of_lt_of_le hi hj) ((sent _ hi).trans_le hd')

variable (C) in
/-- If the messages and the outputs are ready in time, the conversation has a joint circuit. -/
theorem exists_protocol_of_ready (output : Party → (C.Coin → F2) → F2) (ordered : Monotone time)
    (speaks : ∀ i, time (C.turn i) ≤ d ∧ C.Ready time (C.turn i) (time (C.turn i)) (C.transcript · i))
    (outputs : ∀ p, ∃ t, C.party t = p ∧ C.Ready time t d (output p)) :
    ∃ (P : Protocol) (coin : C.Coin ≃ Fin P.coins) (bit : Fin P.length ≃ C.Bit),
      P.size ≤ Fintype.card C.Coin + (Fintype.card C.Bit + 2) * 2 ^ (d + 1) + Fintype.card C.Bit ∧
      P.DepthAtMost (d + 1 : ℕ) ∧ C.IsHeldBy P coin bit ∧ ∀ r p, P.output p r = output p fun c => r (coin c) := by
  classical
  choose last own ready using outputs
  -- A coin belongs to the first turn of its owner.
  have acts (p : Party) : ∃ t, C.party t = p := ⟨_, own p⟩
  let V := {v : ℕ × ℕ × ((C.Coin → F2) → F2) // C.Ready time v.1 v.2.1 v.2.2}
  let out : C.Bit ⊕ Party → V := Sum.elim (fun i => ⟨(_, _, _), (speaks i).2⟩) fun p => ⟨(_, _, _), ready p⟩
  refine (exists_protocol_of_graph (fun v : V => v.1.2.2) (·.1.2.1)
    (Sum.elim (fun c => Nat.find (acts (C.owner c))) (·.1.1)) C.party out (d := d + 1) ?_ ?_ C.turn_lt own
    fun _ _ h => ordered h).imp fun P ⟨coin, bit, size, depth, messages, parties, coins, turn, same⟩ =>
      ⟨coin, bit, size, depth, {
        messages, turn
        sender j hj := (congrFun parties j).trans (ite_eq_left hj)
        owner c := (congr parties (coins c)).trans (Nat.find_spec (acts _))
        transcript r i := same r (.inl i) }, fun r p => same r (.inr p)⟩
  · rintro ⟨⟨t, e, f⟩, h : C.Ready time t e f⟩
    cases h with
    | @coin _ c hc =>
      exact ⟨1, by omega, fun _ => .inl c, (· 0), fun _ => rfl, fun _ =>
        ⟨nofun, Nat.find_min' _ hc.symm, .inl ((Nat.find_spec (acts _)).trans hc)⟩⟩
    | @heard _ i earlier sent =>
      exact ⟨1, by omega, fun _ => .inr (out (.inl i)), (· 0), fun _ => rfl, fun _ =>
        ⟨fun _ h => Sum.inr.inj h ▸ sent, earlier.le, .inr ⟨i, rfl⟩⟩⟩
    | const c => exact ⟨0, by omega, nofun, fun _ => c, fun _ => rfl, nofun⟩
    | @gate e f g op hf hg =>
      refine ⟨2, le_rfl, fun a => .inr ⟨(t, e, if a = 0 then f else g), by split_ifs <;> assumption⟩,
        fun x => op (x 0) (x 1), fun _ => rfl, fun _ => ⟨?_, le_rfl, .inl rfl⟩⟩
      rintro _ ⟨⟩
      exact e.lt_succ_self
  · rintro (i | p)
    exacts [Nat.lt_succ_of_le (speaks i).1, d.lt_succ_self]

variable (C) in
/-- The parties prepare for depth `D`, the message `j` takes depth `δ j`, and the outputs take depth `D`. If the
messages take depth `D` in all, then the joint circuit has depth `O(D)`. -/
theorem exists_protocol (output : Party → (C.Coin → F2) → F2) (δ : ℕ → ℕ)
    (coins : Fintype.card C.Coin ≤ 2 ^ D) (bits : Fintype.card C.Bit ≤ 2 ^ D)
    (speaks : ∀ i, HasDepth (C.prepared (C.sender (C.turn i)) D ∪ C.heard (C.turn i)) (δ (C.turn i)) (C.transcript · i))
    (total : ∑ j ∈ range C.messages, (δ j + 1) ≤ D)
    (outputs : ∀ p, HasDepth (C.prepared p D ∪ C.heard C.messages) D (output p)) :
    ∃ (P : Protocol) (coin : C.Coin ≃ Fin P.coins) (bit : Fin P.length ≃ C.Bit),
      P.size ≤ 2 ^ (4 * D + 3) ∧ P.DepthAtMost (3 * D + 1 : ℕ) ∧ C.IsHeldBy P coin bit ∧
      ∀ r p, P.output p r = output p fun c => r (coin c) := by
  let start (j : ℕ) := D + ∑ i ∈ range j, (δ i + 1)
  have sent {i j : ℕ} (h : i < j) : start i + δ i < start j := by
    have := sum_le_sum_of_subset (f := fun i => δ i + 1) (range_subset_range.2 (Nat.succ_le_of_lt h))
    simp only [start, sum_range_succ] at this ⊢
    omega
  have finished : start C.messages ≤ 2 * D := by simp only [start]; omega
  have ordered : StrictMono fun j => start j + δ j := fun _ _ h => Nat.lt_add_right _ (sent h)
  refine (C.exists_protocol_of_ready (d := 3 * D) output ordered.monotone (fun i => ⟨?_, ?_⟩)
    fun p => ?_).imp fun P ⟨coin, bit, size, rest⟩ => ⟨coin, bit, size.trans ?_, rest⟩
  · have := sent (C.turn_lt i)
    omega
  · exact .of_prepared (by rw [party, ite_eq_left (C.turn_lt i)]; exact speaks i) le_rfl (Nat.le_add_right _ _) fun _ => sent
  · obtain ⟨t, rfl, ht⟩ := C.exists_last_turn p
    refine ⟨t, rfl, ?_⟩
    rw [show 3 * D = 2 * D + D by omega]
    exact .of_prepared (outputs _) ht (by omega) fun _ h => (sent h).trans_le finished
  · have := Nat.two_pow_pos D
    have : 2 ^ D ≤ 2 ^ (4 * D) := Nat.pow_le_pow_right two_pos (by omega)
    calc _ ≤ 2 ^ (4 * D) + 3 * 2 ^ D * 2 ^ (3 * D + 1) + 2 ^ (4 * D) := by gcongr <;> omega
      _ = _ := by ring

end Conversation

end LogDepthKeys
