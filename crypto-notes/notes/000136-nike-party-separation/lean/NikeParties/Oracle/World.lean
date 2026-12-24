import NikeParties.Basic.Infinite
import NikeParties.Oracle.Languages

/-!
# The ideal key exchange beside a second oracle

In `world T H`, machines can query the ideal key exchange `T` and a language `H`. Short queries have short answers, and
a finite part of the table answers only short queries.
-/

noncomputable section

namespace NikeParties

open Complexity

variable {k L : ℕ} {T : Table} {O H : Oracle}

/-! ## Queries and points as data -/

instance : Data Query where
  nonempty := ⟨.pub []⟩
  recognized := (Recognized.bool.list.prod Recognized.bool.list.finset.option).of_codes (fun _ => Query.fields)
    (fun _ _ => rfl) fun _ => fun | (x, none) => ⟨.pub x, rfl⟩ | (x, some Y) => ⟨.key x Y, rfl⟩

/-- A point is a string or a set of strings. -/
def Point.fields : Point → Word ⊕ Finset Word
  | .g x => .inl x
  | .f Y => .inr Y

instance : Coded Point := .comap Point.fields <| by rintro (_ | _) (_ | _) <;> simp [Point.fields]

instance : Data Point where
  nonempty := ⟨.g []⟩
  recognized := (Recognized.bool.list.sum Recognized.bool.list.finset).of_codes (fun _ => Point.fields) (fun _ _ => rfl)
    fun _ => fun | .inl x => ⟨.g x, rfl⟩ | .inr Y => ⟨.f Y, rfl⟩

section
variable {α : Type} {e : α → Complexity.Tree} {x : α → Word} {Y : α → Finset Word}

@[ptime] theorem Query.ptime_pub (hx : PTime e x) : PTime e fun a => Query.pub (x a) := PTree.node hx (.const _)

@[ptime] theorem Query.ptime_key (hx : PTime e x) (hY : PTime e Y) : PTime e fun a => Query.key (x a) (Y a) :=
  PTree.node hx hY.some

@[ptime] theorem Query.ptime_fields {q : α → Query} (h : PTime e q) : PTime e fun a => (q a).fields := h

@[ptime] theorem Point.ptime_g (hx : PTime e x) : PTime e fun a => Point.g (x a) := hx.inl (γ := fun _ => Finset Word)

@[ptime] theorem Point.ptime_f (hY : PTime e Y) : PTime e fun a => Point.f (Y a) := hY.inr (β := fun _ => Word)

@[ptime] theorem Point.ptime_fields {p : α → Point} (h : PTime e p) : PTime e fun a => (p a).fields := h

end

/-! ## Lengths -/

theorem Table.IsFull.length_answer_le (hT : T.IsFull k) : ∀ q, (T.answer q).length ≤ 3 * q.privateKey.length
  | .pub x => (hT.length_g x).le
  | .key x Y => (hT _).trans_le <| by
    by_cases h : ∃ L, .f (insert (T (.g x)) Y) ∈ points k L
    · exact (width_f h.choose_spec (Finset.mem_insert_self ..)).trans_le ((Nat.div_le_self ..).trans_eq (hT.length_g x))
    · exact (width_eq_zero (not_exists.1 h)).trans_le (Nat.zero_le _)

theorem Query.length_privateKey_le (q : Query) : q.privateKey.length ≤ codeLength q := by
  have split : codeLength q = codeLength q.privateKey + codeLength q.fields.2 + 1 :=
    codeLength_pair q.fields.1 q.fields.2
  have := (length_lt_size_enc q.privateKey).trans_eq (codeLength_eq _).symm
  omega

/-- Short words are decided by a finite part of the table. -/
theorem Table.IsFull.world_upTo (hT : T.IsFull k) (H : Oracle) :
    ∀ {w : Word}, w.length ≤ L → world (T.upTo k L) H w = world T H w
  | [], _ | true :: _, _ => rfl
  | false :: w, (short : w.length < L) => by
    classical
    refine decide_eq_decide.2 (exists_congr fun (q, i) => and_congr_right ?_)
    rintro rfl
    have := (codeLength_pair q i).ge.trans short.le
    rw [hT.answer_upTo, ite_eq_left (q.length_privateKey_le.trans (by omega))]

theorem width_le {p : Point} (h : p ∈ points k L) : p.width k ≤ 3 * L := by
  obtain x | Y := p
  · exact Nat.mul_le_mul_left 3 (g_mem_points.1 h)
  obtain ⟨n, le, same, -⟩ := f_mem_points.1 h
  obtain rfl | ⟨y, hy⟩ := Y.eq_empty_or_nonempty
  · simp [Point.width]
  · rw [width_f h hy, same y hy]
    omega

theorem length_answer_le (hT : T ∈ (randomTable k L).support) (q : Query) : (T.answer q).length ≤ 3 * L := by
  obtain ⟨outside, inside⟩ := mem_support_randomTable.1 hT
  have short (p : Point) : (T p).length ≤ 3 * L := by
    by_cases h : p ∈ points k L
    exacts [(inside p h).trans_le (width_le h), by simp [outside p h]]
  cases q <;> exact short _

/-- A bound on the length of the points, and of the queries that have an answer, when private keys have up to `L`
bits. -/
def lengthLimit (k L : ℕ) : ℕ := k * (12 * L + 2) + 4 * L + 5

theorem size_le_of_subset {Y Y' : Finset Word} (h : .f Y' ∈ points k L) (sub : Y ⊆ Y') :
    (enc Y).size ≤ k * (12 * L + 2) + 1 := by
  obtain ⟨n, le, same, few⟩ := f_mem_points.1 h
  refine (size_enc_list_le (l := sorted Y) (k := 12 * L + 1) fun y hy => (Tree.size_ofBits_le y).trans ?_).trans
    (Nat.succ_le_succ (Nat.mul_le_mul_right _ ((length_sorted Y).trans_le ((Finset.card_le_card sub).trans few))))
  have := same y (sub (mem_sorted.1 hy))
  omega

theorem size_le_lengthLimit {p : Point} (h : p ∈ points k L) : (enc p).size ≤ lengthLimit k L := by
  obtain x | Y := p
  · change 1 + (Tree.ofBits x).size + 1 ≤ _ + _
    linarith [Tree.size_ofBits_le x, g_mem_points.1 h, (k * (12 * L + 2)).zero_le]
  · change 3 + (enc Y).size + 1 ≤ _ + _
    linarith [size_le_of_subset h le_rfl]

theorem answer_eq_nil (hT : T ∈ (randomTable k L).support) {q : Query} (long : lengthLimit k L < codeLength q) :
    T.answer q = [] := by
  obtain ⟨outside, inside⟩ := mem_support_randomTable.1 hT
  by_contra proper
  rw [codeLength_eq] at long
  obtain x | ⟨x, Y⟩ := q
  · exact long.not_ge (le_of_eq_of_le (congrArg (· + 1) (add_comm ..))
      (size_le_lengthLimit (not_imp_comm.1 (outside _) proper)))
  have set : .f (insert (T (.g x)) Y) ∈ points k L := not_imp_comm.1 (outside _) proper
  have key : .g x ∈ points k L := not_imp_comm.1 (outside _) fun blank => proper <| List.eq_nil_of_length_eq_zero <|
    (inside _ set).trans ((width_f set (Finset.mem_insert_self ..)).trans (by simp [blank]))
  change _ + _ < (Tree.ofBits x).size + ((enc Y).size + 1 + 1) + 1 at long
  linarith [Tree.size_ofBits_le x, g_mem_points.1 key, size_le_of_subset set (Finset.subset_insert ..)]

/-! ## Machines can use the key exchange -/

theorem Table.IsFull.computes_answer (hT : T.IsFull k) (H : Oracle) : (world T H).Computes T.answer :=
  Oracle.Computes.left.of_bitsOf <| (((PBound.const 12).mul PTime.self.codeLength.pbound).add (.const 1)).of_le
    fun q => by linarith [codeLength_word_le (T.answer q), hT.length_answer_le q, q.length_privateKey_le]

theorem Table.IsFull.computes_answer_upTo (hT : T.IsFull k) (H : Oracle) :
    (world T H).Computes fun p : ℕ × Query => (T.upTo k p.1).answer p.2 :=
  (((hT.computes_answer H).pull fun p : ℕ × Query => p.2).map
    fun p w => if p.2.privateKey.length ≤ p.1 then w else []).congr fun _ => hT.answer_upTo ..

/-- Whoever can compute both halves of the oracle can compute the whole. The table may depend on a parameter. -/
theorem Oracle.Computes.worlds {S : Type} [Coded S] {T : S → Table}
    (hT : O.Computes fun p : S × Query => (T p.1).answer p.2) (hH : O.Computes H) :
    O.Computes fun p : S × Word => world (T p.1) H p.2 :=
  ((((hT.bitsOf (f := fun s => (T s).answer)).pull fun p : S × Word => (p.1, p.2.tail)).pair
    (hH.pull fun p => p.2.tail)).map
      fun p b => if p.2 = [] then false else if p.2.head? = some true then b.2 else b.1).congr
        (by rintro ⟨s, _ | ⟨_ | _, w⟩⟩ <;> rfl)

protected theorem Oracle.Computes.world (hT : O.Computes T.answer) (hH : O.Computes H) : O.Computes (world T H) :=
  ((hT.pull Prod.snd).worlds (T := fun _ : Unit => T) hH).pull ((), ·)

end NikeParties
