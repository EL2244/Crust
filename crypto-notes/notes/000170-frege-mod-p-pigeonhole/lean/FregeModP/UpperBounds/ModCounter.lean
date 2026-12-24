import FregeModP.UpperBounds.DoubleCounting
/-!
# MOD_q gates are a counter modulo q

The axioms add an argument only at the end of a gate. By induction on the arguments that follow it, the Prover can
also add one in the middle.
-/
noncomputable section
namespace FregeModP.UpperBounds.ModCounter
open ProofSystems Finset Game
variable {q k : ℕ} {V : Type} {G : Game q V} {l : List V}

/-- A gate over a list of variables, whose head is the last argument. -/
def gate (r : ZMod q) (l : List V) : Formula q V := .mod r (l.map .var).reverse

/-- The game allows gates over `2 ^ k` variables, and their axioms. -/
structure Roomy (G : Game q V) (k : ℕ) : Prop where
  gates : G.gates
  logSize : k + 47 ≤ G.logSize
  depth : 24 ≤ G.depth

theorem gate_within {gates : Prop} (h : gates) (short : l.length ≤ 2 ^ k) (r : ZMod q) :
    Within gates (k + 1) 1 (gate r l) := by
  refine ⟨?_, Formula.depth_mod_le.2 (by simp [Formula.depth]), .inl h⟩
  have size : (gate r l).size = l.length + 1 := by simp [gate, Formula.size, Function.comp_def]
  have := k.two_pow_pos
  omega

theorem Roomy.allows (room : Roomy G k) (short : l.length ≤ 2 ^ k) (r : ZMod q) : G.Allows (gate r l).not :=
  let ⟨gates, _, _⟩ := room
  (gate_within gates short r).not.mono

/-- The last argument of a gate can be subtracted from its residue. -/
theorem proves_axiom (room : Roomy G k) {v : V} (short : (v :: l).length ≤ 2 ^ k) (r : ZMod q) :
    G.Proves 93 fun α => α (gate r (v :: l)) = α (gate (r - (α (.var v)).toNat) l) := by
  have last : gate r (v :: l) = .mod r ((l.map .var).reverse ++ [.var v]) := by simp [gate]
  refine (proves_mod (last ▸ gate_within room.gates short r) (gate_within room.gates (Nat.le_of_succ_le short)) (.var v)
    room.logSize room.depth).imp fun α holds => ?_
  rw [last, holds]
  cases α (.var v) <;> simp [gate]

/-- The Liar affirms the gate for the residue `r`, and no other. -/
def Says (α : Answers q V) (l : List V) (r : ZMod q) : Prop := ∀ r', α (gate r' l) = true ↔ r' = r

variable [NeZero q]

/-- The residue that the Liar affirms. -/
def reading (α : Answers q V) (l : List V) : ZMod q := ∑ r, if α (gate r l) then r else 0

theorem Says.reading_eq {α : Answers q V} {r : ZMod q} (h : Says α l r) : reading α l = r := by
  simp [reading, h _]

variable (room : Roomy G k)
include room

theorem determined_gates (short : l.length ≤ 2 ^ k) : Determined G.Allows q fun α r => α (gate r l) := by
  simpa using Determined.answers fun r => (room.allows short r).of_not

theorem determined_reading (short : l.length ≤ 2 ^ k) : Determined G.Allows q (reading · l) :=
  (determined_gates room short).map fun said => ∑ r, if said r then r else 0

theorem proves_says_cons {v : V} (short : (v :: l).length ≤ 2 ^ k) :
    G.Proves (93 * q) fun α => ∀ r, Says α l r → Says α (v :: l) (r + (α (.var v)).toNat) :=
  (Proves.all (proves_axiom room short)).imp (fun α step r affirms r' => by rw [step, affirms, sub_eq_iff_eq_add])
    (by rw [ZMod.card, Nat.mul_comm])

/-- The Liar has to affirm exactly one residue. -/
theorem proves_says (short : l.length ≤ 2 ^ k) : G.Proves (96 * q + k * q) fun α => ∃ r, Says α l r := by
  have empty (r : ZMod q) : G.Proves 3 fun α => α (gate r ([] : List V)) = true ↔ r = 0 := by
    have allowed := room.allows (l := []) (Nat.zero_le _) r
    rcases eq_or_ne r 0 with rfl | ne
    · exact (proves_given allowed.of_not (.inr .zero)).imp (by simp)
    · exact ((proves_given allowed (.inr (.nonzero r ne))).and (proves_not allowed)).imp (by grind)
  have search := Proves.list_induction (G := G) (h := 93 * q) (H := fun _ => True) (fun t α => ∃ r, Says α t r) short
    (fun t ht => (determined_gates room (ht.length_le.trans short)).map fun said => ∃ r, ∀ r', said r' = true ↔ r' = r)
    fun v t ht => (proves_says_cons room (ht.length_le.trans short)).imp
      fun α step _ ⟨r, affirms⟩ => ⟨_, step r affirms⟩
  exact ((Proves.all empty).and search).imp (fun α both => both.2 trivial ⟨0, both.1⟩) (by rw [ZMod.card]; omega)

/-- An argument at the end. -/
theorem proves_reading_cons {v : V} (short : (v :: l).length ≤ 2 ^ k) :
    G.Proves (189 * q + k * q) fun α => reading α (v :: l) = reading α l + (α (.var v)).toNat :=
  ((proves_says room (Nat.le_of_succ_le short)).and (proves_says_cons room short)).imp
    fun α ⟨⟨r, affirms⟩, step⟩ => by rw [(step r affirms).reading_eq, affirms.reading_eq]

/-- An argument in the middle. -/
theorem proves_reading_middle {v : V} {later : List V} (short : (later ++ v :: l).length ≤ 2 ^ k) :
    G.Proves (1000 * q * (k + 1)) fun α =>
      reading α (later ++ v :: l) = reading α (later ++ l) + (α (.var v)).toNat := by
  have shorter {t} (ht : t <:+ later) : (t ++ v :: l).length ≤ 2 ^ k ∧ (t ++ l).length ≤ 2 ^ k := by
    have := ht.length_le
    grind
  have search (a : Bool) := Proves.list_induction (G := G) (h := 2 * (189 * q + k * q)) (H := fun _ => True) (k := k)
    (l := later) (fun t α => reading α (t ++ v :: l) = reading α (t ++ l) + a.toNat) (by grind)
    (fun t ht =>
      (determined_reading room (shorter ht).1).map₂ (determined_reading room (shorter ht).2) (· = · + a.toNat))
    fun w t ht => ((proves_reading_cons room (shorter ht).1).and (proves_reading_cons room (shorter ht).2)).imp
      fun α both _ ih => by
        simp only [List.append_eq, List.cons_append] at both ⊢
        rw [both.1, both.2, ih, add_right_comm]
  exact ((proves_reading_cons room (shorter List.nil_suffix).1).and (Proves.all search)).imp
    (fun α both => both.2 _ trivial both.1) (by rw [Fintype.card_bool]; linarith [Nat.zero_le (k * q), q.zero_le])

/-- **The counter.** The value of a set is read from the gates over its entries, taken in a fixed order. -/
def counter {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → V) (few : Fintype.card ι ≤ 2 ^ k) :
    Counter G X q k (1000 * q * (k + 1)) :=
  let entries (S : Finset ι) := (univ.toList.filter (· ∈ S)).map X
  have short (S) : (entries S).length ≤ 2 ^ k :=
    (List.length_map _).trans_le ((List.length_filter_le _ _).trans (by simpa using few))
  { value S α := reading α (entries S)
    width := q
    determined S := determined_reading room (short S)
    search_le := by linarith [Nat.zero_le (k * q), q.zero_le]
    law S i new := by
      obtain ⟨later, earlier, split⟩ := List.append_of_mem (mem_toList.2 (mem_univ i))
      have nodup := split ▸ nodup_toList (univ : Finset ι)
      have same {t : List ι} (ht : i ∉ t) : t.filter (· ∈ insert i S) = t.filter (· ∈ S) :=
        List.filter_congr (by grind)
      have with_i := short (insert i S)
      simp only [entries, split, List.filter_append, List.filter_cons, mem_insert_self, new, decide_true, decide_false,
        same (t := later) (by grind), same (t := earlier) (by grind), List.map_append] at with_i ⊢
      exact proves_reading_middle room with_i }

end FregeModP.UpperBounds.ModCounter
