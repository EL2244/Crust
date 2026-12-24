import NikeParties.Attack.Hidden

/-!
# Step 3: this Bob never shows the oracle a personal key (Section 6.3)

A party that makes up the hidden secrets no longer needs the oracle to accept its personal keys. It opens a secret with
a key from the rehearsals, or one that it has just begun to use, if it can. Otherwise it makes the secret up.
-/

noncomputable section

namespace NikeParties

open Cryptography (QueryAlg Agrees)
open Cryptography.QueryAlg

variable {α : Type} {k m n t : ℕ} {T T' : Table} {own keys fixed v : View} {B : QueryAlg Point Word α}

open Classical in
/-- The table `T`, overwritten by the partial oracle `v`. -/
def patch (v : View) (T : Table) : Table := fun p => if h : p ∈ dom v then h.choose else T p

theorem patch_eq_splice (h : Agrees T v) (T' : Table) : patch v T' = splice (dom v) T T' := funext fun p => by
  by_cases hp : p ∈ dom v
  · exact (dite_eq_left hp).trans ((h _ hp.choose_spec).symm.trans (splice_of_mem hp).symm)
  · exact (dite_eq_right hp).trans (splice_of_notMem hp).symm

theorem dom_append (v v' : View) : dom (v ++ v') = dom v ∪ dom v' := Set.ext fun _ => by simp [dom, exists_or]

theorem dom_cons (p : Point) (w : Word) (v : View) : dom ((p, w) :: v) = insert p (dom v) :=
  Set.ext fun _ => by simp [dom, exists_or]

/-- The points that `A` reads, with their values. -/
def viewOf (A : Alg α) (T : Table) : View := (record A).run T.answer

theorem agrees_viewOf (A : Alg α) (T : Table) : Agrees T (viewOf A T) := fun _ h => (mem_run_record.1 h).2

theorem dom_viewOf (A : Alg α) (T : Table) : dom (viewOf A T) = reads A T :=
  Set.ext fun _ => by simp [dom, viewOf, mem_run_record]

open Classical in
/-- **Algorithm 6.7.** Run an algorithm whose first phase read `own`. The private keys that may be shown to the oracle
are in `keys`, and the secrets that none of them opens are taken from `T'`. -/
def simulate (own : View) (T' : Table) (keys : View) : QueryAlg Point Word α → Alg α
  | ret a => ret a
  | ask p next =>
    if p ∈ dom own then simulate own T' keys (next (patch own T' p))
    else match p with
      | .g x => ask (.pub x) fun y => simulate own T' ((.g x, y) :: keys) (next y)
      | .f Y =>
        if h : ∃ x, ∃ y ∈ Y, (.g x, y) ∈ keys then ask (.key h.choose Y) fun w => simulate own T' keys (next w)
        else simulate own T' keys (next (T' (.f Y)))

theorem atMost_simulate (h : B.AtMost n) : (simulate own T' keys B).AtMost n := by
  fun_induction simulate own T' keys B generalizing n
  case case1 => exact atMost_ret _
  all_goals
    rename_i ih
    obtain _ | n := n
    · exact h.elim
  · exact (ih (h _)).mono n.le_succ
  · exact fun y => ih y (h y)
  · exact fun w => ih w (h w)
  · exact (ih (h _)).mono n.le_succ

/-- The key that rule (c) presents does open the set. -/
theorem insert_key (agrees : Agrees T keys) {Y : Finset Word} (h : ∃ x, ∃ y ∈ Y, (.g x, y) ∈ keys) :
    insert (T (.g h.choose)) Y = Y ∧ .g h.choose ∈ dom keys :=
  let ⟨y, hy, key⟩ := h.choose_spec
  ⟨Finset.insert_eq_of_mem (by rwa [agrees _ key]), y, key⟩

/-- **Equation (6.4).** The simulation goes back to the oracle for no point of `own`, except those in `keys`. So `own`
may be inconsistent with the oracle, and the pretence is never exposed. -/
theorem simulate_avoids (agrees : Agrees T keys) {q : Point} (hq : q ∈ dom own) (absent : q ∉ dom keys) :
    q ∉ reads (simulate own T' keys B) T := by
  fun_induction simulate own T' keys B with
  | case1 => simp
  | case2 keys p next _ ih => exact ih agrees absent
  | case3 keys next x new ih =>
    have ne := ne_of_mem_of_not_mem hq new
    simpa [ne] using ih (T (.g x)) (Cryptography.agrees_cons.2 ⟨rfl, agrees⟩) (by simp [dom_cons, ne, absent])
  | case4 keys next Y h new ih =>
    obtain ⟨opens, key⟩ := insert_key agrees h
    rw [reads_key, opens, Finset.mem_insert, Finset.mem_insert]
    exact not_or.2 ⟨(ne_of_mem_of_not_mem key absent).symm, not_or.2 ⟨ne_of_mem_of_not_mem hq new, ih _ agrees absent⟩⟩
  | case5 keys next Y _ _ ih => exact ih agrees absent

namespace OracleProtocol.Tapes
variable {P : OracleProtocol m} {ω : P.Tapes t} {S : Set Point} {i : Fin m}

/-- The invariant of the simulation. Of the private keys in the set `S` of points known so far, `keys` holds those that
are not personal. -/
structure HoldsKeys (ω : P.Tapes t) (fixed : View) (T : Table) (S : Set Point) (keys : View) : Prop where
  agrees : Agrees T keys
  known : ω.known fixed T ⊆ S
  impersonal : ∀ x, .g x ∈ dom keys → ¬ω.Personal fixed T x
  complete : ∀ x, .g x ∈ S → ¬ω.Personal fixed T x → .g x ∈ dom keys

theorem HoldsKeys.insert (h : HoldsKeys ω fixed T S keys) {p : Point} (old : ∀ x, .g x = p → .g x ∈ S) :
    HoldsKeys ω fixed T (insert p S) keys :=
  ⟨h.agrees, h.known.trans (Set.subset_insert ..), h.impersonal, fun x hx => h.complete x (hx.elim (old x) id)⟩

theorem HoldsKeys.cons (h : HoldsKeys ω fixed T S keys) {x : Word} (hx : ¬ω.Personal fixed T x) :
    HoldsKeys ω fixed T (Insert.insert (.g x) S) ((.g x, T (.g x)) :: keys) := by
  refine ⟨Cryptography.agrees_cons.2 ⟨rfl, h.agrees⟩, h.known.trans (Set.subset_insert ..), ?_, ?_⟩ <;> rw [dom_cons]
  · rintro x' (⟨⟨⟩⟩ | old)
    exacts [hx, h.impersonal x' old]
  · exact fun x' mem impersonal => mem.imp_right (h.complete x' · impersonal)

/-- Rule (d) is right: a set that no available key opens is hidden, unless one of its public keys was guessed. -/
theorem HoldsKeys.mem_hidden (h : HoldsKeys ω fixed T S keys) {Y : Finset Word} (valid : Valid k Y)
    (locked : ¬∃ x, ∃ y ∈ Y, (.g x, y) ∈ keys) (apart : .f Y ∈ ω.early T → .f Y ∈ ω.learned T)
    (noGuess : ∀ x, T (.g x) ∈ Y → .g x ∈ S) : .f Y ∈ ω.hidden k fixed T := by
  have personal (x) (opens : T (.g x) ∈ Y) : ω.Personal fixed T x := not_not.1 fun impersonal =>
    let ⟨y, key⟩ := h.complete x (noGuess x opens) impersonal
    locked ⟨x, y, by rwa [h.agrees _ key] at opens, key⟩
  refine ⟨Y, rfl, valid, fun early => ?_, personal⟩
  obtain ⟨x, read, opens⟩ := exists_key_of_mem_reads (apart early)
  exact (personal x opens).2.1 read

/-- The induction in Lemma 6.8. As long as there is no intersection and no guess, the simulation answers as the oracle
with made-up hidden secrets does. -/
theorem HoldsKeys.run_simulate (h : HoldsKeys ω fixed T S keys) (agrees : Agrees T own) (early : dom own ⊆ ω.early T)
    (blank : ∀ Y, ¬Valid k Y → T' (.f Y) = T (.f Y))
    (apart : ∀ p ∈ B.asked (ω.madeUp k fixed T T'), p ∉ dom own → p ∈ ω.early T → p ∈ ω.learned T)
    (noGuess : ¬Guesses k (ω.madeUp k fixed T T') S (B.asked (ω.madeUp k fixed T T'))) :
    (simulate own T' keys B).run T.answer = B.run (ω.madeUp k fixed T T') := by
  induction B generalizing S keys with
  | ret => rfl
  | ask p next ih =>
    obtain ⟨now, later⟩ := List.forall_mem_cons.1 apart
    have go {w keys} (value : ω.madeUp k fixed T T' p = w) (h : HoldsKeys ω fixed T (Insert.insert p S) keys) :
        (simulate own T' keys (next w)).run T.answer = (ask p next).run (ω.madeUp k fixed T T') :=
      value ▸ ih _ h later fun guess => noGuess (.inr guess)
    unfold simulate
    split_ifs with mine
    · -- (a) The point was read in the first phase, so it is not hidden.
      rw [patch_eq_splice agrees, splice_of_mem mine]
      exact go (splice_of_mem (notMem_hidden (.inl (early mine)))) (h.insert fun _ e => e ▸ h.known (.inl (early mine)))
    obtain x | Y := p
    · -- (b) A new private key is not personal.
      exact go (madeUp_g x) (h.cons fun personal => personal.2.1 (now mine personal.1))
    dsimp only
    split_ifs with key
    · -- (c) A key that is not personal opens the set, so it is not hidden.
      obtain ⟨opens, held⟩ := insert_key h.agrees key
      rw [run_ask, Table.answer, opens]
      refine go (splice_of_mem ?_) (h.insert nofun)
      rintro ⟨_, ⟨⟩, -, -, personal⟩
      exact h.impersonal _ held (personal _ (Finset.insert_eq_self.1 opens))
    · -- (d) The set is hidden, or has no secret.
      refine go ?_ (h.insert nofun)
      by_cases valid : Valid k Y
      · exact splice_of_notMem (not_not.2 (h.mem_hidden valid key (now mine) fun x opens => not_not.1 fun unknown =>
          noGuess (.inl ⟨x, by simpa using unknown, by simpa [names, valid] using opens⟩)))
      · rw [madeUp, splice, Set.piecewise, blank Y valid, ite_self]

/-- What Eve knows after her rehearsals, which the paper calls `D`. -/
def rehearsed (ω : P.Tapes t) (fixed : View) (T : Table) : View :=
  fixed ++ viewOf (P.learn (ω.transcript T) ω.rehearsals) T

theorem dom_rehearsed : dom (ω.rehearsed fixed T) = dom fixed ∪ ω.learned T := by
  rw [rehearsed, dom_append, dom_viewOf, learned]

theorem agrees_rehearsed (h : Agrees T fixed) : Agrees T (ω.rehearsed fixed T) :=
  Cryptography.agrees_append.2 ⟨h, agrees_viewOf _ _⟩

/-- **Lemma 6.8.** Given its real first phase, the simulation of party `i` outputs the list that the party would output
with made-up hidden secrets, unless Intersect or Guess occurs in that run. -/
theorem run_simulate [NeZero m] (hT : Agrees T fixed) (agrees : Agrees T own) (real : dom own = ω.own T i)
    (blank : ∀ Y, ¬Valid k Y → T' (.f Y) = T (.f Y))
    (apart : ¬ω.Intersect (ω.madeUp k fixed T T')) (noGuess : ¬ω.Guess k fixed i (ω.madeUp k fixed T T')) :
    (simulate own T' (ω.rehearsed fixed T) (byPoints (ω.second T i))).run T.answer =
      ω.list (ω.madeUp k fixed T T') i := by
  have start : ω.SameStart T (ω.madeUp k fixed T T') := sameStart_madeUp
  rw [Intersect, start.own, start.learned, start.second] at apart
  simp only [Guess, known, early, start.own, start.learned, start.second] at noGuess
  have holds : HoldsKeys ω fixed T (ω.known fixed T) (ω.rehearsed fixed T) := by
    refine ⟨agrees_rehearsed hT, le_rfl, fun x => ?_, fun x => ?_⟩ <;>
      simp only [dom_rehearsed, Personal, known, Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq] <;> tauto
  rw [list, start.second, ← run_byPoints (ω.second T i)]
  refine holds.run_simulate agrees (real ▸ fun p hp => ⟨i, hp⟩) blank ?_ noGuess
  rw [real]
  exact fun p read notMine ⟨j, his⟩ => not_not.1 fun new =>
    apart ⟨j, p, his, new, i, fun e => notMine (e ▸ his), List.mem_toFinset.2 read⟩

end OracleProtocol.Tapes
end NikeParties
