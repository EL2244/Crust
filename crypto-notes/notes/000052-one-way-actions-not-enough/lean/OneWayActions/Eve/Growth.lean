import OneWayActions.Eve.Programs

/-!
# Eve's history grows slowly

Each of Eve's votes has all the strings of her history as its inputs, and is padded to a great length. Even so, the number of
strings that a query adds, and their length, do not depend on the history or on the padding. This is why the padding can be
chosen last, large enough for the whole history to fit.
-/

noncomputable section
namespace OneWayActions.Hashing
open Cryptography Classical

variable {H : Hashing} {α : Type} {F : Table H.Query}

/-- Every query has a positive size, so the total size bounds the number of queries. -/
theorem length_asked_le {M : H.Alg α} {q : ℕ} (cost : M.CostsAtMost Query.size q) : (M.asked (oracle F)).length ≤ q := by
  refine (QueryAlg.atMost_iff_costsAtMost.2 (cost.of_le ?_ le_rfl)).length_le _
  rintro (z | w)
  exacts [length_pos z, w.size_pos]

namespace Eve
variable {E : H.Eve} {h₀ h h' : H.History} {t : List Bool} {n n' : ℕ}

/-- A vote has few winners, so it names few queries. -/
theorem length_named_le (w : H.Ballot) : (E.named (oracle F (.vote w))).length ≤ 2 * w.precision := by
  rw [named, Finset.length_toList]
  refine le_trans (b := (oracle F (.vote w)).elected.card) ?_ (Finset.card_image_le.trans (w.card_winners_le _ _))
  refine Finset.card_le_card_of_injOn (fun i => .inl (E.number i)) (fun _ mem => (Finset.mem_filter.1 mem).2) ?_
  intro i hi j hj same
  simpa [number, (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hj).1, Fin.val_inj] using same

/-- A stage consists of one vote and the queries that it names. -/
theorem length_asked_learn_le (j : ℕ) : ((E.learn h₀ t j).asked (oracle F)).length ≤ j * (1 + 2 * E.κ) := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [learn, QueryAlg.asked_bind, List.length_append, Nat.succ_mul]
    simp only [stage, QueryAlg.asked_ask, QueryAlg.asked_map, asked_askAll, List.length_cons]
    exact Nat.add_le_add ih ((Nat.add_comm _ 1).trans_le (Nat.add_le_add_left (length_named_le _) 1))

/-- If a program votes only for short positions, then only short positions win. -/
theorem length_le_of_elects {precision : ℕ} {pos : 0 < precision} {vote : H.Simulation → Law H.Candidate}
    (short : ∀ sim z, .inr z ∈ (vote sim).support → H.length z ≤ E.q) {p : H.Decoded} {τ : List Bool} {z : H.Position}
    (wins : (E.poll h₀ t h precision pos vote).Elects p τ (.inr z)) : H.length z ≤ E.q := by
  by_contra long
  refine (one_div_pos.2 (Nat.cast_pos.2 pos)).not_ge (((Ballot.le_threshold _ τ).trans wins.2).trans ?_)
  refine Law.ex_le_const_support _ fun π mem => Law.ex_le_const (redraw E.arena blank) fun G => ?_
  refine (Law.pr_eq_zero_iff (E := (· = Sum.inr (π z)))).2 (fun c voted eq => long ?_) |>.le
  exact (H.length_hash _ π mem z).ge.trans (short _ _ (eq ▸ voted))

/-- Bounds for a history that `n` queries of the parties and of Eve have produced. -/
structure Bounds (E : H.Eve) (h : H.History) (n : ℕ) : Prop where
  length_le : h.length ≤ n
  card_le : h.strings.card ≤ n * E.growth
  short : ∀ y ∈ h.strings, y.length ≤ E.q
  weight_le : ∀ e ∈ h, e.1.weight ≤ n * E.growth
  size_le : ∀ e ∈ h, e.1.size ≤ max E.s (n * E.growth * (E.q + 1))

theorem bounds_nil : E.Bounds [] 0 := by constructor <;> simp [History.strings]

namespace Bounds

theorem mono (bounds : E.Bounds h n) (le : n ≤ n') : E.Bounds h n' :=
  have more := Nat.mul_le_mul_right E.growth le
  ⟨bounds.length_le.trans le, bounds.card_le.trans more, bounds.short, fun e mem => (bounds.weight_le e mem).trans more,
    fun e mem => (bounds.size_le e mem).trans (max_le_max le_rfl (Nat.mul_le_mul_right _ more))⟩

theorem perm (bounds : E.Bounds h n) (perm : h'.Perm h) : E.Bounds h' n :=
  have same : h'.strings = h.strings := Finset.ext fun y => by simp only [History.mem_strings, perm.mem_iff]
  ⟨perm.length_eq.trans_le bounds.length_le, same ▸ bounds.card_le, same ▸ bounds.short,
    fun e mem => bounds.weight_le e (perm.subset mem), fun e mem => bounds.size_le e (perm.subset mem)⟩

/-- The size of the next vote, without its padding. -/
theorem data_le (bounds : E.Bounds h n) : E.κ + ∑ y ∈ h.strings, (y.length + 1) ≤ (n + 1) * E.growth * (E.q + 1) := by
  have strings : ∑ y ∈ h.strings, (y.length + 1) ≤ n * E.growth * (E.q + 1) :=
    (Finset.sum_le_card_nsmul _ _ _ fun y mem => Nat.add_le_add_right (bounds.short y mem) 1).trans
      (Nat.mul_le_mul_right _ bounds.card_le)
  have precision : E.κ ≤ E.growth * (E.q + 1) :=
    le_trans (by rw [Parameters.growth]; omega) (Nat.le_mul_of_pos_right _ E.q.succ_pos)
  linarith

/-- So the history fits into a vote, up to the end of the last trial. -/
theorem fits (bounds : E.Bounds h n) (lt : n < E.totalLength) : E.Fits h :=
  bounds.data_le.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lt)).trans E.enough.fits)

/-- One more query, which brings the strings `new`. -/
theorem snoc (bounds : E.Bounds h n) {i : H.Query} {a : Answer} (new : Finset (List Bool))
    (sub : i.strings a ⊆ h.strings ∪ new) (few : new.card ≤ E.growth) (short : ∀ y ∈ new, y.length ≤ E.q)
    (weight : i.weight ≤ (n + 1) * E.growth) (size : i.size ≤ max E.s ((n + 1) * E.growth * (E.q + 1))) :
    E.Bounds (h ++ [(i, a)]) (n + 1) := by
  have old := bounds.mono n.le_succ
  have strings : History.strings (h ++ [(i, a)]) ⊆ h.strings ∪ new := by
    rw [History.strings_append]
    exact Finset.union_subset Finset.subset_union_left (by simpa [History.strings] using sub)
  constructor
  case length_le => simpa using bounds.length_le
  case card_le =>
    rw [Nat.succ_mul]
    exact (Finset.card_le_card strings).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add bounds.card_le few))
  case short => exact fun y mem => (Finset.mem_union.1 (strings mem)).elim (bounds.short y) (short y)
  case weight_le => exact List.forall_mem_append.2 ⟨old.weight_le, List.forall_mem_singleton.2 weight⟩
  case size_le => exact List.forall_mem_append.2 ⟨old.size_le, List.forall_mem_singleton.2 size⟩

/-- A query from the arena. -/
theorem ask (bounds : E.Bounds h n) (valid : F.Valid) {i : H.Query} (inside : i ∈ E.arena) :
    E.Bounds (h ++ [(i, oracle F i)]) (n + 1) := by
  have size := E.isArena.size_le i inside
  have weight : i.weight ≤ E.growth := i.weight_le.trans (by rw [Parameters.growth]; omega)
  have pos : 0 < (n + 1) * E.growth := Nat.mul_pos n.succ_pos (by rw [Parameters.growth]; omega)
  exact bounds.snoc _ Finset.subset_union_right ((i.card_strings_le F).trans weight)
    (fun y mem => (Query.length_le_size valid mem).trans size) (weight.trans (Nat.le_mul_of_pos_left _ n.succ_pos))
    (le_max_of_le_right ((Nat.le_succ_of_le size).trans (Nat.le_mul_of_pos_left _ pos)))

/-- A list of such queries. -/
theorem askAll (bounds : E.Bounds h n) (valid : F.Valid) {l : List H.Query} (inside : ∀ i ∈ l, i ∈ E.arena) :
    E.Bounds (h ++ l.map fun i => (i, oracle F i)) (n + l.length) := by
  induction l generalizing h n with
  | nil => simpa using bounds
  | cons i l ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 inside
    simpa [Nat.add_assoc, Nat.add_comm 1] using ih (bounds.ask valid first) rest

/-- One of Eve's votes. -/
theorem poll (bounds : E.Bounds h n) (valid : F.Valid) {precision : ℕ} {pos : 0 < precision} (le : precision ≤ E.κ)
    {vote : H.Simulation → Law H.Candidate} (short : ∀ sim z, .inr z ∈ (vote sim).support → H.length z ≤ E.q)
    {w : H.Ballot} (eq : w = E.poll h₀ t h precision pos vote) :
    E.Bounds (h ++ [(.vote w, oracle F (.vote w))]) (n + 1) := by
  subst eq
  have few : 1 + 2 * precision ≤ E.growth := by rw [Parameters.growth]; omega
  refine bounds.snoc (oracle F (.vote (E.poll h₀ t h precision pos vote))).encodings Finset.Subset.rfl ?_
    (fun y mem => ?_) ?_ (max_le_max le_rfl ((Nat.add_le_add_right le _).trans bounds.data_le))
  · exact Finset.card_toRight_le.trans <| Finset.card_image_le.trans <|
      (Ballot.card_winners_le _ _ _).trans ((Nat.le_add_left _ 1).trans few)
  · obtain ⟨z, wins, rfl⟩ := mem_encodings_oracle.1 mem
    exact (valid _).trans_le (length_le_of_elects short wins)
  · exact (Nat.add_le_add bounds.card_le few).trans (Nat.succ_mul _ _).ge

/-- One stage. -/
theorem stage (bounds : E.Bounds h n) (valid : F.Valid) :
    E.Bounds ((E.stage h₀ t h).run (oracle F)) (n + (1 + 2 * E.κ)) := by
  have short (a : Lookup H.Query) (z : H.Position) (eq : E.candidate a = .inr z) : H.length z ≤ E.q := by
    obtain (u | w) | y := a <;> simp only [candidate] at eq <;> grind
  have voted := bounds.poll (w := E.lookupPoll h₀ t h) valid le_rfl
    (fun _ z mem => (mem_support_law.1 mem).elim fun _ => short _ z) rfl
  simp only [Eve.stage, QueryAlg.run_ask, QueryAlg.run_map, run_askAll, ← Nat.add_assoc]
  exact (voted.askAll (l := E.named _) valid fun i mem => (Finset.mem_filter.1 (Finset.mem_toList.1 mem)).1).mono
    (Nat.add_le_add_left (length_named_le _) _)

/-- The first `j` stages. -/
theorem history (bounds : E.Bounds h₀ n) (valid : F.Valid) (t : List Bool) (j : ℕ) :
    E.Bounds (E.history h₀ t F j) (n + j * (1 + 2 * E.κ)) := by
  induction j with
  | zero => exact bounds.mono (Nat.le_add_right _ _)
  | succ j ih =>
    rw [history_succ, Nat.succ_mul, ← Nat.add_assoc]
    exact ih.stage valid

/-- Some stages, and the final vote. -/
theorem guess (bounds : E.Bounds h₀ n) (valid : F.Valid) (t : List Bool) {j : ℕ} (lt : j < E.J) :
    E.Bounds (h₀ ++ (E.guess h₀ t j).trace (oracle F)) (n + E.J * (1 + 2 * E.κ)) := by
  rw [Eve.guess, QueryAlg.trace_bind, ← List.append_assoc, ← history_eq]
  refine ((bounds.history valid t j).poll (w := E.outputPoll h₀ t _) valid E.enough.precision (by simp) rfl).mono ?_
  linarith [Nat.mul_le_mul_right (1 + 2 * E.κ) (Nat.add_one_le_of_lt lt), Nat.zero_le E.κ]

/-- The parties' queries, which come before Eve's. -/
theorem insert (bounds : E.Bounds (h ++ h') n) (valid : F.Valid) {M : H.Alg α} (cost : M.CostsAtMost Query.size E.q)
    (inside : StaysIn M E.arena) : E.Bounds (h ++ (M.trace (oracle F) ++ h')) (n + E.q) := by
  refine ((bounds.askAll valid (inside F valid)).mono (Nat.add_le_add_left (length_asked_le cost) n)).perm ?_
  rw [List.append_assoc]
  exact List.perm_append_comm.append_left h

end Bounds
end Eve
end OneWayActions.Hashing
