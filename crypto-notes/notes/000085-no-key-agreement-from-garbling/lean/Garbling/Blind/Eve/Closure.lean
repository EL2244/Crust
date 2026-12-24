import Garbling.Blind.Eve.Unguessable
import Garbling.Blind.Sums

/-!
# Few queries are hidden from a careful eavesdropper (Lemma A.25)

Call Eve *careful* if she has the oracle run each circuit on at most one input, and never a circuit that she has garbled
herself. Unless somebody guesses, every such circuit was garbled by a party or in an earlier run, and the run costs a
quarter of that query. So all the runs together make at most `n` queries, however long she goes on.

These queries and those of the real execution form the *closure*, which takes the place of the paper's set `𝒦ᵢ`.
-/

noncomputable section
namespace Garbling.Blind.Eve
open Cryptography Classical

/-- The garbled pairs that are evaluated in a list of queries. -/
def evaluated (l : List EveQuery) : List GarbledPair := l.filterMap fun | .ask (.eval e) => some e | _ => none

@[simp] theorem mem_evaluated {l : List EveQuery} {e : GarbledPair} : e ∈ evaluated l ↔ .ask (.eval e) ∈ l := by
  refine List.mem_filterMap.trans ⟨fun ⟨Q, mem, h⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
  split at h <;> cases h
  exact mem

@[simp] theorem evaluated_append (l l' : List EveQuery) : evaluated (l ++ l') = evaluated l ++ evaluated l' :=
  List.filterMap_append

/-- If `e` is valid for a circuit, then that circuit is large, and the queries `l` neither garble it nor evaluate it on
another input. -/
def Unknown (x : ℕ) (H : Table) (l : List EveQuery) (e : GarbledPair) : Prop :=
  ∀ z, e.ValidFor H z →
    e.shape.Large x ∧ .ask (.garble z) ∉ l ∧ ∀ e', .ask (.eval e') ∈ l → e'.ValidFor H z → e' = e

/-- Only unknown garbled pairs are evaluated. -/
inductive Careful (x : ℕ) (H : Table) : List EveQuery → Prop
  | nil : Careful x H []
  | snoc {l Q} : Careful x H l → (∀ e, Q = .ask (.eval e) → Unknown x H l e) → Careful x H (l ++ [Q])

variable {F : Format} {x n : ℕ} {H : Table} {l l' : List EveQuery} {real : List Query}

theorem Careful.append (h : Careful x H l) (plain : ∀ e, .ask (.eval e) ∉ l') : Careful x H (l ++ l') := by
  induction l' generalizing l with
  | nil => simpa using h
  | cons Q l' ih =>
    simpa using ih (h.snoc (Q := Q) fun e eq => (plain e (eq ▸ .head _)).elim) fun e mem => plain e (.tail _ mem)

/-- The valid garbled pairs that Eve has had the oracle evaluate. -/
def hits (H : Table) (l : List EveQuery) : Finset GarbledPair :=
  (evaluated l).toFinset.filter fun e => ∃ z, e.ValidFor H z

theorem mem_hits {e : GarbledPair} : e ∈ hits H l ↔ .ask (.eval e) ∈ l ∧ ∃ z, e.ValidFor H z := by simp [hits]

theorem hits_mono (sub : l ⊆ l') : hits H l ⊆ hits H l' := fun _ h => mem_hits.2 ((mem_hits.1 h).imp_left (sub ·))

/-- The direct and hidden queries of the real execution, and the hidden queries of Eve's evaluations. -/
def closure (F : Format) (H : Table) (real : List Query) (l : List EveQuery) : Finset Query :=
  (real.toFinset.biUnion fun q => insert q (hidden F H q)) ∪ (hits H l).biUnion fun e => hidden F H (.eval e)

theorem closure_mono (sub : hits H l ⊆ hits H l') : closure F H real l ⊆ closure F H real l' :=
  Finset.union_subset_union_right (Finset.biUnion_subset_biUnion_of_subset_left _ sub)

theorem hidden_subset_closure {e : GarbledPair} (h : .ask (.eval e) ∈ l) :
    hidden F H (.eval e) ⊆ closure F H real l := by
  refine fun q hq => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, mem_hits.2 ⟨h, ?_⟩, hq⟩)
  cases hz : first (e.ValidFor H) with
  | none => simp [hidden, hz] at hq
  | some z => exact ⟨z, of_first_eq_some hz⟩

/-- Every circuit that the oracle runs for Eve was garbled by a query of the closure, and is run on only one input. -/
theorem Careful.charged (h : Careful x H l) (honest : ¬Guesses F x H ∅ (real.map .ask ++ l)) {e : GarbledPair}
    {z : LabeledCircuit} (mem : .ask (.eval e) ∈ l) (valid : e.ValidFor H z) :
    .garble z ∈ closure F H real l ∧ ∀ e', .ask (.eval e') ∈ l → e'.ValidFor H z → e' = e := by
  induction h with
  | nil => cases mem
  | @snoc l Q _ unknown ih =>
    have grows : closure F H real l ⊆ closure F H real (l ++ [Q]) :=
      closure_mono (hits_mono (List.subset_append_left _ _))
    simp only [List.mem_append, List.mem_singleton] at mem ⊢
    rcases mem with old | rfl
    · have := ih (fun ⟨b, e, z, pre, h⟩ => honest ⟨b, e, z, pre.trans (by simp), h⟩) old
      exact ⟨grows this.1, fun e' mem valid' => mem.elim (this.2 e' · valid')
        fun eq => ((unknown e' eq.symm z valid').2.2 e old valid).symm⟩
    obtain ⟨large, notHers, once⟩ := unknown e rfl z valid
    refine ⟨grows (by_contra fun out => ?_), fun e' mem valid' => mem.elim (once e' · valid') (by simp)⟩
    -- Eve has not garbled the circuit herself. If no query of the closure has either, then she has guessed it.
    refine honest ⟨real.map .ask ++ l, e, z, by simp, large, valid, by simp, fun q mem touch => ?_⟩
    rcases List.mem_append.1 mem with mem | mem
    · exact out (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨q, by simpa using mem, touch⟩))
    rcases Finset.mem_insert.1 touch with rfl | touch
    · exact notHers mem
    cases q with
    | eval e' => exact out (hidden_subset_closure mem touch)
    | _ => simp [hidden] at touch

/-! ## The count -/

/-- The hidden queries of a query have at most a quarter of its length. -/
theorem cost_hidden (F : Format) (H : Table) (q : Query) : 4 * ∑ p ∈ hidden F H q, p.length ≤ q.length := by
  cases q with
  | eval e =>
    cases hz : first (e.ValidFor H) with
    | none => simp [hidden, hz]
    | some z =>
      have valid : e.ValidFor H z := of_first_eq_some hz
      rw [hidden, hz, valid.length_eq]
      exact Nat.mul_le_mul_left 4 ((sum_toFinset_le _ _).trans ((F.start_cost z e).sum_le H))
  | _ => simp [hidden]

/-- The length of the closure is at most `5 / 4` of that of the parties' queries, plus a quarter of that of Eve's valid
evaluations. -/
theorem cost_closure (F : Format) (H : Table) (real : List Query) (l : List EveQuery) :
    4 * ∑ q ∈ closure F H real l, q.length ≤
      5 * (real.map Query.length).sum + ∑ e ∈ hits H l, (Query.eval e).length := by
  have parties (q : Query) : 4 * ∑ p ∈ insert q (hidden F H q), p.length ≤ 5 * q.length := by
    grw [Finset.insert_eq, sum_union_le, Finset.sum_singleton, mul_add, cost_hidden]
    omega
  grw [closure, sum_union_le, sum_biUnion_le, sum_biUnion_le, ← sum_toFinset_le]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun q _ => parties q) (Finset.sum_le_sum fun e _ => cost_hidden F H _)

/-- Each of Eve's valid evaluations is charged to a different garbling in the closure, which has the same length. -/
theorem Careful.cost_hits (h : Careful x H l) (honest : ¬Guesses F x H ∅ (real.map .ask ++ l)) :
    ∑ e ∈ hits H l, (Query.eval e).length ≤ ∑ q ∈ closure F H real l, q.length := by
  have (e) (he : e ∈ hits H l) :
      ∃ q ∈ closure F H real l, q.length = (Query.eval e).length ∧ ∃ z, q = .garble z ∧ e.ValidFor H z :=
    have ⟨mem, z, valid⟩ := mem_hits.1 he
    ⟨_, (h.charged honest mem valid).1, valid.length_eq.symm, z, rfl, valid⟩
  have _ : Nonempty Query := ⟨.hash []⟩
  choose! garbler inside length valid using this
  rw [← Finset.sum_congr rfl length, ← Finset.sum_image (f := Query.length) (g := garbler) fun e he e' he' eq => ?_]
  · exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 inside)
  obtain ⟨z, hz, v⟩ := valid e he
  obtain ⟨z', hz', v'⟩ := valid e' he'
  cases hz.symm.trans (eq.trans hz')
  exact (h.charged honest (mem_hits.1 he').1 v').2 e (mem_hits.1 he).1 v

/-- **Lemma A.25.** The closure has at most `n` queries, and Eve evaluates at most `n` valid garbled pairs. -/
theorem Careful.card_le (h : Careful x H l) (honest : ¬Guesses F x H ∅ (real.map .ask ++ l))
    (cheap : (real.map Query.length).sum ≤ 2 * n) : (closure F H real l).card ≤ n ∧ (hits H l).card ≤ n := by
  have four {ι : Type} (s : Finset ι) (q : ι → Query) : s.card * 4 ≤ ∑ i ∈ s, (q i).length :=
    s.card_nsmul_le_sum _ 4 fun i _ => (q i).four_le_length
  have := cost_closure F H real l
  have := h.cost_hits honest
  have := four (closure F H real l) fun q => q
  have := four (hits H l) .eval
  omega

end Garbling.Blind.Eve
