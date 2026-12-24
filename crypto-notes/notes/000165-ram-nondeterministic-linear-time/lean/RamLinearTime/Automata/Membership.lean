import RamLinearTime.Automata.Merging
import RamLinearTime.Programming.Guess
import RamLinearTime.Programming.Lookup

/-! # The reduction of automata is in nondeterministic linear time

The completed automaton may be too large to write down. It is enough to guess which states are reachable and how they are merged, and to
check this against the given transitions. -/

namespace RamLinearTime

namespace IncompleteDFA

/-- The states with a label less than `k` include all the reachable ones, and those with equal labels can be merged. -/
def Labelled (I : IncompleteDFA) (k : ℕ) (label : ℕ → ℕ) : Prop :=
  (I.start < I.states ∧ label I.start < k) ∧
  (∀ e ∈ I.transitions, e.1 < I.states ∧ e.2.1 < I.letters ∧ e.2.2 < I.states ∧ (label e.1 < k → label e.2.2 < k)) ∧
  Determines I.transitions (fun e => (e.1, e.2.1)) (·.2.2) ∧
  Determines I.transitions (fun e => (label e.1, e.2.1)) (fun e => if label e.1 < k then label e.2.2 else 0) ∧
  Determines (List.range I.states) (fun q => (label q, 0)) fun q => if label q < k ∧ q ∈ I.accepting then 1 else 0

variable {I : IncompleteDFA} {k : ℕ} {label : ℕ → ℕ}

theorem ReducesTo.exists_labelled (h : I.ReducesTo k) : ∃ label : ℕ → ℕ, (∀ q, label q ≤ k) ∧
    ∀ label', (∀ q < I.states, label' q = label q) → I.Labelled k label' := by
  classical
  obtain ⟨step, merge, Reachable, completes, start, reachable, accepting, commutes⟩ := h.nonempty_merging
  obtain ⟨A, -, -, first, -, inside⟩ := h
  replace first : I.start < I.states := first ▸ A.start.2
  replace inside (e) (mem : e ∈ I.transitions) : e.1 < I.states ∧ e.2.1 < I.letters ∧ e.2.2 < I.states := by
    obtain ⟨q, a, rfl⟩ := inside e mem
    exact ⟨q.2, a.2, Fin.is_lt _⟩
  refine ⟨fun q => if Reachable q then merge q else k, fun q => by dsimp only; split <;> omega, fun label eq => ?_⟩
  have lt {q} (state : q < I.states) : label q < k ↔ Reachable q := by rw [eq q state]; dsimp only; split <;> simp [*]
  have merged {q q'} (state : q < I.states) (state' : q' < I.states) (h : Reachable q) (h' : Reachable q') :
      label q = label q' ↔ merge q = merge q' := by simp only [eq q state, eq q' state', h, h', ite_true, Fin.val_inj]
  have next {e} (mem : e ∈ I.transitions) (h : Reachable e.1) : Reachable e.2.2 := completes e mem ▸ reachable h (inside e mem).2.1
  refine ⟨⟨first, (lt first).2 start⟩, fun e mem => ?_, fun e mem e' mem' same => ?_, fun e mem e' mem' same => ?_,
    fun q mem q' mem' same => ?_⟩
  · obtain ⟨source, letter, target⟩ := inside e mem
    exact ⟨source, letter, target, fun h => (lt target).2 (next mem ((lt source).1 h))⟩
  all_goals
    obtain ⟨same, letters⟩ := Prod.mk.inj same
    dsimp only
  · rw [← completes e mem, ← completes e' mem', same, letters]
  · obtain ⟨source, letter, target⟩ := inside e mem
    obtain ⟨source', -, target'⟩ := inside e' mem'
    refine ite_congr (by rw [same]) (fun small => ?_) fun _ => rfl
    have h := (lt source).1 (same ▸ small)
    have h' := (lt source').1 small
    rw [merged target target' (next mem h) (next mem' h'), ← completes e mem, ← completes e' mem', ← letters]
    exact commutes h h' ((merged source source' h h').1 same) letter
  · rw [List.mem_range] at mem mem'
    refine if_congr (same ▸ and_congr_right fun small => ?_) rfl rfl
    have h : Reachable q := (lt mem).1 (by omega)
    have h' : Reachable q' := (lt mem').1 (by omega)
    exact accepting h h' ((merged mem mem' h h').1 same)

theorem Labelled.reducesTo (h : I.Labelled k label) : I.ReducesTo k := by
  obtain ⟨⟨start, reached⟩, inside, deterministic, commutes, accepting⟩ := h
  -- Where the class `c` goes by the letter `a`. If no transition says, it goes back to the start.
  choose target small agrees using fun (c : Fin k) (a : ℕ) => show ∃ t : Fin I.states, label t < k ∧
      ∀ e ∈ I.transitions, label e.1 = c ∧ e.2.1 = a → label e.2.2 = label t by
    by_cases given : ∃ e ∈ I.transitions, label e.1 = c ∧ e.2.1 = a
    · obtain ⟨e, mem, eq⟩ := given
      exact ⟨⟨_, (inside e mem).2.2.1⟩, (inside e mem).2.2.2 (eq.1 ▸ c.2), fun e' mem' eq' => by
        simpa [eq, eq'] using commutes e' mem' e mem⟩
    · exact ⟨⟨_, start⟩, reached, fun e mem eq => absurd ⟨e, mem, eq⟩ given⟩
  choose step completes follows using fun q a : ℕ => show ∃ t : Fin I.states,
      (∀ e ∈ I.transitions, e.1 = q ∧ e.2.1 = a → e.2.2 = t) ∧ ∀ c : Fin k, label q = c → label t = label (target c a) by
    by_cases given : ∃ e ∈ I.transitions, e.1 = q ∧ e.2.1 = a
    · obtain ⟨e, mem, rfl, rfl⟩ := given
      exact ⟨⟨_, (inside e mem).2.2.1⟩, fun e' mem' eq => deterministic e' mem' e mem (Prod.ext eq.1 eq.2),
        fun c eq => agrees c _ e mem ⟨eq, rfl⟩⟩
    · exact ⟨target ⟨min (label q) (k - 1), by omega⟩ a, fun e mem eq => absurd ⟨e, mem, eq⟩ given, fun c eq =>
        congrArg (fun c => label (target c a)) (Fin.ext (by dsimp only; omega))⟩
  let A : DFA (Fin I.letters) (Fin I.states) := ⟨fun q a => step q a, ⟨_, start⟩, {q | q.val ∈ I.accepting}⟩
  let B : DFA (Fin I.letters) (Fin k) := ⟨fun c a => ⟨_, small c a⟩, ⟨_, reached⟩, {c | ∃ q < I.states, label q = c.val ∧ q ∈ I.accepting}⟩
  refine ⟨A, B, accepts_eq_of_related (fun q c => label q = c) rfl (fun q c a => follows q a c) fun q c eq => ?_, rfl, fun _ => .rfl,
    fun e mem => ⟨⟨_, (inside e mem).1⟩, ⟨_, (inside e mem).2.1⟩, Prod.ext rfl (Prod.ext rfl (completes _ _ e mem ⟨rfl, rfl⟩))⟩⟩
  refine ⟨fun mem => ⟨q, q.2, eq, mem⟩, fun ⟨q', lt, eq', mem⟩ => ?_⟩
  have same := accepting q (List.mem_range.2 q.2) q' (List.mem_range.2 lt) (by simp [eq, eq'])
  by_contra none
  simp [eq', mem, show q.val ∉ I.accepting from none] at same

/-! ## Reading an input -/

abbrev triple (l : List ℕ) (j : ℕ) : ℕ × ℕ × ℕ := (l.getD (3 * j) 0, l.getD (3 * j + 1) 0, l.getD (3 * j + 2) 0)

/-- The part of the input that lists the transitions. -/
abbrev rest (x : List ℕ) : List ℕ := (x.drop 5).drop (x.getD 4 0)

abbrev decode (x : List ℕ) : IncompleteDFA :=
  ⟨x.getD 1 0, x.getD 2 0, x.getD 3 0, (x.drop 5).take (x.getD 4 0), (List.range ((rest x).length / 3)).map (triple (rest x))⟩

theorem decode_code (I : IncompleteDFA) (k : ℕ) : decode (k :: I.code) = I := by
  have triples (l : List (ℕ × ℕ × ℕ)) {flat} (eq : flat = l.flatMap fun e => [e.1, e.2.1, e.2.2]) :
      (List.range (flat.length / 3)).map (triple flat) = l := by
    induction l generalizing flat with
    | nil => simp [eq]
    | cons e l ih =>
      rw [show flat.length / 3 = (l.flatMap fun e => [e.1, e.2.1, e.2.2]).length / 3 + 1 by
        rw [eq]; exact Nat.add_div_right _ (Nat.succ_pos 2), List.range_succ_eq_map, List.map_cons, List.map_map, eq]
      exact congrArg _ (ih rfl)
  rw [decode, triples I.transitions (by simp [rest, code])]
  simp [code]

end IncompleteDFA

open IncompleteDFA

section
variable {α : Type} {input : α → List ℕ} {x : α → Input} (hx : Listed input (fun a => (x a).length) fun a => (x a).entries)

theorem Input.getD_lt (x : Input) {l : List ℕ} (part : l ⊆ x.entries) (i : ℕ) : l.getD i 0 < x.length := by
  by_cases lt : i < l.length
  · simpa [lt] using x.small _ (part (List.getElem_mem lt))
  · simpa [lt] using Nat.zero_lt_of_lt x.two_le

include hx

theorem decided_wellFormed :
    Decided input (fun a => (x a).length) fun a => (x a).entries = (x a).entries.getD 0 0 :: (decode (x a).entries).code := by
  have index := within_index (input := input) (T := fun a => (x a).length)
  have rows : Listed input (fun a => (x a).length) fun a => (decode (x a).entries).transitions.flatMap fun e => [e.1, e.2.1, e.2.2] := by
    simp only [Listed, List.flatMap_map, triple]
    exact .flatMap 3 (by const_time) (fun _ _ => rfl) (by const_time)
  obtain ⟨y, hy, eq⟩ : ∃ y, Listed input (fun a => (x a).length) y ∧ ∀ a, (x a).entries.getD 0 0 :: (decode (x a).entries).code = y a :=
    ⟨fun a => (x a).entries.getD 0 0 :: (decode (x a).entries).code, by simp only [code]; const_time, fun _ => rfl⟩
  refine ((hx.length.eq hy.length).and (decided_forall (N := fun a => (x a).length) hx.length (.of_le fun _ => le_rfl)
    (fun a i => (x a).entries.getD i 0 = (y a).getD i 0) (by const_time))).congr fun q => ?_
  simp only [eq]
  exact ⟨fun h => by simp [← h], fun ⟨length, h⟩ => List.ext_getElem length fun i lt lt' => by simpa [lt, lt'] using h i lt⟩

theorem decided_labelled (label : α → ℕ → ℕ) (hlabel : (within input fun a => (x a).length).Array fun q => label q.1)
    (small : ∀ a q, label a q < (x a).length) :
    Decided input (fun a => (x a).length) fun a => (decode (x a).entries).Labelled ((x a).entries.getD 0 0) (label a) := by
  let n (a : α) := (x a).length
  let k (a : α) := (x a).entries.getD 0 0
  have hn : Computed input n n := hx.length
  have index := within_index (input := input) (T := n)
  have entry (a i) : (rest (x a).entries).getD i 0 < n a := (x a).getD_lt ((List.drop_sublist ..).trans (List.drop_sublist ..)).subset i
  -- A dictionary tells whether a state accepts.
  have accepts ⦃v : α × ℕ → ℕ⦄ (hv : (within input n).Num v) :
      (within input n).Test fun q => v q ∈ (decode (x q.1).entries).accepting := by
    let l (a : α) := ((x a).entries.drop 5).take ((x a).entries.getD 4 0)
    have hl : Listed input n l := by const_time
    obtain ⟨find, hfind, finds⟩ := exists_lookup (N := fun a => (l a).length) hl.length (.of_le fun a => by simp [l, n])
      (fun a i => (l a).getD i 0) hl.getD hn fun a i _ => ((x a).getD_lt ((List.take_sublist ..).trans (List.drop_sublist ..)).subset i).le
    refine (((hfind hv).lt hl.length).and ((hl.getD (hfind hv)).eq hv)).congr fun q => ?_
    have mem : v q ∈ l q.1 ↔ ∃ i < (l q.1).length, (l q.1).getD i 0 = v q := by
      generalize l q.1 = l, v q = v
      rw [List.mem_iff_getElem]
      exact exists_congr fun i => by by_cases lt : i < l.length <;> simp [lt]
    exact mem.trans ⟨fun ⟨i, lt, eq⟩ => eq ▸ finds q.1 i lt, fun h => ⟨_, h⟩⟩
  have count : Computed input n fun a => (rest (x a).entries).length / 3 := by const_time
  have few : Affords n fun a => (rest (x a).entries).length / 3 := .of_le fun a => by simp [n, Input.length]; omega
  refine .and (by dsimp only; const_time) (.and ?_ (.and ?_ (.and ?_ ?_)))
  · simp only [List.forall_mem_map, List.mem_range]
    exact decided_forall count few (fun a j => let e := triple (rest (x a).entries) j; let I := decode (x a).entries
      e.1 < I.states ∧ e.2.1 < I.letters ∧ e.2.2 < I.states ∧ (label a e.1 < k a → label a e.2.2 < k a))
      (by dsimp only [triple, k]; const_time)
  · refine decided_determines count few (fun a => triple (rest (x a).entries)) (fun _ e => e.1) (fun _ e => e.2.1) (fun _ e => e.2.2) hn
      (fun a _ _ => ⟨entry a _, entry a _⟩) ?_ ?_ ?_ <;> dsimp only [triple] <;> const_time
  · refine decided_determines count few (fun a => triple (rest (x a).entries)) (fun a e => label a e.1) (fun _ e => e.2.1)
      (fun a e => if label a e.1 < k a then label a e.2.2 else 0) hn (fun a _ _ => ⟨small a _, entry a _⟩) ?_ ?_ ?_ <;>
      dsimp only [triple, k] <;> const_time
  · simpa only [List.map_id'] using decided_determines (T := n) (N := fun a => (x a).entries.getD 1 0) (hx.getD (ConstTime.const _ 1))
      (.of_le fun a => ((x a).getD_lt (List.Subset.refl _) 1).le) (fun _ q => q) label (fun _ _ => 0)
      (fun a q => if label a q < k a ∧ q ∈ (decode (x a).entries).accepting then 1 else 0) hn
      (fun a q _ => ⟨small a q, Nat.zero_lt_of_lt (small a q)⟩) (by const_time) (by const_time) (by const_time)

end

theorem automatonReduction_mem_NTIME : AutomatonReduction ∈ NTIME fun n => n := by
  obtain ⟨hx, hr⟩ := (listed_input (fun a : Input × List ℕ => join a.1.entries a.2) fun a => a.1.length).unjoin
  convert mem_NTIME_of_decided (c := 1) (k := 1)
    (R := fun x r => x.entries = x.entries.getD 0 0 :: (decode x.entries).code ∧
      (decode x.entries).Labelled (x.entries.getD 0 0) fun q => r.getD q 0 % x.length)
    ((decided_wellFormed (x := Prod.fst) hx).and (decided_labelled (x := Prod.fst) hx (fun a q => a.2.getD q 0 % a.1.length)
      (by const_time) fun a _ => Nat.mod_lt _ (Nat.zero_lt_of_lt a.1.two_le)))
  refine Set.ext fun x => ⟨fun ⟨I, k, eq, reduces⟩ => ?_, fun ⟨r, _, eq, labelled⟩ => ⟨_, _, eq, labelled.reducesTo⟩⟩
  obtain ⟨label, le, labelled⟩ := reduces.exists_labelled
  have small (q) : label q < x.length := (le q).trans_lt (x.small k (by simp [eq]))
  have states : I.states < x.length := x.small _ (by simp [eq, code])
  have decoded : x.entries.getD 0 0 = k ∧ decode x.entries = I := eq ▸ ⟨rfl, decode_code I k⟩
  refine ⟨(List.range x.length).map label, by simp [strings, small], ?_⟩
  rw [decoded.1, decoded.2]
  exact ⟨eq, labelled _ fun q lt => by simp [lt.trans states, Nat.mod_eq_of_lt (small q)]⟩

end RamLinearTime
