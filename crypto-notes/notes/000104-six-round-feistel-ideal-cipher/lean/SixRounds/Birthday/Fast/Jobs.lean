import SixRounds.Birthday.Fast.Simulator
import SixRounds.Birthday.Worlds.Detection

/-!
# The least job that is ready gives the simulator's next move

A job is `Ready` if its candidate passes the test in `Network.advance`. Nothing here assumes that the game has been lucky, or even
that the table is consistent, so the bound on the time holds in every run.
-/

noncomputable section
namespace SixRounds.Birthday
open Classical Cryptography

variable {r : ℕ} {K Tag W X : Type}

/-- The order in which the candidates are listed. -/
def Candidate.Before : Candidate r K X → Candidate r K X → Prop := Prod.Lex (· < ·) (Prod.Lex (· < ·) (·.1 < ·.1))

/-- The order in which `Network.advance` comes to the jobs. -/
def Job.Before : Job r K X → Job r K X → Prop := Prod.Lex (· < ·) (·.1.Before ·.1)

/-- From every nonempty set of jobs, the function picks one that comes first in that order. -/
structure PicksFirst (least : Finset (Job r K X) → Option (Job r K X)) : Prop where
  succeeds : ∀ {S t}, t ∈ S → least S ≠ none
  mem : ∀ {S t}, least S = some t → t ∈ S
  first : ∀ {S t}, least S = some t → ∀ t' ∈ S, ¬t'.Before t

namespace Network
variable (net : Network r K Tag W X) (E : K × Bool × X → X) (T : List (Entry r Tag W))

/-- The list `chains`, with the places of the entries. -/
def candidates : List (Candidate r K X) :=
  (net.both T).zipIdx.flatMap fun e => (net.both T).zipIdx.flatMap fun e' =>
    [false, true].map fun d => (e.2, e'.2, d, net.origin d e.1 e'.1)

/-- The two tests of `advance`. -/
def Passes (check d : Bool) (σ : Vertex r K X) : Prop :=
  if check then net.IsCheck T d σ ∧ 6 ≤ net.reach T d σ + net.reach T (!d) (partner E d σ) else net.Approaching T d σ

/-- The job's chain passes its test, at the length for which the job is responsible. -/
def Ready (t : Job r K X) : Prop := net.Passes E T t.check t.dir t.origin ∧ t.length = min (net.reach T t.dir t.origin) 6

variable {net E T} {B : List (Entry r Tag W)} {M : Memory r Tag W} {c : Candidate r K X} {t : Job r K X} {d : Bool}
  {σ : Vertex r K X}

/-! ## Candidates -/

theorem mem_candidates : c ∈ net.candidates T ↔
    ∃ e e', (net.both T)[c.1]? = some e ∧ (net.both T)[c.2.1]? = some e' ∧ net.origin c.2.2.1 e e' = c.2.2.2 := by
  obtain ⟨i, j, d, σ⟩ := c
  simp only [candidates, List.mem_flatMap, List.mem_map, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨e, he, e', he', _, -, ⟨⟩⟩
    exact ⟨_, _, he, he', rfl⟩
  · rintro ⟨e, e', he, he', rfl⟩
    exact ⟨(e, i), he, (e', j), he', d, by simp, rfl⟩

theorem getElem?_both_append {i : ℕ} {e} (h : (net.both T)[i]? = some e) : (net.both (T ++ B))[i]? = some e := by
  rwa [both_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]

theorem mem_candidates_append (h : c ∈ net.candidates T) : c ∈ net.candidates (T ++ B) :=
  have ⟨e, e', he, he', eq⟩ := mem_candidates.1 h
  mem_candidates.2 ⟨e, e', getElem?_both_append he, getElem?_both_append he', eq⟩

theorem chains_eq_map : net.chains T = (net.candidates T).map (·.2.2) := by
  conv_lhs => rw [chains, ← List.zipIdx_map_fst 0 (net.both T)]
  simp only [candidates, List.map_flatMap, List.flatMap_map]
  rfl

theorem pairwise_candidates : (net.candidates T).Pairwise Candidate.Before := by
  have places : (net.both T).zipIdx.Pairwise (·.2 < ·.2) := by
    rw [← List.pairwise_map, List.zipIdx_map_snd]; exact List.pairwise_lt_range'
  refine List.pairwise_flatMap.2 ⟨fun e _ => List.pairwise_flatMap.2 ⟨by simp [Candidate.Before, Prod.lex_def],
    places.imp fun h => ?_⟩, places.imp fun h => ?_⟩ <;> simp only [List.forall_mem_flatMap, List.forall_mem_map] <;> intros
  exacts [.right _ (.left _ _ h), .left _ _ h]

/-! ## The next move -/

theorem find?_eq_none {check : Bool}
    (idle : ∀ t : Job r K X, t.check = check → t.candidate ∈ net.candidates T → ¬net.Ready E T t) :
    (net.chains T).find? (fun p => net.Passes E T check p.1 p.2) = none := by
  rw [List.find?_eq_none, chains_eq_map, List.forall_mem_map]
  exact fun c hc passes => idle (check, c, min (net.reach T c.2.2.1 c.2.2.2) 6) rfl hc ⟨of_decide_eq_true passes, rfl⟩

variable (net E T) in
/-- The job has a candidate, and no job before it is ready. -/
structure IsNext (t : Job r K X) : Prop where
  mem : t.candidate ∈ net.candidates T
  idle : ∀ t' : Job r K X, t'.Before t → t'.candidate ∈ net.candidates T → ¬net.Ready E T t'

theorem IsNext.find? (h : net.IsNext E T t) (passes : net.Passes E T t.check t.dir t.origin) :
    (net.chains T).find? (fun p => net.Passes E T t.check p.1 p.2) = some (t.dir, t.origin) := by
  obtain ⟨before, after, split⟩ := List.append_of_mem h.mem
  refine List.find?_eq_some_iff_append.2 ⟨decide_eq_true passes, before.map (·.2.2), after.map (·.2.2),
    by rw [chains_eq_map, split, List.map_append]; rfl, List.forall_mem_map.2 fun c hc => ?_⟩
  have earlier := (List.pairwise_append.1 (split ▸ pairwise_candidates)).2.2 c hc _ List.mem_cons_self
  simpa using fun passes => h.idle (t.check, c, min (net.reach T c.2.2.1 c.2.2.2) 6) (.right _ earlier)
    (split ▸ List.mem_append_left _ hc) ⟨passes, rfl⟩

theorem run_advance : (net.advance M).run E =
    match (net.chains M.1).find? (fun p => net.Passes E M.1 false p.1 p.2),
      (net.chains M.1).find? (fun p => net.Passes E M.1 true p.1 p.2) with
    | some (d, σ), _ => draw M (net.point d (net.tip M.1 d σ))
    | none, some (d, σ) => net.finish M d (net.tip M.1 d σ) (net.tip M.1 (!d) (partner E d σ))
    | none, none => M := by
  simp only [advance, Passes, ite_true, Bool.false_eq_true, ite_false]
  cases (net.chains M.1).find? fun p => net.Approaching M.1 p.1 p.2
  · simp only [QueryAlg.run_bind, run_askAll, List.find?_map, List.find?_filter, Function.comp_def, decide_eq_true_eq]
    cases List.find? _ (net.chains M.1) <;> rfl
  · rfl

/-- If no job is ready, the simulator does nothing. -/
theorem run_advance_of_idle (idle : ∀ t : Job r K X, t.candidate ∈ net.candidates M.1 → ¬net.Ready E M.1 t) :
    (net.advance M).run E = M := by
  rw [run_advance, find?_eq_none fun t _ => idle t, find?_eq_none fun t _ => idle t]

theorem IsNext.approach (h : net.IsNext E M.1 t) (kind : t.check = false) (passes : net.Approaching M.1 t.dir t.origin) :
    (net.advance M).run E = draw M (net.point t.dir (net.tip M.1 t.dir t.origin)) := by
  rw [run_advance, ← kind, h.find? (by rwa [kind])]

theorem IsNext.no_approach (h : net.IsNext E T t) (kind : t.check = true) :
    (net.chains T).find? (fun p => net.Passes E T false p.1 p.2) = none :=
  find?_eq_none fun t' kind' => h.idle t' (.left _ _ (show t'.check < t.check by rw [kind, kind']; decide))

theorem IsNext.finish (h : net.IsNext E M.1 t) (kind : t.check = true) (passes : net.Passes E M.1 true t.dir t.origin) :
    (net.advance M).run E =
      net.finish M t.dir (net.tip M.1 t.dir t.origin) (net.tip M.1 (!t.dir) (partner E t.dir t.origin)) := by
  rw [run_advance, h.no_approach kind, ← kind, h.find? (by rwa [kind])]

/-- The simulator makes the query of the next check. -/
theorem IsNext.asked (h : net.IsNext E M.1 t) (kind : t.check = true) (check : net.IsCheck M.1 t.dir t.origin) :
    queryAt t.dir t.origin ∈ (net.advance M).asked E := by
  have idle := h.no_approach kind
  simp only [Passes, Bool.false_eq_true, ite_false] at idle
  simp only [advance, idle, QueryAlg.asked_bind, asked_askAll]
  exact List.mem_append_left _ (List.mem_map_of_mem (a := (t.dir, t.origin))
    (List.mem_filter.2 ⟨chains_eq_map ▸ List.mem_map_of_mem h.mem, decide_eq_true check⟩))

/-- A move adds at most `r` entries. -/
theorem advance_appends (M : Memory r Tag W) : ∃ B, ((net.advance M).run E).1 = M.1 ++ B ∧ B.length ≤ r := by
  have := net.rounds
  rw [run_advance]
  split
  · exact ⟨_, rfl, by simp; omega⟩
  · rename_i d σ _ _
    have := ahead_le d (net.tip M.1 d σ)
    exact ⟨_, rfl, by simp [fill, net.length_solve]; omega⟩
  · exact ⟨[], by simp⟩

/-! ## Jobs that can never become ready -/

/-- A tip stays where it is, or its point has become defined and it moves on. -/
theorem tip_append_cases (net : Network r K Tag W X) (T B : List (Entry r Tag W)) (d : Bool) (σ : Vertex r K X) :
    net.tip (T ++ B) d σ = net.tip T d σ ∨
      net.Open (T ++ B) d (net.tip T d σ) ∧ ahead d (net.tip (T ++ B) d σ) < ahead d (net.tip T d σ) := by
  induction σ using net.chain_induction T d with
  | step σ h ih => rwa [← h.tip_move, ← (h.append (B := B)).tip_move, h.move_append]
  | stop σ h =>
    rw [tip_of_not_open h]
    exact (_root_.em (net.Open (T ++ B) d σ)).symm.imp tip_of_not_open fun o => ⟨o, Nat.lt_of_sub_pos (open_iff.1 o)⟩

theorem ahead_tip_append (net : Network r K Tag W X) (T B : List (Entry r Tag W)) (d : Bool) (σ : Vertex r K X) :
    ahead d (net.tip (T ++ B) d σ) ≤ ahead d (net.tip T d σ) :=
  (net.tip_append_cases T B d σ).elim (fun e => by rw [e]) (·.2.le)

/-- Once a chain has the length that its job expects, only the other half of a check is still worth waiting for. -/
theorem Ready.of_append (h : net.Ready E (T ++ B) t) (long : t.length ≤ net.reach T t.dir t.origin) :
    if t.check then net.IsCheck T t.dir t.origin else net.Approaching T t.dir t.origin := by
  obtain ⟨passes, length⟩ := h
  have := net.ahead_tip_append T B t.dir t.origin
  unfold Passes at passes
  split_ifs at passes ⊢
  · obtain ⟨⟨start, _, four | ⟨_, rising⟩⟩, -⟩ := passes
    · exact ⟨start, by omega, .inl (by omega)⟩
    have three : 3 ≤ net.reach T t.dir t.origin := by omega
    obtain ⟨o, two⟩ := open_of_le three
    exact ⟨start, by omega, .inr ⟨three, (o.move_append ▸ rising).of_append (open_of_le two).1⟩⟩
  · obtain ⟨stop, _, _, room⟩ := passes
    exact ⟨mt Open.append stop, by omega, by omega, room⟩

end Network
end SixRounds.Birthday
