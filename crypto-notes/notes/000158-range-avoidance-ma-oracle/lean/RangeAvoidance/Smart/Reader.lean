import RangeAvoidance.Smart.DecisionTrees
import RangeAvoidance.Oracles.Compile

/-!
# Machines for a black box ask borderline questions

A black box is put into an oracle, and the machine is given the circuit that reads it from there. An oracle gate in one
of its questions is then a probe.
-/

noncomputable section

namespace RangeAvoidance

open Complexity Finset

namespace Smart

variable {N : ℕ}

/-- The oracle that has the bit `k` of `G x` at the strings of length `N + k` that begin with `x`. -/
def oracleFor (G : Str N → Str (N + 1)) : Lang := {l | orZero (G (ofBits N l)) (l.length - N) = 1}

/-- The circuit that reads these bits. -/
def reader (N : ℕ) : OracleInstance :=
  ⟨N, List.ofFn fun k : Fin (N + 1) => .inr (List.range N ++ List.replicate k.val 0), fun k => N + k.val⟩

theorem ptree_reader : PTree enc fun N => enc (reader N) :=
  PTree.node PTree.self (PTree.node (show PTime enc fun N => (reader N).2.1 by unfold reader; ptime)
    (show PTime enc fun N (k : Fin (N + 1)) => N + k.val by ptime))

theorem run_reader (G : Str N → Str (N + 1)) : (reader N).run (oracleFor G) = G := by
  refine funext fun (x : Str N) => funext fun (k : Fin (N + 1)) => ?_
  refine (congrArg (List.getD · (N + k.val) 0) (Compile.exec_ofFn _ (G x) (List.ofFn x) fun i => ?_)).trans
    (by simp [List.getElem?_append_right, Nat.le_of_lt_succ k.2, -List.ofFn_succ])
  have read : ofBits N ((List.range N ++ List.replicate i.val 0).map fun j =>
      decide ((List.ofFn x ++ (List.ofFn (G x)).take i.val).getD j 0 = 1)) = x := funext fun j => by
    simpa [ofBits, List.getElem?_append_left, F2.toBool, -F2.ofBool_toBool] using F2.ofBool_toBool (x j)
  simp only [OracleGate.value, boolIndicator_eq_true, oracleFor, Set.mem_ofPred_eq, read]
  simpa [orZero, i.2] using (F2.eq_ite (G x i)).symm

/-- Each gate probes `G` at most once. -/
theorem local_exec (gates : List OracleGate) (w : List F2) :
    Local gates.length fun G : Str N → Str (N + 1) => Compile.exec (oracleFor G) gates w := by
  induction gates generalizing w with
  | nil => exact fun _ => ⟨[], le_rfl, fun _ _ => rfl⟩
  | cons g gates ih =>
    intro G
    obtain ⟨seen, few, same⟩ := ih (w ++ [g.value (oracleFor G) w]) G
    refine ⟨ofBits N (g.elim (fun _ => []) fun l => l.map fun i => decide (w.getD i 0 = 1)) :: seen,
      Nat.succ_le_succ few, fun G' agree => ?_⟩
    have first : g.value (oracleFor G') w = g.value (oracleFor G) w := by
      have := agree _ List.mem_cons_self
      rcases g with t | l
      · rfl
      · simp only [OracleGate.value, boolIndicator_eq_true, oracleFor, Set.mem_ofPred_eq]
        exact if_congr (iff_of_eq (congrArg (fun y => orZero y _ = 1) this)) rfl rfl
    exact (congrArg (fun c => Compile.exec (oracleFor G') gates (w ++ [c])) first).trans
      (same G' fun x hx => agree x (List.mem_cons_of_mem _ hx))

theorem stable_answer {V : OracleVerifier} {q : ℕ} (short : V.2.2.1.length ≤ q) : Stable (3 * q)
    fun G : Str N → Str (N + 1) => Answer fun τ => (unif (Str V.2.1)).pr (V.Accepts (oracleFor G) τ) := by
  classical
  refine (Stable.question (q := q) (fun τ r G => decide (V.Accepts (oracleFor G) τ r)) fun τ r G => ?_).mono le_rfl
    fun G b answer => by simpa only [decide_eq_true_iff] using answer
  obtain ⟨seen, few, same⟩ := local_exec V.2.2.1 (List.ofFn τ ++ List.ofFn r) G
  exact ⟨seen, few.trans short, fun G' agree =>
    decide_eq_decide.2 (iff_of_eq (congrArg (List.getD · V.2.2.2 0 = 1) (same G' agree)))⟩

variable (M : OracleAlgorithm OracleInstance OracleVerifier Bool (List F2))

/-- The first `k` questions satisfy the promise, and `l` is the list of their answers. -/
def ReadsUpTo (N : ℕ) : ℕ → (Str N → Str (N + 1)) → List Bool → Prop
  | 0, _, l => l = []
  | k + 1, G, l => ∃ l', ReadsUpTo N k G l' ∧ ∃ b,
    Answer (fun τ => (unif _).pr ((M.query (reader N) l').Accepts (oracleFor G) τ)) b ∧ l = l' ++ [b]

variable {M}

theorem ReadsUpTo.length {k : ℕ} {G : Str N → Str (N + 1)} {l : List Bool} (h : ReadsUpTo M N k G l) : l.length = k := by
  induction k generalizing l with
  | zero => exact congrArg List.length h
  | succ k ih =>
    obtain ⟨l, h, b, -, rfl⟩ := h
    simp [ih h]

theorem stable_readsUpTo {q k : ℕ} (small : ∀ l : List Bool, l.length ≤ k → (M.query (reader N) l).2.2.1.length ≤ q) :
    Stable (3 * q * k) (ReadsUpTo M N k) := by
  induction k with
  | zero => exact .const []
  | succ k ih =>
    exact (ih fun l le => small l (by omega)).bind fun _ l smart =>
      (stable_answer (small l (smart.length.trans_le k.le_succ))).bind (n' := 0) fun _ b _ => .const (l ++ [b])

end Smart

open Smart in
/-- Every machine has a black box about which it asks a borderline question, or whose range contains its output. -/
theorem no_smart_reader {M : OracleAlgorithm OracleInstance OracleVerifier Bool (List F2)} (hM : M.IsPolyTime) :
    ∃ (N : ℕ) (G : Str N → Str (N + 1)), ∀ O, (oracleCircuitProblem (oracleFor G)).SolvedBy O → Misses G (M.run O (reader N)) →
      ∃ k < M.rounds (reader N), M.query (reader N) (M.answers O (reader N) k) ∉
        (oracleCircuitProblem (oracleFor G)).yes ∪ (oracleCircuitProblem (oracleFor G)).no := by
  have input := ptree_reader
  have rounds := hM.rounds.call input
  obtain ⟨q, hq, small⟩ := exists_bound_on_lists (fun N l => (M.query (reader N) l).2.2.1.length)
    ((ptime_query hM).substAlong (f := M.query) (fun p : Σ _ : ℕ, List Bool => reader p.1)
      (input.pull Sigma.fst ptree_ext) .var).snd.snd.fst.length
    rounds
  obtain ⟨c, -, le⟩ := PBound.exists_le_poly (t := fun N => N) (((PBound.const 3).mul hq.pbound).mul rounds.pbound) 0
  obtain ⟨N, large⟩ : ∃ N, poly c N + 2 ≤ 2 ^ N := by
    obtain ⟨N, slow, big⟩ := (((tendsto_pow_const_div_const_pow_of_one_lt (c + 1) one_lt_two).eventually
      (gt_mem_nhds one_pos)).and (Filter.eventually_ge_atTop (c + 3))).exists
    have pos : 1 ≤ N ^ c := Nat.one_le_pow _ _ (by omega)
    have lt : N ^ (c + 1) ≤ 2 ^ N := by exact_mod_cast ((div_lt_one (by positivity)).1 slow).le
    exact ⟨N, le_trans (by unfold poly; rw [pow_succ]; nlinarith) lt⟩
  obtain ⟨G, -, defeats⟩ := exists_defeating
    (fun (_ : Fin 1) G y => ∃ l, ReadsUpTo M N (M.rounds (reader N)) G l ∧ y = ofList (N + 1) (M.output (reader N) l))
    (fun _ => (stable_readsUpTo (small N)).bind (n' := 0) fun _ l _ => .const _) univ 0
    (by have := le N; simp; omega)
  refine ⟨N, G, fun O hO ⟨length, misses⟩ => by_contra fun smart => ?_⟩
  have reads (k : ℕ) (hk : k ≤ M.rounds (reader N)) : ReadsUpTo M N k G (M.answers O (reader N) k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      refine ⟨_, ih (by omega), _, ?_, rfl⟩
      rcases not_not.1 fun outside => smart ⟨k, hk, outside⟩ with yes | no
      · exact hO.1 _ yes ▸ yes
      · exact hO.2 _ no ▸ no
  obtain ⟨x, eq⟩ := defeats 0 _ ⟨_, reads _ le_rfl, rfl⟩
  exact misses x (by rw [eq]; exact ofFn_ofList length)

end RangeAvoidance
