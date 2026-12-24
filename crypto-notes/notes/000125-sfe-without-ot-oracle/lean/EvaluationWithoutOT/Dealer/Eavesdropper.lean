import EvaluationWithoutOT.Dealer.Following
import EvaluationWithoutOT.Dealer.FewRecords
import EvaluationWithoutOT.Dealer.Reuse

/-!
# An eavesdropper makes the record (Sections 3.5 and 9.7)

Eve has no view to take a hint from. She starts over after each message, and her hint is the set of words that her
previous pass has opened. That pass depends on the leaks that it used, so she cycles through a small stock of them.
-/

noncomputable section
namespace EvaluationWithoutOT.Dealer
open Finset Shared

/-- Of the `g` leaks, Eve uses `s` pairs. These are enough for a record to forget each leak, up to the error `δ`. -/
structure Stock (N g s : ℕ) (δ : ℝ) : Prop where
  pos : 0 < s
  enough : 2 * s ≤ g
  forgets : √(recordBits N / 2 ^ s) ≤ δ

variable {Δ : ℕ → Dealer} {μ : Law (Tables Addr)} {Msg V : Type} {N g e i n s T : ℕ} {δ : ℝ}

namespace Setting
variable (X : Setting Δ μ Msg N g) {D : Dialogue (Query Request) (Answer (Option Reply)) V Msg} {O₀ : Tables Addr}
  {ω : World Addr V} {σ : Record Msg Observation} {messages : ℕ → List Msg}

/-! ## The passes -/

/-- Eve's first `i` passes, with `s` pairs of leaks. -/
def eve (s : ℕ) : ℕ → Law (List Msg → Algorithm (Record Msg Observation))
  | 0 => .pure fun _ => .ret ⟨[], [], []⟩
  | i + 1 => (eve s i).bind fun a => (unif Bool).bind fun b => X.coins.map fun c l =>
      (a l).bind fun σ => X.replay c (openedWords σ.marks) (groupOf s i b) (l.take i)

theorem eve_asksWithin (s i : ℕ) :
    ∀ a ∈ (X.eve s i).support, ∀ l, (a l).AsksWithin (cheap (services Δ) (replayCost N)) (i * replayCost N) := by
  induction i with
  | zero => simp [eve]
  | succ i ih =>
    simp only [eve, Law.mem_support_bind, Law.mem_support_map, Nat.succ_mul]
    rintro _ ⟨a, ha, b, -, c, -, rfl⟩ l
    exact (ih a ha l).bind fun σ => X.replay_asksWithin

/-- The result of her pass `i`, with the guide `σ` and the leak `e`. -/
def realPass (messages : ℕ → List Msg) (i : ℕ) (σ : Record Msg Observation) (e : ℕ) (O : Tables Addr) :
    Law (Record Msg Observation) :=
  X.coins.map fun c => (X.replay c (openedWords σ.marks) e (messages i)).run (oracle (services Δ) O)

/-- What that result would be if she could compute the imitated record from any hint. -/
def idealPass (messages : ℕ → List Msg) (i : ℕ) (σ : Record Msg Observation) (e : ℕ) (O : Tables Addr) :
    Law (Record Msg Observation) :=
  X.coins.map fun c => X.imitatedRecord c (openedWords σ.marks) e O (messages i)

def idealPasses (s : ℕ) (messages : ℕ → List Msg) (O : Tables Addr) : ℕ → Law (Record Msg Observation) :=
  passes s (X.idealPass messages) ⟨[], [], []⟩ fun _ => O

theorem run_eve (O : Tables Addr) (hi : i ≤ n + 1) :
    ((X.eve s i).map fun a => (a (execution Δ D ω n).messages).run (oracle (services Δ) O)) =
      passes s (X.realPass fun i => (execution Δ D ω i).messages) ⟨[], [], []⟩ (fun _ => O) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [passes, ← ih (by omega)]
    simp only [eve, realPass, Law.bind_map, Law.map_bind, Law.map_map, Cryptography.QueryAlg.run_bind,
      take_messages D ω (Nat.le_of_succ_le_succ hi)]

/-! ## Step 1: the ideal passes have nearly the right law -/

/-- The leak `e` of the next level, in all sessions. This is the paper's `Fₑ`. -/
def leakCells (e : ℕ) : Set (Cell Addr) := {c | ∃ κ sk, c = .data κ sk (.leak (X.level κ) e)}

open Classical in
/-- A pass with the leak `e` reads no other hidden cell. -/
theorem idealPass_piecewise (y : Tables Addr) : X.idealPass messages i σ e ((X.leakCells e).piecewise y O₀) =
    X.idealPass messages i σ e (X.hidden.piecewise y O₀) := by
  have sub : X.leakCells e ⊆ X.hidden := by rintro _ ⟨κ, sk, rfl⟩; exact rfl
  have alike : X.Alike ((X.leakCells e).piecewise y O₀) (X.hidden.piecewise y O₀) :=
    (((X.leakCells e).piecewise_eqOn_compl y O₀).mono (Set.compl_subset_compl.2 sub)).trans (alike_piecewise y)
  refine Law.map_congr _ fun c => alike.record_eq _ fun H sk _ => ?_
  have mem : .data H.κ sk (.leak (X.level H.κ) e) ∈ X.leakCells e := ⟨_, _, rfl⟩
  have leak : session ((X.leakCells e).piecewise y O₀) H.κ sk (.leak (X.level H.κ) e) =
      session (X.hidden.piecewise y O₀) H.κ sk (.leak (X.level H.κ) e) := by simp [session, mem, sub mem]
  simp only [imitated, position_of_hidden (alike.session_eq H.κ sk), backup_of_hidden (alike.session_eq H.κ sk), leak]

/-- By Lemmas 9.5(a) and 9.7, each ideal pass has nearly the law of the real record. -/
theorem close_idealPasses (h₀ : O₀ ∈ μ.support) (stock : Stock N g s δ) (short : ∀ i ≤ n, (messages i).length ≤ N) :
    Close δ ((X.redraw O₀).bind fun O => X.idealPasses s messages O (n + 1)) (X.target O₀ (messages n)) := by
  classical
  have indep := X.source.indep.blocks (fun e y => (X.leakCells e).piecewise y O₀) X.leakCells
    (fun e y y' h => funext fun c => if_ctx_congr .rfl (h c) fun _ => rfl)
    (by rintro e e' _ ⟨κ, sk, rfl⟩ ⟨κ', sk', h⟩; exact (Addr.leak.inj (Cell.data.inj h).2.2).2)
  have close := (reuse stock.pos indep (n := n) (target := fun i => X.target O₀ (messages i))
    (Φ := X.idealPass messages) (fun i _ σ e he => by
      simp only [Law.map_bind, idealPass_piecewise]
      simpa only [Law.map_bind, redraw, idealPass] using X.imitatedRecord_law h₀ (he.trans_le stock.enough) _ _)
    (fun i hi => X.card_target O₀ (short i hi)) ⟨[], [], []⟩).mono stock.forgets
  have same (y i) : passes s (X.idealPass messages) ⟨[], [], []⟩ (fun e => (X.leakCells e).piecewise y O₀) i =
      X.idealPasses s messages (X.hidden.piecewise y O₀) i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [passes, ih]; simp only [idealPasses, passes, idealPass_piecewise]
  rw [Law.map_bind, μ.bind_congr fun y => same y (n + 1)] at close
  rwa [redraw, Law.map_bind]

/-! ## Step 2: the hints are adequate -/

variable (D) in
/-- The result of `i` passes has kept track of the execution. -/
def OnTrack (ω : World Addr V) : ℕ → Record Msg Observation → Prop
  | 0, σ => σ.marks = []
  | i + 1, σ => X.Tracks ω.1 (execution Δ D ω) i σ

variable {X} in
/-- Its opened words are then a hint for the next pass. -/
theorem OnTrack.guides (h : X.OnTrack D ω i σ) :
    X.FewWords (openedWords σ.marks) ∧ ∀ H, X.common (execution Δ D ω i).asked H ⊆ openedWords σ.marks H := by
  cases i with
  | zero =>
    refine ⟨fun H _ => .empty (by simp [show σ.marks = [] from h, openedWords, Marked]), fun H w common => ?_⟩
    obtain ⟨_, _, ⟨⟩, -⟩ := common alice
  | succ i => exact ⟨Tracks.few h, Tracks.guides h⟩

/-- An ideal pass is hardly likelier to lose track than the real record is. -/
theorem pr_not_onTrack (h₀ : ω.1 ∈ μ.support) (stock : Stock N g s δ) (hi : i ≤ N + 1) :
    ((X.redraw ω.1).ex fun O => (X.idealPasses s (fun i => (execution Δ D ω i).messages) O i).pr
      (¬X.OnTrack D ω i ·)) ≤ X.miss D (i - 1) ω + δ := by
  cases i with
  | zero =>
    exact Law.ex_le_const _ fun O => (Law.pr_eq_zero_iff.2 (by simp [idealPasses, passes, OnTrack])).le.trans
      (add_nonneg (Law.pr_nonneg ..) ((Real.sqrt_nonneg _).trans stock.forgets))
  | succ i =>
    exact (X.close_idealPasses (n := i) (messages := fun i => (execution Δ D ω i).messages) h₀ stock
      fun j hj => (D.length_messages _ ω.2 j).trans_le (by omega)).pr_le _

/-! ## Step 3: Eve computes the ideal passes -/

variable {X} in
/-- Her last pass has nearly the law of the real record, jointly with the memories of the parties. -/
theorem Follows.close_eve (h : X.Follows D T δ) (stock : Stock N g s δ) (hn : n ≤ T) : Close ((4 * n + 5) * δ)
    ((X.eve s (n + 1)).bind fun a => D.outcome (μ.map (oracle (services Δ))) n fun s O => (a s.messages).run O)
    (X.joint D n) := by
  have short := hn.trans h.short
  refine (h.close_joint _ _ (ε := fun ω => ∑ i ∈ range (n + 1), ((X.miss D (i - 1) ω + δ) + (X.miss D i ω + δ)) + δ)
    fun ω h₀ => ?_).mono ?_
  · refine Close.trans ?_ (X.close_idealPasses (n := n) (messages := fun i => (execution Δ D ω i).messages) h₀ stock
      fun j hj => (D.length_messages _ ω.2 j).trans_le (by omega))
    simp only [X.run_eve _ le_rfl]
    -- The real passes agree with the ideal ones as long as these keep track.
    refine (close_bind_on_support _ fun O hO =>
      close_passes stock.pos (Good := X.OnTrack D ω) fun i hi σ good e he => by
        obtain ⟨few, guides⟩ := good.guides
        exact close_replay h₀ (alike_of_mem hO) (by omega) (he.trans_le stock.enough) few guides).mono ?_
    simp only [Law.ex_sum, Law.ex_add]
    refine sum_le_sum fun i hi => ?_
    rw [mem_range] at hi
    exact add_le_add (X.pr_not_onTrack h₀ stock (by omega)) (X.pr_not_onTrack (i := i + 1) h₀ stock (by omega))
  · simp only [Law.ex_add, Law.ex_sum, Law.ex_const]
    calc _ ≤ ∑ _i ∈ range (n + 1), 4 * δ + δ := add_le_add (sum_le_sum fun i hi => by
            rw [mem_range] at hi
            linarith [h.ex_miss_le (i := i) (by omega), h.ex_miss_le (i := i - 1) (by omega)]) le_rfl
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

end Setting

/-! ## The parameters -/

/-- For `T` moves, each pass may have the error `1 / (precision T + 1)`. -/
def precision (T : ℕ) : ℕ := (4 * T + 6) * (T + 1)

/-- A bound on Eve's work, which also exceeds the number of bits in a record by far. She uses `log₂` of this many pairs
of leaks. -/
def eveCost (T N : ℕ) : ℕ := N + (T + 1) * replayCost N + 2 * (recordBits N * (precision T + 1) ^ 2) + 2

theorem polyBounded_precision : PolyBounded precision := by unfold precision; fun_prop

theorem le_eveCost (T N : ℕ) : N ≤ eveCost T N := by unfold eveCost; omega

theorem polyBounded_eveCost {N : ℕ → ℕ} (h : PolyBounded N) : PolyBounded fun T => eveCost T (N T) := by
  unfold eveCost replayCost lookCost wordBound recordBits precision
  fun_prop

theorem stock_eveCost (T N : ℕ) :
    Stock N (2 * Nat.log 2 (eveCost T N)) (Nat.log 2 (eveCost T N)) (1 / (precision T + 1)) := by
  have large : 2 * (recordBits N * (precision T + 1) ^ 2) + 2 ≤ eveCost T N := by unfold eveCost; omega
  have log := Nat.lt_pow_succ_log_self (b := 2) (by omega) (eveCost T N)
  refine ⟨Nat.le_log_of_pow_le (by omega) (by omega), le_rfl, ?_⟩
  rw [Real.sqrt_le_left (by positivity), div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast (by omega : recordBits N * (precision T + 1) ^ 2 ≤ 2 ^ Nat.log 2 (eveCost T N))

theorem Followable.finalRecord {ok : Set (Query Request)}
    (h : Followable Δ μ ok T N (2 * Nat.log 2 (eveCost T N)) (1 / (precision T + 1))) :
    HasFinalRecord (μ.map (oracle (services Δ))) ok T (cheap (services Δ) (eveCost T N)) (eveCost T N) := by
  intro V Msg D asks n hn
  obtain ⟨X, follows⟩ := h V Msg D asks
  obtain ⟨ideal, indep, close⟩ := follows.indep n hn
  have cost {k} (hk : k ≤ T + 1) : k * replayCost N ≤ eveCost T N :=
    (Nat.mul_le_mul_right _ hk).trans (by unfold eveCost; omega)
  refine ⟨_, X.eve (Nat.log 2 (eveCost T N)) (n + 1), fun a ha l => ?_, ideal, indep,
    ((follows.close_eve (stock_eveCost T N) hn).trans close).mono ?_⟩
  · exact (X.eve_asksWithin _ _ a ha l).mono (fun q h => Nat.le_trans h (by simpa using cost (k := 1) (by omega)))
      (cost (by omega))
  · have hn : (n : ℝ) ≤ T := Nat.cast_le.2 hn
    rw [mul_one_div, ← add_div, div_le_div_iff₀ (by positivity) (by positivity), precision]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) T]

end EvaluationWithoutOT.Dealer
