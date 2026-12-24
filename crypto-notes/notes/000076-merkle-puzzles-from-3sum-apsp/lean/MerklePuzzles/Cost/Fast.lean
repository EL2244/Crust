import MerklePuzzles.Cost.Tables

/-!
# Maps of cost `n ^ (a + o(1))`

A fast map is put together from local steps, batches of calls, tallies by key, and loops of `n ^ o(1)` rounds.
-/

noncomputable section
namespace MerklePuzzles
open Words

variable [Scale] [Model] {I J K X Y Z : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Stored (Y N)] [∀ N, Stored (Z N)]
  {a b c s t : ℝ}

/-- The model computes `f` at the cost `n ^ (a + o(1))`. -/
structure Fast (a : ℝ) (f : ∀ N, X N → Y N) : Prop where
  input : Sized X a
  output : Sized Y a
  routine : ∃ F, Runs a F ∧ ∀ N x, F N (word x) = word (f N x)

omit [Scale] [Model] in
theorem Words.take_eq_self {m : ℕ} {x : Words} (zero : ∀ i, m ≤ i → x i = 0) : take m x = x :=
  funext fun i => by
    by_cases lt : i < m
    · exact ite_eq_left lt
    · exact (ite_eq_right lt).trans (zero i (not_lt.1 lt)).symm

variable {f : ∀ N, X N → Y N}

theorem Local.fast (h : Local f) (input : Sized X a) (output : Sized Y a) : Fast a f :=
  let ⟨_, lazy, spec⟩ := h
  let ⟨_, w, zero⟩ := input.width
  let ⟨_, w', zero'⟩ := output.width
  ⟨input, output, _, (lazy.known w w').runs, fun N x => by rw [take_eq_self (zero N x), spec, take_eq_self (zero' N _)]⟩

namespace Fast

/-- A local map costs no more than the sizes of its input and output. -/
theorem of_local [hX : Sized X s] [hY : Sized Y t] (h : Local f := by locality) (le : max s t ≤ a := by exponents) :
    Fast a f :=
  h.fast (hX.mono ((le_max_left ..).trans le)) (hY.mono ((le_max_right ..).trans le))

/-- A map of cost `n ^ o(1)` is local. -/
theorem toLocal (h : Fast 0 f) : Local f :=
  let ⟨_, runs, spec⟩ := h.routine
  let ⟨_, w, zero⟩ := h.input.width
  let ⟨_, w', zero'⟩ := h.output.width
  ⟨_, .of_runs runs (w.add w'), fun N x => by
    rw [take_eq_self (x := word x) fun i le => zero N x i (by omega), spec,
      take_eq_self fun i le => zero' N _ i (by omega)]⟩

theorem nonneg (h : Fast a f) : 0 ≤ a := h.input.nonneg

theorem mono (h : Fast a f) (le : a ≤ b := by exponents) : Fast b f :=
  let ⟨F, runs, spec⟩ := h.routine
  ⟨h.input.mono le, h.output.mono le, F, Model.mono runs le, spec⟩

theorem of_eq {g : ∀ N, X N → Y N} (h : Fast a f) (eq : ∀ N x, f N x = g N x) : Fast a g := by
  rwa [show f = g from funext fun N => funext (eq N)] at h

theorem comp {g : ∀ N, Y N → Z N} (hg : Fast a g) (hf : Fast a f) : Fast a fun N x => g N (f N x) :=
  let ⟨_, runs, spec⟩ := hf.routine
  let ⟨_, runs', spec'⟩ := hg.routine
  ⟨hf.input, hg.output, _, Model.comp runs runs', fun N x => by rw [spec, spec']⟩

theorem pair {g : ∀ N, X N → Z N} (hf : Fast a f) (hg : Fast a g) : Fast a fun N x => (f N x, g N x) := by
  obtain ⟨F, runs, spec⟩ := hf.routine
  obtain ⟨G, runs', spec'⟩ := hg.routine
  obtain ⟨m, w, zero⟩ := (hf.output.prod hg.output).width
  have half := w.index.op_const .div 2
  have both : Known a m fun N x => interleave (F N x) (G N x) :=
    ((w.index.mod (.param w (Model.const 2))).branch ((w.known runs).lookup half) ((w.known runs').lookup half)).of_eq
      fun N x i lt => by simp [interleave, take, Op.eval, show i / 2 < m N by omega]
  exact ⟨hf.input, hf.output.prod hg.output, _, both.runs, fun N x => by
    rw [spec, spec']; exact take_eq_self (zero N (f N x, g N x))⟩

/-- Keep the input along with the result. -/
theorem keep (hf : Fast a f) : Fast a fun N x => (x, f N x) := (Local.id.fast hf.input hf.input).pair hf

/-- Follow `f` by a local step, which sees both the input and the result. -/
theorem step (hf : Fast a f) (g : ∀ N, X N → Y N → Z N) [hZ : Sized Z t]
    (h : Local fun N (p : X N × Y N) => g N p.1 p.2 := by locality) (le : t ≤ a := by exponents) :
    Fast a fun N x => g N x (f N x) :=
  (h.fast hf.keep.output (hZ.mono le)).comp hf.keep

/-! ## Loops -/

/-- A loop of `n ^ o(1)` rounds that runs through the states `state N x 0`, `state N x 1`, …, whose words stay short. -/
theorem loop_of_bound (T : ℕ → ℕ) [rounds : Param T] [small : Small T] (state : ∀ N, X N → ℕ → Y N)
    {next : ∀ N, X N × ℕ × Y N → Y N} (start : Fast a fun N x => state N x 0) (h : Fast a next)
    (spec : ∀ N x, ∀ t < T N, next N (x, t, state N x t) = state N x (t + 1))
    {B : ℕ → ℕ} (poly : Poly B) (short : ∀ N x, ∀ t ≤ T N, ∀ i, word (state N x t) i ≤ B N) :
    Fast a fun N x => state N x (T N) := by
  have first : Fast a fun N x => (x, 0, state N x 0) :=
    start.step (hZ := h.input) (fun _ x y => (x, 0, y)) (le := le_rfl)
  have round : Fast a fun N (p : X N × ℕ × Y N) => (p.1, p.2.1 + 1, next N p) :=
    h.step (hZ := h.input) (fun _ p y => (p.1, p.2.1 + 1, y)) (le := le_rfl)
  suffices Fast a fun N x => (x, T N, state N x (T N)) from (Local.id.snd.snd.fast h.input h.output).comp this
  obtain ⟨F, runs, specF⟩ := first.routine
  obtain ⟨G, runs', specG⟩ := round.routine
  obtain ⟨m, w, zero⟩ := h.input.width
  obtain ⟨c, bound⟩ := (poly.add rounds.poly).exists_lt_pow
  -- Cap every word after each round. On the states of the loop this changes nothing.
  have cap : Param fun N => (scale N + 2) ^ c := inferInstance
  have limit := w.input.op .add ((Known.param w cap.runs).op .sub w.input)
  have capped : Known a m fun N x i => min (G N x i) (max (x i) ((scale N + 2) ^ c)) :=
    ((w.known runs').op .sub ((w.known runs').op .sub limit)).of_eq fun N x i _ => by simp only [Op.eval]; omega
  refine ⟨first.input, first.output, _, Model.iterate rounds.runs small.grows runs capped.runs cap.poly
    (fun N x i => by unfold take; split_ifs; exacts [min_le_right .., Nat.zero_le _]), fun N x => ?_⟩
  suffices ∀ t ≤ T N, (fun x => take (m N) fun i => min (G N x i) (max (x i) ((scale N + 2) ^ c)))^[t] (F N (word x)) =
    word (x, t, state N x t) from this _ le_rfl
  intro t le
  induction t with
  | zero => exact specF N x
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (by omega), specG, spec N x t le]
    refine (congrArg _ (funext fun i => min_eq_left ?_)).trans (take_eq_self (zero N _))
    have := short N x (t + 1) le (i / 2 / 2)
    have := bound N
    show (if i % 2 = 0 then word x (i / 2) else if i / 2 % 2 = 0 then (if i / 2 / 2 = 0 then t + 1 else 0)
      else word (state N x (t + 1)) (i / 2 / 2)) ≤ max (if i % 2 = 0 then word x (i / 2) else _) _
    split_ifs <;> omega

/-- The same when the type of the states shows that their words are short. -/
theorem loop (T : ℕ → ℕ) [Param T] [Small T] [short : Short Y] (state : ∀ N, X N → ℕ → Y N)
    {next : ∀ N, X N × ℕ × Y N → Y N} (start : Fast a fun N x => state N x 0) (h : Fast a next)
    (spec : ∀ N x, ∀ t < T N, next N (x, t, state N x t) = state N x (t + 1)) : Fast a fun N x => state N x (T N) :=
  let ⟨_, poly, le⟩ := short.bound
  loop_of_bound T state start h spec poly fun N _ _ _ => le N _

/-! ## Batches and tallies -/

variable [∀ N, Stored (I N)] [∀ N, Numbered (I N)] [Index I] [∀ N, Stored (J N)] [∀ N, Numbered (J N)] [Index J]
  [∀ N, Stored (K N)] [∀ N, Numbered (K N)] [Index K]

/-- `n ^ c` calls of cost `n ^ b` each. -/
theorem batch [j : Count J c] (h : Fast b f) : Fast (c + b) fun N (x : J N → X N) j => f N (x j) := by
  obtain ⟨F, runs, spec⟩ := h.routine
  refine ⟨Sized.table (h := h.input), Sized.table (h := h.output), _,
    Model.batch (Index.param (J := J)).runs j.grows runs, fun N x => funext fun k => ?_⟩
  rw [word_table fun j => f N (x j), Words.batch]
  by_cases pos : 0 < count (J N)
  · rw [ite_eq_right pos.ne', dite_eq_left pos, ← spec]
    exact congrArg (F N · _) (funext fun l => by rw [← word_entry, Equiv.apply_symm_apply])
  · rw [ite_eq_left (by omega), dite_eq_right pos]

/-- Call `g` on every entry of a table. -/
theorem each {u : ∀ N, X N → J N → Y N} {g : ∀ N, Y N → Z N} [Count J c] (hu : Fast a u) (h : Fast b g)
    (le : c + b ≤ a := by exponents) : Fast a fun N x j => g N (u N x j) :=
  ((h.batch (J := J)).mono le).comp hu

private theorem join {m : ℕ → ℕ} (w : Width m a) {key value query : ∀ N, X N → ℕ → ℕ}
    (hk : Fast a fun N x (i : Fin (m N)) => key N x i.val) (hv : Fast a fun N x (i : Fin (m N)) => value N x i.val)
    (hq : Fast a fun N x (i : Fin (m N)) => query N x i.val) :
    Fast a fun N x (i : Fin (m N)) => ∑ k ∈ Finset.range (m N), if key N x k = query N x i then value N x k else 0 := by
  obtain ⟨_, runsK, specK⟩ := hk.routine
  obtain ⟨_, runsV, specV⟩ := hv.routine
  obtain ⟨_, runsQ, specQ⟩ := hq.routine
  refine ⟨hk.input, hk.output, _, Model.join w.runs w.grows runsK runsV runsQ, fun N x => ?_⟩
  rw [specK, specV, specQ, word_array, word_array, word_array,
    word_array _ fun i => ∑ k ∈ Finset.range (m N), if key N x k = query N x i then value N x k else 0]
  funext i
  refine ite_congr rfl (fun lt => Finset.sum_congr rfl fun k hk => ?_) fun _ => rfl
  simp only [take, lt, Finset.mem_range.1 hk, ite_true]

/-- **Fact 8.5.** For each query, the total value of the records that have it as their key. The cost is the number of
records plus the number of queries. -/
theorem tally [∀ N, Fintype (I N)] [∀ N, DecidableEq (K N)] [records : Count I b] [queries : Count J c]
    {key : ∀ N, X N → I N → K N} {value : ∀ N, X N → I N → ℕ} {query : ∀ N, X N → J N → K N}
    (hk : Fast a key) (hv : Fast a value) (hq : Fast a query) (le : max b c ≤ a := by exponents) :
    Fast a fun N x j => ∑ i, if key N x i = query N x j then value N x i else 0 := by
  have w : Width (fun N => count (I N) + count (J N)) a :=
    ⟨Param.runs, (Grows.add (hf := records.grows) (hg := queries.grows)).mono le⟩
  have padded : Sized (fun N => Fin (count (I N) + count (J N)) → ℕ) a :=
    (Sized.table (J := fun N => Fin (count (I N) + count (J N))) (X := fun _ => ℕ) (j := ⟨w.grows⟩)).mono
      (add_zero a).le
  have keys := hk.step (hZ := padded) fun N _ key (k : Fin (count (I N) + count (J N))) =>
    if h : k.val < count (I N) then (number (key (number.symm ⟨k, h⟩))).val else 0
  have values := hv.step (hZ := padded) fun N _ value (k : Fin (count (I N) + count (J N))) =>
    if h : k.val < count (I N) then value (number.symm ⟨k, h⟩) else 0
  have questions := hq.step (hZ := padded) fun N _ query (k : Fin (count (I N) + count (J N))) =>
    if h : k.val < count (J N) then (number (query (number.symm ⟨k, h⟩))).val else 0
  have totals := join w
    (key := fun N x k => if h : k < count (I N) then (number (key N x (number.symm ⟨k, h⟩))).val else 0)
    (value := fun N x k => if h : k < count (I N) then value N x (number.symm ⟨k, h⟩) else 0)
    (query := fun N x k => if h : k < count (J N) then (number (query N x (number.symm ⟨k, h⟩))).val else 0)
    keys values questions
  refine (totals.step (fun N _ total (j : J N) => total ⟨number j, by omega⟩)).of_eq fun N x => funext fun j => ?_
  rw [Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range (count (J N))) fun k _ => by simp, add_zero,
    Finset.sum_range, ← Equiv.sum_comp (number (J := I N))]
  exact Finset.sum_congr rfl fun i _ => by simp [Fin.val_inj]

/-- The sum of a table. -/
theorem total [∀ N, Fintype (I N)] [Count I b] : Fast b fun N (u : I N → ℕ) => ∑ i, u i :=
  have := Count.nonneg I
  ((tally (a := b) (X := fun N => I N → ℕ) (I := I) (J := fun _ => Unit) (K := fun _ => Unit) (key := fun _ _ _ => ())
    (value := fun _ u => u) (query := fun _ _ _ => ()) of_local of_local of_local).step
    fun _ _ total => total ()).of_eq fun _ _ => by simp

end Fast

end MerklePuzzles
