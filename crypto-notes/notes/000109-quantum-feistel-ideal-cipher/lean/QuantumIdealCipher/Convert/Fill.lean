import QuantumIdealCipher.Convert.Views
import QuantumIdealCipher.Chains.Fresh

/-! # Completing a chain without the cipher

From a vertex, walk out to both ends. From a cipher entry, walk in from both ends to the middle. A walk looks up each
round, and draws the next coordinate if the round is missing. This is right because every coordinate beyond the old
chain is fresh. The paper's counterpart is Procedure 12.6. -/

noncomputable section
namespace QuantumIdealCipher.Convert
open Program Complexity Closure
variable {net : Network} {C W V ι : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V}
  {K : Submodule F2 V} {Z : Cycle F} {A : Database net V}

/-- The coordinates of the vertex of a given level, or of the cipher entry if no level is given. -/
def given (net : Network) : Option ℕ → Set ℕ
  | none => {c | c < net.d ∨ net.r ≤ c}
  | some i => {c | i ≤ c ∧ c < i + net.d}

/-- The chain of `Z` in `A` has its cipher entry, or else it has the vertex of the given level. -/
def StartsAt (A : Database net V) (Z : Cycle F) : Option ℕ → Prop
  | none => Z.cipher ∈ A.ciphers
  | some i => Z.VertexIn A.space i ∧ Z.cipher ∉ A.ciphers

/-- The presentation `A` accounts for all that a program knows, if it can look up the entries `R` and its registers hold
`x`. -/
structure Accounts (A : Database net V) (F : Oracle net.roundShape V) (K : Submodule F2 V) (R : Set (net.Round V))
    (x : W → V) : Prop where
  admissible : A.Admissible F
  rounds : A.rounds ⊆ R
  known : K ≤ A.space
  words : ∀ w, x w ∈ A.space

variable [DecidableEq W] {reg : net.Coord → W} {state : (net.Coord → V) → C × (W → V)}
  {slot : ι → Option (net.Round V)} {α : Arc net}

variable (K Z reg state slot α) in
/-- A walk can look up the rounds of the arc `α`, and may draw the coordinates outside it. -/
structure Walkable : Prop where
  missing : ∀ j : Fin net.r, (∀ k, slot k ≠ some (Z.round j)) → ¬ α.HasRound j
  fresh : ∀ c : Fin (net.r + net.d), ¬ α.Has c → ∀ part : Set ℕ, c.val ∈ part →
    Uniform .absent K (state (Z.coordsIn part)).2 (.reg (reg (some c)))

theorem Accounts.walkable (h : Accounts A F K (contents slot) (state 0).2) (varies : Varies state reg)
    (touches : Z.Touches A.space) : Walkable K Z reg state slot (A.chain Z) where
  missing j missing has := (h.rounds ((h.admissible.isChain touches).round j has)).elim missing
  fresh c off part mem := by
    obtain ⟨f, space, marks⟩ := h.admissible.exists_marks touches c.2 off
    refine uniform_iff.2 ⟨f, h.known.trans space, fun w => ?_⟩
    by_cases inLog : ∃ k, reg k = w
    · obtain ⟨_ | k, rfl⟩ := inLog
      · simp [varies.inside, Trace.coordsIn, Form.reg_apply, varies.injective.eq_iff, marks.mask]
      · by_cases same : k = c <;>
          simp [varies.inside, Trace.coordsIn, Form.reg_apply, varies.injective.eq_iff, apply_ite f, marks.x,
            Fin.val_inj, same, mem]
    · rw [varies.outside w (not_exists.1 inLog) _ 0, Form.reg_apply, ite_eq_right (Ne.symm (not_exists.1 inLog _))]
      exact space (h.words w)

variable [Fintype ι] [Coded ι]

/-- Completes the cycle in the registers `reg`. The argument is its key and the level at which to start. -/
def fill (S : Slots net.roundShape C W ι) (reg : net.Coord → W) : Program .absent C W (net.Key × Option ℕ) :=
  (S.walk reg false).call (fun e => (e.1, e.2.elim (0, net.d + 3) (·, net.r))) ;;
  (S.walk reg true).call fun e => (e.1, e.2.elim (2 * net.d + 3, net.r) (0, ·))

variable [Fintype W] {S : Slots net.roundShape C W ι} (varies : Varies state reg)
  (slots : ∀ a, S.entry (state a) = slot) (sound : contents slot ⊆ F.entries)
include varies slots sound

/-- From a cipher entry. The old chain is short or complete, so the two walks meet outside it or need not draw. -/
theorem fill_runs_cipher (h : Walkable K Z reg state slot α)
    (short : α.last + net.r ≤ α.first + (net.d + 3) ∨ α.first.val = 0 ∧ α.last.val = net.r) :
    (fill S reg).Runs .absent K (Z.key, none) (state (Z.coordsIn (given net none))) (state (Z.coordsIn .univ)) := by
  have bounds := net.bounds
  have right (j) : net.far false j = j + net.d := rfl
  have left (j) : net.far true j = j := rfl
  refine Runs.seq (m := state (Z.coordsIn {c | c < 2 * net.d + 3 ∨ net.r ≤ c})) ?_ ?_
  · refine Slots.walk_runs (lo := 0) (hi := net.d + 3) varies slots (fun i _ h => sound ⟨i, h⟩) (by omega)
      (by simp +contextual [given]) ?new ?result fun j _ _ missing part _ => h.fresh ⟨j + net.d, by omega⟩ ?_ part
    case new | result =>
      simp only [given, right, Set.mem_ofPred_eq]
      omega
    have off := h.missing j missing
    show ¬ α.Has (j + net.d)
    omega
  · refine Slots.walk_runs (lo := 2 * net.d + 3) (hi := net.r) varies slots (fun i _ h => sound ⟨i, h⟩) le_rfl
      (by simp +contextual) ?new ?result fun j _ _ missing part _ => h.fresh ⟨j, by omega⟩ ?_ part
    case new | result =>
      simp only [left, Set.mem_ofPred_eq, Set.mem_univ, true_iff]
      omega
    have off := h.missing j missing
    show ¬ α.Has j
    omega

/-- From a vertex of the old chain. -/
theorem fill_runs_vertex (h : Walkable K Z reg state slot α) {i : ℕ} (first : α.first ≤ i) (last : i ≤ α.last) :
    (fill S reg).Runs .absent K (Z.key, some i) (state (Z.coordsIn (given net (some i))))
      (state (Z.coordsIn .univ)) := by
  have bounds := net.bounds
  have right (j) : net.far false j = j + net.d := rfl
  have left (j) : net.far true j = j := rfl
  rw [Z.coordsIn_congr (done := .univ) (done' := {c | c < net.r + net.d}) (by simp)]
  refine Runs.seq (m := state (Z.coordsIn {c | i ≤ c ∧ c < net.r + net.d})) ?_ ?_
  · refine Slots.walk_runs (lo := i) (hi := net.r) varies slots (fun i _ h => sound ⟨i, h⟩) le_rfl
      (fun _ lo hi => ⟨lo, hi⟩) ?new ?result fun j _ _ missing part _ => h.fresh ⟨j + net.d, by omega⟩ ?_ part
    case new | result =>
      simp only [given, right, Set.mem_ofPred_eq]
      omega
    have off := h.missing j missing
    show ¬ α.Has (j + net.d)
    omega
  · refine Slots.walk_runs (lo := 0) (hi := i) varies slots (fun i _ h => sound ⟨i, h⟩) (by omega)
      (fun c lo (_ : c < i + net.d) => ⟨lo, by omega⟩) ?new ?result
      fun j _ _ missing part _ => h.fresh ⟨j, by omega⟩ ?_ part
    case new | result =>
      simp only [left, Set.mem_ofPred_eq]
      omega
    have off := h.missing j missing
    show ¬ α.Has j
    omega

/-- The walks find the cycle if all its entries are in the slots, and also if they start on its chain in a presentation
that accounts for what the program knows. -/
theorem fill_runs {level : Option ℕ} (bound : ∀ i, level = some i → i ≤ net.r)
    (enough : Z ∈ cycles F (contents slot) ∨
      ∃ A : Database net V, Accounts A F K (contents slot) (state 0).2 ∧ StartsAt A Z level) :
    (fill S reg).Runs .absent K (Z.key, level) (state (Z.coordsIn (given net level))) (state (Z.coordsIn .univ)) := by
  have bounds := net.bounds
  rcases enough with complete | ⟨A, accounts, start⟩
  · obtain ⟨α, first, last⟩ : ∃ α : Arc net, α.first.val = 0 ∧ α.last.val = net.r := ⟨⟨0, Fin.last _⟩, rfl, rfl⟩
    have walkable : Walkable K Z reg state slot α :=
      ⟨fun j missing => ((complete j).elim missing).elim, fun c off => by omega⟩
    obtain _ | i := level
    · exact fill_runs_cipher varies slots sound walkable (.inr ⟨first, last⟩)
    · exact fill_runs_vertex varies slots sound walkable (by omega) (last.symm ▸ bound i rfl)
  have admissible := accounts.admissible
  obtain _ | i := level
  · have touches := admissible.touches_of_cipher start
    have chain := admissible.isChain touches
    exact fill_runs_cipher varies slots sound (accounts.walkable varies touches)
      ((chain.cipher start).imp_left chain.short)
  · obtain ⟨vertex, noCipher⟩ := start
    have le := bound i rfl
    have touches : Z.Touches A.space := ⟨i, le, vertex⟩
    have straight := mt (admissible.isChain touches).wraps noCipher
    have first := admissible.has_of_mem touches (c := i) (by omega) (vertex.x _ le_rfl (by omega))
    have last := admissible.has_of_mem touches (c := i + net.d - 1) (by omega) (vertex.x _ (by omega) (by omega))
    exact fill_runs_vertex varies slots sound (accounts.walkable varies touches) (by omega) (by omega)

end QuantumIdealCipher.Convert
