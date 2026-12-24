import CircuitBounds.Masking.Records
import CircuitBounds.Masking.Wires
/-!
# A wire that avoids an index reads one cell (Lemma 11.4)

Fix the keys of all indices but `i`. Every round other than round `i` is then a known shift followed by a known mask. So an
entry before round `i` is a function of one copy of the source, and an entry after round `i` is a function of one entry of
the last row, which the tag and the content of one cell give.
-/
noncomputable section
namespace CircuitBounds.Masking
open Switching
variable {n q m : ℕ} {U : SeededCircuit n} {Key : Type}

/-! ## The free cells -/

/-- The free cell of a node holds the true values that arrive there, and its constraint is that of the node. -/
def nodeCell (f : Input n → Bool) (α : Input n) (a : Fin U.size) : FreeCell (U.tau f) where
  content y e := (carried U a.castSucc e).value α (U.value f y α)
  constraint := U.constraint f α a
  implied := U.oneImplies_constraint f α a
  questions := [.gate a, U.circuit.arg a 0, U.circuit.arg a 1].map fun b => (U.nodeValue_isAtomic f α b).choose
  few := by simp
  determined y y' same := by
    have answer (b) := (U.nodeValue_isAtomic f α b).choose_spec
    simp only [List.forall_mem_map, List.forall_mem_cons, answer] at same
    obtain ⟨self, first, second, -⟩ := same
    have args : ∀ e, (U.circuit.arg a e).value α (U.value f y α) = (U.circuit.arg a e).value α (U.value f y' α) :=
      Fin.forall_fin_two.2 ⟨first, second⟩
    refine ⟨funext fun e => ?_, ?_⟩
    · rw [carried, Fin.lastCases_castSucc]
      split
      exacts [self, args e]
    · simp only [SeededCircuit.constraint, Circuit.CorrectAt, args, show U.value f y α a = U.value f y' α a from self]

/-- In the block of the sink nothing is really free: the cell at its unused pointer holds its decoys. -/
def Strings.freeCell (R : Strings U q m) (f : Input n → Bool) (b : Input n × Site U) : FreeCell (U.tau f) :=
  Fin.lastCases (motive := fun _ => FreeCell (U.tau f)) (.fixed (R.content b.1 (sink U) (R.pointer b.1 (sink U))))
    (nodeCell f b.1) b.2

namespace Layer
variable (L : Layer U q m Key) (i : Fin q)

/-- Given the keys of the other indices, the wire is on each input a fixed function of one cell's tag and content. -/
def ReadsOneCell (w : Wire (Situation U (Keys U q Key)) n) : Prop :=
  ∀ (ω : Keys U q Key) f α, ∃ R : Reading (Input n × Site U) (Pos m) (Tag q), ∀ κ : Keys U q Key, (∀ l ≠ i, κ l = ω l) →
    R.Gives ((L.strings κ).records i) ((L.strings κ).freeCell f) fun y => w ⟨κ, f, y⟩ α

variable {L i} {w : Wire (Situation U (Keys U q Key)) n}

/-- The other keys may choose a wire that reads one cell, and a function to apply to it. -/
theorem ReadsOneCell.of_choice (choice : ∀ (ω : Keys U q Key) α, ∃ u, L.ReadsOneCell i u ∧ ∃ φ : Bool → Bool,
    ∀ x : Situation U (Keys U q Key), (∀ l ≠ i, x.key l = ω l) → w x α = φ (u x α)) : L.ReadsOneCell i w := by
  intro ω f α
  obtain ⟨u, reads, φ, e⟩ := choice ω α
  obtain ⟨R, gives⟩ := reads ω f α
  exact ⟨⟨R.cell, fun tag c => φ (R.fn tag c)⟩, fun κ same =>
    ⟨fun fixed y => (e ⟨κ, f, y⟩ same).trans (congrArg φ ((gives κ same).ifFixed fixed y)),
      fun free y holds => (e ⟨κ, f, y⟩ same).trans (congrArg φ ((gives κ same).ifFree free y holds))⟩⟩

/-- If the other keys determine the wire, any cell will do. -/
theorem ReadsOneCell.of_keys (φ : Keys U q Key → Input n → Bool)
    (determined : ∀ κ ω α, (∀ l ≠ i, κ l = ω l) → φ κ α = φ ω α) : L.ReadsOneCell i fun x α => φ x.key α :=
  fun ω _ α => ⟨⟨((α, sink U), 0), fun _ _ => φ ω α⟩, fun κ same =>
    ⟨fun _ _ => determined κ ω α same, fun _ _ _ => determined κ ω α same⟩⟩

variable (L i)

/-! ## The two ends of an edge -/

theorem result_node (a : Fin U.size) (e : Fin 2) (σ : Pos m) (x : Situation U (Keys U q Key)) (α : Input n) :
    L.result a.castSucc e σ x α = if σ = (L.strings x.key).pointer α a.castSucc then (nodeCell x.f α a).content x.y e
      else (L.strings x.key).content α a.castSucc σ e := by
  rw [result, Edge.result_eq, hide, Strings.content, edge, Strings.edge_pointer]
  rfl

theorem copy_reads (a : Fin U.size) (σ : Pos m) : L.ReadsOneCell i (L.copy a σ) := by
  refine fun _ f α => ⟨⟨((home U a α, a.castSucc), σ), fun _ => combine U a⟩, fun κ _ =>
    ⟨fun fixed y => ?_, fun free y => ?_⟩⟩
  · have fixed : σ ≠ (L.strings κ).pointer (home U a α) a.castSucc := Ne.symm fixed
    refine (L.copy_eq_combine a σ ⟨κ, f, y⟩ α fun free => (fixed free).elim).trans ?_
    exact congrArg (combine U a) (funext fun e => (L.result_node ..).trans (ite_eq_right fixed))
  · simp only [Strings.freeCell, Fin.lastCases_castSucc]
    refine fun holds => (L.copy_eq_combine a σ ⟨κ, f, y⟩ α fun _ => holds).trans ?_
    exact congrArg (combine U a) (funext fun e => (L.result_node ..).trans (ite_eq_left (Eq.symm free)))

/-- Any function of the tag and the result of an edge at one position reads the cell at that position. -/
theorem tag_and_result_read (g : Site U) (e : Fin 2) (σ : Pos m) (φ : (Lane q → Bool) → Bool → Bool) :
    L.ReadsOneCell i fun x α => φ ((L.edge g e x α).tag i σ) (L.result g e σ x α) := by
  intro _ f α
  induction g using Fin.lastCases with
  | cast a =>
    refine ⟨⟨((α, a.castSucc), σ), fun tag c => φ (tag e) (c e)⟩, fun κ _ => ⟨fun fixed y => ?_, fun free y _ => ?_⟩⟩
    · exact congrArg (φ _) ((L.result_node a e σ ⟨κ, f, y⟩ α).trans (ite_eq_right (Ne.symm fixed)))
    · simp only [Strings.freeCell, Fin.lastCases_castSucc]
      exact congrArg (φ _) ((L.result_node a e σ ⟨κ, f, y⟩ α).trans (ite_eq_left (Eq.symm free)))
  | last =>
    have result (κ y) : L.result (sink U) e σ ⟨κ, f, y⟩ α =
        if σ = 0 then f α else (L.strings κ).content α (sink U) σ e := by
      rw [result_sink, hide, Strings.content, Strings.edge_pointer_sink, edge]
    refine ⟨⟨((α, sink U), σ), fun tag c => φ (tag e) (if σ = 0 then f α else c e)⟩, fun κ _ =>
      ⟨fun _ y => congrArg (φ _) (result κ y), fun free y _ => ?_⟩⟩
    have free : (L.strings κ).pointer α (sink U) = σ := free
    simp only [Strings.freeCell, Fin.lastCases_last, free]
    exact congrArg (φ _) (result κ y)

/-! ## The rounds -/

variable {L i} {g : Site U} {e : Fin 2} {lane : Lane q}

theorem usedIn_eq {x : Situation U (Keys U q Key)} {ω : Keys U q Key} {l : Fin q} (same : x.key l = ω l) (α : Input n) :
    (L.edge g e x α).usedIn l = ((L.strings ω).edge α g e).usedIn l :=
  Strings.usedIn_congr (by unfold strings; rw [same]) α g e

/-- A round other than round `i` can be followed forward and backward. -/
theorem round_reads_iff {l : Fin q} (other : l ≠ i) :
    (∀ σ, L.ReadsOneCell i (L.row g e lane (l + 1) σ)) ↔ ∀ σ, L.ReadsOneCell i (L.row g e lane l σ) := by
  have known (ω : Keys U q Key) (α) : ∃ (shift : Pos m) (mask : Pos m → Bool), ∀ σ (x : Situation U (Keys U q Key)),
      x.key l = ω l → L.row g e lane (l + 1) σ x α = L.row g e lane l (σ + shift) x α + mask σ := by
    refine ⟨((L.strings ω).edge α g e).shift lane l, ((L.strings ω).edge α g e).mask lane l, fun σ x same => ?_⟩
    have used := usedIn_eq (L := L) (g := g) (e := e) same α
    simp only [Edge.usedIn, Prod.mk.injEq] at used
    simp only [Edge.shift, Edge.mask, ← used.1, ← used.2.1, ← used.2.2]
    exact rounds_succ _ _ _ l σ
  refine ⟨fun after σ => .of_choice fun ω α => ?_, fun before σ => .of_choice fun ω α => ?_⟩ <;>
    obtain ⟨shift, mask, step⟩ := known ω α
  · exact ⟨_, after (σ - shift), (· - mask (σ - shift)), fun x same => by
      simp only [step _ x (same l other), sub_add_cancel, add_sub_cancel_right]⟩
  · exact ⟨_, before (σ + shift), (· + mask σ), fun x same => step σ x (same l other)⟩

theorem first_row_reads (real : carried U g e = source U g e) (avoids : lane.1 ≠ some i) (σ : Pos m) :
    L.ReadsOneCell i (L.row g e lane 0 σ) := by
  have constant (φ : Input n → Bool) : L.ReadsOneCell i fun _ α => φ α := .of_keys (fun _ => φ) fun _ _ _ _ => rfl
  rcases lane with ⟨_ | j, _ | _⟩
  · rw [show L.row g e (none, false) 0 σ = _ from L.first_row_eq real σ]
    cases source U g e
    exacts [constant _, constant _, L.copy_reads i _ σ]
  · exact constant fun _ => 0
  · exact constant fun _ => 0
  · refine .of_keys (fun κ α => hide 0 0 (fun δ => L.string (κ j g) (α, .inr (e, none, δ))) σ) fun κ ω α same => ?_
    simp only [same j (by simpa using avoids)]

theorem last_row_reads (avoids : lane.1 ≠ some i) (σ : Pos m) : L.ReadsOneCell i (L.row g e lane q σ) := by
  have reads := L.tag_and_result_read i g e σ fun tag result => tag lane + if lane = .main then result else 0
  simp only [result, ← Edge.row_eq_tag _ _ avoids] at reads
  exact reads

/-- Every entry of a row that does not have the index `i` reads one cell. -/
theorem row_reads (real : carried U g e = source U g e) (avoids : lane.1 ≠ some i) {t : ℕ} (le : t ≤ q) :
    ∀ σ, L.ReadsOneCell i (L.row g e lane t σ) := by
  by_cases early : t ≤ i
  · induction t with
    | zero => exact first_row_reads real avoids
    | succ t ih => exact (round_reads_iff (l := ⟨t, le⟩) (Fin.ne_of_lt early)).2 (ih (by omega) (by omega))
  · induction le using Nat.decreasingInduction with
    | self => exact last_row_reads avoids
    | of_succ t lt ih => exact (round_reads_iff (l := ⟨t, lt⟩) (Fin.ne_of_gt (Nat.lt_of_not_le early))).1 (ih (by omega))

end Layer
end CircuitBounds.Masking
