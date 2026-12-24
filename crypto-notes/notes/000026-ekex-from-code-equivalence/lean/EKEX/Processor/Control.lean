import EKEX.Processor.Selector

/-! # What the simulation knows classically

The machine goes through `T` ticks, counting down. It has a query at every tick whose number is a multiple of 2¹⁰. The processor is *active*
when its own remaining time equals that number. A step with a query takes 2¹⁰ off its time, so it lasts 2¹⁰ ticks, and one of these has the
machine's query. -/

noncomputable section
namespace EKEX.Unrolling
open Complexity Function Matrix Shared.Quantum
variable {n k k' L : ℕ} {In Shown X β : Type} [Bits In] [Bits Shown] [Bits β]

/-- Whether an access is due; the processor's remaining time; whether it waits for a query; and where the banks start. -/
abbrev Control (n k : ℕ) : Type := Bool × (Fin 140 → Bool) × Bool × Starts n k

/-- Whether the processor takes a step at tick `t + 1`. -/
def active (t : ℕ) (c : Control n k) : Bool := decide (c.2.1 = lowDigits 140 (t + 1))

theorem hasCirc_active (t : ℕ) : HasCirc (active (n := n) (k := k) t) (2 ^ 10) := by unfold active; circuit

/-- What changes at tick `t + 1`, if the processor's circuit gives `z`. -/
def react (E : Processor k In) (t : ℕ) (c : Control n k) (z : E.Registers) : Control n k :=
  (active t c && !z E.session,
    if active t c then (if z E.stop then lowDigits 140 0 else if z E.query then lowDigits 140 (t - (2 ^ 10 - 1)) else lowDigits 140 t) else c.2.1,
    if active t c then E.queries t z else c.2.2.1,
    if active t c && z E.session then enter c.2.2.2 (z ∘ E.start) else c.2.2.2)

/-- The query has been made. -/
def settle (c : Control n k) : Control n k := (c.1, c.2.1, false, c.2.2.2)

section
variable (E : Processor k In) {t e : ℕ} (due waits : Bool) (starts : Starts n k) (z : E.Registers)

theorem active_now : active t (due, lowDigits 140 (t + 1), waits, starts) = true := decide_eq_true rfl

theorem active_later (le : e ≤ t) (small : t < 2 ^ 132) : active t (due, lowDigits 140 e, waits, starts) = false :=
  decide_eq_false ((lowDigits_inj (by omega) (by omega)).not.2 (by omega))

theorem react_now : react E t (due, lowDigits 140 (t + 1), waits, starts) z =
    (!z E.session, lowDigits 140 (E.timeLeft t z), E.queries t z, if z E.session then enter starts (z ∘ E.start) else starts) := by
  rw [react, active_now, Processor.timeLeft]
  cases z E.stop <;> cases z E.query <;> simp

theorem react_later (le : e ≤ t) (small : t < 2 ^ 132) :
    react E t (due, lowDigits 140 e, waits, starts) z = (false, lowDigits 140 e, waits, starts) := by
  rw [react, active_later _ _ _ le small]; rfl

/-- A query of the machine comes before the processor wakes up. -/
theorem query_in_time (asks : E.queries t z) : E.timeLeft t z < 2 ^ 10 * ((t + 1) / 2 ^ 10) := by
  rw [Processor.queries, Bool.and_eq_true, decide_eq_true_eq] at asks
  rw [Processor.timeLeft, ite_eq_left asks.1]
  split_ifs <;> omega

end

/-- The answer to a request for a key. -/
abbrev Answer : Type := Option (Fin 512) → Bool

def keyOf (y : Answer) : Option Key := if y none then some fun i => y (some i) else none

theorem keyOf_answer (keys : Keys n) (j : Fin n) : keyOf (keys.answer j fun _ => true) = keys j true := by
  rw [Keys.answer, ite_eq_left rfl]
  cases keys j true <;> rfl

theorem answer_after (keys : Keys n) {i j : Fin n} (ne : i ≠ j) (request) : (keys.after j request).answer i = keys.answer i := by
  unfold Keys.after Keys.answer
  split_ifs <;> simp only [update_of_ne ne]

/-! ## Keeping the store -/

/-- A way for a machine with addresses of `k'` bits to keep the processor's memory and the banks. It may depend on classical data `X`,
which never change. -/
structure Keeper (n k L k' : ℕ) (X β : Type) [Bits β] : Type where
  /-- Which cells of the banks are written. -/
  present : X → Fin n × Fin L → Bool
  /-- What the machine has on its wires and in its memory. -/
  wires : X → Store k (Fin n × Fin L) → β
  memory : X → Store k (Fin n × Fin L) → Memory k'
  faithful : ∀ x, Injective fun store => (qubits (wires x store), memory x store)
  /-- The classical data, the banks and the machine's memory at the start. The last does not depend on the sessions. -/
  file : (Fin n → Delivery L) → X
  banks : (Fin n → Delivery L) → Fin n × Fin L → Cell
  table : Memory k → Memory k'
  memory_start : ∀ d m, memory (file d) (Sum.elim m (banks d)) = table m

namespace Keeper
variable (κ : Keeper n k L k' X β)

/-- The sessions `d` are filed without loss. -/
def Holds (d : Fin n → Delivery L) : Prop := ∀ j i, d j i = if κ.present (κ.file d) (j, i) then some (κ.banks d (j, i)) else none

/-- `s` gates fill the wires at the start. -/
def Loads (s : ℕ) : Prop := ∀ m, HasCirc (fun d => κ.wires (κ.file d) (Sum.elim m (κ.banks d))) s

end Keeper

/-- The first `T` requests write the sessions `d`, whichever party they name. -/
def Delivers (T : ℕ) (d : Fin n → Delivery L) (deliver : ℕ → Bool → Delivery L) : Prop :=
  ∀ j < T, ∀ alice, deliver j alice = if h : j < n then d ⟨j, h⟩ else fun _ => none

theorem Delivers.ready {T : ℕ} {d : Fin n → Delivery L} {deliver : ℕ → Bool → Delivery L} {κ : Keeper n k L k' X β}
    (h : Delivers T d deliver) (holds : κ.Holds d) (table : Memory k) :
    Ready deliver (κ.present (κ.file d)) T 0 (fun _ => none) (Sum.elim table (κ.banks d)) := by
  refine ⟨by simp, fun j _ early alice i => ?_⟩
  rw [h j (by omega)]
  by_cases inside : j < n <;> simp only [inside, dite_true, dite_false, Sum.elim_inr]
  exact holds _ i

theorem home_none (present : Fin n × Fin L → Bool) : home (k := k) present (fun _ => none) = .inl :=
  funext fun _ => home_eq_inl.2 ⟨rfl, by simp [Hit]⟩

/-! ## Gate counts -/

/-- The sizes for which we count gates. -/
structure InRange (n k T : ℕ) : Prop where
  pos : 1 ≤ n
  few : n ≤ 2 ^ 32
  short : k ≤ 260
  steps : n ≤ T
  small : T ≤ 2 ^ 132

namespace InRange
variable {T : ℕ} (range : InRange n k T) (E : Processor k In)
include range

theorem len_control : len (Control n k) ≤ 2 ^ 41 := by
  obtain ⟨-, few, short, -, -⟩ := range
  circuit

theorem reacts (t : ℕ) : HasCirc (fun x : Control n k × E.Registers => react E t x.1 x.2) (2 ^ 68) := by
  obtain ⟨-, few, short, -, -⟩ := range
  have next (starts : Starts n k) (s) : enter starts s = fun j =>
      if ¬(starts j).isSome ∧ ∀ i : Fin n, i < j → (starts i).isSome then some s else starts j := by
    unfold enter; simp only [Option.isSome_iff_ne_none, Ne, not_not]
  have enters : HasCirc (fun x : Starts n k × Address k => enter x.1 x.2) (2 ^ 68 - 2 ^ 45) := by circuit [next]
  have := hasCirc_active (n := n) (k := k) t
  circuit [react, Processor.queries]

end InRange

theorem hasCirc_formats (E : Processor k (Shown × Option Key)) :
    HasCirc (fun (x : (Fin n → Shown) × (Fin n → Answer)) j => E.format (x.1 j, keyOf (x.2 j))) (n * 2 ^ 81) :=
  have one (j : Fin n) : HasCirc (fun x : (Fin n → Shown) × (Fin n → Answer) => (x.1 j, keyOf (x.2 j))) (2 ^ 80) := by circuit [keyOf]
  Circuit.table _ (Fintype.card_fin n).le fun j => (Circuit.after E.efficient _ (one j)).mono (by decide)

end EKEX.Unrolling
