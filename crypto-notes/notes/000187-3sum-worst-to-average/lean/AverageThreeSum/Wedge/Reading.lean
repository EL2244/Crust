import AverageThreeSum.Sanity.Faithful
import Shared.Probability.Basic

/-!
# In `t` steps, a program reads at most `t` entries of a list

So a program is a random decision tree of depth `t`, and lower bounds for such trees apply to it.
-/

noncomputable section
namespace AverageThreeSum
open Complexity.WordRAM Filter Function

variable {ι Ω α β : Type} {t : ℕ}

/-- In the list `h` we read the positions `next 0 h`, `next 1 h`, and so on. The first `t` entries that we see settle
the value of `f`. -/
def Settles (next : ℕ → (ι → Ω) → ι) (t : ℕ) (f : (ι → Ω) → α) : Prop :=
  ∀ h h', (∀ i < t, h' (next i h) = h (next i h)) → f h' = f h

/-- Each position is chosen after seeing the entries at the earlier ones. -/
def Adaptive (next : ℕ → (ι → Ω) → ι) : Prop := ∀ i, Settles next i (next i)

/-- `f` is computed by reading `t` entries. -/
def Reads (t : ℕ) (f : (ι → Ω) → α) : Prop := ∃ next, Adaptive next ∧ Settles next t f

theorem Reads.map {f : (ι → Ω) → α} (reads : Reads t f) (g : α → β) : Reads t fun h => g (f h) :=
  reads.imp fun _ ⟨adaptive, settles⟩ => ⟨adaptive, fun h h' agree => congrArg g (settles h h' agree)⟩

/-- However its coins fall, the randomized algorithm `A` reads `t` entries. -/
def AlwaysReads (t : ℕ) (A : (ι → Ω) → Law α) : Prop :=
  ∃ (Coins : Type) (μ : Law Coins) (f : Coins → (ι → Ω) → α), (∀ coins, Reads t (f coins)) ∧ ∀ h, A h = μ.map (f · h)

/-! ## Inputs that are written entry by entry -/

section
variable {X Y : Type} [Written X] [Written Y]

/-- Each bit that is written for `x h` depends on only one entry of `h`. -/
def Entrywise (x : (ι → Ω) → X) : Prop := ∀ k : ℕ, ∃ u, DependsOn (fun h => (write (x h))[k]?) {u}

theorem Entrywise.array {m : ℕ} [Nonempty ι] {x : (ι → Ω) → Fin m → X} (each : ∀ j, Entrywise (x · j)) :
    Entrywise x := by
  intro k
  by_cases inside : k < m * Written.length X
  · have pos : 0 < Written.length X := Nat.pos_of_lt_mul_left inside
    have bit (y : Fin m → X) :
        (write y)[k]? = (write (y ⟨_, (Nat.div_lt_iff_lt_mul pos).2 inside⟩))[k % Written.length X]? := by
      show (Vector.ofFn fun i => write (y i)).flatten[k]? = _
      simp [inside, Nat.mod_lt k pos]
    simpa only [bit] using each _ _
  · have beyond (y : Fin m → X) : (write y)[k]? = none := Vector.getElem?_eq_none (not_lt.1 inside)
    exact ⟨Classical.arbitrary ι, fun _ _ _ => by simp only [beyond]⟩

theorem entrywise_list {n : ℕ} [NeZero n] : Entrywise fun h : Fin n → X => h :=
  .array fun u _ => ⟨u, fun _ _ same => by simp only [same u rfl]⟩

/-! ## Programs -/

/-- One instruction looks at one word of the input. -/
theorem reads_run (p : Program) (w : ℕ) (r : List ℕ) {input : (ι → Ω) → List ℕ}
    (length : ∀ h h', (input h').length = (input h).length)
    (entrywise : ∀ k : ℕ, ∃ u, DependsOn (fun h => (input h)[k]?) {u}) (t : ℕ) :
    Reads t fun h => p.run w (input h) r t := by
  choose entry depends using entrywise
  -- The entry that the next instruction looks at, if it looks at any.
  let wanted (c : Config w) : ι := entry (if let some (.input _ a) := p[c.pc]? then (c.reg a).toNat else 0)
  have step (c : Config w) (i : Instr) (current : p[c.pc]? = some i) (h h' : ι → Ω)
      (same : h' (wanted c) = h (wanted c)) : i.exec (input h') c = i.exec (input h) c := by
    have word := depends _ (x := h') (y := h) (forall_eq.2 same)
    cases i <;> simp only [current] at word <;> simp only [Instr.exec, List.getD_eq_getElem?_getD, word, length h h']
  have settles (t : ℕ) : Settles (fun i h => wanted (p.run w (input h) r i)) t fun h => p.run w (input h) r t := by
    induction t with
    | zero => exact fun _ _ _ => rfl
    | succ t ih =>
      intro h h' agree
      have before : p.run w (input h') r t = p.run w (input h) r t := ih h h' fun i lt => agree i (by omega)
      simp only [Program.run, before]
      split
      exacts [step _ _ ‹_› h h' (agree t t.lt_succ_self), rfl]
  exact ⟨_, fun i h h' agree => congrArg wanted (settles i h h' agree), settles t⟩

/-- The length of a program's words does not give the input away. -/
theorem scale_cells (n : ℕ) (x : X) : scale (n :: cells x) = max n (Written.length X + 1) := by
  have bits (l : List Bool) (k : ℕ) : (l.map Bool.toNat).foldr max (k + 1) = k + 1 := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      have := b.toNat_le
      rw [List.map_cons, List.foldr_cons, ih]
      omega
  simp only [scale, cells, List.foldr_cons, List.length_cons, bits, List.length_map, Vector.length_toList]

theorem alwaysReads_of_machine [Faithful Y] [Nonempty Y] {machine : Machine} {n : ℕ} {A : X → Law Y}
    (runs : ∀ x, machine.OutputsLaw (n :: cells x) ((A x).map cells) t) {x : (ι → Ω) → X} (entrywise : Entrywise x) :
    AlwaysReads t fun h => A (x h) := by
  obtain ⟨w, word⟩ : ∃ w, ∀ x : X, machine.wordLength (n :: cells x) = w :=
    ⟨_, fun x => by rw [Machine.wordLength, scale_cells]⟩
  obtain ⟨decode, decodes⟩ : ∃ decode : List ℕ → Y, ∀ y, decode (cells y) = y := cells_injective.hasLeftInverse
  have words (k : ℕ) : ∃ u, DependsOn (fun h => (n :: cells (x h))[k]?) {u} := by
    refine (entrywise (k - 1)).imp fun u depends h h' same => ?_
    rcases k with _ | k
    · rfl
    · simpa [cells] using congrArg (Option.map Bool.toNat) (depends same)
  refine ⟨_, unif (Fin t → Fin (2 ^ w)),
    fun r h => decode (machine.program.run w (n :: cells (x h)) (List.ofFn fun i => (r i).val) t).output,
    fun r => (reads_run _ w _ (by simp [cells]) words t).map fun c => decode c.output, fun h => ?_⟩
  have printed := congrArg (Law.map · decode) (runs (x h)).2
  simp only [word, Law.map_map, decodes, Law.map_id] at printed
  exact printed.symm

end

/-- An algorithm reads no more entries than its cost. A circuit pays for all of them, since its inputs count. -/
theorem Cost.AtMost.reads {X Y : ℕ → Type} [∀ n, Written (X n)] [∀ n, Written (Y n)] [∀ n, Faithful (Y n)]
    [∀ n, Nonempty (Y n)] {cost : Cost} {a : ℝ} {A : ∀ n, X n → Law (Y n)} (h : cost.AtMost A a) :
    ∀ᶠ n : ℕ in atTop, Written.length (X n) ≤ ⌊(n : ℝ) ^ a⌋₊ ∨
      ∀ (ι Ω : Type) (x : (ι → Ω) → X n), Entrywise x → AlwaysReads ⌊(n : ℝ) ^ a⌋₊ fun h => A n (x h) := by
  cases cost with
  | time =>
    obtain ⟨machine, runs⟩ := h
    exact runs.mono fun n runs => .inr fun _ _ _ => alwaysReads_of_machine runs
  | size => exact Eventually.mono h fun _ small => .inl (le_of_add_le_left small.1)

end AverageThreeSum
