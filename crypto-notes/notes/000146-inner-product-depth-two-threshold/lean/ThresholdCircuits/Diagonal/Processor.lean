import ThresholdCircuits.Diagonal.Step
import ThresholdCircuits.Formulas.Easy

/-!
# The universal processor

A processor makes `T` consecutive steps of the machine that is stored in the memory. It also pins `P` entries of the
tables, which it takes from its input, and it pins every bit of that input, so that the machine can read its own
description.
-/

noncomputable section

namespace ThresholdCircuits.Universal

open Finset

variable {w r D P T : ℕ} {Common : Type}

/-- The bits of a vertex's own input: whether it has a processor; its number, the next number, and the block in which
its input is stored; and for each of `P` entries, whether it is used, its address and its value. -/
abbrev Own (w r D P : ℕ) : Type := Unit ⊕ Fin 3 × Fin w ⊕ Fin P × Option (AddrBit w r D ⊕ ValBit w r D)

/-- The tasks of a processor: steps, entries of the tables, and bits of the input. -/
abbrev Task (w r D P T : ℕ) (Common : Type) : Type := Fin T ⊕ Fin P ⊕ Own w r D P ⊕ Common

/-- A number, as a word. -/
def word (k : ℕ) (i : Fin w) : Bool := k.testBit i

variable (input : Own w r D P ⊕ Common → Fin w → Bool) (y : Own w r D P ⊕ Common → Bool)

/-- One of the three words in the input. -/
def field (k : Fin 3) (i : Fin w) : Bool := y (.inl (.inr (.inl (k, i))))

/-- The bits of an entry in the input. -/
def entryBit (j : Fin P) (i : Option (AddrBit w r D ⊕ ValBit w r D)) : Bool := y (.inl (.inr (.inr (j, i))))

/-- The address of the state before the step `τ`. Time counts down. -/
def before (τ : Fin T) : Addr w r D :=
  if τ.1 + 1 < T then stateAt (field y 0, word (τ + 1)) else stateAt (field y 1, word 0)

/-- The seven addresses of a task. -/
def taskAddr (c : Fin 7 → Val w r D) : Task w r D P T Common → Fin 7 → Addr w r D
  | .inl τ => stepAddr (before y τ) (stateAt (field y 0, word τ)) c
  | .inr (.inl j) => fun _ i => entryBit y j (some (.inl i))
  | .inr (.inr i) => fun _ => dataAt (field y 2) (input i)

/-- The factor of a task. -/
def taskFactor (c : Fin 7 → Val w r D) : Task w r D P T Common → ℤ
  | .inl _ => Fintype.card (Val w r D) * stepWeight (c 1) (c 5) (c 6)
  | .inr (.inl j) => if entryBit y j none then pin (fun i => entryBit y j (some (.inr i))) (c 0) else 1
  | .inr (.inr i) => pin (value blank blank (fun _ => y i) 0) (c 0)

/-- A task checks its addresses `a` and contributes its factor. -/
def task (k : Task w r D P T Common) (a : Fin 7 → Addr w r D) (c : Fin 7 → Val w r D) : ℤ :=
  if y (.inl (.inl ())) then if ∀ i, a i = taskAddr input y c k i then taskFactor y c k else 0 else 1

theorem abs_task (k : Task w r D P T Common) (a c) : |task input y k a c| ≤ Fintype.card (Val w r D) := by
  have one : (1 : ℤ) ≤ Fintype.card (Val w r D) := by exact_mod_cast Fintype.card_pos
  rcases k with _ | _ | _ <;> simp only [task, taskFactor, stepWeight, sign, pin] <;>
    generalize (Fintype.card (Val w r D) : ℤ) = B at one <;> split_ifs <;> rw [abs_le] <;> omega

/-- The factor of a task, in terms of the memory. -/
def taskValue (z : Addr w r D → Val w r D) : Task w r D P T Common → ℤ
  | .inl τ => Fintype.card (Val w r D) * transition z (z (before y τ)) (z (stateAt (field y 0, word τ)))
  | .inr (.inl j) => if entryBit y j none then
      pin (fun i => entryBit y j (some (.inr i))) (z fun i => entryBit y j (some (.inl i))) else 1
  | .inr (.inr i) => pin (value blank blank (fun _ => y i) 0) (z (dataAt (field y 2) (input i)))

/-- The seven values that a task finds in the memory `z`. -/
def taskReads (z : Addr w r D → Val w r D) : Task w r D P T Common → Fin 7 → Val w r D
  | .inl τ =>
    let p := z (before y τ)
    let p' := z (stateAt (field y 0, word τ))
    let cell := z (cellAt (short p) (short p'))
    let block := z (linkAt (long p) (short cell))
    ![p, p', cell, block, z (dataAt (long block) (long cell)), entry z p p', z (linkAt (long p) (short (entry z p p')))]
  | .inr (.inl j) => fun _ => z fun i => entryBit y j (some (.inl i))
  | .inr (.inr i) => fun _ => z (dataAt (field y 2) (input i))

theorem taskAddr_taskReads (z : Addr w r D → Val w r D) (k : Task w r D P T Common) (i : Fin 7) :
    z (taskAddr input y (taskReads input y z k) k i) = taskReads input y z k i := by
  rcases k with τ | j | j
  · fin_cases i <;> simp [taskAddr, taskReads, stepAddr, entry]
  all_goals rfl

theorem taskFactor_taskReads (z : Addr w r D → Val w r D) (k : Task w r D P T Common) :
    taskFactor y (taskReads input y z k) k = taskValue input y z k := by
  rcases k with τ | j | j <;> simp [taskFactor, taskValue, taskReads, transition]

/-- Each address of a task depends only on the values that were read before. -/
theorem taskAddr_dependsOn (k : Task w r D P T Common) (i : Fin 7) :
    DependsOn (taskAddr input y · k i) (Set.Iio i) := by
  intro c c' (e : ∀ j < i, c j = c' j)
  rcases k with τ | j | j
  · fin_cases i <;> simp (disch := decide) [taskAddr, stepAddr, e]
  all_goals rfl

/-- Exactly one guess of the addresses passes the check. -/
theorem sum_task (active : y (.inl (.inl ())) = true) (z : Addr w r D → Val w r D) (k : Task w r D P T Common) :
    ∑ a, (task input y k a fun i => z (a i) : ℝ) = taskValue input y z k := by
  simp only [task, ite_eq_left active, ← taskFactor_taskReads]
  exact sum_adaptive (taskAddr input y · k) (taskAddr_dependsOn input y k) z _ (taskAddr_taskReads input y z k)
    (taskFactor y · k)

/-! ## A task is a test of bounded depth -/

variable {Ω ι : Type} {cells : Ω → ι → ℕ} {n d : ℕ}

theorem easy_address {tag : Fin 5} {l l' : Ω → Fin w → Bool} {s s' : Ω → Fin r → Bool} {x : Ω → Fin D → Bool}
    (hl : EasyWord cells n (d + 1) l) (hl' : EasyWord cells n (d + 1) l') (hs : EasyWord cells n (d + 1) s)
    (hs' : EasyWord cells n (d + 1) s') (hx : EasyWord cells n (d + 1) x) :
    EasyWord cells n (d + 1) fun ω => address tag (l ω) (l' ω) (s ω) (s' ω) (x ω) := by
  rintro (i | i | i | i | i | i)
  exacts [.const (p := decide (i = tag) = true), hl i, hl' i, hs i, hs' i, hx i]

theorem easy_value {l : Ω → Fin w → Bool} {s : Ω → Fin r → Bool} {x : Ω → Fin D → Bool}
    (hl : EasyWord cells n (d + 1) l) (hs : EasyWord cells n (d + 1) s) (hx : EasyWord cells n (d + 1) x) :
    EasyWord cells n (d + 1) fun ω => value (l ω) (s ω) (x ω) 0 := by
  rintro (i | i | i | i)
  exacts [hl i, hs i, hx i, .const (p := decide ((0 : ℤ) = if i then 1 else -1) = true)]

/-- A task only compares words, so it has a formula of size polynomial in their lengths. -/
theorem shallow_task {y : Ω → Own w r D P ⊕ Common → Bool} {a : Ω → Fin 7 → Addr w r D} {c : Ω → Fin 7 → Val w r D}
    (hα : Fintype.card (AddrBit w r D) ≤ n) (hβ : Fintype.card (ValBit w r D) ≤ n) (seven : Fintype.card (Fin 7) ≤ n)
    (hy : ∀ d, EasyWord cells n (d + 1) y) (ha : ∀ d i, EasyWord cells n (d + 1) (a · i))
    (hc : ∀ d i, EasyWord cells n (d + 1) (c · i)) (k : Task w r D P T Common) :
    Shallow cells n 60 fun ω => task input (y ω) k (a ω) (c ω) := by
  have card (d) : Shallow cells n (d + 2) fun _ => (Fintype.card (Val w r D) : ℤ) :=
    .congr (.prod hβ fun _ => .const (c := 2)) fun _ => by rw [Fintype.card_fun, prod_const, card_univ]; simp
  have hlong (d j) : EasyWord cells n (d + 1) fun ω => long (c ω j) := fun _ => hc d j _
  have hshort (d j) : EasyWord cells n (d + 1) fun ω => short (c ω j) := fun _ => hc d j _
  have hfield (d j) : EasyWord cells n (d + 1) fun ω => field (y ω) j := fun _ => hy d _
  refine .ite (hy _ _) (.ite (.all seven fun i => EasyWord.eq hα (ha _ i) ?_) ?_ .const) .const
  · rcases k with τ | j | j
    · fin_cases i
      · exact .ite .const (easy_address (hfield _ _) .const .const .const .const)
          (easy_address (hfield _ _) .const .const .const .const)
      · exact easy_address (hfield _ _) .const .const .const .const
      · exact easy_address .const .const (hshort _ _) (hshort _ _) .const
      · exact easy_address (hlong _ _) .const (hshort _ _) .const .const
      · exact easy_address (hlong _ _) (hlong _ _) .const .const .const
      · exact easy_address .const .const (hshort _ _) (hshort _ _) fun _ => hc _ 4 _
      · exact easy_address (hlong _ _) .const (hshort _ _) .const .const
    · exact fun _ => hy _ _
    · exact easy_address (hfield _ _) .const .const .const .const
  · rcases k with τ | j | j
    · exact .mul (card _) (.ite (EasyWord.eq hβ (hc _ 1) (easy_value (hlong _ _) (hshort _ _) .const))
        (.ite (hc _ 5 _) .const (.ite (hc _ 5 _) .const .const)) .const)
    · exact .ite (hy _ _) (.ite (EasyWord.eq hβ (hc _ 0) fun _ => hy _ _) (card _) .const) .const
    · exact .ite (EasyWord.eq hβ (hc _ 0) (easy_value .const .const fun _ => hy _ j)) (card _) .const

end ThresholdCircuits.Universal
