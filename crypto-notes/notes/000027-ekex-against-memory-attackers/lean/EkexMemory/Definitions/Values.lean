import EkexMemory.Definitions.Strategy

/-!
# The values of a run

This is a run without its codes. It records the values that the eight forms take, as if the commitments hid nothing but who had
chosen each value, and then holds the dialogues.
-/

noncomputable section
namespace EkexMemory
variable {F : Type} [Field F]

/-- The value yₜ of a form in Bob's answer at time `t`, if he received the value `x`. -/
def BobKnows.answer (B : BobKnows F) (t : ℕ) (x : F) : F := (if t.bodd = B.b then x else -x) + B.o t

/-- The value xₜ of a form in Alice's commitment at a time `t < T`. She either drew it, or translated Bob's last answer. -/
def Form.value (f : Form) (a : Bool) (drew : ℕ → F) (B : BobKnows F) (t : ℕ) : F :=
  if t.bodd = (a ^^ f.j) then drew t else B.answer (t + 1) (drew (t + 1)) + drew t

variable [Fintype F] [DecidableEq F]

/-- Independent uniform numbers for the times `0, …, T`. -/
def uniformUpTo (T : ℕ) : Law (ℕ → F) := law fun (v : Fin (T + 1) → F) t => if h : t < T + 1 then v ⟨t, h⟩ else 0

/-- The pairs (xₜ, yₜ) of each form, and the dialogues. -/
abbrev Overheard (F : Type) : Type := (Fin 8 → List (F × F)) × Dialogues 8 (Bool × List F)

variable (F) in
/-- What is overheard in a run of `M` rounds, and Bob's bit, if Alice has the bit `a` and decodes correctly. The values at
the first time `T` are left out, as the first commitment need not have an opening. -/
def valuesOfRun (S : Strategy 8) (M : ℕ) (a : Bool) : Law (Overheard F × Option Bool) := do
  let b ← unif (Fin 8 → Bool)
  let drew ← Law.pi fun i => uniformUpTo (form M i).T
  let o ← Law.pi fun i => uniformUpTo (form M i).T
  let B (i) : BobKnows F := ⟨b i, o i⟩
  let x (i) := (form M i).value a (drew i) (B i)
  let short ← shortMessages S M a (fun i => ⟨drew i, (B i).answer 0 (x i 0)⟩) B
  return ((fun i => (List.range (form M i).T).map fun t => (x i t, (B i).answer t (x i t)), short.1), short.2)

end EkexMemory
