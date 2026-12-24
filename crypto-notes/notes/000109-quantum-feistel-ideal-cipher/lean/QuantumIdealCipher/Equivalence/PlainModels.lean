import QuantumIdealCipher.Composition.Transitivity

/-! # Models whose points and answers are plain strings of bits

All the models in the proof of the equivalence are of this kind, so a circuit can read and write their queries. -/

noncomputable section
namespace QuantumIdealCipher
open Complexity
variable {Z Z' : ℕ → Type} [∀ n, Coded (Z n)] [∀ n, Layout (Z n)] [∀ n, Coded (Z' n)] [∀ n, Layout (Z' n)]

@[ptime] theorem ptime_eval {α : Type} {e : α → Complexity.Tree} {n : α → ℕ} (p : Polynomial ℕ) (hn : PTime e n) :
    PTime e fun a => p.eval (n a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    ptime
  | monomial k c =>
    simp only [Polynomial.eval_monomial]
    ptime

/-- Works out what the points and answers of the models are, and then proves polynomial time. -/
macro "model_polytime" : tactic => `(tactic| ((try dsimp only); polytime))

variable (Z) in
/-- The values of `Z n` are all the bit strings of some length, and are easy to read and write. -/
structure IsString : Prop where
  full (n : ℕ) : FullLayout (Z n)
  layout {α : Type} {e : α → Complexity.Tree} {n : α → ℕ} : PTime e n → PLayout e fun a => Z (n a)

namespace IsString

theorem bool : IsString fun _ => Bool := ⟨fun _ => .bool, fun _ => .bool⟩

theorem word {k : ℕ → ℕ} (hk : PolyTime k := by polytime) : IsString fun n => Word (k n) :=
  ⟨fun _ => .word _, fun hn => .word (hk.call hn)⟩

theorem prod (h : IsString Z) (h' : IsString Z') : IsString fun n => Z n × Z' n :=
  ⟨fun n => (h.full n).prod (h'.full n), fun hn => (h.layout hn).prod (h'.layout hn)⟩

theorem block : IsString fun n => Word n × Word n := .prod word word

theorem playout (h : IsString Z) : PLayout enc Z := h.layout (n := fun n => n) (by ptime)

theorem stored (h : IsString Z) : Stored enc Z := h.playout.stored

end IsString

namespace IdealModel
variable (A : IdealModel) [∀ n, Coded (A.Point n)] [∀ n, Coded (A.Answer n)]

/-- The points and the answers are strings, and answers are easy to add. -/
class Plain : Prop where
  point : IsString A.Point
  answer : IsString A.Answer
  add : PAdd enc A.Answer := by model_polytime

theorem isString_query [h : A.Plain] : IsString A.Query := h.point.prod h.answer

instance Plain.onStrings [A.Plain] : A.OnStrings := ⟨A.isString_query.full, A.isString_query.playout.width.polyTime⟩

end IdealModel

variable (k : ℕ) (κ ℓ : Polynomial ℕ)

instance : (oracleModel ℓ).Plain := { point := .word, answer := .word }

instance : (roundsModel k κ).Plain := { point := .prod .word (.prod .word .word), answer := .word }

instance : (cipherModel κ).Plain := { point := .prod .bool (.prod .word .block), answer := .block }

instance : permutationModel.Plain := { point := .prod .bool .block, answer := .block }

end QuantumIdealCipher
