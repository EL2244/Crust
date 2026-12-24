import OneWayHelp.Protocol.ThreeMessages
import OneWayHelp.Machines.Primitives

/-!
# The basic protocol

Section 8.2 of the paper. Each party has two secret keys. With `a` and `b` they run the *main session*: Alice sends
every block, encrypted under its own password, and Bob opens the blocks that he requires and replies. With `a'` and `b'`
they run a *side session*, which gives them one cell of its table. The shared key is that cell together with `b`.
-/

noncomputable section
namespace OneWayHelp.Basic
open Complexity Cryptography

set_option synthInstance.maxSize 1024

section Types
variable (κ : Param)

/-- The secret keys of one session. -/
abbrev Keys : Type := KeyA κ × KeyB κ
/-- Bob sends the public key and the column index of `b'`, and the public key of `b`. -/
abbrev First : Type := (PublicKey κ × Line κ) × PublicKey κ
/-- Alice sends the public key and the row index of `a'`, the public key of `a`, and the encrypted blocks. -/
abbrev Second : Type := (PublicKey κ × Line κ) × PublicKey κ × (Index κ → Block κ)
abbrev SharedKey : Type := Option (Password κ) × KeyB κ
/-- The transcript. -/
abbrev View : Type := First κ × Second κ × Reply κ
/-- What the transcript shows of the main session. -/
abbrev MainPart : Type := Session κ × (Index κ → Block κ) × Reply κ

end Types

section
variable {κ : Param} (Z : Helper κ) (G : Password κ → Block κ)

/-- Bob opens the blocks whose passwords he has. -/
def decrypt (passwords : Table κ) (c : Index κ → Block κ) : Index κ → Option (Block κ) :=
  fun j => (passwords j).map fun p => c j + G p

/-- **The basic protocol,** with the generator `G`. -/
def protocol : ThreeMessages (KeyA κ × KeyA κ) (KeyB κ × KeyB κ) (First κ) (Second κ) (Reply κ) (SharedKey κ) where
  first := fun (b', b) => (Z.genB b', Z.pkB b)
  second := fun ((a', a), _, pkB) =>
    let list := Z.list (a, pkB)
    (Z.genA a', Z.pkA a, fun j => (list j).2 + G (list j).1)
  third := fun ((b', b), (pkA', row), pkA, c) =>
    (Z.reply (b, pkA, decrypt G (Z.req (b, pkA)) c), Z.col (b', pkA') row, b)
  finish := fun ((a', a), ((pkB', column), pkB), m) => (Z.row (a', pkB') column, (Z.dec (a, pkB, m)).getD 0)

/-! ## The two parts of the transcript -/

def sidePart (k : Keys κ) : Session κ × Index κ := (Z.session k.1 k.2, Z.cell k.1 k.2)

def mainPart (k : Keys κ) : MainPart κ :=
  (Z.session k.1 k.2, fun j => Z.block k.1 k.2 j + G (Z.password k.1 k.2 j), Z.message k.1 k.2)

/-- The transcript that consists of two given parts. -/
def view (s : Session κ × Index κ) (w : MainPart κ) : View κ :=
  (((s.1.2, s.2.2), w.1.2), ((s.1.1, s.2.1), w.1.1, w.2.1), w.2.2)

/-- The two sessions are independent. -/
theorem ex_secrets (φ : (KeyA κ × KeyA κ) × KeyB κ × KeyB κ → ℝ) :
    (unif _).ex φ = (unif (Keys κ)).ex fun k' => (unif (Keys κ)).ex fun k => φ ((k'.1, k.1), k'.2, k.2) := by
  simp only [ex_unif_pair]
  exact Law.ex_congr _ fun _ => Law.ex_comm ..

variable {Z} {θ : Session κ → Table κ}

/-- Bob decrypts the blocks that he requires correctly. -/
theorem run_eq (h : Z.HasTables θ) (k' k : Keys κ) : (protocol Z G).run ((k'.1, k.1), k'.2, k.2) =
    (view (sidePart Z k') (mainPart Z G k), θ (sidePart Z k').1 (sidePart Z k').2, k.2) := by
  obtain ⟨a, b⟩ := k
  have opens (j : Index κ) : ((Z.req (b, Z.pkA a) j).map fun p => Z.block a b j + G (Z.password a b j) + G p) =
      (Z.req (b, Z.pkA a) j).map fun _ => Z.block a b j := by
    cases hp : Z.req (b, Z.pkA a) j with
    | none => rfl
    | some p =>
      rw [h.safe a b j p (h.required a b j p hp)]
      exact congrArg some (funext fun _ => CharTwo.add_cancel_right ..)
  exact Prod.ext (Prod.ext rfl (Prod.ext rfl (congrArg (fun x => Z.reply (b, Z.pkA a, x)) (funext opens))))
    (Prod.ext (h.col k'.1 k'.2 _) rfl)

/-- The parties disagree only if the helper errs. -/
theorem error_le (h : Z.HasTables θ) : (protocol Z G).error ≤ 1 / 2 ^ (κ.val / 2) := by
  refine (ex_secrets _).trans_le (Law.ex_le_const _ fun k' => le_trans ?_ h.correct)
  refine Law.pr_mono (unif (Keys κ)) (E := fun k => (protocol Z G).keyA ((k'.1, k.1), k'.2, k.2) ≠
    ((protocol Z G).run ((k'.1, k.1), k'.2, k.2)).2) fun k differ right => differ ?_
  rw [ThreeMessages.keyA, run_eq G h]
  exact Prod.ext (h.row k'.1 k'.2 _) (congrArg (·.getD 0) right)

end

/-! ## Running time -/

variable {α Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {O : α → Q → A} {κ : α → Param} {Z : ∀ a, Helper (κ a)}
  {G : ∀ a, Password (κ a) → Block (κ a)} (hκ : PTime e κ) (hZ : Offers e Z O)
  (hG : OTime (ext e fun a => Password (κ a)) (fun p => G p.1 p.2) fun p => O p.1)
include hκ hZ hG

theorem oTime_second : OTime (ext e fun a => (KeyA (κ a) × KeyA (κ a)) × First (κ a))
    (fun p => (protocol (Z p.1) (G p.1)).second p.2) fun p => O p.1 := by
  unfold protocol
  oracletime

omit hZ in
theorem oTime_decrypt : OTime (ext e fun a => Table (κ a) × (Index (κ a) → Block (κ a)))
    (fun p => decrypt (G p.1) p.2.1 p.2.2) fun p => O p.1 := by
  unfold decrypt
  oracletime

theorem oTime_third : OTime (ext e fun a => (KeyB (κ a) × KeyB (κ a)) × Second (κ a))
    (fun p => (protocol (Z p.1) (G p.1)).third p.2) fun p => O p.1 := by
  replace hG := oTime_decrypt hκ hG
  unfold protocol
  oracletime

theorem efficient : ThreeMessages.Efficient e (fun a => protocol (Z a) (G a)) O := by
  refine ⟨?_, oTime_second hκ hZ hG, oTime_third hκ hZ hG, ?_⟩ <;> unfold protocol <;> oracletime

end OneWayHelp.Basic
