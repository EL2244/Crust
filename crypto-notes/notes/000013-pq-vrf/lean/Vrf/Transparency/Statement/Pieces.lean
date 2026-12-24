import Vrf.Transparency.Statement.Keyed
import Vrf.Transparency.Statement.Rotatable
/-! # Direct proofs and list proofs as tasks -/
noncomputable section
namespace Vrf.Transparency
open Vrf.Vole Transparency.Lists

/-- Circuits of one shape, one for each value `p` of the public constants, that accept exactly the rows with `ok`. -/
structure Check {Key J : Type} (bits : Key → Bits J) (κ P Row : Type) (ok : P → (κ → Key) → Row → Prop) where
  (R W : Type) [fin : Fintype W] (outs top : ℕ) (gates : ℕ → ℕ)
  (circuit : P → Circuit R (κ × J) W) (row : Row → Bits R)
  top_eq : ∀ p, (circuit p).top = top
  outs_eq : ∀ p, (circuit p).out.length = outs
  gates_eq : ∀ p d, ((circuit p).ands d).length = gates d
  spec : ∀ p k r, (circuit p).Accepts (fun j => bits (k j.1) j.2) (row r) ↔ ok p k r
attribute [instance] Check.fin
variable {Key Pub U Y J κ P Row : Type}
/-- `2^ν` rows in the order `o`, under the keys and constants that a statement names. -/
def Check.task {bits : Key → Bits J} {ok : P → (κ → Key) → Row → Prop} (c : Check bits κ P Row ok) (U Y : Type) {ν : ℕ}
    (o : (Fin ν → Bool) ≃ Fin (2 ^ ν)) {St : Type} (pub : St → κ → Pub) (par : St → P) (rows : St → Fin (2 ^ ν) → Row) :
    Task Pub U Y J κ Empty c.R c.W ⟨ν, c.outs, c.top, c.gates, o⟩ :=
  ⟨St, pub, fun _ => nofun, fun s => c.circuit (par s), fun s i => c.row (rows s i), fun _ => c.top_eq _, fun _ => c.outs_eq _,
    fun _ => c.gates_eq _⟩
/-- `n` labels under one key, with no sumcheck. -/
def direct (Pub U Y J : Type) (n : ℕ) : Task Pub U Y J Unit (Fin n) Empty Empty ⟨0, 0, 0, 0, num⟩ where
  St := Pub × (Fin n → U × Y)
  pub s _ := s.1
  call s i := ((), s.2 i)
  circuit _ := ⟨nofun, nofun, nofun, nofun, nofun, 0, nofun, nofun, nofun, fun _ => [], fun _ => .nil, nofun, []⟩
  rows _ _ := nofun
  top _ := rfl
  outs _ := rfl
  gates _ _ := rfl

/-- A witness is a pair of keys, which is one key twice where a statement has one public key. -/
structure Pairing (κ Key : Type) where
  (split : Key × Key → κ → Key) (join : (κ → Key) → Key × Key)
  split_join : ∀ k, split (join k) = k
def Pairing.one : Pairing Unit Key := ⟨fun w _ => w.1, fun k => (k (), k ()), fun _ => rfl⟩
def Pairing.two : Pairing Bool Key := ⟨fun w b => cond b w.2 w.1, fun k => (k false, k true), fun _ => funext fun b => by cases b <;> rfl⟩
/-- A task as a relation on pairs of keys. -/
def Task.use {F : Whole} {C : Keys F.G.K Key Pub U Y} {N R W : Type} [Fintype κ] [Fintype N] [Fintype W] {z : Size}
    (A : Task Pub U Y C.J κ N R W z) (h : A.Faithful C) (π : Pairing κ Key) : (A.lists C).Use (Key × Key) where
  rel s w := π.join (π.split w) = w ∧ A.Means C s (π.split w)
  fill s w := A.fill C s (π.split w)
  read x := some (π.join (Task.keys C x))
  honest s w r := ⟨(h.1 s _ r.2).1, by rw [(h.1 s _ r.2).2, r.1]⟩
/-- The statements with `P`. -/
def Task.only {N R W : Type} {z : Size} (A : Task Pub U Y J κ N R W z) (P : A.St → Prop) : Task Pub U Y J κ N R W z :=
  ⟨{s // P s}, (A.pub ·.1), (A.call ·.1), (A.circuit ·.1), (A.rows ·.1), (A.top ·.1), (A.outs ·.1), (A.gates ·.1)⟩
/-- The input and the output of the call behind a label of the alternating VRF. In odd generations the label is the input. -/
def asconCall {S F : Type} [Field F] (p : Alternating.Pub S F) (a : F × F) : F × F :=
  if p.odd then (a.2, p.α * a.1 + p.β) else (p.α * a.1 + p.β, a.2)
end Vrf.Transparency
