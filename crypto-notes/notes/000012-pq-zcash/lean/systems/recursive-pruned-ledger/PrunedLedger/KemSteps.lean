import PrunedLedger.MemoScan
import Ledger.Averages
import Mathlib.Data.Fintype.Prod
/-! The KEM steps. All coins and ss are words below N; J is the PRF for invalid ciphertexts. -/
namespace PrunedLedger.MemoHops
open M Hide Function
variable (Q : M.Kem) (J : Nat → Nat → Nat) (N : Nat) {G n : Nat}
def one (p : Prop) [Decidable p] : ℚ := if p then 1 else 0
/-- Dec with implicit rejection; g is the coin of Gen -/
def decJ (g j c : Nat) : Nat := (Q.dec (Q.gen g).2 c).getD (J j c)
/-- an adversary with Dec under key w; the challenge cs is refused -/
inductive CA | ret (b : Bool) | dec (w : Bool) (c : Nat) (k : Nat → CA)
def CA.run (cs : Nat) (o : Bool → Nat → Nat) : CA → Bool
  | .ret b => b | .dec w c k => (k (if c = cs then 0 else o w c)).run cs o
/-- IND-CCA: B gets ke, ct, and ss or a uniform word -/
def ind (b : Bool) (B : Nat → Nat → Nat → CA) : ℚ := avg N fun g => avg N fun j => avg N fun e => avg N fun u =>
  let c := Q.enc (Q.gen g).1 e; one ((B (Q.gen g).1 c.1 (if b then u else c.2)).run c.1 fun _ => decJ Q J g j)
/-- wANO-CCA: B gets two keys and a ct to one of them -/
def ano (b : Bool) (B : Nat → Nat → Nat → CA) : ℚ := avg N fun g => avg N fun j => avg N fun e => avg N fun g' =>
  avg N fun j' => let c := (Q.enc (Q.gen (if b then g' else g)).1 e).1
    one ((B (Q.gen g).1 (Q.gen g').1 c).run c fun w => if w then decJ Q J g' j' else decJ Q J g j)
/-- PRF: does some listed test pass on the value at its point -/
def prfR (L : List (Nat × (Nat → Bool))) : ℚ := avg N fun j => one (∃ x ∈ L, x.2 (J j x.1))
def prfI (L : List (Nat × (Nat → Bool))) : ℚ := Ex N (L.map (·.1)) fun φ => one (∃ x ∈ L, x.2 (φ x.1))
def δ1 : ℚ := avg N fun g => avg N fun e => let c := Q.enc (Q.gen g).1 e; one (Q.dec (Q.gen g).2 c.1 ≠ some c.2)
def δ2 : ℚ := avg N fun g => avg N fun e => avg N fun g' => one (Q.dec (Q.gen g').2 (Q.enc (Q.gen g).1 e).1 ≠ none)

/-- a reader tries c under key i and keeps ss only if it passes p -/
inductive D (G : Nat) | ret (b : Bool) | dec (i : Fin G) (c : Nat) (p : Nat → Bool) (k : Option Nat → D G)
def D.run (o : Fin G → Nat → Option Nat) : D G → Bool | .ret b => b | .dec i c p k => (k ((o i c).filter p)).run o
abbrev X (G n : Nat) := Fin G × Fin n
/-- coins of Gen and J by key; of Enc, ss and the fresh key by key and rank; the program's own -/
inductive Co (G n : Nat) | g (i : Fin G) | j (i : Fin G) | e (x : X G n) | u (x : X G n) | f (x : X G n) | own (m : Nat)
  deriving DecidableEq
/-- a program gets its coins, the keys, and (ct, ss) by key and rank -/
abbrev Prog (G n : Nat) := (Nat → Nat) → (Fin G → Nat) → (X G n → Nat × Nat) → D G
variable (A : Prog G n) (ω : Co G n → Nat)
def kes (i : Fin G) : Nat := (Q.gen (ω (.g i))).1
/-- mode 0 real, 1 uniform ss, 2 also a fresh key -/
def tbl (ke : Fin G → Nat) (md : X G n → Nat) (x : X G n) : Nat × Nat :=
  let c := Q.enc (if md x = 2 then (Q.gen (ω (.f x))).1 else ke x.1) (ω (.e x)); (c.1, if md x = 0 then c.2 else ω (.u x))
/-- an honest ct gives its ss under its key and nothing under others -/
def closed (t : X G n → Nat × Nat) (i : Fin G) (c : Nat) : Option (Option Nat) :=
  if ∃ x, (t x).1 = c then some (((List.finRange n).find? fun j => (t (i, j)).1 = c).map fun j => (t (i, j)).2) else none
def prog (md : X G n → Nat) : D G := A (fun m => ω (.own m)) (kes Q ω) (tbl Q ω (kes Q ω) md)
def valid (i : Fin G) (c : Nat) : Option Nat := Q.dec (Q.gen (ω (.g i))).2 c
def real : Bool := (prog Q A ω 0).run (valid Q ω)
def or1 (i : Fin G) (c : Nat) : Option Nat := (closed (tbl Q ω (kes Q ω) 0) i c).getD (valid Q ω i c)
/-- Game 2 is md = 0, Game 3 is md = 2 -/
def game (md : X G n → Nat) : Bool := (prog Q A ω md).run fun i c =>
  (closed (tbl Q ω (kes Q ω) md) i c).getD (some (decJ Q J (ω (.g i)) (ω (.j i)) c))
/-! the reductions -/
def D.red (i0 : Fin G) (t : X G n → Nat × Nat) : D G → CA
  | .ret b => .ret b
  | .dec i c p k => match closed t i c with
    | some a => (k (a.filter p)).red i0 t
    | none => if i = i0 then .dec false c fun v => (k ((some v).filter p)).red i0 t
      else (k ((some (decJ Q J (ω (.g i)) (ω (.j i)) c)).filter p)).red i0 t
def modes (T : List (X G n)) (x : X G n) : Nat := if x ∈ T then 2 else 0
def red (T : List (X G n)) (x : X G n) (ke c ss : Nat) : CA :=
  let k := update (kes Q ω) x.1 ke; let t := update (tbl Q ω k (modes T)) x (c, ss)
  (A (fun m => ω (.own m)) k t).red Q J ω x.1 t
/-- the other invalid ciphertexts tried under key i0 in Game 1, with their tests -/
def D.bad (i0 : Fin G) : D G → List (Nat × (Nat → Bool))
  | .ret _ => [] | .dec i c p k => (if i = i0 ∧ closed (tbl Q ω (kes Q ω) 0) i c = none ∧ valid Q ω i c = none
      then [(c, p)] else []) ++ (k ((or1 Q ω i c).filter p)).bad i0
def all (G n : Nat) : List (X G n) := List.finRange G ×ˢ List.finRange n
end PrunedLedger.MemoHops
