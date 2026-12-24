import Vrf.Ring.Statement.Function
import Vrf.Nizk.Statement
/-! # A ring VRF from any function, any form of ring and any proof system (proofs.md, section 2) -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk

/-- How a ring reaches the verifier: whole, or as the root of a tree. A path shows that a key lies under a root. -/
structure Members (W : Ideal.World) (V : Type) where
  (Ring Root Path : Type)
  keys : Ring → List V
  root : Ring → Calc W Root
  opens : Root → Path → V → Calc W Prop
/-- The chance of a path from an unlisted key, under the true root of a ring that the attacker chose. -/
def stray {W : Ideal.World} {V : Type} (T : Members W V) (B : Prog W.Z W.R (Option (T.Ring × T.Path × V))) : ℝ :=
  W.Pr fun ω => do
    let r ← B
    pure (∃ g p v, r = some (g, p, v) ∧ v ∉ T.keys g ∧ (T.opens ((T.root g).val ω) p v).val ω)

/-- A statement: the ring's hash or root, the input, the message and the value. -/
structure Stm (Root X M V : Type) where (root : Root) (x : X) (m : M) (v : V)

/-- The parts of a ring VRF. The label `none` is the word "key". The proof system's statement is `Stm` with the public
data `C` that the oracles give for it, such as the two hashed points. -/
structure Scheme (W : Ideal.World) (K X M V : Type) where
  F : Fn W K (Option X) V
  T : Members W V
  (C Wit : Type)
  inst : Stm T.Root X M V → Calc W C
  rel : Stm T.Root X M V × C → Wit → Prop
  (key : Wit → K) (path : Wit → T.Path)
  wit : Stm T.Root X M V → K → T.Path → Calc W Wit
  /-- A witness gives a key whose public key has a path and whose value is `v`. -/
  sound : ∀ ω s w, rel (s, (inst s).val ω) w →
    (T.opens s.root (path w) ((F (key w) none).val ω)).val ω ∧ (F (key w) (some s.x)).val ω = s.v
  /-- Such a key and path give a witness. -/
  complete : ∀ ω s k p, (T.opens s.root p ((F k none).val ω)).val ω → (F k (some s.x)).val ω = s.v →
    rel (s, (inst s).val ω) ((wit s k p).val ω) ∧ key ((wit s k p).val ω) = k
  (Z Pf G : Type) (RZ : Z → Type) (ν : (z : Z) → PMF (RZ z))
  Γ : System rel RZ Pf G
  /-- The coins of each proof are fresh, so one statement may be proved many times. -/
  fresh : ¬ Γ.once
  unset : ∀ z, Γ.set Γ.start z = none
  /-- The hashes tell apart statements that differ in root, input, message or value. -/
  apart : ∀ s s', Γ.same s s' → s.1 = s'.1
  /-- A right guess at a proof's secret gives the key. -/
  (keyOf : G → K) (guessed : ∀ w, keyOf (Γ.secret w) = key w)

namespace Scheme
variable {W : Ideal.World} {K X M V α : Type} (S : Scheme W K X M V)
abbrev St := Stm S.T.Root X M V
/-- Programs on the public oracles and the proof system's hashes. -/
abbrev Base := Nizk.World W.R S.RZ
/-- The chance of a true result when the proof system's hashes are random oracles. -/
def Pr (p : W.Ω → S.Base Prop) : ℝ := W.Pr fun ω => aside S.ν (p ω)
/-- The environment in which the proof system's advantages are taken. -/
def env : Env (W.Z ⊕ S.Z) (Two W.R S.RZ) := rom W.env S.ν
def prove (s : S.St) (k : K) (p : S.T.Path) : S.Base (Option S.Pf) := do
  let c ← up (S.inst s).prog; let w ← up (S.wit s k p).prog
  own (S.Γ.prove (s, c) w)
def verify (s : S.St) (π : S.Pf) : S.Base Bool := do
  let c ← up (S.inst s).prog
  own (S.Γ.verify (s, c) π)

/-- What a reduction learns from a check: the verdict and, if the extractor gave a witness, its key, path and public key. -/
abbrev Found := Bool × Option (K × S.T.Path × V)
/-- Programs in the proof system's simulated world, with further calls `E` beside the public oracles. -/
abbrev Sim (E : Type) (RE : E → Type) := Trier (Two W.R RE) S.RZ (S.St × S.C) S.Wit S.Pf S.G
variable {E : Type} {RE : E → Type}
/-- Code on the public oracles, in the simulated world. -/
def pub (p : Prog W.Z W.R α) : S.Sim E RE α :=
  p.via fun z => call (R := Try.Reply (Two W.R RE) S.RZ S.Wit S.G) (.other (.inl z))
def further (e : E) : S.Sim E RE (RE e) := call (R := Try.Reply (Two W.R RE) S.RZ S.Wit S.G) (.other (.inr e))
/-- Verifies, extracts, and evaluates the extracted key's public key. -/
def check (s : S.St) (π : S.Pf) : S.Sim E RE S.Found := do
  let c ← S.pub (S.inst s).prog
  let r : Bool × Option S.Wit ← call (R := Try.Reply (Two W.R RE) S.RZ S.Wit S.G) (.check (s, c) π)
  match r.2 with
  | none => pure (r.1, none)
  | some w =>
    if S.rel (s, c) w then (fun pk => (r.1, some (S.key w, S.path w, pk))) <$> S.pub (S.F (S.key w) none).prog
    else pure (r.1, none)
/-- A reduction runs the simulated world itself, with private random oracles for the proof system's hashes. -/
def inside (watch : Bool) (p : S.Sim E RE α) : Prog (W.Z ⊕ E) (Two W.R RE) α := aside S.ν (Prod.fst <$> S.Γ.ideal watch p)
/-- The further calls answered by code on the public oracles. -/
def close (h : (e : E) → Prog W.Z W.R (RE e)) (p : S.Sim E RE α) : Trier W.R S.RZ (S.St × S.C) S.Wit S.Pf S.G α :=
  p.via fun
    | .other (.inl z) => call (R := Try.Reply W.R S.RZ S.Wit S.G) (.other z)
    | .other (.inr e) => (h e).via fun z => call (R := Try.Reply W.R S.RZ S.Wit S.G) (.other z)
    | .hash z => call (R := Try.Reply W.R S.RZ S.Wit S.G) (.hash z)
    | .simulate s => call (R := Try.Reply W.R S.RZ S.Wit S.G) (.simulate s)
    | .check s π => call (R := Try.Reply W.R S.RZ S.Wit S.G) (.check s π)
    | .guesses => call (R := Try.Reply W.R S.RZ S.Wit S.G) .guesses
end Scheme

/-- The same for programs on the public oracles and further calls. -/
def closeWorld {W : Ideal.World} {E α : Type} {RE : E → Type} (h : (e : E) → Prog W.Z W.R (RE e))
    (p : Prog (W.Z ⊕ E) (Two W.R RE) α) : Prog W.Z W.R α :=
  p.via fun | .inl z => call z | .inr e => h e
/-- Runs a program for each member of a list, in order. -/
def forEach {Q α β : Type} {R : Q → Type} (l : List α) (f : α → Prog Q R β) : Prog Q R (List β) :=
  l.foldr (fun a w => do let b ← f a; let bs ← w; pure (b :: bs)) (pure [])
/-- One call of a random oracle whose table the host keeps. -/
def lookup {Q A B : Type} {R : Q → Type} [Fintype B] [Nonempty B] (a : A) (T : A → Option B) : Prog Q R (B × (A → Option B)) :=
  match T a with
  | some b => pure (b, T)
  | none => (fun b => (b, update T a (some b))) <$> sample (unif B)

end Vrf.Ring
