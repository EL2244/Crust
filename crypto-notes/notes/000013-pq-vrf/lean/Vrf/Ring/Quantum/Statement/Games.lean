import Vrf.Ring.Statement.SharedAscon
import Vrf.Qrom.Statement.Played
/-! # What Theorem 1 asks of the function and of the proof system, against quantum queries

A quantum attacker enters as a counted program (Vrf.Qrom.Counted). Each game stands beside a side world `E` of tables, whose calls
are free. The oracles of the proof system are any tables `E₀`, such as random oracles with ideal ciphers. No game reads a list of
queries: soundness takes the place of extraction, and the simulator tests guesses as they come. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk Vrf.Qrom
open Quantum (Tabled)

/-! ## The function -/
section
variable {W : Ideal.World} {K A V G : Type} {RG : G → Type}
/-- The chance of a true result, for a game that may read the tables `ω` to judge. -/
def chanceBy (W : Ideal.World) (E : Env G RG) (p : W.Ω → Prog (W.Z ⊕ G) (Two W.R RG) Prop) : ℝ :=
  ((W.μ.bind fun ω => (Core.beside (.fixed (W.g ω)) E).law (p ω)) True).toReal
/-- **ε_twin:** the attacker lists a label and a value that two keys fit. It need not know the keys. -/
def twin (F : Fn W K A V) (E : Env G RG) (B : Prog (W.Z ⊕ G) (Two W.R RG) (List (A × V))) : ℝ := chanceBy W E fun ω =>
  (fun l => ∃ c ∈ l, ∃ k k', k ≠ k' ∧ (F k c.1).val ω = c.2 ∧ (F k' c.1).val ω = c.2) <$> B
/-- A teller asks for a member's value at a label, and tests a guess at a member's key. -/
abbrev Tell (U : ℕ) (K A V : Type) : Fin U × A ⊕ Fin U × K → Type := Two (fun _ => V) fun _ => Bool
abbrev Teller (W : Ideal.World) (RG : G → Type) (U : ℕ) (K A V : Type) := Prog ((W.Z ⊕ G) ⊕ (Fin U × A ⊕ Fin U × K)) (Two (Two W.R RG) (Tell U K A V))
variable {U : ℕ} {α : Type}
/-- Values from the table `f`, and tests from `t`. -/
def telling (f : Fin U × A → V) (t : Fin U × K → Bool) (D : Teller W RG U K A V α) : Prog (W.Z ⊕ G) (Two W.R RG) α :=
  D.via fun | .inl z => call z | .inr (.inl p) => pure (f p) | .inr (.inr p) => pure (t p)
/-- Oracles and tests may be called in superposition. Values are asked for classically. -/
def Tell.oracle {Q : Type} : Q ⊕ (Fin U × A ⊕ Fin U × K) → Bool | .inr (.inl _) => false | _ => true
def Tell.test {Q : Type} : Q ⊕ (Fin U × A ⊕ Fin U × K) → Bool | .inr (.inr _) => true | _ => false
def onTell (o : W.Z → Bool) : (W.Z ⊕ G) ⊕ (Fin U × A ⊕ Fin U × K) → Bool | .inl (.inl z) => o z | c => Tell.test c
/-- Tests and the calls of public oracles that `o` marks count together, `j` in a routine, and `v` values are asked for. -/
def Teller.Fits (D : Teller W RG U K A V α) (o : W.Z → Bool) (j q d h v : ℕ) : Prop :=
  Counted Tell.oracle (onTell o) j q d h D ∧ Law.Calls (!Tell.oracle ·) D v
/-- A lister makes such calls, and lists `n` pairs at most. -/
def Lists (B : Prog (W.Z ⊕ G) (Two W.R RG) (List (A × V))) (o : W.Z → Bool) (j q d h n : ℕ) : Prop :=
  Counted all (Sum.elim o fun _ => false) j q d h B ∧ Leaves (·.length ≤ n) B
variable [Fintype K] [Nonempty K] [Fintype A] [Fintype V] [Nonempty V] (F : Fn W K A V) (E : Env G RG)
def tellReal (D : Teller W RG U K A V Prop) : ℝ := chanceBy W E fun ω => do
  let k ← sample (unif (Fin U → K))
  telling (fun p => (F (k p.1) p.2).val ω) (fun p => decide (k p.1 = p.2)) D
def tellIdeal (D : Teller W RG U K A V Prop) : ℝ := chanceBy W E fun _ => do
  let f ← sample (unif (Fin U × A → V))
  telling f (fun _ => false) D
/-- **ε_tell:** the weak PRF game, with tests that pass at the member's key in the real world and never in the ideal one. -/
def tell (D : Teller W RG U K A V Prop) : ℝ := |tellReal F E D - tellIdeal E D|
end

/-! ## The proof system -/
namespace Scheme
variable {W : Ideal.World} {K X M V G α : Type} (S : Scheme W K X M V) {RG : G → Type}
/-- Programs on the public oracles, the side world and the proof system's oracles. -/
abbrev Wide (RG : G → Type) := Nizk.World (Two W.R RG) S.RZ
def wide (E : Env G RG) (E₀ : Env S.Z S.RZ) : Env ((W.Z ⊕ G) ⊕ S.Z) (Two (Two W.R RG) S.RZ) := Core.beside (Core.beside W.env E) E₀
/-- The statement with its public data. -/
def full (s : S.St) : S.Wide RG (S.St × S.C) := (s, ·) <$> up (up (S.inst s).prog)
/-- An accepted proof of a statement that has no witness. -/
def lies (E : Env G RG) (E₀ : Env S.Z S.RZ) (B : S.Wide RG (S.St × S.Pf)) : ℝ :=
  S.Γ.sound (S.wide E E₀) do let x ← B; (·, x.2) <$> S.full x.1
/-- **Soundness.** The attacker makes `q` queries in `d` layers and `h` classical ones to the proof system's oracles. -/
def QSound (E₀ : Env S.Z S.RZ) (b : (q d h : ℕ) → ℝ) : Prop := ∀ (G : Type) (RG : G → Type) (E : Env G RG) (B : S.Wide RG (S.St × S.Pf)) q d h,
  Tabled E all → Counted all Sum.isRight 1 q d h B → S.lies E E₀ B ≤ b q d h

/-- The proof system's oracles, and the test (n, g): the witness of the proof number n, if its secret is g. -/
abbrev Probe : S.Z ⊕ ℕ × S.G → Type := Two S.RZ fun _ => Option S.Wit
/-- A simulator with tests. It makes proofs from statements, and answers queries from its state, the oracles and a test. -/
structure Told where
  (τ : Type) (start : τ)
  query : τ → (z : S.Z) → Prog _ S.Probe (S.RZ z)
  simulate : S.St × S.C → τ → Prog S.Z S.RZ (Option S.Pf × τ)
/-- An attacker that asks for proofs. A request is a statement with something in `I`. -/
abbrev Wants (RG : G → Type) (I : Type) := Asker (Two W.R RG) S.RZ S.St I S.Pf
/-- It makes `q` queries in `d` layers and `h` classical ones to the proof system's oracles, and `n` classical requests. -/
def Wants.Fits {I : Type} (B : S.Wants RG I α) (q d h n : ℕ) : Prop :=
  Counted (fun c => !(c matches .prove ..)) (· matches .hash _) 1 q d h B ∧ Law.Calls (· matches .prove ..) B n
/-- The real prover. A request without a witness is refused. -/
def proving : (c : Nizk.Ask (W.Z ⊕ G) S.Z S.St S.Wit) → S.Wide RG (c.Reply (Two W.R RG) S.RZ S.Pf)
  | .other g => call (R := Two (Two W.R RG) S.RZ) (.inl g)
  | .hash z => call (R := Two (Two W.R RG) S.RZ) (.inr z)
  | .prove s w => do let x ← S.full s; if S.rel x w then own (S.Γ.prove x w) else pure none
variable {S} (T : S.Told)
/-- A query, with the tests answered by `t`. -/
def Told.ask (t : ℕ × S.G → Option S.Wit) (u : T.τ) (z : S.Z) : Prog S.Z S.RZ (S.RZ z) :=
  (T.query u z).via fun | .inl z => call z | .inr p => pure (t p)
/-- The simulator in the prover's place. The game keeps the witnesses, the oldest first, and answers the tests. -/
def Told.host : (c : Nizk.Ask (W.Z ⊕ G) S.Z S.St S.Wit) → T.τ × List S.Wit → S.Wide RG (c.Reply (Two W.R RG) S.RZ S.Pf × T.τ × List S.Wit)
  | .other g, u => (·, u) <$> call (R := Two (Two W.R RG) S.RZ) (.inl g)
  | .hash z, u => (·, u) <$> own (T.ask (fun p => u.2[p.1]?.filter fun w => decide (S.Γ.secret w = p.2)) u.1 z)
  | .prove s w, u => do
    let x ← S.full s
    if S.rel x w then (fun r => (r.1, r.2, u.2 ++ [w])) <$> own (T.simulate x u.1) else pure (none, u)
variable (E : Env G RG) (E₀ : Env S.Z S.RZ)
/-- ε_zk: the gap between the prover and the simulator with tests. The attacker chooses the witnesses. -/
def Told.gap (B : S.Wants RG S.Wit Prop) : ℝ :=
  |(S.wide E E₀).Pr (B.via S.proving) - (S.wide E E₀).Pr (Prod.fst <$> B.serve T.host (T.start, []))|
/-- The simulator with no witness, for any statement, true or false. All tests fail. The state lists the statements. -/
def Told.bare : (c : Nizk.Ask (W.Z ⊕ G) S.Z S.St Unit) → T.τ × List S.St → S.Wide RG (c.Reply (Two W.R RG) S.RZ S.Pf × T.τ × List S.St)
  | .other g, u => (·, u) <$> call (R := Two (Two W.R RG) S.RZ) (.inl g)
  | .hash z, u => (·, u) <$> own (T.ask (fun _ => none) u.1 z)
  | .prove s _, u => do let x ← S.full s; (fun r => (r.1, r.2, s :: u.2)) <$> own (T.simulate x u.1)
/-- ε_ss: an accepted proof, under the simulator's answers, of a statement that has no witness and was not simulated. -/
def Told.lies (B : S.Wants RG Unit (S.St × S.Pf)) : ℝ := (S.wide E E₀).Pr do
  let r ← B.serve T.bare (T.start, [])
  let x ← S.full r.1.1
  let ok ← own ((S.Γ.verify x r.1.2).via (T.ask (fun _ => none) r.2.1))
  pure (ok = true ∧ r.1.1 ∉ r.2.2 ∧ ¬ ∃ w, S.rel x w)
/-- **Zero knowledge with tests.** -/
def Told.Hides (ε : (q d h n : ℕ) → ℝ) : Prop := ∀ (G : Type) (RG : G → Type) (E : Env G RG) (B : S.Wants RG S.Wit Prop) q d h n,
  Tabled E all → B.Fits S q d h n → T.gap E E₀ B ≤ ε q d h n
/-- **Simulation soundness.** -/
def Told.Sound (b : (q d h n : ℕ) → ℝ) : Prop := ∀ (G : Type) (RG : G → Type) (E : Env G RG) (B : S.Wants RG Unit (S.St × S.Pf)) q d h n,
  Tabled E all → B.Fits S q d h n → T.lies E E₀ B ≤ b q d h n
/-- A query draws nothing, makes one test at most and one call of the oracles at most. So it may be in superposition. -/
def Told.Lifts : Prop := ∀ u z, Reads all Sum.isRight (T.query u z) 1 ∧ Reads all Sum.isLeft (T.query u z) 1

/-! ## The ring VRF in the shared games -/
variable (S) (Y : Type) [Fintype Y] [Nonempty Y]
/-- The outer hash. -/
def outerHash (X V Y : Type) [Fintype Y] [Nonempty Y] : Env (X × V) fun _ => Y := .random fun _ => unif Y
/-- The public oracles, the proof system's and the outer hash. With random oracles it is `Scheme.hashes`. -/
def upon : Env _ (S.Hashes Y) := Core.beside (Core.beside W.env E₀) (outerHash X V Y)
variable {S}
/-- A verifier that reads the ring: only listed keys have paths, and a root names one list. -/
structure Listed.Read (L : S.Listed) : Prop where
  closed : ∀ ω g p v, (S.T.opens ((S.T.root g).val ω) p v).val ω → v ∈ S.T.keys g
  one : ∀ ω l l' g g', L.ring l = some g → L.ring l' = some g' → (S.T.root g).val ω = (S.T.root g').val ω → l = l'
/-- The code on the public oracles draws nothing, and nor does the verifier. -/
structure Plain (S : Scheme W K X M V) : Prop where
  (F : ∀ k a, NoDraw (S.F k a).prog) (root : ∀ g, NoDraw (S.T.root g).prog) (inst : ∀ s, NoDraw (S.inst s).prog)
  (wit : ∀ s k p, NoDraw (S.wit s k p).prog) (verify : ∀ s π, NoDraw (S.Γ.verify s π))
variable [Fintype K] [Nonempty K] [Fintype V] [Nonempty V]
/-- **The simulator** of `Listed.blind`, on a simulator whose tests all fail. -/
def Listed.told (L : S.Listed) (U : ℕ) : (L.vrf Y).Blind U where
  τ := T.τ × List ((X × V) × Y)
  Z := X × Y
  V _ := V
  ν _ := unif V
  start := (·, T.start, []) <$> sample (unif (Fin U → V))
  oracle
    | .inl (.inl z), t => (·, t) <$> below Y (up (call z))
    | .inl (.inr z), t => (·, t) <$> below Y (own (T.ask (fun _ => none) t.1 z))
    | .inr a, t => (·, t) <$> (t.2.find? (·.1 = a)).elim (up (S.out a)) fun e => pure e.2
  prove l x m _ y t := (L.ring l).elim (pure ((none, ()), t)) fun g => do
    let v : V ← call (R := Two (S.Hashes Y) fun _ : X × Y => V) (.inr (x, y))
    let root ← below Y (up (S.T.root g).prog)
    let c ← below Y (up (S.inst ⟨root, x, m, v⟩).prog)
    let r ← below Y (own (T.simulate (⟨root, x, m, v⟩, c) t.1))
    pure ((r.1.map (v, ·), ()), r.2, ((x, v), y) :: t.2)
end Scheme

end Vrf.Ring
