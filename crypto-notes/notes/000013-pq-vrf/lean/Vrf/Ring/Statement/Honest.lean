import Vrf.Ring.Statement.Scheme
/-! # Theorem 1, parts 3 and 4: honest members

`U` honest members are fixed at the start, and the attacker gets their public keys. It may ask a member for its value on
any input, or for a proof with any input, message, root and path. A member refuses (`none`) if the path does not show its
key under the root, and its prover may give up (`some (v, none)`); the attacker sees both. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
namespace Scheme
variable {W : Ideal.World} {K X M V Y α : Type} (S : Scheme W K X M V) {U : ℕ}

inductive Ask (U : ℕ) | world (z : W.Z) | hash (z : S.Z) | value (i : Fin U) (x : X)
  | prove (i : Fin U) (root : S.T.Root) (p : S.T.Path) (x : X) (m : M)
abbrev Ask.Reply : S.Ask U → Type
  | .world z => W.R z | .hash z => S.RZ z | .value .. => V | .prove .. => Option (V × Option S.Pf)
abbrev Asks (U : ℕ) := Prog (S.Ask U) (Ask.Reply S)
abbrev Attacker (U : ℕ) (α : Type) := (Fin U → V) → S.Asks U α

/-- The honest members, with keys `k` and public keys `pk`. -/
def member (k : Fin U → K) (pk : Fin U → V) : (c : S.Ask U) → S.Base (c.Reply S)
  | .world z => call (R := Two W.R S.RZ) (.inl z)
  | .hash z => call (R := Two W.R S.RZ) (.inr z)
  | .value i x => up (S.F (k i) (some x)).prog
  | .prove i root p x m => do
    if ← up (S.T.opens root p (pk i)).prog then
      let v ← up (S.F (k i) (some x)).prog
      (fun π => some (v, π)) <$> S.prove ⟨root, x, m, v⟩ (k i) p
    else pure none
/-- Calls for the members' values, at the word "key" or at an input. -/
abbrev Vals (U : ℕ) (X V : Type) : Fin U × Option X → Type := fun _ => V
/-- The members in the simulated world: values come from the further calls, and proofs from their statements alone. -/
def shadow (pk : Fin U → V) : (c : S.Ask U) → S.Sim _ (Vals U X V) (c.Reply S)
  | .world z => S.pub (call z)
  | .hash z => call (R := Try.Reply (Two W.R (Vals U X V)) S.RZ S.Wit S.G) (.hash z)
  | .value i x => S.further (RE := Vals U X V) (i, some x)
  | .prove i root p x m => do
    if ← S.pub (S.T.opens root p (pk i)).prog then
      let v : V ← S.further (RE := Vals U X V) (i, some x)
      let c ← S.pub (S.inst ⟨root, x, m, v⟩).prog
      (fun π => some (v, π)) <$> call (R := Try.Reply (Two W.R (Vals U X V)) S.RZ S.Wit S.G) (.simulate (⟨root, x, m, v⟩, c))
    else pure none
/-- The attacker in the simulated world, with the public keys. -/
def simulated (A : S.Attacker U α) : S.Sim _ (Vals U X V) ((Fin U → V) × α) := do
  let pk ← each U fun i => S.further (RE := Vals U X V) (i, none)
  (pk, ·) <$> (A pk).via (S.shadow pk)

variable [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V]
/-- The real world. -/
def real (A : S.Attacker U Prop) : ℝ := S.Pr fun _ => do
  let k ← sample (unif (Fin U → K))
  let pk ← each U fun i => up (S.F (k i) none).prog
  (A pk).via (S.member k pk)
/-- The ideal world: public keys and values are independent uniform strings, one for each member and input, and proofs
are simulated from their statements. -/
def ideal (A : S.Attacker U Prop) : ℝ := prfIdeal (S.inside false (Prod.snd <$> S.simulated A))

/-- The reduction to hiding draws the keys, and hands each statement with its witness to the proof system's game. -/
def zkR (A : S.Attacker U Prop) : Asker W.R S.RZ (S.St × S.C) S.Wit S.Pf Prop := do
  let pub {α : Type} (p : Prog W.Z W.R α) : Asker W.R S.RZ (S.St × S.C) S.Wit S.Pf α :=
    p.via fun z => call (R := Nizk.Ask.Reply W.R S.RZ S.Pf) (.other z)
  let k ← sample (unif (Fin U → K))
  let pk ← each U fun i => pub (S.F (k i) none).prog
  (A pk).via fun
    | .world z => pub (call z)
    | .hash z => call (R := Nizk.Ask.Reply W.R S.RZ S.Pf) (.hash z)
    | .value i x => pub (S.F (k i) (some x)).prog
    | .prove i root p x m => do
      if ← pub (S.T.opens root p (pk i)).prog then
        let v ← pub (S.F (k i) (some x)).prog
        let c ← pub (S.inst ⟨root, x, m, v⟩).prog
        let w ← pub (S.wit ⟨root, x, m, v⟩ (k i) p).prog
        (fun π => some (v, π)) <$> call (R := Nizk.Ask.Reply W.R S.RZ S.Pf) (.prove (⟨root, x, m, v⟩, c) w)
      else pure none
/-- Some guess of the simulator's list opens an honest public key. Each guess costs one evaluation. -/
def opened (pk : Fin U → V) : S.Sim _ (Vals U X V) Prop := do
  let l : List ((S.St × S.C) × S.G) ← call (R := Try.Reply (Two W.R (Vals U X V)) S.RZ S.Wit S.G) .guesses
  (fun vs => ∃ i, pk i ∈ vs) <$> forEach l fun g => S.pub (S.F (S.keyOf g.2) none).prog
/-- The distinguisher accepts if the attacker does, or if a guess opens an honest public key. -/
def prfR (A : S.Attacker U Prop) : PrfAdv W U (Option X) V := S.inside true do
  let r ← S.simulated A
  (r.2 ∨ ·) <$> S.opened r.1
/-- The attacker with the opposite verdict. -/
def flip (A : S.Attacker U Prop) : S.Attacker U Prop := fun pk => Not <$> A pk

/-! ## Forging and framing -/
/-- A proof for a ring that the verifier reads or whose root it computed, or one under any root with a member and an
input whose output it is said to share. -/
inductive Forgery (U : ℕ) | ring (g : S.T.Ring) (x : X) (m : M) (v : V) (π : S.Pf)
  | frame (s : S.St) (π : S.Pf) (i : Fin U) (x' : X)
/-- A forger also calls the outer hash `H′`. -/
abbrev Forges (U : ℕ) (Y : Type) := Prog (S.Ask U ⊕ X × V) (Two (Ask.Reply S) fun _ => Y)
abbrev Forger (U : ℕ) (Y : Type) := (Fin U → V) → S.Forges U Y (S.Forgery U)
/-- Lists the statements of the requests that members served. -/
def noting : (c : S.Ask U ⊕ X × V) → List S.St → S.Forges U Y (Two (Ask.Reply S) (fun _ => Y) c × List S.St)
  | .inl (.prove i root p x m), l => (fun r : Option (V × Option S.Pf) => (r, r.elim l fun r => ⟨root, x, m, r.1⟩ :: l)) <$>
      call (R := Two (Ask.Reply S) fun _ => Y) (.inl (.prove i root p x m))
  | c, l => (·, l) <$> call c
def base (p : S.Base α) : S.Asks U α := p.via fun
  | .inl z => call (R := Ask.Reply S) (.world z) | .inr z => call (R := Ask.Reply S) (.hash z)
variable [Fintype Y] [Nonempty Y]
/-- Runs the forger to its end. The result is the forgery, its statement, whether that is new, and whether the ring is wholly
honest or the two outputs are equal. -/
def claimed (A : S.Forger U Y) : S.Attacker U (S.Forgery U × S.St × S.Pf × Prop) := fun pk => aside (fun _ => unif Y) do
  let r ← (A pk).serve S.noting []
  match r.1 with
  | .ring g x m v π =>
    let root ← up (S.base (up (S.T.root g).prog))
    pure (r.1, ⟨root, x, m, v⟩, π, ⟨root, x, m, v⟩ ∉ r.2 ∧ ∀ a ∈ S.T.keys g, ∃ i, a = pk i)
  | .frame s π i x' =>
    let v' : V ← up (call (R := Ask.Reply S) (.value i x'))
    let y : Y ← call (R := Two (Ask.Reply S) fun _ => Y) (.inr (s.x, s.v))
    let y' : Y ← call (R := Two (Ask.Reply S) fun _ => Y) (.inr (x', v'))
    pure (r.1, s, π, s ∉ r.2 ∧ y = y')
/-- The forger wins with an accepted proof of a new statement, for a wholly honest ring or with a member's output. -/
def judged (A : S.Forger U Y) : S.Attacker U Prop := fun pk => do
  let r ← S.claimed A pk
  let ok ← S.base (S.verify r.2.1 r.2.2.1)
  pure (ok = true ∧ r.2.2.2)
/-- The forger beside simulated proofs, with its proof checked by the extractor. -/
def opening (A : S.Forger U Y) : S.Sim _ (Vals U X V) ((Fin U → V) × S.Forgery U × S.St × S.Found) := do
  let r ← S.simulated (S.claimed A)
  (r.1, r.2.1, r.2.2.1, ·) <$> S.check r.2.2.1 r.2.2.2.1
/-- The members' values, computed from their keys. -/
def values (k : Fin U → K) : (e : Fin U × Option X) → Prog W.Z W.R (Vals U X V e) := fun e => (S.F (k e.1) e.2).prog
def forgeExt (A : S.Forger U Y) : Trier W.R S.RZ (S.St × S.C) S.Wit S.Pf S.G Unit := do
  let k ← sample (unif (Fin U → K))
  (fun _ => ()) <$> S.close (S.values k) (S.opening A)
def forgeStray (A : S.Forger U Y) : Prog W.Z W.R (Option (S.T.Ring × S.T.Path × V)) := do
  let k ← sample (unif (Fin U → K))
  let r ← closeWorld (S.values k) (S.inside true (S.opening A))
  pure (match r.2.1, r.2.2.2.2 with | .ring g .., some f => some (g, f.2) | _, _ => none)
def forgeColl (A : S.Forger U Y) : Prog W.Z W.R (Option (Option X × K × K)) := do
  let k ← sample (unif (Fin U → K))
  let r ← closeWorld (S.values k) (S.inside true (S.opening A))
  pure (match r.2.1, r.2.2.2.2 with | .frame s _ i _, some f => some (some s.x, f.1, k i) | _, _ => none)
/-- Accepts if the extracted key or a guess opens an honest public key. -/
def forgePrf (A : S.Forger U Y) : PrfAdv W U (Option X) V := S.inside true do
  let r ← S.opening A
  ((∃ f ∈ r.2.2.2.2, ∃ i, f.2.2 = r.1 i) ∨ ·) <$> S.opened r.1
end Scheme

/-- **Theorem 1, part 3.** The real world passes the ideal one by at most ε_zk + ε_prf + U·|K|/|V|, and the same holds the
other way through the attacker with the opposite verdict. -/
def Secret : Prop := ∀ (W : Ideal.World) (K X M V : Type) [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V]
    (S : Scheme W K X M V) (U : ℕ) (A : S.Attacker U Prop),
  S.real A - S.ideal A ≤ S.Γ.slack S.env (S.zkR A) + prf S.F (S.prfR A) + U * Fintype.card K / Fintype.card V ∧
  S.ideal A - S.real A ≤ S.Γ.slack S.env (S.zkR (S.flip A)) + prf S.F (S.prfR (S.flip A)) + U * Fintype.card K / Fintype.card V
/-- **Part 4,** with `q` calls of `H′` by the forger and two by the judge. -/
def Unforgeable : Prop := ∀ (W : Ideal.World) (K X M V Y : Type) [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V]
    [Fintype Y] [Nonempty Y] (S : Scheme W K X M V) (U : ℕ) (A : S.Forger U Y) (q : ℕ), (∀ pk, (A pk).Calls second q) →
  S.real (S.judged A) ≤ S.Γ.slack S.env (S.zkR (S.judged A)) + S.Γ.simExt S.env (S.forgeExt A) + stray S.T (S.forgeStray A)
    + coll S.F (S.forgeColl A) + prf S.F (S.forgePrf A) + (q + 2) ^ 2 / (2 * Fintype.card Y) + U * Fintype.card K / Fintype.card V

end Vrf.Ring
