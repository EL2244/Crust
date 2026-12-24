import Games.Layer.Subst
/-! Signers that keep a state. Their forgery games are the standard games of a scheme that holds the state in one extra oracle, a memory
cell the forger cannot query. -/
open Sylvanite
namespace Games
variable {Q M PK SK S α σ : Type} {R : Q → Type}

/-- A signature scheme whose signer returns a new secret key with each signature. -/
structure Stateful (Q : Type) (R : Q → Type) (M PK SK S : Type) where
  keygen : Comp Q R (PK × SK)
  sign : PK → SK → M → Comp Q R (S × SK)
  verify : PK → M → S → Comp Q R Bool

variable (X : Stateful Q R M PK SK S)

/-- Passes queries on, signs messages with the present key and lists them with their signatures. -/
def Stateful.signer (pk : PK) : ∀ q : Q ⊕ M, List (M × S) × SK → Comp Q R (SumR R (fun _ => S) q × List (M × S) × SK)
  | .inl q, l => .query q fun r => .pure (r, l)
  | .inr m, l => (X.sign pk l.2 m).bind fun s => .pure (s.1, (m, s.1) :: l.1, s.2)

def Stateful.forge (fresh : List (M × S) → M × S → Bool) (A : Forger Q R M PK S) : Comp Q R Bool :=
  X.keygen.bind fun k => ((A k.1).sim (X.signer k.1) ([], k.2)).bind fun o =>
    (X.verify k.1 o.1.1 o.1.2).bind fun v => .pure (fresh o.2.1 o.1 && v)

open Classical in
noncomputable def Stateful.euf := X.forge fun l o => decide (o.1 ∉ l.map Prod.fst)
open Classical in
noncomputable def Stateful.suf := X.forge fun l o => decide (o ∉ l)

/-- The first signature, on `m`, verifies. -/
def Stateful.first (m : M) : Comp Q R Bool := X.keygen.bind fun k => (X.sign k.1 k.2 m).bind fun s => X.verify k.1 m s.1

/-- The oracle and a cell, which stores a key and returns the one that it held. -/
abbrev Celled (R : Q → Type) (SK : Type) : Q ⊕ SK → Type := SumR R fun _ => Option SK
def cell : ∀ q : Q ⊕ SK, Option SK → Comp Q R (Celled R SK q × Option SK)
  | .inl q, c => .query q fun r => .pure (r, c)
  | .inr k, c => .pure (c, some k)
def outer (SK : Type) (q : Q) : Comp (Q ⊕ SK) (Celled R SK) (R q) := .ask (R := Celled R SK) (.inl q)

/-- The scheme without state: it takes the key from the cell, the first time from its argument, signs and puts the new key back. -/
def Stateful.celled : Scheme (Q ⊕ SK) (Celled R SK) M PK SK S where
  keygen := X.keygen.subst (outer SK)
  sign pk sk m := .query (.inr sk) fun c : Option SK => ((X.sign pk (c.getD sk) m).subst (outer SK)).bind fun s => .query (.inr s.2) fun _ => .pure s.1
  verify pk m s := (X.verify pk m s).subst (outer SK)

theorem beside_cell (c : Comp Q R α) (k : Option SK) : (c.subst (outer SK)).sim cell k = c.bind fun a => .pure (a, k) := by
  rw [sim_subst]; exact sim_pass ..

theorem Stateful.signer_celled (pk sk) (A : Comp (Q ⊕ M) (SumR R fun _ => S) α) (l) (c : Option SK) (K : α × List (M × S) → Comp Q R σ) :
    (((A.subst (withSigner M S (outer SK))).sim (X.celled.signer pk sk) l).sim cell c).bind (fun o => K o.1) =
      (A.sim (X.signer pk) (l, c.getD sk)).bind fun o => K (o.1, o.2.1) := by
  induction A generalizing l c with
  | pure a => rfl
  | sample p k ih => exact congrArg _ (funext fun b => ih b l c)
  | query q k ih =>
    rcases q with q | m
    · exact congrArg _ (funext fun r => ih r l c)
    · simp only [Comp.subst, withSigner, Comp.ask, Comp.bind, Comp.sim, Scheme.signer, celled, cell, sim_bind, bind_assoc, beside_cell, signer]
      exact congrArg _ (funext fun s => ih s.1 _ (some s.2))

/-- The game with state is the standard game with the cell, empty at the start. -/
theorem Stateful.forge_celled (fresh) (A : Forger Q R M PK S) :
    ((X.celled.forge fresh fun pk => (A pk).subst (withSigner M S (outer SK))).sim cell none).bind (fun o => .pure o.1) = X.forge fresh A := by
  simp only [Scheme.forge, forge, sim_bind, bind_assoc, celled, beside_cell, Comp.bind, Comp.sim]
  exact congrArg _ (funext fun k => X.signer_celled k.1 k.2 (A k.1) [] none fun o => (X.verify k.1 o.1.1 o.1.2).bind fun v => .pure (fresh o.2 o.1 && v))

/-- A signer that keeps its key plays the standard game. -/
theorem Scheme.forge_stateful (Y : Scheme Q R M PK SK S) (fresh) (A : Forger Q R M PK S) :
    Stateful.forge ⟨Y.keygen, fun pk sk m => (Y.sign pk sk m).bind fun s => .pure (s, sk), Y.verify⟩ fresh A = Y.forge fresh A := by
  refine congrArg (Comp.bind _) (funext fun k => ?_)
  rw [sim_map (fun l => (l, k.2)) (Y.signer k.1 k.2), bind_assoc]
  · rfl
  · rintro (q | m) l <;> simp [Stateful.signer, Scheme.signer, Comp.bind, bind_assoc]

end Games
