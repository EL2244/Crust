import QuantumIdealCipher.Chains.Subspaces

/-! # Databases as presentations

A space of formal sums with total round functions on it is an algebraic structure, and a database is a list of equations
that hold in it. The database presents the structure if these equations imply all the others, as with generators and
relations for a group. Then every other answer is as fresh as the equations allow.

The presentations of one structure play the part of a class of the paper (Definition 10.14). Working in one fixed
structure removes every "up to a change of variables", and with it amalgamation, confluence and the uniqueness of
closures (Lemmas 10.12, 10.13, 10.15 and 10.17, and Corollary 10.18): adding true equations to a presentation gives
another. -/

noncomputable section
namespace QuantumIdealCipher
variable {net : Network} {V V' : Type} [AddCommGroup V] [Module F2 V] [AddCommGroup V'] [Module F2 V']

/-- Some entries, and a subspace that is to contain their words and the words known outside. -/
structure Database (net : Network) (V : Type) [AddCommGroup V] [Module F2 V] where
  space : Submodule F2 V
  rounds : Set (net.Round V)
  ciphers : Set (net.Cipher V)

namespace Database
variable (A : Database net V) (F : Oracle net.roundShape V)

/-- After the substitution `φ`, the entries are true of the round functions `F'` and of their cipher. -/
structure TrueOf (F' : Oracle net.roundShape V') (φ : V →ₗ[F2] V') : Prop where
  rounds : ∀ w ∈ A.rounds, w.map φ ∈ F'.entries
  ciphers : ∀ e ∈ A.ciphers, e.map φ ∈ F'.cipher.entries

/-- The database is finite, its entries are true of `F`, and everything else about `F` follows from them. -/
structure Presents : Prop where
  fg : A.space.FG
  rounds_mem : A.rounds ⊆ F.entries
  rounds_in : ∀ w ∈ A.rounds, w.In A.space
  ciphers_mem : A.ciphers ⊆ F.cipher.entries
  ciphers_in : ∀ e ∈ A.ciphers, e.In A.space
  /-- Every word can be computed from the space. -/
  generates : ∀ U, A.space ≤ U → reach F U ≤ U → ∀ v, v ∈ U
  /-- A substitution that makes the entries true extends to one that makes all of `F` true. -/
  universal : ∀ (V' : Type) [AddCommGroup V'] [Module F2 V'] (F' : Oracle net.roundShape V') (φ : V →ₗ[F2] V'),
    A.TrueOf F' φ → ∃ ψ : V →ₗ[F2] V', (∀ v ∈ A.space, ψ v = φ v) ∧ ∀ w ∈ F.entries, w.map ψ ∈ F'.entries

end Database

/-- The round entries of `Z` in `R` are all of them, or lie on an arc of at most five (for Even–Mansour, four). -/
def Cycle.WholeOrShort {F : Oracle net.roundShape V} (Z : Cycle F) (R : Set (net.Round V)) : Prop :=
  Z ∈ cycles F R ∨ ∃ α : Arc net, α.Short (net.d + 3) ∧ ∀ j : Fin net.r, Z.round j ∈ R → α.HasRound j

/-- A presentation in which every chain through the cipher is complete or short (Definition 10.4). -/
structure Database.Admissible (A : Database net V) (F : Oracle net.roundShape V) : Prop extends A.Presents F where
  short : ∀ Z : Cycle F, Z.cipher ∈ A.ciphers → Z.WholeOrShort A.rounds

/-- An admissible presentation in which every cycle with a window is complete. -/
structure Database.Closed (A : Database net V) (F : Oracle net.roundShape V) : Prop extends A.Admissible F where
  saturated : Saturated F A.rounds
  cipher : ∀ Z ∈ cycles F A.rounds, Z.cipher ∈ A.ciphers

/-- Apart from finitely many entries, the round functions answer with fresh variables. -/
def Generic (F : Oracle net.roundShape V) : Prop := ∃ A : Database net V, A.Presents F ∧ A.ciphers = ∅

/-- The simulator's table, while the attacker knows `K`: the round entries of the least closed presentation. In the real
world the table is `F.held K`. -/
def ideal (F : Oracle net.roundShape V) (K : Submodule F2 V) : Set (net.Round V) :=
  {w | ∀ A : Database net V, A.Closed F → K ≤ A.space → w ∈ A.rounds}

/-- The cipher's table, while the attacker knows `K`. -/
def idealCiphers (F : Oracle net.roundShape V) (K : Submodule F2 V) : Set (net.Cipher V) :=
  F.cipher.held (K ⊔ spanOf (ideal F K))

end QuantumIdealCipher
