import ThreeXors.ThinTables.Tables.SubspacesAndPublicSeeds

/-! # The noise

Definitions 13.10 and 13.12. A pair of noise specifications (`Chart`) lists the spaces of some independent uniform
tables, and the noise E(m) (`block`) is a polynomial in these tables and m. Noise products are called planes, and their
factors lanes. The frame g_* is `g₀`, and the argument m_* is `m₀`.

The definitions are symmetric: the given tables are `Tables A B`, and the hidden ones are `Tables B A`. -/

open scoped Classical

noncomputable section

namespace Pke.BiasedNoise

open Pke.Keys

/-- A noise specification over the frames `G`. Its spaces have the letters of Definition 13.10. -/
structure Chart (X G : Type) : Type 1 where
  /-- The noise products. -/
  Plane : Type
  [fintype : Fintype Plane]
  /-- The frame g(l) of a noise factor. -/
  frame : Plane × Bool → G
  /-- The two helper frames h(l, e) of a noise factor. -/
  helper : Plane × Bool → Bool → G
  /-- The space from which the frames of the other specification take a summand of their tables. -/
  S : Keys.Sub X
  /-- The cofactors of the multiples of the argument that the noise absorbs. -/
  P : Keys.Sub X
  /-- The space of the main cofactor p_l of a noise factor. -/
  L : Plane × Bool → Keys.Sub X
  /-- The space of the shifts that a noise factor absorbs. -/
  C : Plane × Bool → Keys.Sub X
  /-- The space of the mask t_l of a noise factor. -/
  B : Plane × Bool → Keys.Sub X
  /-- The spaces of the cofactors q_{l,e} of the tables of the helper frames. -/
  Q : Plane × Bool → Bool → Keys.Sub X
  /-- The space from which the table m_g of a frame takes its other summand. -/
  H : G → Keys.Sub X

attribute [instance] Chart.fintype

namespace Chart

variable {X G : Type} (A B : Chart X G)

/-- A noise factor: a noise product and one of its two sides. -/
abbrev Lane : Type := A.Plane × Bool

/-- The space M(g) of the table m_g of a frame. -/
def M (g : G) : Keys.Sub X := B.S ⊔ A.H g

/-- The space R(l) in which the noise factor z_l lies. -/
def R (l : A.Lane) : Keys.Sub X := A.B l ⊔ A.C l

/-- The indices of the given tables m_g, t_l, q_{l,e} and p'_{l'}, in this order. Those of the hidden tables are
`Draw B A`. -/
abbrev Draw : Type := G ⊕ A.Lane ⊕ A.Lane × Bool ⊕ B.Lane

/-- The space from which a given table is drawn. -/
def space : Draw A B → Keys.Sub X
  | .inl g => A.M B g
  | .inr (.inl l) => A.B l
  | .inr (.inr (.inl p)) => A.Q p.1 p.2
  | .inr (.inr (.inr l)) => B.L l

/-- The given tables, each as a member of its space. The coins of the noise are a uniform pair in
`Coins A B × Coins B A`. -/
abbrev Coins : Type := ∀ j, A.space B j

/-- A family of tables with the indices of the given tables. -/
abbrev Tables : Type := Draw A B → Table X

variable {A B}

/-- The drawn tables, without the information that they lie in their spaces. -/
def Coins.val (ω : Coins A B) : Tables A B := fun j => ω j

namespace Tables
variable (T : Tables A B)

/-- The table m_g of a frame. -/
abbrev m (g : G) : Table X := T (.inl g)

/-- The mask t_l of a noise factor. -/
abbrev t (l : A.Lane) : Table X := T (.inr (.inl l))

/-- The cofactor q_{l,e} of the table of a helper frame. -/
abbrev q (l : A.Lane) (e : Bool) : Table X := T (.inr (.inr (.inl (l, e))))

/-- The main cofactor p'_l of a noise factor of the other specification. -/
abbrev w (l : B.Lane) : Table X := T (.inr (.inr (.inr l)))

/-- The part t_l + ∑ m_{h(l,e)} q_{l,e} of a noise factor, which involves only given tables. -/
def offset (l : A.Lane) : Table X := T.t l + ∑ e, T.m (A.helper l e) * T.q l e

/-- The noise factor z_l, for the main cofactors `p`. -/
def lane (p : A.Lane → Table X) (l : A.Lane) : Table X := T.offset l + T.m (A.frame l) * p l

open Classical in
/-- The same tables, with the argument `m₀` in place of the table of the frame `g₀`. -/
noncomputable def withFrame (g₀ : G) (m₀ : Table X) : Tables A B := Function.update T (.inl g₀) m₀

end Tables

/-- The sum of the noise products, given their factors `z`. -/
def pairs {P : Type} [Fintype P] (z : P × Bool → Table X) : Table X := ∑ π, z (π, false) * z (π, true)

variable [Fintype G]

/-- The noise vector, for the given tables `T` and the hidden tables `T'`. Its first component z_* has the index `none`,
and the others are the primed factors. -/
def N (T : Tables A B) (T' : Tables B A) : Option B.Lane → Table X
  | none => ∑ g, T.m g * T'.m g + pairs (T.lane T'.w)
  | some l => T'.lane T.w l

/-- Multiplies the factors of a noise vector in pairs, and adds the products to its first component. -/
def fold {P : Type} [Fintype P] (v : Option (P × Bool) → Table X) : Table X := v none + pairs fun l => v (some l)

/-- The polynomial (13.4), in the given tables `T` and the hidden tables `T'`. -/
def E (T : Tables A B) (T' : Tables B A) : Table X := fold (N T T')

variable (A B)

/-- The noise E(m₀), as a function of its coins. -/
noncomputable def block (g₀ : G) (m₀ : Table X) (ω : Coins A B × Coins B A) : Table X :=
  E (ω.1.val.withFrame g₀ m₀) ω.2.val

/-- The space of shifts: m₀P for the first component, and C'(l) for each primed factor. -/
def shifts (m₀ : Table X) : Submodule F2 (Option B.Lane → Table X) :=
  .pi Set.univ fun o => o.elim (scale m₀ A.P) B.C

/-- The specification `A` is thin in `U` relative to `B`. -/
structure Thin (U : Keys.Sub X) : Prop where
  /-- The noise products lie in `U`. -/
  range : ∀ π, A.R (π, false) * A.R (π, true) ≤ U
  /-- The product of the table of a frame with a member of S lies in `U`. -/
  frame : ∀ g, A.M B g * A.S ≤ U
  /-- The summand m_{g(l)} p_l of a noise factor lies in C(l). -/
  leg : ∀ l, A.M B (A.frame l) * A.L l ≤ A.C l
  /-- The summands m_{h(l,e)} q_{l,e} lie in R(l). -/
  helper : ∀ l e, A.M B (A.helper l e) * A.Q l e ≤ A.R l

/-- The specification is pointed: `g₀` is not a helper frame, and the space S and the spaces of the masks contain 1. -/
structure Pointed (g₀ : G) : Prop where
  helper_ne : ∀ l e, A.helper l e ≠ g₀
  H_eq : A.H g₀ = ⊥
  one_S : 1 ∈ A.S
  one_B : ∀ l, 1 ∈ A.B l

end Chart

/-- The indicator of the common zeros of the tables `κ`. For the aggregates, this is the public set. -/
def zeros {X ι : Type} [Fintype ι] (κ : ι → Table X) : Table X := ∏ i, (1 + κ i)

namespace Chart

variable {X G ι : Type} [Fintype X] [Fintype G] [Fintype ι] (V : ι → Keys.Sub X) (A B : Chart X G) (g₀ : G)

/-- What the distinguisher of Definition 13.12 sees: the aggregates `κ`, the given tables, and the noise vector plus the
shift `z` on the public set. -/
noncomputable def view (m₀ : Table X) (κ : ∀ i, V i) (ω : Coins A B × Coins B A) (z : Option B.Lane → Table X) :
    (ι → Table X) × Tables A B × (Option B.Lane → Table X) :=
  (fun i => κ i, ω.1.val.withFrame g₀ m₀,
    fun o => zeros (fun i => (κ i : Table X)) * (N (ω.1.val.withFrame g₀ m₀) ω.2.val o + z o))

/-- **Invariance under shifts** (Definition 13.12), with aggregates drawn from the spaces `V`. For every argument,
adding a uniform shift to the noise vector cannot be detected on the public set, even by someone who knows the given
tables. -/
def Shifts (s : ℕ) (ε : ℝ) : Prop :=
  ∀ m₀, (law fun p : (∀ i, V i) × Coins A B × Coins B A => view V A B g₀ m₀ p.1 p.2 0) ≈[s, ε]
    law fun p : ((∀ i, V i) × Coins A B × Coins B A) × A.shifts B m₀ => view V A B g₀ m₀ p.1.1 p.1.2 p.2

end Chart

end Pke.BiasedNoise
