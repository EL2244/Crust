import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.PolynomialsInSymbols
import Foundations.Bits.DegreeSmul
import Foundations.Circuit.ClassW
import Foundations.Math.Growth
import Foundations.Notions.Encryption
import Foundations.Notions.Kdm
import Foundations.Program.Closure

/-! # Split masks and the symbolic sharing

This folder is Sections 23.6 and 23.7, which rebuild the tool Share so that its remainder can be cancelled again in a
later pass. For that, every monomial of the remainder must be a coefficient times symbols, which stand for uniform
tables, and the windows of both must be known.

This file has the two definitions. A split mask (`Draw`, Definition 23.23) replaces a uniform mask by a polynomial whose
product with a cofactor is already a sum of shares on two sides, up to a remainder. The symbolic sharing (`Sharing`,
Definition 23.34) splits many products of polynomials into such shares, modulo a constant number of aggregates. The
result, Theorem 23.35, is in `RealizationOfSharing`.

Windows come in pairs, as in Definition 23.1: all factors of a monomial are blind to `F`, and its coefficient is also
blind to `G`. -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys MvPolynomial Classical

/-- The multidegrees with at most `d` classes, all different and all in `A`. -/
def Distinct {Cl : Type} (A : Set Cl) (d : ℕ) : Set (Multiset Cl) := {t | t.Nodup ∧ t.card ≤ d ∧ ∀ c ∈ t, c ∈ A}

/-- The same without the empty multidegree, so that each monomial has a symbol that can be opened. -/
def Distinct₁ {Cl : Type} (A : Set Cl) (d : ℕ) : Set (Multiset Cl) := {t | t ≠ 0 ∧ t ∈ Distinct A d}

/-- The polynomials `v` can be substituted for the symbols of `S₀`: each is a sum of symbols of `S` with the same class
and at least the same window. This takes the place of the paper's extensions of a set of symbols. -/
def Symbols.Stands {X N Sy Cl : Type} [Fintype X] [DecidableEq X] (S : Symbols X N Cl) (S₀ : Symbols X Sy Cl)
    (v : Sy → Poly X N) : Prop := ∀ ν, v ν ∈ S.Mon (S₀.win ν) .univ {{S₀.cl ν}}

/-- The value of a polynomial under a valid assignment `u`. -/
noncomputable def Symbols.value {X Sy Cl : Type} (S : Symbols X Sy Cl) (u : ∀ ν, Bl (S.win ν)) :
    Poly X Sy →+* Table X := eval fun ν => u ν

/-- The paper's live_t, which keeps the shares of side `t` and replaces the others by 0. -/
def onSide {J M : Type} [Zero M] (side : J → F2) (t : F2) (U : J → M) : J → M := fun j => if side j = t then U j else 0

/-- A split mask (Definition 23.23), with symbols `Sy`, shares `J` and pieces `Cp`. These are only its windows, classes
and sides, and `Draw.Maps` is a realization. The mask and all shares have the same set of pieces. -/
structure Draw (X Cl Sy J Cp : Type) : Type where
  /-- The windows and classes of the symbols. -/
  sym : Symbols X Sy Cl
  /-- The classes that the mask may use. -/
  cls : Set Cl
  /-- The cofactor window. -/
  cof : Finset X
  /-- The side of a share. -/
  side : J → F2
  /-- The two windows of a piece of the mask. -/
  (maskF maskG : Cp → Finset X)
  /-- The two windows of a piece of the first factor of a share. -/
  (fstF fstG : J → Cp → Finset X)
  /-- The window of the second factor of a share, which is a table that comes from the key. -/
  snd : J → Finset X
  /-- The pairs of windows that occur in the remainder. -/
  rest : Finset X → Finset X → Prop

namespace Draw
variable {X Cl Sy J Cp : Type} [Fintype X] [DecidableEq X] [Fintype Sy] [Fintype J] (D : Draw X Cl Sy J Cp)

/-- The space of a split mask, on which its value looks uniform. -/
def space : Keys.Sub X := ⨆ c, Bl (D.maskF c)

/-- A valid family: for each share, two tables in the spaces of its factors. -/
def Fits (U : J → Fin 2 → Table X) : Prop := ∀ j, U j 0 ∈ ⨆ c, Bl (D.fstF j c) ∧ U j 1 ∈ Bl (D.snd j)

/-- A realization of a split mask at `(s, ε)`. A key gives the polynomial `mask` and the factors `fst` and `snd` of the
shares, where the variable `none` stands for the cofactor. The paper's (Mask form) is `mask_mem`, (Mask identity) is
`fst_mem` with `rest_mem`, and (Mask hiding) is `hides`. -/
structure Maps (s : ℕ) (ε : ℝ) : Type 1 where
  /-- The keys. -/
  K : Type
  [finite : Finite K] [nonempty : Nonempty K]
  mask : K → Poly X Sy
  fst : K → J → Poly X (Option Sy)
  snd : K → J → Table X
  snd_mem : ∀ k j, snd k j ∈ Bl (D.snd j)
  /-- The mask is a sum of pieces, whose monomials have one or two symbols. -/
  mask_mem : ∀ {N} {S : Symbols X N Cl} {v}, S.Stands D.sym v → ∀ k,
    aeval v (mask k) ∈ ⨆ c, S.Mon (D.maskF c) (D.maskG c) (Distinct₁ D.cls 2)
  /-- So is the first factor of a share, if the cofactor `b` has degree at most 1, in symbols of other classes. -/
  fst_mem : ∀ {N} {S : Symbols X N Cl} {v}, S.Stands D.sym v → ∀ {A b}, Disjoint D.cls A →
    b ∈ S.Mon D.cof ∅ (Distinct A 1) → ∀ k j,
      aeval (Option.elim' b v) (fst k j) ∈ ⨆ c, S.Mon (D.fstF j c) (D.fstG j c) (Distinct₁ (D.cls ∪ A) 2)
  /-- The mask times the cofactor is the sum of the shares, up to a remainder of degree at most 3. -/
  rest_mem : ∀ {N} {S : Symbols X N Cl} {v}, S.Stands D.sym v → ∀ {A b}, Disjoint D.cls A →
    b ∈ S.Mon D.cof ∅ (Distinct A 1) → ∀ k,
      aeval v (mask k) * b + ∑ j, aeval (Option.elim' b v) (fst k j) * C (snd k j) ∈
        S.span fun F G t => D.rest F G ∧ t ∈ Distinct₁ (D.cls ∪ A) 3
  /-- The shares of either side look like an ideal family `U` that does not depend on the cofactor. Given those of side
  1, the mask also looks uniform. -/
  hides : ∀ t : F2, ∃ (Ξ : Type) (_ : Finite Ξ) (_ : Nonempty Ξ) (U : Ξ → J → Fin 2 → Table X),
    (∀ ξ, D.Fits (U ξ)) ∧ ∀ b ∈ Bl D.cof,
      (law fun ω : K × ∀ ν, Bl (D.sym.win ν) => (t • D.sym.value ω.2 (mask ω.1),
        onSide D.side t fun j => ![eval (Option.elim' b fun ν => ω.2 ν) (fst ω.1 j), snd ω.1 j])) ≈[s, ε]
        law fun q : D.space × Ξ => (t • (q.1 : Table X), onSide D.side t (U q.2))

attribute [instance] Maps.finite Maps.nonempty

/-- The split mask has a realization at `(s, ε)`. -/
def Holds (s : ℕ) (ε : ℝ) : Prop := Nonempty (D.Maps s ε)

end Draw

/-- The windows of a symbolic sharing of the products `a o * b o`, whose factors have components with the windows `α o
i` and `β o j`. Each origin `o` has symbols `Sy` and shares `J`, whose first factors have pieces `Cp`. One aggregate
hides the left factors, and there is one more for each kind in `Kd`, with posts `Pc`. `Stair.share` is the instance of
Construction 23.33. -/
structure Sharing (X Cl O I I' Sy J Cp Kd Pc : Type) : Type where
  α : O → I → Finset X
  β : O → I' → Finset X
  /-- The windows and classes of the symbols of an origin. -/
  sym : O → Symbols X Sy Cl
  /-- The classes that the sharing may use. -/
  cls : Set Cl
  /-- The side of a share. -/
  side : O → J → F2
  /-- The two windows of a piece of the first factor of a share. -/
  (fstF fstG : O → J → Cp → Finset X)
  /-- The window of the second factor of a share. -/
  snd : O → J → Finset X
  /-- The aggregate to which a post belongs. -/
  letter : Pc → Kd
  /-- The component of the right factor that a post helps to hide. -/
  comp : Pc → I'
  /-- The two windows of a post. -/
  (postF postG : O → Pc → Finset X)
  /-- The windows of the coefficients in the mask of a left component. -/
  pad : O → I → Finset X → Prop
  /-- The pairs of windows of those monomials in the remainder of `o` that have a component of the right factor of `o'`
  and are not cross terms of the left aggregate. -/
  right : (o o' : O) → I' → Finset X → Finset X → Prop
  /-- The pairs of windows of those monomials in the remainder of `o` that have symbols of `o'` but no data. -/
  free : (o o' : O) → Finset X → Finset X → Prop

namespace Sharing
variable {X Cl O I I' Sy J Cp Kd Pc : Type} [DecidableEq X] (Z : Sharing X Cl O I I' Sy J Cp Kd Pc)

/-- The windows and multidegrees of the monomials in the remainder of the origin `o`, when the data have the
multidegrees `T` and `T'` and their coefficients are also blind to `γ` and `γ'`. The cases `data` and `pad` are cross
terms with another origin, (i) in the paper's (Remainder form), and `right` and `free` correspond to (ii). -/
inductive Rest (γ : O → I → Finset X) (γ' : O → I' → Finset X) (T T' : Set (Multiset Cl)) (o : O) :
    Finset X → Finset X → Multiset Cl → Prop
  /-- The left factor of another origin times the right factor of `o`. -/
  | data {o' i j t t'} (ne : o' ≠ o) (ht : t ∈ T) (ht' : t' ∈ T') :
    Rest γ γ' T T' o (Z.α o' i ∩ Z.β o j) (γ o' i ∩ γ' o j) (t + t')
  /-- The mask of that left factor times the right factor of `o`. -/
  | pad {o' i j G t t'} (ne : o' ≠ o) (h : Z.pad o' i G) (ht : t ∈ Distinct₁ Z.cls 2) (ht' : t' ∈ T') :
    Rest γ γ' T T' o (Z.α o' i ∩ Z.β o j) (G ∩ γ' o j) (t + t')
  /-- Any other product of symbols of the sharing with a right factor. -/
  | right {o' j F G t t'} (h : Z.right o o' j F G) (ht : t ∈ Distinct₁ Z.cls 2) (ht' : t' ∈ T') :
    Rest γ γ' T T' o F (G ∩ γ' o' j) (t + t')
  /-- A monomial in the symbols of the sharing alone. -/
  | free {o' F G t} (h : Z.free o o' F G) (ht : t ∈ Distinct₁ Z.cls 3) : Rest γ γ' T T' o F G t

/-- The space of an aggregate, where `none` is the aggregate of the left factors. -/
def space : Option Kd → Keys.Sub X
  | none => ⨆ (o) (i), Bl (Z.α o i)
  | some l => ⨆ (o) (c) (_ : Z.letter c = l), Bl (Z.postF o c)

/-- For each share of each origin, two tables in the spaces of its factors. -/
def Fits (U : O → J → Fin 2 → Table X) : Prop :=
  ∀ o j, U o j 0 ∈ ⨆ c, Bl (Z.fstF o j c) ∧ U o j 1 ∈ Bl (Z.snd o j)

/-- The aggregates Λ of Definition 23.34, in any ring. One is the sum of the left factors `a` under their masks `z`, and
for each kind there is the sum of the multiples `m * b` of the right factors under their masks `p`. -/
def post {R : Type} [CommRing R] [Fintype O] (a b z : O → R) (m p : O → Kd → R) : Option Kd → R
  | none => ∑ o, (a o + z o)
  | some l => ∑ o, (m o l * b o + p o l)

variable [Fintype X] [Fintype O] [Fintype Sy] [Fintype J] [Fintype Kd]

/-- A realization of a symbolic sharing at `(s, ε)`, a form of Definition 23.34: for each origin, polynomials in its
symbols whose coefficients come from its key. The paper's (Share form) is `fst_mem` with `snd_mem`, (Remainder form) is
`rest_mem`, and (Share hiding) is `hides`. That the windows of the remainder are large is stated apart, in `Covered`. -/
structure Maps (s : ℕ) (ε : ℝ) : Type 1 where
  /-- The keys of an origin. -/
  K : O → Type
  [finite : ∀ o, Finite (K o)] [nonempty : ∀ o, Nonempty (K o)]
  /-- The mask ẑ of the left factor. -/
  pad : ∀ o, K o → Poly X Sy
  /-- The multiplier m of the right factor and the mask p, in the aggregate of each kind. -/
  (mul mask : ∀ o, K o → Kd → Poly X Sy)
  /-- The table γ by which that aggregate is multiplied. -/
  cof : ∀ o, K o → Kd → Table X
  /-- The first factors of the shares. -/
  fst : ∀ o, K o → J → Poly X Sy
  /-- Their second factors, which are tables. -/
  snd : ∀ o, K o → J → Table X
  snd_mem : ∀ o k j, snd o k j ∈ Bl (Z.snd o j)
  pad_mem : ∀ {N} {S : Symbols X N Cl} {o v}, S.Stands (Z.sym o) v → ∀ k,
    aeval v (pad o k) ∈ S.span fun F G t => (∃ i, F = Z.α o i ∧ Z.pad o i G) ∧ t ∈ Distinct₁ Z.cls 2
  mul_mem : ∀ {N} {S : Symbols X N Cl} {o v}, S.Stands (Z.sym o) v → ∀ k l,
    aeval v (mul o k l) ∈ S.span fun F _ t => (∃ i, F = Z.α o i) ∧ t ∈ Distinct₁ Z.cls 1
  mask_mem : ∀ {N} {S : Symbols X N Cl} {o v}, S.Stands (Z.sym o) v → ∀ k l, aeval v (mask o k l) ∈
    ⨆ (c) (_ : Z.letter c = l), S.Mon (Z.postF o c) (Z.postG o c) (Distinct₁ Z.cls 2)
  fst_mem : ∀ {N} {S : Symbols X N Cl} {o v}, S.Stands (Z.sym o) v → ∀ k j,
    aeval v (fst o k j) ∈ ⨆ c, S.Mon (Z.fstF o j c) (Z.fstG o j c) (Distinct₁ Z.cls 2)
  /-- The product of an origin is the sum of its shares, multiples of the aggregates and a remainder. -/
  rest_mem : ∀ {N} {S : Symbols X N Cl} {v : O → Sy → Poly X N}, (∀ o, S.Stands (Z.sym o) (v o)) →
    ∀ {γ γ' T T'} {a b : O → Poly X N}, (∀ o, a o ∈ ⨆ i, S.Mon (Z.α o i) (γ o i) T) →
      (∀ o, b o ∈ ⨆ j, S.Mon (Z.β o j) (γ' o j) T') → ∀ (k : ∀ o, K o) (o : O),
      let L := post a b (fun o => aeval (v o) (pad o (k o))) (fun o l => aeval (v o) (mul o (k o) l))
        fun o l => aeval (v o) (mask o (k o) l)
      a o * b o + ∑ j, aeval (v o) (fst o (k o) j) * C (snd o (k o) j) + L none * b o +
        ∑ l, L (some l) * C (cof o (k o) l) ∈ S.span (Z.Rest γ γ' T T' o)
  /-- For every choice of sides, the aggregates and the shares of those sides look like uniform tables and an
  independent family `U` that does not depend on the data. -/
  hides : ∀ t : O → F2, ∃ (Ξ : Type) (_ : Finite Ξ) (_ : Nonempty Ξ) (U : Ξ → O → J → Fin 2 → Table X),
    (∀ ξ, Z.Fits (U ξ)) ∧ ∀ a b : O → Table X, (∀ o, a o ∈ ⨆ i, Bl (Z.α o i)) → (∀ o, b o ∈ ⨆ j, Bl (Z.β o j)) →
      (law fun ω : ∀ o, K o × ∀ ν, Bl ((Z.sym o).win ν) =>
        (post a b (fun o => (Z.sym o).value (ω o).2 (pad o (ω o).1))
          (fun o l => (Z.sym o).value (ω o).2 (mul o (ω o).1 l)) fun o l => (Z.sym o).value (ω o).2 (mask o (ω o).1 l),
        fun o => onSide (Z.side o) (t o) fun j => ![(Z.sym o).value (ω o).2 (fst o (ω o).1 j), snd o (ω o).1 j]))
        ≈[s, ε] law fun q : (∀ l, Z.space l) × Ξ =>
          (fun l => (q.1 l : Table X), fun o => onSide (Z.side o) (t o) (U q.2 o))

attribute [instance] Maps.finite Maps.nonempty

/-- The sharing has a realization at `(s, ε)`. -/
def Holds (s : ℕ) (ε : ℝ) : Prop := Nonempty (Z.Maps s ε)

omit [Fintype X] [Fintype O] [Fintype Sy] [Fintype J] [Fintype Kd] in
/-- `Y o` is a carrier of the origin `o`: its symbols, shares and posts are all blind to that set. A monomial of a
remainder that involves two origins is blind to the intersection of their carriers. -/
structure Carried (Y : O → Finset X) : Prop where
  sym : ∀ o ν, Y o ⊆ (Z.sym o).win ν
  fst : ∀ o j c, Y o ⊆ Z.fstF o j c
  snd : ∀ o j, Y o ⊆ Z.snd o j
  post : ∀ o c, Y o ⊆ Z.postF o c
  right : ∀ o o' j F G, Z.right o o' j F G → Y o ∩ Y o' ⊆ F
  free : ∀ o o' F G, Z.free o o' F G → Y o ∩ Y o' ⊆ F

omit [Fintype X] [Fintype O] [Fintype Sy] [Fintype J] [Fintype Kd] in
/-- The windows are large, as in Theorem 23.35(b), (c) and (Remainder form). Here `short T W` stands for "`W` is large
in `T`", which is asked of the windows `F`, and `last` stands for "base-large", which is asked of the windows `G` of the
coefficients. -/
structure Covered [Fintype X] (kind : J → Kd) (short : Finset X → Finset X → Prop) (last : Finset X → Prop) :
    Prop where
  fstF : ∀ o j c, short .univ (Z.fstF o j c)
  fstG : ∀ o j c, last (Z.fstG o j c)
  snd : ∀ o j, short .univ (Z.snd o j) ∧ last (Z.snd o j)
  cross : ∀ o j o' j' c, (o', j') ≠ (o, j) → kind j' = kind j →
    short .univ (Z.fstF o' j' c ∩ Z.snd o j) ∧ last (Z.fstG o' j' c ∩ Z.snd o j)
  postF : ∀ o c, short (Z.β o (Z.comp c)) (Z.postF o c)
  postG : ∀ o c, last (Z.postG o c)
  pad : ∀ o i G, Z.pad o i G → last G
  right : ∀ o o' j F G, Z.right o o' j F G → short (Z.β o' j) F ∧ last G
  free : ∀ o o' F G, Z.free o o' F G → (short .univ F ∨ ∃ j, short (Z.β o' j) F) ∧ last G

end Sharing

end Pke.IndependentFactors
