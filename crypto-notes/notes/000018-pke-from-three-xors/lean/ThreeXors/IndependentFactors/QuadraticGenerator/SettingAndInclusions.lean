import ThreeXors.IndependentFactors.CopyAndOpen.MergingCopiedProducts
import ThreeXors.IndependentFactors.QuadraticGenerator.GeneratorOnSpaces
import ThreeXors.IndependentFactors.Rows.RowsAndTheirWindows
import ThreeXors.ThreeObjects.HintProblem.GeneralizedHintProblem

/-! # The setting of the reduction

Definition 21.21 and the statement of Theorem 21.22. The reduction uses four constituents (`Setting`): an opening of the
masks, a copy of the unknown terms, a sharing of the products at the input wires, and a copy of the shares. It works for
any windows such that all remainders lie in the space of Y₀ and all cofactors lie in the spaces paired with their
aggregates (`Good`).

Throughout, `V` indexes the hidden bits, `Cm` the summands of a factor, and `Jx` the gates of an item. A box is called a
`Cell`, an unknown term a debt, and an aggregate a `Letter`. Unlike the paper, we let every pair of a box and a wire be
an unknown term, and ask for inclusions only at the pairs that are `Owed`. -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Classical

namespace Quad

/-- An item is a table that the circuit decrypts: at an input wire, one summand of the left or the right factor. -/
abbrev Item (V Cm : Type) : Type := (V × V) × Fin 2 × Cm

/-- Each item has its own gates, indexed by `Jx`. -/
abbrev Gate (V Cm Jx : Type) : Type := Item V Cm × Jx

/-- A wire is an input wire, which carries a product of two hidden bits, or a gate. -/
abbrev Wire (V Cm Jx : Type) : Type := V × V ⊕ Gate V Cm Jx

/-- A box, whose value is a pad. The box `none` holds the table K_* that the hidden bit multiplies. Every other box
holds one summand of the left or right mask of an input wire or of a gate. -/
abbrev Cell (V Cm Jx : Type) : Type := Option (Item V Cm ⊕ Gate V Cm Jx × Fin 2 × Cm)

/-- The windows w(i) of the items, and the windows W(u, a, e) of the new factors into which the unknown terms on each
wire are copied. -/
structure Windows (X V Cm Jx : Type) : Type where
  item : Item V Cm → Finset X
  wire : Wire V Cm Jx → Cm → Fin 2 → Finset X

namespace Windows
variable {X V Cm Jx : Type} [Fintype X] [DecidableEq X] (w : Windows X V Cm Jx)

/-- The window w_u of the value of a wire: all coordinates at an input wire, and the window of its item at a gate. -/
def tag : Wire V Cm Jx → Finset X := Sum.elim (fun _ => Finset.univ) fun g => w.item g.1

/-- The window D of a box, which is that of the table it has to mask. The table K_* has the empty window. -/
def cell : Cell V Cm Jx → Finset X
  | none => ∅
  | some (.inl i) => w.item i
  | some (.inr (g, a, j)) => if a = 0 then w.item g.1 ∩ w.wire (.inr g) j 0 else w.wire (.inr g) j 1

/-- The partners of a box: the boxes of the other mask of the same wire, one for each summand `j`. -/
def partner : Item V Cm ⊕ Gate V Cm Jx × Fin 2 × Cm → Cm → Cell V Cm Jx
  | .inl (u, a, _), j => some (.inl (u, a.rev, j))
  | .inr (g, a, _), j => some (.inr (g, a.rev, j))

/-- The forms of the partners of the box may read the wire. These are the cases (On-input), (Item-gate) and (Gate-gate)
of Definition 21.21, without the condition on ranks. -/
def Owes : Item V Cm ⊕ Gate V Cm Jx × Fin 2 × Cm → Wire V Cm Jx → Prop
  | .inl _, .inl _ => True
  | .inl (u, a, _), .inr g => g.1.1 = u ∧ g.1.2.1 = a.rev
  | .inr (_, a, _), .inl _ => a = 0
  | .inr (g, a, _), .inr g' => a = 1 ∧ g'.1 = g.1

/-- The unknown terms that the reduction has to cancel: those of K_* on input wires, and those allowed by `Owes`. All
others vanish. -/
def Owed (d : Cell V Cm Jx × Wire V Cm Jx) : Prop := d.1.elim (∃ u, d.2 = .inl u) (Owes · d.2)

/-- The wire into whose product an unknown term is merged, or `none` if the term is not owed. -/
noncomputable def owedWire (d : Cell V Cm Jx × Wire V Cm Jx) : Option (Wire V Cm Jx) :=
  if Owed d then some d.2 else none

theorem owedWire_eq_some {d : Cell V Cm Jx × Wire V Cm Jx} {x} : owedWire d = some x ↔ Owed d ∧ d.2 = x := by
  simp [owedWire]

variable [Fintype V] [Fintype Cm] [Fintype Jx]

/-- The family of unknown terms, one for each box and wire. The known table of a term has one summand for each partner
of the box, which is blind to the window of that partner. -/
@[reducible] noncomputable def debts : Debts X (Cell V Cm Jx) (Wire V Cm Jx) where
  Debt := Cell V Cm Jx × Wire V Cm Jx
  Be := Cm
  cell := Prod.fst
  name := Prod.snd
  win d j := d.1.elim Finset.univ fun κ => if Owes κ d.2 then w.cell (partner κ j) else Finset.univ

/-- The family of products to be shared: the product of the new factors at each input wire. -/
@[reducible] noncomputable def inputs : Pairs X where
  O := V × V
  A := (V × V) × Cm
  B := (V × V) × Cm
  orgA := Prod.fst
  orgB := Prod.fst
  α i := w.wire (.inl i.1) i.2 0
  β j := w.wire (.inl j.1) j.2 1

end Windows

end Quad

/-- The shares of a sharing, as a family of products that can be copied. -/
@[reducible] noncomputable def Share.sides {X : Type} {P : Pairs X} (σ : Share P) : Pairs X where
  O := σ.J
  A := σ.J
  B := σ.J
  orgA := id
  orgB := id
  α j := σ.win j 0
  β j := σ.win j 1

namespace Quad

/-- A setting (Definition 21.21): windows, an opening of the boxes, a copy `norm` of the unknown terms, a sharing of the
products at the input wires, and a copy of its shares. The new factors of both copies have their summands indexed by
`Cm`. -/
structure Setting (X V Cm Jx : Type) [Fintype X] [DecidableEq X] [Fintype V] [Fintype Cm] [Fintype Jx] : Type 1 where
  /-- The windows of the items and of the new factors. -/
  w : Windows X V Cm Jx
  /-- O: the opening of every box at every wire. -/
  opening : Open X (Cell V Cm Jx) (Wire V Cm Jx)
  /-- N: the copy of the unknown terms. -/
  norm : Copy (w.debts.pairs opening)
  /-- S: the sharing of the products at the input wires. -/
  share : Share w.inputs
  /-- C: the copy of the shares. -/
  copy : Copy share.sides
  normComp : Cm ≃ norm.Comp
  copyComp : Cm ≃ copy.Comp
  /-- The space of Y₀, which absorbs the remainders. -/
  U : Keys.Sub X
  /-- The space of the uniform factor that is paired with an aggregate, which absorbs its cofactors. -/
  Ξ : opening.L ⊕ norm.L ⊕ share.L ⊕ copy.L → Keys.Sub X

namespace Setting
variable {X V Cm Jx : Type} [Fintype X] [DecidableEq X] [Fintype V] [Fintype Cm] [Fintype Jx] (T : Setting X V Cm Jx)

/-- The aggregates of all four constituents. -/
abbrev Letter : Type := T.opening.L ⊕ T.norm.L ⊕ T.share.L ⊕ T.copy.L

/-- The space in which an aggregate looks uniform. -/
def space : T.Letter → Keys.Sub X :=
  Sum.elim T.opening.space (Sum.elim T.norm.space (Sum.elim T.share.space T.copy.space))

/-- The spaces of the role sums of the generator. It has a product for each of three sectors, namely the input wires
(`none`) and the gates of the items of either side, whose factors are sums of masks. And it has a product for each
aggregate, whose right factor is uniform in `T.Ξ l`. -/
def words : Option ((Option (Fin 2) ⊕ T.Letter) × Fin 2) → Keys.Sub X
  | none => T.U
  | some (.inl none, a) => ⨆ (u) (j), Bl (T.w.item (u, a, j))
  | some (.inl (some a'), a) => ⨆ (g : Gate V Cm Jx) (_ : g.1.2.1 = a') (j), Bl (T.w.cell (some (.inr (g, a, j))))
  | some (.inr l, a) => if a = 0 then T.space l else T.Ξ l

/-- The input wire and the side of a share. Shares that agree in both are merged into one product. -/
def target (j : T.share.J) : (V × V) × F2 := (T.share.org j, T.share.side j)

/-- The setting is good (Definition 21.21): the new factors have the right windows, all remainders and cross terms lie
in `T.U`, and all cofactors lie in the spaces `T.Ξ`. -/
structure Good : Prop where
  /-- The value of a box looks uniform in the space that it has to mask. -/
  cell : ∀ κ, T.opening.D κ = T.w.cell κ
  /-- (New-windows) for the copy of the unknown terms. -/
  wire : ∀ d j a, Windows.Owed d → T.w.wire d.2 j a ⊆ T.norm.out d (T.normComp j) a
  /-- (New-windows) for the copy of the shares. -/
  item : ∀ o j a, T.w.item (T.share.org o, a, j) ⊆ T.copy.out o (T.copyComp j) a
  /-- (Sector-cross): cross terms between different input wires are remainders. -/
  cross_item : ∀ u u' j j', u ≠ u' → Bl (T.w.item (u, 0, j) ∩ T.w.item (u', 1, j')) ≤ T.U
  /-- (Sector-cross): so are cross terms between different gates of one sector. -/
  cross_gate : ∀ (g g' : Gate V Cm Jx) j j', g ≠ g' → g.1.2.1 = g'.1.2.1 →
    Bl (T.w.cell (some (.inr (g, 0, j))) ∩ T.w.cell (some (.inr (g', 1, j')))) ≤ T.U
  /-- (Unknown-remainders), with the next four fields: what is left over from opening, copying and merging the unknown
  terms is absorbed, even after multiplication by the value of the wire. -/
  norm_cross : ∀ x, Bl (T.w.tag x) * T.norm.cross Windows.owedWire (some x) ≤ T.U
  norm_rest : ∀ d, Windows.Owed d → Bl (T.w.tag d.2) * T.norm.rest d ≤ T.U
  norm_cof : ∀ d l, Windows.Owed d → Bl (T.w.tag d.2) * T.norm.cof d l ≤ T.Ξ (.inr (.inl l))
  open_rest : ∀ d, Windows.Owed d →
    Bl (T.w.tag d.2) * (T.w.debts.space d * T.opening.rest d.1 d.2) ≤ T.U
  open_cof : ∀ d l, Windows.Owed d →
    Bl (T.w.tag d.2) * (T.w.debts.space d * T.opening.cof d.1 d.2 l) ≤ T.Ξ (.inl l)
  /-- (Share-remainders), with the next four fields: what is left over from the sharing, and from copying and merging
  its shares, is absorbed. -/
  share_rest : ∀ u, T.share.rest u ≤ T.U
  share_cof : ∀ u l, T.share.cof u l ≤ T.Ξ (.inr (.inr (.inl l)))
  copy_cross : ∀ t, T.copy.cross T.target t ≤ T.U
  copy_rest : ∀ o, T.copy.rest o ≤ T.U
  copy_cof : ∀ o l, T.copy.cof o l ≤ T.Ξ (.inr (.inr (.inr l)))

/-- A bound for the size of the setting: the summands of known tables, the shares, the aggregates and the posts, all
counted together. -/
noncomputable def count : ℕ :=
  Fintype.card (Cell V Cm Jx × Wire V Cm Jx × Cm) + Fintype.card T.share.J + Fintype.card T.Letter +
    Fintype.card (Σ κ, T.opening.Post κ) + Fintype.card (Σ d, T.norm.Post d) + Fintype.card (Σ o, T.copy.Post o)

end Setting

end Quad

/-- **Theorem 21.22.** Suppose that the four constituents of a good setting are secure, that tables can be selected by
hidden bits, and that the hint problem is hard. Then the generator of the setting is secure, with a loss that is a fixed
power of a bound `Z` on all sizes. -/
def GoodSettingIsSecure : Prop :=
  ∃ k, ∀ {X V Cm Jx R P : Type} [Fintype X] [DecidableEq X] [Fintype V] [Fintype Cm] [Nonempty Cm] [Fintype Jx]
    [Bits R] [Bits P] [Finite P] [Nonempty P] (T : Quad.Setting X V Cm Jx) (φ : R × (V → F2) → V → P) (v₀ : V)
    {Z s s' : ℕ} {ε : ℝ}, T.Good → T.opening.Holds s ε → T.norm.Holds s ε → T.copy.Holds s ε →
    T.share.Holds (fun _ _ => True) s ε → CarriesAll φ X (Quad.Item V Cm) (·.1) (Fintype.card Jx) Z s ε →
    ¬Solved φ v₀ s ε → 2 ^ Fintype.card X + T.count + 2 ≤ Z → s' + Z ^ k ≤ s → QuadraticOn T.words s' (Z ^ k * ε)

end Pke.IndependentFactors
