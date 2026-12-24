import ThreeXors.IndependentFactors.Shifts.Reduction.AggregatesCoinsAndTables

/-! # The revealed tables as functions of the keys

This folder proves that the revealed tables of the reduction look independent and uniform (Theorem 27.8, here
`Maps.hides`). Step 1 of that proof changes the coins and fixes everything but the keys (`Fixed`). So this file defines
the tables of Definition 26.43 a second time, as functions of the keys alone, ending with the revealed tables
(`Keys.shown`). `ChangeOfCoins` shows that the two definitions agree.

The argument `ℓ` is the family Θ of Step 1. It stands in for the selected candidates of the noise factors, so that these
can be varied apart from the keys. -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

namespace Whole
variable (S : Whole)

/-- A table for each pair of a leaf and an assignment, blind to the window of the leaf. Such a family gives the dummy
pads and, after the change of coins, the ciphertexts of the inactive pairs. -/
abbrev Idle : Type := ∀ q : S.Tri, Bl (S.leafWin q.1.1)

/-- A table for each terminal, blind to its window: the masks Ψ that split the final tables, or their selected sides
Ψᶜ. -/
abbrev Halves : Type := ∀ φ : S.Fn, Bl (φ.1.x.set S.σ)

/-- The one-time pads `pd`, with the dummy pads `u` substituted at the pairs that are inactive for the hidden bits
`c`. -/
noncomputable def idle (c : S.Vec) (pd : S.Pads) (u : S.Idle) : S.Pads :=
  fun q => if q.1.2 = q.1.1.sel.at c then pd q else u q

/-- What the hybrids hold fixed: the hidden bits `c`, open data `y` that are active for them, the selected sides `W` of
the split final tables, and the ciphertexts `v` of the inactive pairs. -/
structure Fixed : Type where
  c : S.Vec
  y : S.Open
  active : S.Active c y
  W : S.Halves
  v : S.Idle

/-- Whatever has a key: a root, the sharing of a batch at the inputs and a type, or the noise factors as a whole. -/
abbrev Holder : Type := S.Rt ⊕ S.In × S.Ty ⊕ Unit

end Whole

namespace Maps
variable {S : Whole} {s : ℕ} {ε : ℝ} (μ : Maps S s ε)

/-- The key of a root, the keys of all origins of a sharing, or the own keys of the noise factors. -/
def HKey : S.Holder → Type
  | .inl r => S.F.Key S.depth r
  | .inr (.inl x) => ∀ y, (μ.maps x.1 x.2).K y
  | .inr (.inr _) => μ.lane.Own

instance (h : S.Holder) : Finite (μ.HKey h) := by
  rcases h with _ | _ | _ <;> unfold HKey <;> infer_instance

instance (h : S.Holder) : Nonempty (μ.HKey h) := by
  rcases h with _ | _ | _ <;> unfold HKey <;> infer_instance

/-- All the keys, that is, all coins of the reduction other than the masks Ψ. -/
abbrev Keys : Type := ∀ h, μ.HKey h

variable {μ} (k : μ.Keys) (f : S.Fixed)

/-- The keys of the roots of the forest. -/
def Keys.roots : S.FKey := fun r => k (.inl r)

/-- The keys of the origins of all sharings. -/
def Keys.shares : μ.SKey := fun u ty => k (.inr (.inl (u, ty)))

/-- The keys that the noise factors read: those of the roots of their links, and their own. -/
noncomputable def Keys.lane : μ.lane.Key := (fun r => k (.inl (S.pRoot r)), k (.inr (.inr ())))

/-- The table that the circuit decrypts at a leaf, which is the side that the hidden bits select. The paper calls it
T^Θ. -/
noncomputable def Keys.live (ℓ : S.lanes.Live) : Leaf S.toSetting → S.Tb
  | .tree i β => S.ev k.roots (S.sym (i.root (i.sel.f f.c), β))
  | .fin s g x => if h : S.IsFinal ⟨.inp, 0, .sel s, g, x⟩ then f.W ⟨_, h⟩ else 0
  | .lane c v lam a => if h : S.B.IsFactorContent c then ℓ (⟨c, h⟩, v) lam a else 0

/-- The ciphertexts. An active pair has the selected table plus its one-time pad, and an inactive pair has a fixed
table. -/
noncomputable def Keys.ct (ℓ : S.lanes.Live) (q : S.Tri) : S.Tb :=
  if q.1.2 = q.1.1.sel.at f.c then k.live f ℓ q.1.1 + f.y.2.2 q else f.v q

/-- The public tables Δ_Θ of the decryption circuits: public bits, evaluation points and ciphertexts. -/
noncomputable def Keys.data (ℓ : S.lanes.Live) : S.Data := fun q =>
  slotPub (fun b _ => f.y.1 b) (f.y.2.1 q) (k.ct f ℓ q)

/-- The public tables Δ₁ that the first component reads. Only the leaves of trees have their ciphertexts, so `ℓ` plays
no part. -/
noncomputable def Keys.data₁ : S.Data := fun q => slotPub (fun b _ => f.y.1 b) (f.y.2.1 q) <|
  match q.1.1 with
  | .tree .. => k.ct f 0 q
  | _ => 0

/-- The datum of each record, that is, the known polynomial of an unknown term or terminal. -/
noncomputable abbrev Keys.dat : S.Ent → S.P := μ.datum S.Γ S.owes k.roots k.shares (k.data₁ f)

/-- The final table of each terminal. -/
noncomputable abbrev Keys.fin : S.Fn → S.Tb := μ.final S.Γ S.owes k.roots k.shares (k.data₁ f)

/-- The values val_Θ of the wires. -/
noncomputable def Keys.wval (ℓ : S.lanes.Live) : Wire S.toSetting → S.Tb
  | .node i β => S.ev k.roots (S.sym (i.root (i.sel.f f.c), β))
  | .leaf l => k.live f ℓ l
  | .slot l b e w => (S.circ S.Γ l b).val (S.pub (k.data f ℓ) l b) (fun v _ => f.c v) e w

/-- The known table C of a sink: 1 at the inputs, where the final table is encrypted, and the final table elsewhere. -/
noncomputable def Keys.sinkTable (φ : S.Sink) : S.Tb := if φ.1.1.chain = .inp then 1 else k.fin f φ.1

/-- The coefficients on the edges of the branching programs of the noise factors. -/
noncomputable def Keys.tabs (ℓ : S.lanes.Live) : S.lanes.Tabs :=
  S.D.tabs (k.sinkTable f) fun g => S.coef S.Γ (k.data f ℓ) g.1

/-- The values of the vertices of those branching programs. -/
noncomputable def Keys.vals (ℓ : S.lanes.Live) : S.lanes.Vals := S.D.vals (k.sinkTable f) fun g => k.wval f ℓ g.1

/-- The revealed tables of the noise factors, with their true selected candidates for `ℓ`. -/
noncomputable def Keys.onLanes : S.lanes.Shown → S.Tb :=
  μ.lane.shown k.lane f.c (k.tabs f (μ.lane.live k.lane f.c)) (k.vals f (μ.lane.live k.lane f.c))

/-- The planted table of a planting. Its wire does not depend on `ℓ` (`Keys.wval_planted`), which is therefore set to
0. -/
noncomputable def Keys.hat (x : S.Pl) : S.Tb := x.wire.elim 1 (k.wval f 0) * S.ev k.roots x.factor

/-- The aggregates of the first component, as polynomials in the vertices of the forest (Definition 26.41). -/
noncomputable def Keys.firstAggregatePoly : S.Letter → S.P
  | .ren u j l => (S.ren u j).letter l
  | .nrm u τ => (S.norm u).letter (S.dataOf (k.dat f) u) τ
  | .shr u ty l => μ.shLetter k.shares u ty l
  | .cp u ty l => μ.cpLetter k.shares u ty l
  | .key u ty e a => μ.keyLetter k.shares u ty e a
  | .copy h g => S.copyOf h g + ∑ o : {o // S.A.IsIdx (.M g) o}, S.sym (.real g o.1, [])

/-- The revealed tables. In order, they are the aggregates, the given tables m, t, q and p', the shifts, the tables H'
and q' of the noise factors, and the main cofactors p. -/
noncomputable def Keys.shown : S.Shown → S.Tb
  | .inl (.inl l) => S.ev k.roots (k.firstAggregatePoly f l)
  | .inl (.inr l) => k.onLanes f (.inl l)
  | .inr (.inl (.inl g)) => S.ev k.roots (∑ o : {o // S.A.IsIdx (.M g) o}, S.sym (.real g o.1, []))
  | .inr (.inl (.inr (.inl l))) => S.ev k.roots (S.cells (l.1.1, l.2) .B)
  | .inr (.inl (.inr (.inr (.inl x)))) => S.ev k.roots (S.cells (x.1.1.1, x.1.2) (.Q x.2))
  | .inr (.inl (.inr (.inr (.inr l)))) => k.onLanes f (.inr (.inl l))
  | .inr (.inr (.inl none)) => S.ev k.roots S.shiftP
  | .inr (.inr (.inl (some l))) => k.onLanes f (.inr (.inr (.inl l)))
  | .inr (.inr (.inr (.inl g))) => k.onLanes f (.inr (.inr (.inr (.inl g))))
  | .inr (.inr (.inr (.inr (.inl x)))) => k.onLanes f (.inr (.inr (.inr (.inr x))))
  | .inr (.inr (.inr (.inr (.inr l)))) =>
    S.ev k.roots (S.cells (l.1.1, l.2) .L) + ∑ x : S.Pl with x.leg.lane = (l.1.1, l.2), k.hat f x

end Maps

end Pke.IndependentFactors.Shift
