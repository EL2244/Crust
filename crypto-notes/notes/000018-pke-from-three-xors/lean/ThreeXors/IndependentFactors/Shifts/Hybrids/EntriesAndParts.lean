import ThreeXors.IndependentFactors.Shifts.Hybrids.OrderOfHybrids

/-! # Bundles and their outputs

This is Step 2 in the proof of Theorem 27.8. The keys are divided among bundles of three kinds: the root bundles of
Table 3 (`Entry`), one bundle for each sharing, and one for the noise factors. A root bundle outputs the sum of its
roots plus a message, which the roots hide. Each revealed table is a sum of tables that bundles output, and these
summands are called its parts (`Part`). -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

namespace Whole
variable (S : Whole)

/-- The root bundles of Table 3. The first four kinds are the posts of a batch. -/
inductive Entry : Type
  /-- A post of the renaming at position `j` of the batch `u`. -/
  | ren (u : S.Us) (j : S.Pos u) (o : S.Cells u j × Step (S.m u.1.pass) × S.Ty)
  /-- A post of the normal form of `u`. -/
  | nrm (u : S.Us) (o : S.Dbt u × Choice (S.Pos u) S.Ty)
  /-- The post of the first factor of a share. -/
  | cp (u : S.In) (ty : S.Ty) (o : S.Tgs u.1 × S.Out u.1)
  /-- The post under the roots that are planted for the bin `y`, with the bit `e` and on the side `a`. -/
  | key (u : S.Us) (ty : S.Ty) (e : F2) (a : Bool) (y : S.Tgs u) (h : e = 0 ∨ u.1.chain = .inp)
  /-- The copy of the frame `g` for the track `h`. Its message is the frame itself. -/
  | copy (h : {h : Fam S.R // h ≠ .item}) (g : {g : Frame // g ≠ none})
  /-- The table m of the frame `g`. -/
  | real (g : {g : Frame // g ≠ none})
  /-- One of the tables t, q and p of a noise factor of the first component. The message of p is what is planted in
  it. -/
  | cell (l : S.A.chart.Lane) (V : Noise.Sym)
  /-- The shift of the first component. -/
  | shift

set_option synthInstance.maxSize 1024 in
instance : Finite S.Entry := .of_equiv _ (proxy_equiv% S.Entry)
noncomputable instance : Fintype S.Entry := .ofFinite _

variable {S}

/-- The indices of the roots in a root bundle. -/
def Entry.Comp : S.Entry → Type
  | .ren .. => RComp S.toSetting
  | .nrm u o => (S.normSets u).Comp o.1
  | .cp u .. => S.Cp u.1
  | .key u ty _ a .. => S.Cores (S.plane u.1 ty) a
  | .copy _ g | .real g => {o // S.A.IsIdx (.M g) o}
  | .cell l V => {o // S.A.IsIdx (V.spc (l.1.1, l.2)) o}
  | .shift => {o // S.A.IsIdx .P o}

instance (e : S.Entry) : Finite e.Comp := by
  cases e <;> unfold Entry.Comp <;> infer_instance

noncomputable instance (e : S.Entry) : Fintype e.Comp := .ofFinite _

/-- The roots of a root bundle, as raw roots. -/
noncomputable def Entry.raw : (e : S.Entry) → e.Comp → Root S.toSetting
  | .ren u j o, h => ((S.ren u j).pad o h).1
  | .nrm u o, h => ((S.norm u).pad o h).1
  | .cp u ty o, c => (S.cp u ty o c).1
  | .key u ty e a y _, K => S.key u ty y a K.1 e
  | .copy h g, o => .copy h g o.1
  | .real g, o => .real g o.1
  | .cell l V, o => .cell (l.1.1, l.2) V o.1
  | .shift, o => .shift o.1

/-- The roots of a root bundle are valid. -/
theorem Entry.isRoot (e : S.Entry) (h : e.Comp) : S.IsRoot (e.raw h) :=
  match e, h with
  | .ren .., _ | .nrm .., _ | .cp .., _ => Subtype.prop _
  | .key u ty _ _ y he, K => Ledger.IsBase.isRoot ⟨Engine.isPlane_plane u ty, Engine.isName_name ty y.2, K.2, he⟩
  | .copy h g, o => Ledger.IsBase.isRoot ⟨h.2, g.2, o.2⟩
  | .real g, o => Ledger.IsBase.isRoot ⟨g.2, o.2⟩
  | .cell l _, o => Ledger.IsBase.isRoot ⟨l.1.2, o.2⟩
  | .shift, o => Ledger.IsBase.isRoot o.2

/-- The roots of a root bundle, as roots of the forest. -/
noncomputable def Entry.root (e : S.Entry) (h : e.Comp) : S.Rt := ⟨_, e.isRoot h⟩

/-- The space of a root bundle: the sums of tables blind to the windows of its roots. -/
noncomputable def Entry.space (e : S.Entry) : Keys.Sub S.X := ⨆ h, Bl (S.rootWin (e.raw h))

/-- The rank of a root bundle, which is that of all its roots (`Entry.rootRank_raw`). The bundles that the hidden bits
`c` select come after all levels. -/
noncomputable def Entry.rank (c : S.Vec) : S.Entry → ℕ
  | .ren u _ o => S.start u.1.level u.1.pass + (S.passWidth - 1 - o.2.1.child.1.length)
  | .nrm u _ => S.start u.1.level u.1.pass + 3
  | .cp u _ o => if S.toEngine.side u o.2 = S.side c o.1.1.2 then S.top + 1 else S.start 0 u.1.1.pass + 1
  | .key u _ e _ y _ =>
    if u.1.chain = .inp ∧ e = S.side c y.1.2 then S.top else S.start u.1.level u.1.pass
  | .copy .. => S.top + 2
  | .real _ | .shift => S.top + 3
  | .cell l _ => (below l.1.1.chain l.1.1.level l.1.1.pass).2 * S.levelWidth + (S.R + 1) * S.passWidth + 1

/-- The revealed table to which the output of a root bundle is added. -/
noncomputable def Entry.target : S.Entry → S.Shown
  | .ren u j o => .inl (.inl (.ren u j ((S.ren u j).group o)))
  | .nrm u o => .inl (.inl (.nrm u o.2))
  | .cp u ty o => .inl (.inl (.cp u ty (S.cpGroup u o)))
  | .key u ty e a .. => .inl (.inl (.key u ty e a))
  | .copy h g => .inl (.inl (.copy h g))
  | .real g => .inr (.inl (.inl g))
  | .cell l .B => .inr (.inl (.inr (.inl l)))
  | .cell l (.Q e) => .inr (.inl (.inr (.inr (.inl (l, e)))))
  | .cell l .L => .inr (.inr (.inr (.inr (.inr l))))
  | .shift => .inr (.inr (.inl none))

variable (S)

/-- A pair of tables for every share of every sharing. The selected shares form such a family (`Keys.products`), and so
do the ideal shares that replace them. -/
abbrev Shares : Type := ∀ x : S.In × S.Ty, S.Tgs x.1.1 → S.Out x.1.1 → Fin 2 → S.Tb

noncomputable instance (u : S.In) : Bits (S.Tgs u.1 → S.Out u.1 → Fin 2 → S.Tb) :=
  have : Finite (S.Out u.1) := inferInstance
  inferInstance

/-- The family is valid in the sense of Step 3: both tables of each pair lie in the spaces of their share. -/
def Fit (x : S.Shares) : Prop := ∀ u ty, (S.share u.1 ty).Fits (x (u, ty))

/-- The summands of the revealed tables: the output of a root bundle, one of the four aggregates of a sharing, or a
revealed table of the noise factors. -/
abbrev Part : Type := S.Entry ⊕ (S.In × S.Ty) × Option (Fin 3) ⊕ S.lanes.Shown

/-- The place of a revealed table of the noise factors among all revealed tables. -/
def laneTarget : S.lanes.Shown → S.Shown
  | .inl l => .inl (.inr l)
  | .inr (.inl l) => .inr (.inl (.inr (.inr (.inr l))))
  | .inr (.inr (.inl l)) => .inr (.inr (.inl (some l)))
  | .inr (.inr (.inr (.inl g))) => .inr (.inr (.inr (.inl g)))
  | .inr (.inr (.inr (.inr x))) => .inr (.inr (.inr (.inr (.inl x))))

/-- The revealed table to which a part is added. -/
noncomputable def partTarget : S.Part → S.Shown :=
  Sum.elim Entry.target (Sum.elim (fun x => .inl (.inl (.shr x.1.1 x.1.2 x.2))) S.laneTarget)

/-- The space in which a part will look uniform. -/
noncomputable def partSpace : S.Part → Keys.Sub S.X :=
  Sum.elim Entry.space (Sum.elim (fun x => (S.share x.1.1.1 x.1.2).space x.2) S.lanes.space)

/-- The keys in a root bundle. -/
def ownEntry (e : S.Entry) : Set S.Holder := Set.range fun h => .inl (e.root h)

/-- The keys in a sharing bundle: those of its origins, and those of the roots that stand for its symbols. -/
def ownShare (x : S.In × S.Ty) : Set S.Holder :=
  insert (.inr (.inl x)) {h | ∃ r y i, h = .inl r ∧ r.1 = .shr x.1.1.1 x.2 y i}

/-- The keys in the factor bundle: the own keys of the noise factors, and those of the roots of their links. -/
def ownLanes : Set S.Holder := insert (.inr (.inr ())) (Set.range fun r => .inl (S.pRoot r))

end Whole

namespace Maps
open Whole
variable {S : Whole} {s : ℕ} {ε : ℝ} {μ : Maps S s ε} (k : μ.Keys) (f : S.Fixed)

/-- The selected shares: at each bin, the two factors of every share on the side that its junta selects. The other
shares are set to 0. -/
noncomputable def Keys.products : S.Shares := fun x y => onSide (S.toEngine.side x.1) (S.side f.c y.1.2) fun j =>
  ![S.ev k.roots (μ.fst k.shares x.1 x.2 (y, j)), μ.snd k.shares x.1 x.2 (y, j)]

/-- The values of the four aggregates of a sharing. -/
noncomputable def Keys.shared (x : S.In × S.Ty) (l : Option (Fin 3)) : S.Tb :=
  S.ev k.roots (μ.shLetter k.shares x.1 x.2 l)

/-- The message of a root bundle, as in Table 3, except that a selected bundle reads its shares from `x`. Making the
selected shares an argument is what breaks the cycle of dependencies. -/
noncomputable def Keys.msg (x : S.Shares) : S.Entry → S.Tb
  | .ren u j o => S.ev k.roots ((S.ren u j).msg o)
  | .nrm u o => S.ev k.roots ((S.norm u).msg (S.dataOf (k.dat f) u) o)
  | .cp u ty o => if S.toEngine.side u o.2 = S.side f.c o.1.1.2 then x (u, ty) o.1 o.2 0
      else S.ev k.roots (μ.fst k.shares u ty o)
  | .key u ty e a y _ =>
    if h : u.1.chain = .inp ∧ e = S.side f.c y.1.2 then
      S.ev k.roots (Engine.inOut (fun u ty o => x (u, ty) o.1 o.2 1) ⟨u, h.1⟩ ty e a y)
    else S.ev k.roots (μ.out k.shares u ty e a y)
  | .copy _ g => S.ev k.roots (∑ o : {o // S.A.IsIdx (.M g) o}, S.sym (.real g o.1, []))
  | .cell l .L => ∑ x : S.Pl with x.leg.lane = (l.1.1, l.2), k.hat f x
  | _ => 0

/-- The output of a root bundle: the sum of the values of its roots, plus its message at `x`. -/
noncomputable def Keys.entry (x : S.Shares) (e : S.Entry) : S.Tb :=
  ∑ h, S.F.value k.roots (e.root h, []) + k.msg f x e

/-- The value of each part, with the messages taken at the true selected shares. -/
noncomputable def Keys.part : S.Part → S.Tb :=
  Sum.elim (k.entry f (k.products f)) (Sum.elim (fun x => k.shared x.1 x.2) (k.onLanes f))

end Maps

end Pke.IndependentFactors.Shift
