import ThreeXors.IndependentFactors.Share.IdentityOfOneStep
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.FactsForFirstComponent
import ThreeXors.IndependentFactors.Shifts.Reduction.DataOfErrorTerms
import ThreeXors.IndependentFactors.Shifts.Reduction.TagsOfWires
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.RowsWithLargerMasks

/-! # Aggregates, coins and the output (Section 26.8)

The first component hands its wires and sinks to the noise factors (`Engine.laneData`, Construction 26.38), and
`Whole` joins the two halves of the reduction. Once the gadgets are realized (`Maps`), the reduction draws its coins ω
and evaluates its polynomials. From its instance of the hint problem it takes only the open data y (`Open`).

The tables are those of Definition 26.43. The reduction can compute the aggregates (`seed`), the given tables, the
shifts and its output (`output`, Definition 26.44). The tables that take the hidden bits c as an argument belong to the
analysis. -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

namespace Engine
variable (S : Engine)

/-! ## What the noise factors take over -/

/-- The sinks: the terminals whose final tables are added to the hidden tables f_g. Those on the tracks of trees are
transferred instead. -/
abbrev Sink : Type := {φ : S.Fn // ∀ j p, φ.1.chain ≠ .tree j p}

/-- The output grid of a sink: its content merged with the tags of its unknown. -/
noncomputable def sinkOut (φ : S.Sink) : S.GridOf :=
  φ.1.1.x.merge ((S.unknownTag φ.1.1.pay false).merge (S.unknownTag φ.1.1.pay true))

/-- The two wires of a sink. At the gates they form its unknown; at the inputs they are 1 and the leaf that decrypts the
masked final table. -/
def sinkWire (φ : S.Sink) (a : Bool) : Option (Wire S.toSetting) :=
  match φ.1.1.pay with
  | .pair g => g a
  | .sel s => bif a then none else some (.leaf (.fin s φ.1.1.g φ.1.1.x))

theorem isWire_sink (φ : S.Sink) {a g} (h : S.sinkWire φ a = some g) : S.IsWire g := by
  obtain ⟨⟨⟨ch, e, g' | s, fr, x⟩, hφ⟩, ne⟩ := φ
  · exact ((hφ.pay a).2 g h).1
  · cases a <;> cases h
    exact ⟨hφ.pay.2, hφ.pay.1 ▸ hφ.content.1⟩

/-- The wires of a sink lie no higher than the leaves. -/
theorem level_sink (φ : S.Sink) {a g} (h : S.sinkWire φ a = some g) : g.level ≤ S.E + 1 := by
  obtain ⟨⟨⟨ch, e, g' | s, fr, x⟩, hφ⟩, ne⟩ := φ
  · obtain ⟨side, wire⟩ := hφ.pay a
    have := (wire g h).2
    cases ch with
    | gate => have := hφ.stage.2.1; omega
    | tree j q => exact (ne j q rfl).elim
    | _ => exact side.elim
  · cases a <;> cases h
    exact le_rfl

theorem sinkOut_subset (φ : S.Sink) : (S.sinkOut φ).set S.σ ⊆ φ.1.1.x.set S.σ :=
  (S.merged_terminal_subset φ.1.2).trans inter_subset_left

theorem sinkOut_subset_wireWin (φ : S.Sink) {a g} (h : S.sinkWire φ a = some g) :
    (S.sinkOut φ).set S.σ ⊆ S.wireWin g := by
  have sub : (S.sinkOut φ).set S.σ ⊆ _ := S.merged_terminal_subset φ.1.2
  obtain ⟨⟨⟨ch, e, g' | s, fr, x⟩, hφ⟩, ne⟩ := φ <;> cases a <;> simp only [sinkWire] at h
  · exact sub.trans (inter_subset_right.trans (inter_subset_left.trans_eq (by rw [h]; rfl)))
  · exact sub.trans (inter_subset_right.trans (inter_subset_right.trans_eq (by rw [h]; rfl)))
  · cases h
    exact sub.trans inter_subset_left
  · cases h

theorem output_sinkOut (φ : S.Sink) : S.L.Output S.me (S.sinkOut φ) := S.output_of_sink φ.1.2 φ.2

variable (Γ : S.Circ)

/-- A wire no higher than the leaves has few descendants, since they all belong to one leaf and its decryption circuits
(Lemma 26.27). -/
theorem card_descendants_le (g : S.Wr) (h : g.1.level ≤ S.E + 1) :
    #{g' | Relation.ReflTransGen (fun a b => ∃ e z, (S.wires Γ).kid a e z = some b) g g'} ≤
      2 ^ S.t * ((S.E + 1) * Fintype.card S.DecWire) + 1 := by
  -- The wire is some leaf l or one of its gates.
  obtain ⟨l, hl⟩ : ∃ l, g.1 = .leaf l ∨ ∃ b n w, n ≤ S.E ∧ g.1 = .slot l b n w := by
    obtain ⟨⟨i, β⟩ | l | ⟨l, b, n, w⟩, hg⟩ := g
    · have := hg.2
      simp only [Wire.level, Setting.L₀] at h
      omega
    exacts [⟨l, .inl rfl⟩, ⟨l, .inr ⟨b, n, w, hg.2.2, rfl⟩⟩]
  -- List the leaf and all its gates.
  let f : Option ((Fin S.t → F2) × Fin (S.E + 1) × S.DecWire) → Wire S.toSetting
    | none => .leaf l
    | some x => .slot l x.1 x.2.1 x.2.2
  refine (card_le_card_of_injOn (t := univ.image f) Subtype.val (fun g' hg' => ?_) Subtype.val_injective.injOn).trans
    (card_image_le.trans_eq (by simp))
  -- Following tails never leaves this list.
  have : g'.1 = .leaf l ∨ ∃ b n w, n ≤ S.E ∧ g'.1 = .slot l b n w := by
    replace hg' := (mem_filter.1 hg').2
    induction hg' with
    | refl => exact hl
    | @tail a b _ k ih =>
      obtain ⟨e, z, k⟩ := k
      obtain ⟨i, β, c, ea, -⟩ | ⟨l', b', ea, -, eb⟩ | ⟨l', b', n, w, w', ea, eb⟩ := Wire.kid_cases (S.tail_val_eq k) <;>
        obtain ih | ⟨_, _, _, _, ih⟩ := ih <;> cases ea.symm.trans ih
      exacts [.inr ⟨_, _, _, le_rfl, eb⟩, .inr ⟨_, _, _, by omega, eb⟩]
  obtain e | ⟨b, n, w, le, e⟩ := this <;> rw [e]
  exacts [mem_image_of_mem f (mem_univ none), mem_image_of_mem f (mem_univ (some (b, ⟨n, Nat.lt_succ_of_le le⟩, w)))]

/-- The descendants of each wire, with the bound on their number. -/
noncomputable def descendantWires :
    (S.wires Γ).Below (S.E + 1) (2 ^ S.t * ((S.E + 1) * Fintype.card S.DecWire) + 1) where
  desc g := {g' | Relation.ReflTransGen (fun a b => ∃ e z, (S.wires Γ).kid a e z = some b) g g'}
  self _ := mem_filter.2 ⟨mem_univ _, .refl⟩
  kid _ _ e z _ h k := mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2.tail ⟨e, z, k⟩⟩
  win g g' h := by
    replace h := (mem_filter.1 h).2
    induction h with
    | refl => exact Subset.rfl
    | tail _ k ih => exact let ⟨_, _, k⟩ := k; ih.trans ((S.wires Γ).kid_win _ _ _ _ k)
  card := S.card_descendants_le Γ

/-- Indices for the edges of the branching programs of the noise factors: a program, one of its stacks and an edge. -/
abbrev ProgramEdge : Type :=
  (S.Sink ⊕ (Lane.Conts S.B × S.V) × Lane.Cores S.w S.J × Bool) × Option (List S.Wr) × Option (Edge S.toSetting)

/-- The condition (Input names) of Definition 25.2: the hidden bits have different numbers, all in range, and the upper
zone of the tree is not empty. -/
structure Inp : Prop where
  inj : S.inp.Injective
  lt : ∀ i, S.inp i < S.B.nH false
  mid_pos : 0 < S.σ.mid

/-- The factor data (Construction 26.38): the wires, sinks and leaves that the noise factors take over from the first
component. `pa` is the edge numbering. -/
@[reducible] noncomputable def laneData (h : S.Inp) (pa : S.ProgramEdge → ℕ) : Lane.Data S.B where
  V := S.V
  J := S.J
  Root := S.Sink
  finRoot := .ofFinite _
  v₀ := S.v₀
  W := S.wires Γ
  L := S.E + 1
  Sz := _
  below := S.descendantWires Γ
  head φ := ⟨fun a => (S.sinkWire φ a).pmap (fun g h => ⟨g, S.isWire_sink φ h⟩) fun _ h => h, (S.sinkOut φ).set S.σ,
    fun _ _ h => let ⟨_, k, _, e⟩ := Option.pmap_eq_some_iff.1 h; e ▸ S.level_sink φ k,
    fun _ _ h => let ⟨_, k, _, e⟩ := Option.pmap_eq_some_iff.1 h; e ▸ S.sinkOut_subset_wireWin φ k⟩
  frame φ := φ.1.1.g
  out φ := .grid (S.sinkOut φ)
  terminal φ := ⟨_, by simpa [S.good.graded.other] using S.output_sinkOut φ, rfl⟩
  head_win _ := rfl
  inp := S.inp
  inp_inj := h.inj
  inp_lt := h.lt
  mid_pos := h.mid_pos
  item u lam a := ⟨.leaf (.lane u.1.1 u.2 lam a), u.1.2⟩
  item_level _ _ _ := le_rfl
  item_win _ _ _ := Subset.rfl
  pa := pa

/-! ## The aggregates and their spaces -/

/-- The aggregates of the first component (Definition 26.41). -/
inductive Letter : Type
  /-- An aggregate of the renaming of open vertex number `j`. -/
  | ren (u : S.Us) (j : S.Pos u) (l : Bool × Bool × S.Ty)
  /-- The aggregate of a normal form for a choice of types. -/
  | nrm (u : S.Us) (τ : Choice (S.Pos u) S.Ty)
  /-- One of the four aggregates of a sharing. -/
  | shr (u : S.In) (ty : S.Ty) (l : Option (Fin 3))
  /-- One of the six aggregates that post the shares. -/
  | cp (u : S.In) (ty : S.Ty) (l : Fin 3 × F2)
  /-- The aggregate that posts the factors on side `a` under the planted roots. -/
  | key (u : S.Us) (ty : S.Ty) (e : F2) (a : Bool)
  /-- The aggregate that ties the copy of m_g for a track to m_g itself. -/
  | copy (h : {h : Fam S.R // h ≠ .item}) (g : {g : Frame // g ≠ none})

instance : Finite S.Letter := by
  let f : (Σ u, S.Pos u × Bool × Bool × S.Ty) ⊕ (Σ u, Choice (S.Pos u) S.Ty) ⊕ S.In × S.Ty × Option (Fin 3) ⊕
      S.In × S.Ty × Fin 3 × F2 ⊕ S.Us × S.Ty × F2 × Bool ⊕ {h : Fam S.R // h ≠ .item} × {g : Frame // g ≠ none} →
      S.Letter
    | .inl ⟨u, j, l⟩ => .ren u j l
    | .inr (.inl ⟨u, τ⟩) => .nrm u τ
    | .inr (.inr (.inl (u, ty, l))) => .shr u ty l
    | .inr (.inr (.inr (.inl (u, ty, l)))) => .cp u ty l
    | .inr (.inr (.inr (.inr (.inl (u, ty, e, a))))) => .key u ty e a
    | .inr (.inr (.inr (.inr (.inr (h, g))))) => .copy h g
  refine .of_surjective f ?_
  rintro (⟨u, j, l⟩ | ⟨u, τ⟩ | ⟨u, ty, l⟩ | ⟨u, ty, l⟩ | ⟨u, ty, e, a⟩ | ⟨h, g⟩)
  exacts [⟨.inl ⟨u, j, l⟩, rfl⟩, ⟨.inr (.inl ⟨u, τ⟩), rfl⟩, ⟨.inr (.inr (.inl (u, ty, l))), rfl⟩,
    ⟨.inr (.inr (.inr (.inl (u, ty, l)))), rfl⟩, ⟨.inr (.inr (.inr (.inr (.inl (u, ty, e, a))))), rfl⟩,
    ⟨.inr (.inr (.inr (.inr (.inr (h, g))))), rfl⟩]

noncomputable instance : Fintype S.Letter := .ofFinite _

/-- The space in which an aggregate of the first component will look uniform (the table in Definition 26.41). -/
noncomputable def firstAggregateSpace : S.Letter → Keys.Sub S.X
  | .ren u j l => ⨆ (o) (_ : (S.ren u j).group o = l) (h), Bl (S.F.rootWin ((S.ren u j).pad o h))
  | .nrm u τ => ⨆ (d) (h), Bl (S.F.rootWin ((S.norm u).pad (d, τ) h))
  | .shr u ty l => (S.share u.1 ty).space l
  | .cp u ty l => ⨆ (o) (_ : S.cpGroup u o = l) (c), Bl (S.F.rootWin (S.cp u ty o c))
  | .key u ty e a => ⨆ (_ : e = 0 ∨ u.1.chain = .inp) (y) (K : S.Cores (S.plane u.1 ty) a),
      Bl (S.rootWin (S.key u ty y a K.1 e))
  | .copy _ g => S.A.space (.M g)

end Engine

/-- All data of the reduction: those of the first component, the two circuits, and the tools and names for the noise
factors. The windows depend on the circuits only through the hidden bits that are read on level 0. -/
structure Whole : Type 1 extends Engine where
  /-- The label circuit and the pad circuit. -/
  Γ : toEngine.Circ
  /-- The decryption circuits are deep enough to run both, and to test all places. -/
  depth_le : Γ.e₀ + Γ.d + 1 ≤ E ∧ toEngine.t + 1 ≤ E
  inp_ok : toEngine.Inp
  /-- The edge numbering. -/
  pa : toEngine.ProgramEdge → ℕ
  /-- The factor tools: codes for the gadgets of the noise factors. -/
  τ : Lane.Tools w.σ
  /-- The factor naming. -/
  ν : (toEngine.laneData Γ inp_ok pa).Names (Lane.Data.outputs B) τ.lam
  numbered : (toEngine.laneData Γ inp_ok pa).Numbered
  τ_good : τ.Good B.me
  ν_good : ν.Good

namespace Whole
variable (S : Whole)

/-- The factor data. -/
noncomputable abbrev D : Lane.Data S.B := S.laneData S.Γ S.inp_ok S.pa

/-- The setting for the part of the reduction that deals with the noise factors (Section 25). -/
noncomputable def lanes : Lane.Setting S.X := (S.D.coding S.τ S.ν).setting

/-- All aggregates: those of the first component and those of the noise factors. -/
abbrev Seed : Type := S.Letter ⊕ S.lanes.Letter

/-- The spaces of the aggregates, the family V of Definition 26.41. -/
noncomputable def seedSpace : S.Seed → Keys.Sub S.X := Sum.elim S.firstAggregateSpace S.lanes.seedSpace

/-- The links of the noise factors, each with the function of one hidden bit that multiplies it. -/
@[reducible] noncomputable def owes : Owed S.toSetting where
  I := S.lanes.PRoot
  cell := S.D.pCell
  bit := Sum.elim (fun _ => none) fun x => some x.2.2
  core := Sum.elim (fun x => x.2) fun x => x.2.1
  sel := Sum.elim (fun x => (S.lanes.scal x.1.1 x.1.2).map .bit)
    fun x => some ⟨{x.1.2}, fun c => if c x.1.2 = x.2.2 then 1 else 0⟩
  isCell := S.D.isHCell_pCell S.numbered
  small := by
    rintro (x | x) s h
    · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 h
      exact Ledger.isSel_bit v
    · cases h
      exact ⟨(card_singleton _).le, fun c =>
        congrArg (if · = x.2.2 then (1 : F2) else 0) (ite_eq_left (mem_singleton_self _)).symm⟩

theorem isRoot_link (r) : S.IsRoot (S.owes.root r) := Ledger.IsBase.isRoot (S.owes.isCell r)

/-- The root of a link, as a valid root of the forest. -/
noncomputable def pRoot (r : S.lanes.PRoot) : S.Rt := ⟨_, S.isRoot_link r⟩

/-! ## Open data and revealed tables -/

/-- For each ciphertext and place, tables that hold an evaluation point of the weak pseudorandom function at every
entry. -/
abbrev Points : Type := S.Tri → Fin S.t → Fin S.π → S.Tb

/-- A one-time pad for each ciphertext. -/
abbrev Pads : Type := S.Tri → S.Tb

/-- Open data (Definition 26.42), which are all that the reduction takes from its instance: the parameter ρ, the
evaluation points and the one-time pads. -/
abbrev Open : Type := (S.Pb → F2) × S.Points × S.Pads

/-- The input labels of an instance: one for each value of each hidden bit, each made of R + 2 keys. -/
abbrev Lab : Type := S.V → F2 → Fin (S.R + 2) × Fin S.κ → F2

/-- The one-time pad of a ciphertext: the sum over its places of the weak pseudorandom function, keyed from the label
`Y i v` at the place `i` with the position `v`. -/
noncomputable def padOf (P : S.Points) (Y : Fin S.t → S.V → Fin (S.R + 2) × Fin S.κ → F2) (q : S.Tri) : S.Tb :=
  ∑ i, (places q.1.1.sel.S S.t i).elim 0 fun v =>
    S.Γ.pad.val (P q i) (fun o _ => Y i v (q.1.1.part, o)) S.Γ.d S.Γ.top

/-- The one-time pads that come from an instance. Each ciphertext uses the labels that its own assignment would
select. -/
noncomputable def pads (P : S.Points) (Y : S.Lab) : S.Pads := fun q => S.padOf P (fun i v => Y v (q.1.2 i)) q

/-- The selected labels, as computed by the label circuit. This is the function φ of the hint problem. -/
def labels (p : (S.Pb → F2) × S.Vec) (v : S.V) (o : Fin (S.R + 2) × Fin S.κ) : F2 :=
  S.Γ.dc.val p.1 p.2 S.Γ.e₀ (S.Γ.out v o)

/-- The open data are active for the hidden bits `c` (Definition 26.42): all tables are blind to their windows, and each
ciphertext whose assignment agrees with `c` has the one-time pad of the selected labels. -/
structure Active (c : S.Vec) (y : S.Open) : Prop where
  point : ∀ q i j, y.2.1 q i j ∈ Bl (S.leafWin q.1.1)
  pad : ∀ q, y.2.2 q ∈ Bl (S.leafWin q.1.1)
  active : ∀ q : S.Tri, q.1.2 = q.1.1.sel.at c → y.2.2 q = S.padOf y.2.1 (fun _ => S.labels (y.1, c)) q

/-- Indices for the revealed tables. In order: the aggregates, the given tables, the shifts, the tables H'_g and q' of
the noise factors, and the main cofactors p. -/
abbrev Shown : Type := S.Seed ⊕ BiasedNoise.Chart.Draw S.A.chart S.B.chart ⊕ Option S.B.chart.Lane ⊕ Frame ⊕
  S.B.chart.Lane × Bool ⊕ S.A.chart.Lane

/-- The spaces of the revealed tables. The table of the special frame `none` is not drawn, and gets the zero space. -/
noncomputable def space : S.Shown → Keys.Sub S.X
  | .inl l => S.seedSpace l
  | .inr (.inl j) => if j = .inl none then ⊥ else S.A.chart.space S.B.chart j
  | .inr (.inr (.inl o)) => o.elim S.A.chart.P S.B.chart.C
  | .inr (.inr (.inr (.inl g))) => S.B.chart.H g
  | .inr (.inr (.inr (.inr (.inl x)))) => S.B.chart.Q x.1 x.2
  | .inr (.inr (.inr (.inr (.inr l)))) => S.A.chart.L l

end Whole

/-! ## Coins, and the tables that the reduction computes -/

/-- Realized gadgets (Definition 26.42): the sharings of the first component, the five gadgets of the noise factors, and
pseudorandomness of the value of each root, all for size `s` and advantage `ε`. -/
structure Maps (S : Whole) (s : ℕ) (ε : ℝ) : Type 1 extends Print S.toEngine s ε where
  /-- The opening of the noise factors, (G1) in Construction 25.10. -/
  ν : S.lanes.opening.Maps s ε
  /-- Their first copy, (G2). -/
  μ₁ : S.lanes.norm.Maps s ε
  /-- Their edge copy, (G3). -/
  μ₂ : S.lanes.second.Maps s ε
  /-- Their sharing, (G4). -/
  η : S.lanes.share.Maps (fun _ _ => True) s ε
  /-- Their side copy, (G5). -/
  μ₃ : S.lanes.third.Maps s ε
  /-- Under a uniform key, the value of a root looks like a uniform table blind to its window. -/
  fold : ∀ (k : S.FKey) r,
    (law fun a => S.F.value (Function.update k r a) (r, [])) ≈[s, ε] law fun t : Bl (S.F.rootWin r) => (t : S.Tb)

/-- The root of a link has the window that the noise factors expect. -/
theorem Whole.rootWin_pRoot (S : Whole) (r) : S.F.rootWin (S.pRoot r) = S.lanes.pWin r := (S.D.pWin_eq r).symm

namespace Maps
variable {S : Whole} {s : ℕ} {ε : ℝ} (μ : Maps S s ε)

/-- The realized gadgets of the noise factors, with values of roots of the forest as the link tables. -/
@[reducible] noncomputable def lane : Lane.Print S.lanes s ε where
  ν := μ.ν
  μ₁ := μ.μ₁
  μ₂ := μ.μ₂
  η := μ.η
  μ₃ := μ.μ₃
  PKey r := S.F.Key S.depth (S.pRoot r)
  p r a := S.F.value (Function.update (fun _ _ => 0) (S.pRoot r) a) (S.pRoot r, [])
  p_mem r _ := Bl.mono (S.F.valid_value _ _) ((S.rootWin_pRoot r).ge.trans subset_union_left)
  p_hides r := S.rootWin_pRoot r ▸ μ.fold _ (S.pRoot r)

/-- The coins of the reduction: the keys of the roots, the keys of the sharings, the own keys of the noise factors, and
a mask Ψ for each terminal. Only the masks at the inputs are used. -/
abbrev Coins : Type := S.FKey × μ.SKey × μ.lane.Own × ∀ φ : S.Fn, Bl (φ.1.x.set S.σ)

instance : Finite μ.SKey := inferInstance
instance : Nonempty μ.SKey := inferInstance
instance : Finite μ.lane.Own := inferInstance
instance : Nonempty μ.lane.Own := inferInstance
instance : Finite μ.Coins := inferInstance
instance : Nonempty μ.Coins := inferInstance

variable (ω : μ.Coins) (y : S.Open)

/-- The keys that the noise factors use: those of the links and their own. -/
noncomputable def laneKey : μ.lane.Key := (fun r => ω.1 (S.pRoot r), ω.2.2.1)

/-- The public tables of the first round, in which only the leaves of trees are encrypted. The data depend on these, and
the other ciphertexts may then depend on the data. -/
noncomputable def data₁ : S.Data := fun q => slotPub (fun b _ => y.1 b) (y.2.1 q) <|
  match q.1.1 with
  | .tree i β => S.ev ω.1 (S.sym (i.root (i.sel.f (i.sel.vec q.1.2)), β)) + y.2.2 q
  | _ => 0

/-- The data of all records, for given coins and open data. -/
noncomputable abbrev dat : S.Ent → S.P := μ.datum S.Γ S.owes ω.1 ω.2.1 (μ.data₁ ω y)

/-- The final tables, for given coins and open data. -/
noncomputable abbrev fin : S.Fn → S.Tb := μ.final S.Γ S.owes ω.1 ω.2.1 (μ.data₁ ω y)

/-- The two tables of a leaf, between which its junta selects. For a final table C of the inputs they are
Ψ and Ψ + C. -/
noncomputable def sides : Leaf S.toSetting → F2 → S.Tb
  | .tree i β, e => S.ev ω.1 (S.sym (i.root e, β))
  | .fin s g x, e => if h : S.IsFinal ⟨.inp, 0, .sel s, g, x⟩ then ω.2.2.2 ⟨_, h⟩ + e • μ.fin ω y ⟨_, h⟩ else 0
  | .lane c v lam a, e => if h : S.B.IsFactorContent c then μ.lane.item (μ.laneKey ω) (⟨c, h⟩, v) e lam a else 0

/-- The public tables, with all ciphertexts. Each is the table that its assignment would select, plus its one-time
pad. -/
noncomputable def data : S.Data := fun q => slotPub (fun b _ => y.1 b) (y.2.1 q)
  (μ.sides ω y q.1.1 (q.1.1.sel.f (q.1.1.sel.vec q.1.2)) + y.2.2 q)

/-- The known factor of a sink: its final table, or 1 at the inputs, where the circuit decrypts the masked product. -/
noncomputable def sinkTable (φ : S.Sink) : S.Tb := if φ.1.1.chain = .inp then 1 else μ.fin ω y φ.1

/-- The tables on the edges of the circuit. -/
noncomputable def laneCoef (g : S.Wr) : Edge S.toSetting → S.Tb := S.coef S.Γ (μ.data ω y) g.1

/-- The tables on the edges of the branching programs of the noise factors. -/
noncomputable def tabs : S.lanes.Tabs := S.D.tabs (μ.sinkTable ω y) (μ.laneCoef ω y)

/-- The aggregates of the first component, as polynomials. -/
noncomputable def letterP : S.Letter → S.P
  | .ren u j l => (S.ren u j).letter l
  | .nrm u τ => (S.norm u).letter (S.dataOf (μ.dat ω y) u) τ
  | .shr u ty l => μ.shLetter ω.2.1 u ty l
  | .cp u ty l => μ.cpLetter ω.2.1 u ty l
  | .key u ty e a => μ.keyLetter ω.2.1 u ty e a
  | .copy h g => S.copyOf h g + ∑ o : {o // S.A.IsIdx (.M g) o}, S.sym (.real g o.1, [])

/-- The values of all aggregates. -/
noncomputable def seed : S.Seed → S.Tb :=
  Sum.elim (fun l => S.ev ω.1 (μ.letterP ω y l)) (μ.lane.letter (μ.laneKey ω) (μ.tabs ω y))

/-- The given tables m_g, t and q of the first component, and p' of the noise factors. The table of the frame `none` is
0 here, and is supplied by `frames`. -/
noncomputable def given : BiasedNoise.Chart.Tables S.A.chart S.B.chart
  | .inl g => S.ev ω.1 (∑ o : {o // S.A.IsIdx (.M g) o}, S.sym (.real g o.1, []))
  | .inr (.inl l) => S.ev ω.1 (S.cells (l.1.1, l.2) .B)
  | .inr (.inr (.inl x)) => S.ev ω.1 (S.cells (x.1.1.1, x.1.2) (.Q x.2))
  | .inr (.inr (.inr l)) => μ.lane.w (μ.laneKey ω) l

/-- The shifts: ζ for the first component, still to be multiplied by the table of the special frame, and ζ' for each
noise factor. -/
noncomputable def shift : Option S.B.chart.Lane → S.Tb
  | none => S.ev ω.1 S.shiftP
  | some l => μ.lane.z (μ.laneKey ω) l

/-- The mask of a main cofactor, to which the planted tables are added. -/
noncomputable def mask (l : S.A.chart.Lane) : S.Tb := S.ev ω.1 (S.cells (l.1.1, l.2) .L)

/-! ## The tables that depend on the hidden bits -/

section Secret
variable (c : S.Vec)

/-- The value of a wire at the hidden bits `c`. -/
noncomputable def wval : Wire S.toSetting → S.Tb
  | .node i β => S.ev ω.1 (S.sym (i.root (i.sel.f c), β))
  | .leaf l => μ.sides ω y l (l.sel.f c)
  | .slot l b e w => (S.circ S.Γ l b).val (S.pub (μ.data ω y) l b) (fun v _ => c v) e w

/-- The value of an unknown at the hidden bits `c`. -/
noncomputable def unknownVal : Payee S.toSetting → S.Tb
  | .pair g => (g false).elim 1 (μ.wval ω y c) * (g true).elim 1 (μ.wval ω y c)
  | .sel s => fun _ => s.f c

/-- The planted table of a planting: the value of its wire times its known factor. -/
noncomputable def hat (x : S.Pl) : S.Tb := x.wire.elim 1 (μ.wval ω y c) * S.ev ω.1 x.factor

/-- The main cofactor p of a noise factor: its mask plus all tables planted in it. -/
noncomputable def leg (l : S.A.chart.Lane) : S.Tb :=
  μ.mask ω l + ∑ x : S.Pl with x.leg.lane = (l.1.1, l.2), μ.hat ω y c x

/-- The values of the sites in the branching programs of the noise factors. -/
noncomputable def vals : S.lanes.Vals := S.D.vals (μ.sinkTable ω y) fun g => μ.wval ω y c g.1

/-- The increment of a frame: the sum of the values of its sinks, which is added to the hidden table f_g. -/
noncomputable def frameIncrement (g : Frame) : S.Tb :=
  ∑ φ : S.Sink with φ.1.1.g = g, S.D.sinkValue (μ.sinkTable ω y) (fun g => μ.wval ω y c g.1) φ

/-- The revealed tables. The hybrids show that they look independent and uniform in their spaces. -/
noncomputable def shown : S.Shown → S.Tb
  | .inl l => μ.seed ω y l
  | .inr (.inl j) => μ.given ω j
  | .inr (.inr (.inl o)) => μ.shift ω o
  | .inr (.inr (.inr (.inl g))) => μ.lane.H (μ.laneKey ω) c g
  | .inr (.inr (.inr (.inr (.inl x)))) => μ.lane.q (μ.laneKey ω) c (μ.vals ω y c) x.1 x.2
  | .inr (.inr (.inr (.inr (.inr l)))) => μ.leg ω y c l

end Secret

/-! ## The output -/

variable (m₀ : S.Tb) (ϱ : Frame → S.Tb)

/-- The given tables, with `m₀` as the table of the special frame `none`. -/
noncomputable def frames : BiasedNoise.Chart.Tables S.A.chart S.B.chart := (μ.given ω).withFrame none m₀

/-- The product of the tables m_g of the two frames of a frame pair. -/
noncomputable def slotM (σ : Slot) : S.Tb := (μ.frames ω m₀).m (σ false) * (μ.frames ω m₀).m (σ true)

/-- What the reduction writes down for the first component (Definition 26.44), where `ϱ` is the free part of the tables
f_g. Its five summands are the known part of Σ m_g f_g, the noise products with nothing planted, the terms induced by
plantings without a wire, the products for the bit 0 at the inputs, and the masks Ψ. -/
noncomputable def known : S.Tb :=
  ∑ g, (μ.frames ω m₀).m g * (ϱ g + μ.lane.maskH (μ.laneKey ω) g +
      ∑ r with S.owes.frame r = g ∧ S.owes.sel r = none, S.ev ω.1 (S.sym (S.owes.root r, []))) +
    BiasedNoise.Chart.pairs ((μ.frames ω m₀).lane (μ.mask ω)) +
    ∑ x : S.Pl with x.wire = none, ∑ V, μ.slotM ω m₀ (V.slot S.me x.other) * S.ev ω.1 (x.factor * S.cells x.other V) +
    ∑ u : S.In, μ.slotM ω m₀ u.1.1.slot * ∑ ty, ∑ y, S.ev ω.1 (S.keys u.1 ty 0 false y * S.keys u.1 ty 0 true y) +
    ∑ φ : S.Fn with φ.1.chain = .inp, (μ.frames ω m₀).m φ.1.g * ω.2.2.2 φ

/-- The output of the reduction (Definition 26.44): the aggregates, the given tables and, at the common zeros, the known
part of each component plus `β` times the shift. `t` is the free part of the tables t'. -/
noncomputable def output (t : S.B.chart.Lane → S.Tb) (β : F2) :
    (S.Seed → S.Tb) × BiasedNoise.Chart.Tables S.A.chart S.B.chart × (Option S.B.chart.Lane → S.Tb) :=
  (μ.seed ω y, μ.frames ω m₀, fun o => BiasedNoise.zeros (μ.seed ω y) *
    o.elim (μ.known ω m₀ ϱ + β • (m₀ * μ.shift ω none)) fun l =>
      t l + μ.lane.known (μ.laneKey ω) ϱ l + β • μ.shift ω (some l))

end Maps

end Pke.IndependentFactors.Shift
