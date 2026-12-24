import ThreeXors.Background.Arithmetic.LinearChoiceOfSummands
import ThreeXors.IndependentFactors.Shifts.Reduction.CancellingOneBatch
import ThreeXors.IndependentFactors.Shifts.Reduction.TriangularFixedPoints

/-! # What each pass has to cancel (Section 26.7)

Four things arrive at a category: induced terms (`birth`), initial terms (`start`), the remainders of the previous pass,
and transfers (`rideAt`). They are added up (`Print.toCancel`), and a fixed linear map spreads the sum over the records
of the category, giving each its *datum*. A datum depends only on earlier ones, pass by pass and with the inputs last,
so this defines all the data (`Print.datum`, Proposition 26.40).

That the linear map loses nothing is proved in the folder `Shifts/Windows`. -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

/-- A category (Definition 26.36): a track, a level, a pass, a frame pair and an unknown. The paper's bins are `Tg`. -/
@[ext] structure Bin (T : Setting) : Type where
  chain : Fam T.R
  level : ℕ
  pass : ℕ
  slot : Slot
  pay : Payee T

/-- A terminal, viewed as a batch of the pass R + 1 with equal frames and no open vertices. -/
def Final.use {T : Setting} (φ : Final T) : Use T := ⟨φ.chain, φ.level, T.R + 1, fun _ => φ.g, 0, ⟨0, 0, 0, 0, []⟩⟩

/-- The links of the noise factors, as the first component sees them (Construction 26.38). Each is a root that is
planted in a hidden table f_g, multiplied by a function of at most one hidden bit. -/
structure Owed (T : Setting) : Type 1 where
  /-- The links. -/
  I : Type
  [finI : Fintype I]
  /-- The helper index of a link, which gives its window and its frame. -/
  cell : I → HelperIndex T.p T.Nd T.C
  /-- For a link of an input name, the value of the hidden bit that selects it. -/
  bit : I → Option F2
  /-- The node pair of a link. -/
  core : I → Lane.Cores T.w T.J
  /-- The junta that multiplies a link, or `none` for the constant 1. -/
  sel : I → Option (Sel T)
  isCell : ∀ r, T.B.IsHelperIndex (cell r)
  small : ∀ r s, sel r = some s → #s.S ≤ 1 ∧ ∀ c, s.f c = s.f (BiasedNoise.Shift.restrictTo s.S c)

attribute [instance] Owed.finI

/-- The root of a link. -/
def Owed.root {T : Setting} (O : Owed T) (r : O.I) : Root T := .lane (O.cell r) (O.bit r) (O.core r)

/-- The frame in whose hidden table a link is planted. -/
noncomputable def Owed.frame {T : Setting} (O : Owed T) (r : O.I) : Frame := (O.cell r).frame T.B.me

namespace Engine
variable (S : Engine)

/-- The records: unknown terms and terminals. -/
abbrev Ent : Type := S.Db ⊕ S.Fn

/-- The batch of a record. -/
def entUse : S.Ent → Use S.toSetting := Sum.elim (fun d => d.1.1.use) fun φ => φ.1.use

/-- The category of a record. -/
def bin (x : S.Ent) : Bin S.toSetting :=
  ⟨(S.entUse x).chain, (S.entUse x).level, (S.entUse x).pass, (S.entUse x).slot,
    x.elim (fun d => d.1.1.pay) fun φ => φ.1.pay⟩

/-- The order in which the data are defined: by pass, first away from the inputs and then at the inputs. -/
def dataOrder (x : S.Ent) : ℕ := if (S.bin x).chain = .inp then S.R + 2 + (S.bin x).pass else (S.bin x).pass

/-- The polynomials that read only vertices whose roots a batch admits and that exist when its pass begins. -/
noncomputable def admitted (u : Use S.toSetting) : Submodule F2 S.P :=
  (supported S.Tb {ν : S.F.Node | S.Before u.pass ν.1.1 ∧ S.Admits u ν.1.1}).toSubmodule.restrictScalars F2

/-- The space in which the datum of a record has to lie (Definition 26.36). -/
noncomputable def Sp (x : S.Ent) : Submodule F2 S.P :=
  S.admitted (S.entUse x) ⊓ x.elim
    (fun d => S.F.symbols.Mon (S.A.cset d.1.1.Y ∪ S.beSet d.1.1) (S.muSet d.1.1) {d.1.1.use.kind.TM})
    fun φ => S.F.symbols.Mon (φ.1.x.set S.σ) ∅ Set.univ

/-- The monomial of a record: the product of its open vertices. -/
noncomputable def mono : S.Ent → S.P := Sum.elim (fun d => (d.1.2.map S.sym).prod) fun _ => 1

/-- The polynomial that a record with a given datum stands for: the datum times the monomial. -/
noncomputable def emb (x : S.Ent) : S.P →ₗ[F2] S.P := (LinearMap.mulRight S.Tb (S.mono x)).restrictScalars F2

/-- The records of a category. -/
noncomputable def ents (b : Bin S.toSetting) : Finset S.Ent := {x | S.bin x = b}

/-- The polynomials that are cancellable in a category, because they can be spread over its records. -/
noncomputable def cancellable (b : Bin S.toSetting) : Submodule F2 S.P := ⨆ x ∈ S.ents b, (S.Sp x).map (S.emb x)

/-- Public tables (Definition 26.37): a table for every public bit of every decryption circuit. -/
abbrev Data : Type := S.Tri → DecPublic S.Pb (Fin S.π) S.t → S.Tb

variable (Γ : S.Circ) (δ : S.Data)

/-- The decryption circuit for a leaf and an assignment to the support of its junta. -/
noncomputable def circ (l : Leaf S.toSetting) (b : Fin S.t → F2) := Γ.slot (places l.sel.S S.t) b l.part

/-- The public tables of the decryption circuit for a leaf and an assignment, or 0 if the pair is not valid. -/
noncomputable def pub (l : Leaf S.toSetting) (b : Fin S.t → F2) : DecPublic S.Pb (Fin S.π) S.t → S.Tb :=
  if h : S.IsLeaf l ∧ l.sel.Cube b then δ ⟨(l, b), h⟩ else 0

/-- The table on an edge into a wire (Definition 26.37). It is 0 if the edge is not of the wire's kind. -/
noncomputable def coef : Wire S.toSetting → Edge S.toSetting → S.Tb
  | .node .., .first _ | .node .., .prod .. => 1
  | .leaf l, .vec b => if l.sel.Cube b then 1 else 0
  | .slot l b (e + 1) w, .pair w' w'' => (S.circ Γ l b).coefVal (S.pub δ l b) e w w' w''
  | _, _ => 0

/-- The coefficient of an unknown in the value of a wire. A wire on level 0 is a junta, and any other is a sum over its
edges. -/
noncomputable def spread (g : Wire S.toSetting) (π : Payee S.toSetting) : S.Tb :=
  match g with
  | .slot l b 0 w => if π = .sel (.bit ((S.circ Γ l b).inp w)) then 1 else 0
  | g => ∑ e with π = .pair (g.kid e), S.coef Γ δ g e

/-- The plantings (Definition 26.15): a batch, a type, a bin, a side and a key core. -/
abbrev Pl : Type := Σ (u : S.Us) (ty : S.Ty) (_ : S.Tgs u) (a : Bool), S.Cores (S.plane u.1 ty) a

variable {S} in
/-- The cofactor index of a planting, whose window will hold the planted table. -/
noncomputable def Pl.leg : S.Pl → Leg S.p S.Nd S.C
  | ⟨u, ty, y, a, K⟩ => ⟨S.name u.1 ty y.1, a, K.1, S.unknownTag y.1.2 a⟩

variable {S} in
/-- The wire whose value is planted: one entry of the unknown or, at the inputs, the root of the selected tree of the
item. -/
noncomputable def Pl.wire : S.Pl → Option (Wire S.toSetting)
  | ⟨u, ty, y, a, K⟩ => match y.1.2 with
    | .pair g => g a
    | .sel s => some (treeWire ⟨S.name u.1 ty y.1, a, K.1, s⟩ [])

variable {S} in
/-- The known factor of a planted table. It is 1 at the inputs, and otherwise the planted root, expanded to the depth at
which the level below opens it. -/
noncomputable def Pl.factor : S.Pl → S.P
  | ⟨u, ty, y, a, K⟩ => if u.1.chain = .inp then 1 else S.ex (S.key u ty y a K.1 0, []) (S.R - max u.1.pass 1)

variable {S} in
/-- The other noise factor in the noise product of a planting. -/
noncomputable def Pl.other (x : S.Pl) : Lane S.p := (x.leg.y.plane, !x.leg.a)

/-- The sum of the roots that make up one of the four known tables of a noise factor: t, one of the two q, or the mask
of p. -/
noncomputable def cells (l : Lane S.p) (V : Noise.Sym) : S.P :=
  ∑ o : {o // S.A.IsIdx (V.spc l) o}, S.sym (.cell l V o.1, [])

/-- The category of the terms that the table `V` of the noise factor `l` induces. They skip pass 0 if their two frames
are equal. -/
noncomputable def birthBin (l : Lane S.p) (V : Noise.Sym) (π : Payee S.toSetting) : Bin S.toSetting :=
  ⟨(below l.1.chain l.1.level l.1.pass).1, (below l.1.chain l.1.level l.1.pass).2,
    if V.slot S.me l false = V.slot S.me l true then 1 else 0, V.slot S.me l, π⟩

/-- The induced terms of a category (Definition 26.39): planted tables times the known tables of the other noise
factor. -/
noncomputable def birth (b : Bin S.toSetting) : S.P :=
  ∑ x : S.Pl, ∑ V with S.birthBin x.other V b.pay = b,
    x.wire.elim 0 fun g => C (S.spread Γ δ g b.pay) * (x.factor * S.cells x.other V)

/-- The sum of the roots that make up the shift ζ of the first component. -/
noncomputable def shiftP : S.P := ∑ o : {o // S.A.IsIdx .P o}, S.sym (.shift o.1, [])

/-- The initial terms of a category (Definition 26.39): the shift, with the hidden bit at `v₀` as its unknown, and the
links that depend on a hidden bit. -/
noncomputable def start (O : Owed S.toSetting) (b : Bin S.toSetting) : S.P :=
  (if b = ⟨.inp, 0, 1, fun _ => none, .sel (.bit S.v₀)⟩ then S.shiftP else 0) +
    ∑ r with ∃ s, O.sel r = some s ∧ b = ⟨.inp, 0, 1, fun _ => O.frame r, .sel s⟩, S.sym (O.root r, [])

/-- The candidate for the value of a tree wire if the junta of its item has the value `e`, expanded down to the
leaves. -/
noncomputable def cand (g : Option (Wire S.toSetting)) (e : F2) : S.P :=
  (g.bind Wire.tree).elim (if e = 0 then 1 else 0) fun x => S.ex (x.1.root e, x.2) (S.d₀ - x.2.length)

/-- The junta that selects between the two candidates of a tree wire. -/
def candSel (g : Option (Wire S.toSetting)) : Sel S.toSetting := (g.bind Wire.tree).elim ⟨∅, 0⟩ fun x => x.1.sel

/-- The factor with which the final table of a terminal is transferred to a category of the inputs: a product of two
candidates. It is 0 unless the terminal lies on a track of trees. -/
noncomputable def rideAt (φ : Final S.toSetting) (b : Bin S.toSetting) : S.P :=
  match φ.chain, φ.pay with
  | .tree j _, .pair g => ∑ e, ∑ e', if b = ⟨.inp, 0, max j.1 1 + 1, fun _ => φ.g,
      .sel ((S.candSel (g false)).both e (S.candSel (g true)) e')⟩ then S.cand (g false) e * S.cand (g true) e' else 0
  | _, _ => 0

/-- The category that receives the remainder of a batch at an unknown. -/
noncomputable def nextBin (u : S.Us) (π : Payee S.toSetting) : Bin S.toSetting :=
  ⟨u.1.chain, u.1.level, u.1.pass + 1, fun _ => kept u.1.slot, π⟩

/-- The data of the unknown terms of one batch, out of those of all records. -/
def dataOf (A : S.Ent → S.P) (u : S.Us) (d : S.Dbt u) : S.P := A (.inl ⟨d.1, d.2.1⟩)

theorem dataOrder_le (x : S.Ent) : S.dataOrder x ≤ 2 * S.R + 3 := by
  have : (S.bin x).pass ≤ S.R + 1 := by
    cases x with
    | inl d => exact d.2.head.use.pass.trans (Nat.le_succ _)
    | inr => exact le_rfl
  unfold dataOrder
  split_ifs <;> omega

/-- The data of a batch are defined before those that receive its remainder. -/
theorem dataOrder_lt_of_nextBin {u π x} (h : S.nextBin u π = S.bin x) (d : S.Dbt u) :
    S.dataOrder (.inl ⟨d.1, d.2.1⟩) < S.dataOrder x := by
  simp only [dataOrder, ← h]
  by_cases e : u.1.chain = .inp <;> simp [nextBin, bin, entUse, d.2.2, e]

/-- Transfers go from the tracks of trees to the inputs. -/
theorem tracks_of_transfer {φ b} (h : S.rideAt φ b ≠ 0) : (∃ j q, φ.chain = .tree j q) ∧ b.chain = .inp := by
  unfold rideAt at h
  split at h
  next j q g e _ =>
    obtain ⟨_, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨_, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ⟨⟨j, q, e⟩, congrArg Bin.chain (ite_ne_right_iff.1 h).1⟩
  · exact (h rfl).elim

/-- A final table is defined before the data to which it is transferred. -/
theorem dataOrder_lt_of_transfer {φ : S.Fn} {x} (h : S.rideAt φ.1 (S.bin x) ≠ 0) :
    S.dataOrder (.inr φ) < S.dataOrder x := by
  obtain ⟨⟨j, q, e⟩, e'⟩ := S.tracks_of_transfer h
  rw [dataOrder, dataOrder, ite_eq_left e', ite_eq_right (by simp [bin, entUse, Final.use, e])]
  exact Nat.lt_add_right _ (Nat.lt_succ_self _)

end Engine

namespace Print
variable {S : Engine} {s : ℕ} {ε : ℝ} (μ : Print S s ε) (Γ : S.Circ) (O : Owed S.toSetting) (k : S.FKey) (κ : μ.SKey)
  (δ : S.Data)

/-- The polynomial to be cancelled in a category, given the data `A` (Definition 26.39): induced terms, initial terms,
remainders and transfers. -/
noncomputable def toCancel (A : S.Ent → S.P) (b : Bin S.toSetting) : S.P :=
  S.birth Γ δ b + S.start O b + ∑ u with S.nextBin u b.pay = b, μ.rest κ u (S.dataOf A u) b.pay * S.descent u +
    ∑ φ : S.Fn, C (S.ev k (A (.inr φ))) * S.rideAt φ.1 b

/-- One round of the recursion: what is to be cancelled in each category is spread over its records. -/
noncomputable def step (A : S.Ent → S.P) (x : S.Ent) : S.P :=
  route (S.ents (S.bin x)) S.Sp S.emb (μ.toCancel Γ O k κ δ A (S.bin x)) x

/-- The data of all records (Proposition 26.40), the fixed point of `step`. -/
noncomputable def datum : S.Ent → S.P := (μ.step Γ O k κ δ)^[2 * S.R + 4] 0

/-- The final table of a terminal: the value of its datum. -/
noncomputable def final (φ : S.Fn) : S.Tb := S.ev k (μ.datum Γ O k κ δ (.inr φ))

/-- Each datum depends only on data that are defined earlier. -/
theorem triangular_step : Triangular S.dataOrder (μ.step Γ O k κ δ) := fun x A A' h => by
  refine congrArg (route _ _ _ · x) (congrArg₂ (· + ·) (congrArg (_ + ·) (sum_congr rfl fun u hu => ?_))
    (sum_congr rfl fun φ _ => ?_))
  -- A remainder reads the data of the previous pass.
  · rw [show S.dataOf A u = S.dataOf A' u from
      _root_.funext fun d => h _ (S.dataOrder_lt_of_nextBin (mem_filter.1 hu).2 d)]
  -- A transfer reads the datum of a terminal of a tree, and goes to the inputs.
  · by_cases e : S.rideAt φ.1 (S.bin x) = 0
    · rw [e, mul_zero, mul_zero]
    · rw [h _ (S.dataOrder_lt_of_transfer e)]

/-- The data satisfy their defining equation. -/
theorem step_datum : μ.step Γ O k κ δ (μ.datum Γ O k κ δ) = μ.datum Γ O k κ δ :=
  (μ.triangular_step Γ O k κ δ).iterate_fixed S.dataOrder_le 0

theorem datum_mem (x : S.Ent) : μ.datum Γ O k κ δ x ∈ S.Sp x := μ.step_datum Γ O k κ δ ▸ route_mem ..

/-- A final table is blind to the set of its content. -/
theorem final_mem (φ : S.Fn) : μ.final Γ O k κ δ φ ∈ Bl (φ.1.x.set S.σ) :=
  Symbols.eval_mem_Bl (S.F.valid_value k) (μ.datum_mem Γ O k κ δ (.inr φ)).2

end Print

end Pke.IndependentFactors.Shift
