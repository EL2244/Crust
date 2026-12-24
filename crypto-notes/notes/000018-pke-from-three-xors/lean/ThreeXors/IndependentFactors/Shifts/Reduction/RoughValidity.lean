import ThreeXors.IndependentFactors.Shifts.Reduction.ColorsOfNodes
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.NamesOfIndices

/-! # Conditions that do not depend on the naming

Validity depends on windows and so on names, yet names have to be chosen for all valid objects. To break the circle,
each notion of validity is weakened to a *rough* one, which drops the conditions on windows and tags and bounds all
lengths by one constant c. The rough objects play the part of the raw objects of Section 26.4: they are the ones that
get counted and named.

All that the rough conditions need of the naming is the indices of the juntas, which they take as an argument. Every
valid object is rough (`IsDebt.rough`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset

namespace Setting

variable (T : Setting)

/-- The exponent for the number of grids of term width `m`, when the literals have the exponent k + 4. -/
def expGrid (k m : ℕ) : ℕ := Fintype.card (Fam T.R) * (T.R + 1) * ((k + 4) * m + 2)

/-- One number `c` bounds all the constants of the setting. -/
structure Bounded (k c : ℕ) : Prop where
  /-- The exponent for the feasible sets of the noise. -/
  Q : T.w.Q k ≤ c
  t : T.t ≤ c
  sN : ∀ i ≤ T.R, T.sN i ≤ c
  wB : ∀ i ≤ T.R, T.wB i ≤ c
  wD : ∀ h, ∀ i ≤ T.R, T.expGrid k (T.wD h i) ≤ c
  size : 4 * T.law.size + 6 ≤ c
  ty : Fintype.card T.Ty ≤ c
  /-- The length of the names inside a sharing. -/
  stair : ∀ i ≤ T.R, (T.stair i).len T.ht 0 ≤ c

theorem d₀_le : T.d₀ ≤ T.depth := by simp only [d₀, depth]; omega

theorem E_le : T.E ≤ T.L₀ := by simp only [L₀]; omega

variable {T} (c : ℕ) (p₀ : Sel T → ℕ)

/-- A junta that is small enough for every pass. -/
def RoughJunta (s : Sel T) : Prop := #s.S ≤ T.t ∧ ∀ b, s.f b = s.f (BiasedNoise.Shift.restrictTo s.S b)

/-- A carrier of some noise product. -/
def RoughCarrier (Y : T.Carriers) : Prop := ∃ π, T.A.IsCarrier π Y

/-- An item with a short core, a small junta and the index of that junta, in any noise product. -/
structure RoughItem (i : Item T) : Prop where
  plane : i.y.plane.Valid T.A.L₀ T.L.nI
  car : RoughCarrier i.y.x
  core : #i.K ≤ T.p.nC
  sel : RoughJunta i.sel
  index : i.y.j = p₀ i.sel

/-- A leaf in the tree of a rough item. Other leaves do not occur in unknowns. -/
def RoughLeaf : Leaf T → Prop
  | .tree i β => RoughItem p₀ i ∧ β.length ≤ T.depth
  | _ => False

/-- A tree wire of a rough item, or a gate that decrypts one of its leaves. -/
def RoughWire : Wire T → Prop
  | .node i β => RoughItem p₀ i ∧ β.length ≤ T.depth
  | .leaf l => RoughLeaf p₀ l
  | .slot l _ e _ => RoughLeaf p₀ l ∧ e ≤ T.L₀

/-- A pair whose entries are rough wires or 1. -/
def RoughPair (g : Bool → Option (Wire T)) : Prop := ∀ a g', g a = some g' → RoughWire p₀ g'

/-- An unknown that is a rough pair or a rough junta. -/
def RoughUnknown : Payee T → Prop
  | .pair g => RoughPair p₀ g
  | .sel s => RoughJunta s

/-- A class of bounded depth whose root class occurs. -/
def RoughClass (x : T.Cl) : Prop := x.1.Valid T.s T.ht ∧ x.2.length ≤ T.depth

/-- A format with bounded grades and at most `c` classes in each list. -/
structure RoughFormat (k : BatchFormat T) : Prop where
  dep : ∀ q, k.dep q ≤ T.R ∧ k.depT q ≤ T.R
  grade : k.grade < c
  TM : k.TM.card ≤ c ∧ ∀ x ∈ k.TM, RoughClass x
  TN : k.TN.length ≤ c ∧ ∀ x ∈ k.TN, RoughClass x

/-- A batch whose numbers are in range and whose format is rough. -/
structure RoughBatch (u : Use T) : Prop where
  level : u.level ≤ T.L₀
  pass : u.pass ≤ T.R
  id : u.id < T.L.nI
  kind : RoughFormat c u.kind

/-- A bin with a rough carrier and a rough unknown. -/
def RoughBin (y : Tg T) : Prop := RoughCarrier y.1 ∧ RoughUnknown p₀ y.2

/-- A header with rough parts, a grid of the right term width and terms of at most `c` literals. -/
structure RoughHeader (d : Head T) : Prop where
  use : RoughBatch c d.use
  tg : RoughBin p₀ (d.Y, d.pay)
  ka : T.L.Valid T.me (T.wD d.use.chain d.use.pass) d.ka
  be : #d.be ≤ c
  mu : #d.mu ≤ c

/-- A base root whose parts are rough or in range. -/
def RoughBase : Root T → Prop
  | .cell l _ o => l.1.Valid T.A.L₀ T.L.nI ∧ ∃ s, T.A.IsIdx s o
  | .real _ o | .copy _ _ o | .shift o => ∃ s, T.A.IsIdx s o
  | .lane v .. => T.B.IsHelperIndex v
  | .rek y _ K _ => T.A.IsName y ∧ #K ≤ T.p.nC
  | .shr u _ y _ | .cp u _ y .. => RoughBatch c u ∧ RoughBin p₀ y
  | _ => False

/-- A vertex of bounded depth below a root in `G`. -/
def RoughVertex (G : Root T → Prop) (ν : Node T) : Prop := G ν.1 ∧ ν.2.length ≤ T.depth

/-- An unknown term with a rough header and at most `c` open vertices, all below roots in `G`. -/
structure RoughTermIn (G : Root T → Prop) (d : Debt T) : Prop where
  head : RoughHeader c p₀ d.1
  node : d.2.length ≤ c ∧ ∀ ν ∈ d.2, RoughVertex G ν

/-- The rough form of `IsNew`: the roots that pass `n` might add to `G`. -/
def RoughNew (G : Root T → Prop) (n : ℕ) : Root T → Prop
  | .ren u j r β .. => RoughBatch c u ∧ u.pass = n ∧ j < c ∧ RoughVertex G (r, β)
  | .nrm d N τ Y h => RoughTermIn c p₀ G (d, N) ∧ τ.length ≤ c ∧ RoughCarrier Y ∧ h.length ≤ c ∧ ∀ x ∈ h, #x.1 ≤ c
  | _ => False

/-- The rough form of `Before`: the roots that might exist when a pass begins. -/
def RoughBefore : ℕ → Root T → Prop
  | 0 => RoughBase c p₀
  | n + 1 => fun r => RoughBefore n r ∨ RoughNew c p₀ (RoughBefore n) n r

end Setting

namespace Setting.Bounded

variable {T : Setting} {k c : ℕ} (h : T.Bounded k c)
include h

/-- `c` is large enough to absorb the small constants in the counting. -/
theorem le : 60 ≤ c := (le_expQ ..).trans h.Q

/-- `c` bounds the depth of the trees, and so the number of passes. -/
theorem depth_lt : T.depth + 6 ≤ c := by
  have : T.R < 2 ^ T.R := Nat.lt_two_pow_self
  have := h.t
  simp only [Setting.t, Setting.depth, pow_add] at *
  omega

theorem height_add_two_le : T.ht + 2 ≤ c := by
  have := h.stair 0 (Nat.zero_le _)
  have := Nat.mul_le_mul_left (T.ht + 1) (show 2 ≤ 14 * (T.stair 0).m + 7 by omega)
  unfold Stair.len at *
  omega

/-- `c` bounds the exponent for the number of literals. -/
theorem lits : k + 4 ≤ c := le_trans (by unfold Consts.Q₀; omega) ((Q₀_le_expQ ..).trans h.Q)

omit h in
/-- When the bounds grow from one pass to the next, it is enough to bound the last ones. -/
theorem of_graded (g : T.Graded) (Q : T.w.Q k ≤ c) (t : T.t ≤ c) (s : T.s ≤ c) (wt : T.p.wt ≤ c)
    (size : 4 * T.law.size + 6 ≤ c) (ty : Fintype.card T.Ty ≤ c) (stair : ∀ i ≤ T.R, (T.stair i).len T.ht 0 ≤ c) :
    T.Bounded k c := by
  have wD (h) (i) (hi : i ≤ T.R) : T.wD h i ≤ T.p.wt :=
    (g.wD_le_W h (Nat.le_succ_of_le hi)).trans (T.p.W_le h i (Nat.le_succ_of_le hi))
  refine ⟨Q, t, fun i hi => (g.sN_mono hi).trans s,
    fun i hi => (g.wB_le .inp i).trans ((wD _ i hi).trans wt), fun h i hi => le_trans ?_ ((Q₀_le_expQ ..).trans Q),
    size, ty, stair⟩
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (wD h i hi)) 2)).trans
    (Nat.le_succ_of_le (Nat.le_add_right ..))

end Setting.Bounded

namespace Ledger

open Setting

variable {S : Ledger} {k c : ℕ}

variable (S) in
/-- The index that the naming gives to a junta. -/
def juntaIndex (s : Sel S.toSetting) : ℕ := S.nm.pay (.sel s)

theorem IsSel.rough {s i} (h : S.IsSel s (2 ^ (i + 2))) (hi : i ≤ S.R + 1) : RoughJunta s :=
  ⟨h.1.trans (Nat.pow_le_pow_right two_pos (by omega)), h.2⟩

theorem IsItem.rough {i} (h : S.IsItem i) : RoughItem S.juntaIndex i :=
  ⟨h.name.plane, ⟨_, h.name.cont⟩, Fresh.card_le h.core.core, h.sel.rough (h.name.plane.pass.trans (Nat.le_succ _)),
    h.index⟩

theorem IsWire.rough {h a g} (hg : S.IsWire g) (side : S.OnSide h a (some g)) : RoughWire S.juntaIndex g := by
  have le := S.d₀_le
  rcases g with ⟨i, β⟩ | ⟨⟨i, β⟩ | _ | _⟩ | ⟨⟨i, β⟩ | _ | _, b, e, w⟩
  · exact ⟨hg.1.rough, hg.2.le.trans le⟩
  · exact ⟨hg.1.rough, hg.2.trans_le le⟩
  · cases h <;> simp [OnSide, Wire.tree] at side
  · cases h <;> simp [OnSide, Wire.tree] at side
  · exact ⟨⟨hg.1.1.rough, hg.1.2.trans_le le⟩, hg.2.2.trans S.E_le⟩
  · cases h <;> simp [OnSide, Wire.tree] at side
  · cases h <;> simp [OnSide, Wire.tree] at side

theorem IsPay.rough_pair {h e i g} (hπ : S.IsPay h e i (.pair g)) : RoughPair S.juntaIndex g := fun a g' e =>
  ((hπ a).2 g' e).1.rough (e ▸ (hπ a).1)

theorem IsPay.rough {h e i π} (hπ : S.IsPay h e i π) (hi : i ≤ S.R + 1) : RoughUnknown S.juntaIndex π := by
  cases π
  exacts [hπ.rough_pair, hπ.2.rough hi]

theorem roughClass_of_colored {x : S.Cl} {a} (h : S.col (.cls x) = some a) : RoughClass x :=
  let ⟨valid, col⟩ := Owner.holderColor_cls_eq_some.1 h
  ⟨valid, Nat.le_succ_of_le (length_lt_two_mul col).le⟩

theorem IsFormat.rough_of_le {h i x} (hx : S.IsFormat h i x) (hi : i + 2 ≤ c) (hs : S.sN i ≤ c) : RoughFormat c x := by
  refine ⟨hx.dep, by have := hx.grade; omega, ⟨?_, fun y hy => roughClass_of_colored (hx.colM y hy)⟩, ?_,
    fun y hy => roughClass_of_colored (hx.colN y hy)⟩ <;> obtain le | le := (by omega : i ≤ 1 ∨ 2 ≤ i)
  · exact (hx.early le).1.trans hs
  · simp [(hx.late le).1]
  · obtain ⟨-, y, e, -⟩ := hx.early le
    rw [e, List.length_singleton]
    omega
  · exact (hx.late le).2.2.trans hs

theorem IsCar.rough {u π m Y} (h : S.IsCar u π m Y) : RoughCarrier Y := by
  refine ⟨⟨u.chain, u.level, u.pass, u.slot, 0, u.id⟩, ?_⟩
  cases Y
  exacts [⟨h.1, h.2.1⟩, ⟨h.1, fun _ => h.2.2.1.2⟩]

theorem IsTg.rough {u y} (h : S.IsTg u y) (hu : u.pass ≤ S.R + 1) : RoughBin S.juntaIndex y :=
  ⟨h.car.rough, h.pay.rough hu⟩

theorem _root_.Pke.IndependentFactors.Shift.IsStage.le {T : Setting} {h e} (he : IsStage (T := T) h e) : e ≤ T.L₀ := by
  cases h <;> simp only [IsStage, Setting.L₀] at he ⊢ <;> omega

variable (hc : S.Bounded k c)
include hc

theorem IsFormat.rough {h i x} (hx : S.IsFormat h i x) (hi : i ≤ S.R) : RoughFormat c x :=
  hx.rough_of_le (by have := hc.depth_lt; simp only [Setting.depth] at this; omega) (hc.sN i hi)

theorem IsUse.rough {u} (h : S.IsUse u) : RoughBatch c u := ⟨h.stage.le, h.pass, h.id, h.kind.rough hc h.pass⟩

theorem IsHead.rough {d} (h : S.IsHead d) : RoughHeader c S.juntaIndex d := by
  have mu := h.mu.card_le.trans (hc.wB _ h.use.pass)
  have key : S.L.Valid S.me (S.wD d.use.chain d.use.pass) d.ka ∧ #d.be ≤ c := by
    have car := h.car
    cases e : d.Y with
    | state Y =>
      rw [e] at car
      obtain ⟨ka, -, be⟩ := h.early car.1
      exact ⟨ka.valid, be.card_le.trans (hc.wB _ h.use.pass)⟩
    | win x =>
      rw [e] at car
      obtain ⟨ka, be⟩ := h.late x e
      exact ⟨ka ▸ car.2.1.drop _, be ▸ mu⟩
  exact ⟨h.use.rough hc, ⟨h.car.rough, h.pay.rough (h.use.pass.trans (Nat.le_succ _))⟩, key.1, key.2, mu⟩

theorem IsBase.rough {r} (h : S.IsBase r) : RoughBase c S.juntaIndex r := by
  have tg {u y} (hu : S.IsUse u) (hy : S.IsTg u y) := And.intro (hu.rough hc) (hy.rough (hu.pass.trans (Nat.le_succ _)))
  cases r
  exacts [⟨h.1, _, h.2⟩, ⟨_, h.2⟩, ⟨_, h.2.2⟩, ⟨_, h⟩, h, ⟨h.2.1, Fresh.card_le h.2.2.1.core⟩, h, h, tg h.1 h.2.2,
    tg h.1 h.2.2]

theorem DebtIn.rough {G G' d} (h : S.DebtIn G d) (hG : ∀ r, G r → G' r) : RoughTermIn c S.juntaIndex G' d := by
  have kind := (h.head.use.rough hc).kind.TN
  rw [← h.cl] at kind
  exact ⟨h.head.rough hc, by simpa using kind.1, fun ν hν =>
    ⟨hG _ (h.node ν hν).1, by simpa [Node.cl] using (kind.2 _ (List.mem_map_of_mem hν)).2⟩⟩

theorem IsNew.rough {G G' n r} (h : S.IsNew G n r) (hG : ∀ r, G r → G' r) : RoughNew c S.juntaIndex G' n r := by
  cases r <;> try exact h.elim
  · obtain ⟨pass, d, hd, rfl, e⟩ := h
    have hd := hd.rough hc hG
    exact ⟨hd.head.use, pass, (List.getElem?_eq_some_iff.1 e).1.trans_le hd.node.1,
      hd.node.2 _ (List.mem_of_getElem? e)⟩
  · obtain ⟨-, hd, hτ, -, near, len, fresh⟩ := h
    have hd := hd.rough hc hG
    refine ⟨hd, hτ.trans_le hd.node.1, near.1.car.rough, len.trans_le hd.node.1, fun x hx => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact (fresh j hj (len ▸ hj)).card_le.trans (le_trans (by omega) hc.size)

theorem Before.rough {n r} (h : S.Before n r) : RoughBefore c S.juntaIndex n r := by
  induction n generalizing r with
  | zero => exact IsBase.rough hc h
  | succ n ih => exact h.imp ih fun h => h.rough hc fun _ => ih

/-- Every valid unknown term is rough, over the roots that might exist at its pass. -/
theorem IsDebt.rough {d} (h : S.IsDebt d) : RoughTermIn c S.juntaIndex (RoughBefore c S.juntaIndex d.1.use.pass) d :=
  DebtIn.rough hc h fun _ => Before.rough hc

theorem IsNamed.rough {ν} (h : S.IsNamed ν) : RoughVertex (RoughBefore c S.juntaIndex (S.R + 1)) ν :=
  ⟨Before.rough hc h.1, h.2.1⟩

end Ledger

end Pke.IndependentFactors.Shift
